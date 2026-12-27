import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s40684 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 9445498668943998795814) (lf 57349)) (node (lf 3154468875) (lf 109961363914776) (lf 3154468875) (lf 3154468875)) (node (lf 57729259970569) (lf 1144014369366425654) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258185) (lf 6936723444023752441864) (lf 7047258185) (lf 7047258185))) (node (node (lf 11342520455) (lf 3162431) (lf 8560226092389193351210) (lf 11342520455)) (node (lf 29140480991253) (lf 136350046027806) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920481182758518798) (lf 1062972116733624328) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7449976937) (lf 8560027917512914272268) (lf 7449976937) (lf 7449976937))) (node (node (lf 12013707411) (lf 3424633) (lf 7231979464182001549372) (lf 12013707411)) (node (lf 35737953542185) (lf 138551887888456) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728663) (lf 1062965521542905892) (lf 1728663) (lf 1728663)) (node (lf 16712130743) (lf 9445471634152094990350) (lf 16712130743) (lf 16712130743))) (node (node (lf 999903581552459926) (lf 92369915854888) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 96114251527134608588390430) (lf 9150395800859894513704) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1826975) (lf 1044957721713770556) (lf 1826975) (lf 1826975)) (node (lf 139104664527069) (lf 8707610890496253411364) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597579) (lf 3260687) (lf 9002857875967457067046) (lf 1597579)) (node (lf 4093943821) (lf 7527028270378879615000) (lf 4093943821) (lf 4093943821)) (node (lf 7969930299079227113608) (lf 927847081589604410) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117020816129196200) (lf 846751500763332616) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 2885787659) (lf 3359055) (lf 1071954575231483954) (lf 2885787659)) (node (lf 134702859460787) (lf 12214255662) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436465225) (lf 950363984375562252) (lf 5436465225) (lf 5436465225)) (node (lf 1990771) (lf 8707628891700623392780) (lf 1990771) (lf 1990771))) (node (node (lf 117110136316053) (lf 3441023) (lf 9445669817824467091516) (lf 117110136316053)) (node (lf 34638710399019) (lf 139654889193596) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901705) (lf 1153012772662566950) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950812216) (lf 9445579720543152078862) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1351717) (lf 98966985719860) (lf 1351717) (lf 1351717)) (node (lf 8657575999) (lf 9298275998224501112872) (lf 8657575999) (lf 8657575999)) (node (lf 1892515) (lf 1098994320709419076) (lf 1892515) (lf 1892515)) (node (lf 14093884496544902529086) (lf 7010564478907416199204) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 7010564482205951082538) (lf 10000343173)) (node (lf 11142112669538808283150) (lf 7084369463003828371480) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162629) (lf 9371900858127027437632) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 9445588724443871952904) (lf 1941613) (lf 1941613))) (node (node (lf 112159649513604) (lf 3375457) (lf 9003056040948131495986) (lf 112159649513604)) (node (lf 31339772796967) (lf 116560312827956) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728707) (lf 1004396184921784334) (lf 1728707) (lf 1728707)) (node (lf 68727329169461) (lf 7231970430594467725324) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671546515) (lf 11275624488) (lf 8707908145663846449220) (lf 10671546515)) (node (lf 4362575925) (lf 1144001175226794014) (lf 4362575925) (lf 4362575925)) (node (lf 614427) (lf 1062972119015325738) (lf 614427) (lf 614427)) (node (lf 8389615675) (lf 9445498659048394145812) (lf 8389615675) (lf 8389615675))) (node (node (lf 88859811120682653817520134) (lf 138549404860474) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 138546787074094) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 1153055659186454644) (lf 7852564549) (lf 7852564549)) (node (lf 8658083965) (lf 7231970443788607258660) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 11208302727) (lf 3195187) (lf 7231970447087142141994) (lf 11208302727)) (node (lf 133602945179827) (lf 7600977376260437671960) (lf 133602945179827) (lf 133602945179827)) (node (lf 130306960662733) (lf 1004392885984198664) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 6936615359831718608908) (lf 1957999) (lf 1957999))) (node (node (lf 1171597) (lf 3391851) (lf 1098982770468175928) (lf 1171597)) (node (lf 855784546461073558) (lf 13825065018) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9002984002601856041108) (lf 950367283447365652) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461525) (lf 8781587004781436207116) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 972861642219094152) (lf 13691805772) (lf 9445804952201567518828) (lf 972861642219094152)) (node (lf 35738356211759) (lf 9371810767442782191646) (lf 35738356211759) (lf 35738356211759)) (node (lf 1663131) (lf 116011630624824) (lf 1663131) (lf 1663131)) (node (lf 114852675792889672658419772) (lf 9445579723841686962196) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31338833158153) (lf 1117004870861127756) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172895966150788) (lf 9150404814656219037748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 7674485120582419595272) (lf 7449927719) (lf 7449927719)) (node (lf 8658034753) (lf 8781587017975575740452) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 855775192826708006) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 136349643374616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135754527527676485877768) (lf 9371810780636921724982) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 8781397851398063046664) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110512261111943) (lf 3440961) (lf 8707908131370195288106) (lf 110512261111943)) (node (lf 33538930286613) (lf 98967321215016) (lf 33538930286613) (lf 33538930286613)) (node (lf 113813078204559) (lf 1004380791624548364) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449944145) (lf 9445471633052583362572) (lf 7449944145) (lf 7449944145))) (node (node (lf 1220629) (lf 3187075) (lf 8781505966376422457404) (lf 1220629)) (node (lf 66524279119913) (lf 136353133035596) (lf 66524279119913) (lf 66524279119913)) (node (lf 2023623) (lf 1153044111160246308) (lf 2023623) (lf 2023623)) (node (lf 17114783927) (lf 8707628892800135020558) (lf 17114783927) (lf 17114783927))) (node (node (lf 253977) (lf 100066497314862) (lf 253977) (lf 253977)) (node (lf 140200551833759) (lf 9150404808059149271080) (lf 140200551833759) (lf 140200551833759)) (node (lf 827459) (lf 1071979319478042684) (lf 827459) (lf 827459)) (node (lf 9445872513900345131228) (lf 765702100364902436) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1089541) (lf 3195157) (lf 8781505954281794551846) (lf 1089541)) (node (lf 1351139265865924644) (lf 810731499300438040) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 8560262142083443753096) (lf 1144019866924613690) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 1098953083654176776) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476770955) (lf 3375445) (lf 7674692309255023198258) (lf 11476770955)) (node (lf 103915996881045) (lf 13690830894) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448841) (lf 1004417075508805644) (lf 5436448841) (lf 5436448841)) (node (lf 16846332147) (lf 6936777489418304241676) (lf 16846332147) (lf 16846332147))) (node (node (lf 954862087250813074) (lf 10939990040) (lf 9445777904215524180028) (lf 954862087250813074)) (node (lf 94905178124558541550665770) (lf 7379454321087469649950) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885013) (lf 116009885696042) (lf 16711885013) (lf 16711885013)) (node (lf 141303956283625) (lf 738671706507608084) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 99517145063557) (lf 1135006073083625524) (lf 99517145063557) (lf 99517145063557)) (node (lf 8657575993) (lf 98959939239982) (lf 8657575993) (lf 8657575993)) (node (lf 1990851) (lf 1071972723750453328) (lf 1990851) (lf 1990851)) (node (lf 141304358953151) (lf 8781451909986754379812) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11074117765) (lf 3162407) (lf 9002812842170206535722) (lf 11074117765)) (node (lf 1581225) (lf 9150404799263056248856) (lf 1581225) (lf 1581225)) (node (lf 51132458639373) (lf 7600977402648716738632) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501005) (lf 8560226073697495678984) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961448981879698046982) (lf 3490145) (lf 9445831941913494585394) (lf 9961448981879698046982)) (node (lf 31339772698647) (lf 12214288438) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610181) (lf 950363984509779982) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434676557187076642734132) (lf 8781496932788888633356) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12282159239) (lf 12080930868) (lf 8707908152260916215888) (lf 12282159239)) (node (lf 139101174472885) (lf 7084369466302363254814) (lf 139101174472885) (lf 139101174472885)) (node (lf 1810643) (lf 1153037514493132842) (lf 1810643) (lf 1810643)) (node (lf 8255266875) (lf 8707664924895688933396) (lf 8255266875) (lf 8255266875))) (node (node (lf 819747502366670982) (lf 954868685058244672) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 117111747322053) (lf 1116998268757737518) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 6124949611188743929864) (lf 16443580645) (lf 16443580645)) (node (lf 70927023808577) (lf 8781496945983028166692) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 8781496949281563050026) (lf 11208417415)) (node (lf 1089971177462849698) (lf 9150539907251877609496) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 130306960629901) (lf 950357387037261832) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735087) (lf 666609714423037964) (lf 8523735087) (lf 8523735087))) (node (node (lf 1712271) (lf 3408241) (lf 1062957271447273528) (lf 1712271)) (node (lf 1107989974220062870) (lf 17046683706) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 974937) (lf 1004393987374891044) (lf 974937) (lf 974937)) (node (lf 9298276040563618513076) (lf 9445777877827245113356) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3959676955) (lf 14228676692) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956079) (lf 9298113863140357341214) (lf 69823350956079) (lf 69823350956079)) (node (lf 761941) (lf 127558314950712) (lf 761941) (lf 761941)) (node (lf 114852675792886373586534460) (lf 9445669795834234535956) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11342766245) (lf 1135023667417153620) (lf 11342766245) (lf 11342766245)) (node (lf 13893181639) (lf 7600959377255090946100) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 8707529810309797806088) (lf 16577798375) (lf 16577798375)) (node (lf 141304358969537) (lf 8781695104366632828964) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 1098969576328593446) (lf 1335429)) (node (lf 128654337392778) (lf 711652307095502872) (lf 128654337392778) (lf 128654337392778)) (node (lf 110514274869385) (lf 9371846809433940754486) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608430249) (lf 7010528434717234380808) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110511187370117) (lf 3178821) (lf 9445795908718429044778) (lf 110511187370117)) (node (lf 64325255864341) (lf 109962437656616) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191291231262545068174) (lf 950350790235832332) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8657936465) (lf 7674593209172499939340) (lf 8657936465) (lf 8657936465))) (node (node (lf 83418980840614172431630340) (lf 3416479) (lf 8560172059089269456956) (lf 83418980840614172431630340)) (node (lf 66524816023577) (lf 136353267253326) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777753) (lf 1004406082137194534) (lf 1777753) (lf 1777753)) (node (lf 66528440393785) (lf 846754799298215950) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 303139) (lf 105557613084718) (lf 303139) (lf 303139)) (node (lf 139650863194270) (lf 1144006672785031208) (lf 139650863194270) (lf 139650863194270)) (node (lf 1892581) (lf 1153044112770859068) (lf 1892581) (lf 1892581)) (node (lf 9335178535360133824700) (lf 7674611236765148987428) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630585349) (lf 3326229) (lf 8781587019075087368230) (lf 4630585349)) (node (lf 61026049810471) (lf 1116976278525034520) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 1135043453861691450) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 7674692286165279014920) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 3359063) (lf 9002857882564526833714) (lf 13624270987)) (node (lf 846776247694688404) (lf 16912449582) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14027448525) (lf 1062972117002059788) (lf 14027448525) (lf 14027448525)) (node (lf 9224480056519836713138) (lf 846753699786588172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 107212584632344) (lf 9445804925813288452156) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 9371702681051725103134) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711884953) (lf 950363986388828202) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812360920) (lf 9002749779680795328532) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1026913085091496068) (lf 100066497347638) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 17248559295) (lf 918834384642424878) (lf 17248559295) (lf 17248559295)) (node (lf 1876069) (lf 1099005866588143720) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106334) (lf 855774093315080228) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 882798990016839722) (lf 13221798021)) (node (lf 30240126951443) (lf 1116976278525132824) (lf 30240126951443) (lf 30240126951443)) (node (lf 100344827939109294114947084) (lf 9372062992111659581512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 9445669789237164769288) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13892706443) (lf 3195235) (lf 1044938474622779448) (lf 13892706443)) (node (lf 93696104730989123407855654) (lf 113261912113206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632852) (lf 1071979316391034894) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576213) (lf 8560145011103226118156) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3825410069) (lf 1335354) (lf 9003074071839315427408) (lf 3825410069)) (node (lf 16913006781) (lf 7822239229252087496734) (lf 16913006781) (lf 16913006781)) (node (lf 1827027) (lf 950367285460631602) (lf 1827027) (lf 1827027)) (node (lf 17114816755) (lf 882786895388934164) (lf 17114816755) (lf 17114816755))) (node (node (lf 1035927981061849222) (lf 1144019869408149568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 1117002666804314158) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 7010393326728413020168) (lf 15906676933) (lf 15906676933)) (node (lf 8658067577) (lf 8707718976887310499876) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 40134926082057) (lf 3178809) (lf 7674701312056231444522) (lf 40134926082057)) (node (lf 1482805) (lf 98966650126366) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132620) (lf 1004406080123928584) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773485263) (lf 6125057699778824273932) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114358739894408) (lf 3506545) (lf 1062977062656868408) (lf 114358739894408)) (node (lf 31339772813337) (lf 116561118134336) (lf 31339772813337) (lf 31339772813337)) (node (lf 12618104419557378146326) (lf 116009483042852) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 9298276040562678857908) (lf 9445831921022773657612) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 86871821664394) (lf 16913031292) (lf 86871821664394) (lf 86871821664394)) (node (lf 69823216705591) (lf 819747494782418984) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369941) (lf 140751649374264) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245757) (lf 9445804903823055896596) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 128104447402121) (lf 1144052856904466556) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893165191) (lf 9150512901047276126260) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 6936714436824497684488) (lf 16040911047) (lf 16040911047)) (node (lf 141304291852480) (lf 9445795905419894161444) (lf 141304291852480) (lf 141304291852480))))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 7674692302657953431590) (lf 1335431)) (node (lf 7315218469) (lf 9371657641756916432920) (lf 7315218469) (lf 7315218469)) (node (lf 128107668906181) (lf 9150539923744552026166) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835670185) (lf 8707628889501600137224) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 110512261243017) (lf 3293509) (lf 855781789896474674) (lf 110512261243017)) (node (lf 64324987297813) (lf 136350717116456) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 116007872430092) (lf 1712209) (lf 1712209)) (node (lf 1657385143260479568) (lf 6936741460621285212172) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 117108257235091) (lf 3539325) (lf 8560226102284798001212) (lf 117108257235091)) (node (lf 94300641436780481776877592) (lf 138552693194836) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 5973385241) (lf 1062965521677123622) (lf 5973385241) (lf 5973385241)) (node (lf 66528305946681) (lf 7674692289463813898254) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1351843) (lf 136350381572142) (lf 1351843) (lf 1351843)) (node (lf 35738356260921) (lf 9150503887250951602216) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876131) (lf 1153044112905076798) (lf 1876131) (lf 1876131)) (node (lf 14093889002893577470062) (lf 9002776810074652622884) (lf 14093889002893577470062) (lf 14093889002893577470062)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 9445795906519405789222) (lf 2483200005)) (node (lf 34637770711055) (lf 7084360455804573614104) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772246155) (lf 7822320312737077985344) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 9002857859474782650376) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3359067) (lf 8781505960878864318514) (lf 1155085)) (node (lf 9002857884217955877012) (lf 105565196386356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 1153044109549633548) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 1062926485121597452) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268893331) (lf 1135014318682636312) (lf 9445804926912800079934) (lf 10268893331)) (node (lf 68723839311931) (lf 864777994169073694) (lf 68723839311931) (lf 68723839311931)) (node (lf 761883) (lf 1004417077522071594) (lf 761883) (lf 761883)) (node (lf 1153058410315186392) (lf 765693304271880212) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 30239724216359) (lf 1135014320695902262) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 105557411708974) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1099008065611399276) (lf 7047258149) (lf 7047258149)) (node (lf 9408965512754617893054) (lf 1071946878650089508) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617319431) (lf 3457325) (lf 1071950177184972842) (lf 2617319431)) (node (lf 92484965266054652776169490) (lf 9150449835259330035736) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 112713566560397) (lf 1004379691844468744) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307833233612) (lf 9445795890026731372552) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 113810124955787) (lf 3211625) (lf 1153024867290284088) (lf 113810124955787)) (node (lf 105015642841255) (lf 139650191573046) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 950352989795991572) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028021) (lf 8707745985290935238668) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84122774184073) (lf 12885450816) (lf 9445795942803289505896) (lf 84122774184073)) (node (lf 35738356244535) (lf 1144001175226892318) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728715) (lf 1153037515030003762) (lf 1728715) (lf 1728715)) (node (lf 70926889558077) (lf 1153002877057695764) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 57727112241189) (lf 1117002671837872200) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172896167502018) (lf 1144052852273938478) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 8707493781512778776584) (lf 15369543845) (lf 15369543845)) (node (lf 8658067521) (lf 8560172045895129923620) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 79791760605869319544422404) (lf 3359035) (lf 9445588743135569625130) (lf 79791760605869319544422404)) (node (lf 64325255864371) (lf 109961766567966) (lf 64325255864371) (lf 64325255864371)) (node (lf 61028331806735) (lf 1004417075240370184) (lf 61028331806735) (lf 61028331806735)) (node (lf 131407344877774) (lf 6936714439023520940044) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3422773267) (lf 3309941) (lf 1099008059235991608) (lf 3422773267)) (node (lf 66524816023607) (lf 112163608428616) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023641) (lf 1004407181514620964) (lf 2023641) (lf 2023641)) (node (lf 8523800631) (lf 6936714440123032567822) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014032031895) (lf 900827138461597726) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638307647519) (lf 1134999473395974184) (lf 34638307647519) (lf 34638307647519)) (node (lf 16980353229) (lf 950367286131720252) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719037) (lf 6936723459416915230756) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15637749897) (lf 98966247473176) (lf 15637749897) (lf 15637749897)) (node (lf 57729259987013) (lf 9372080995515052818484) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 8560027915313891016712) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195139) (lf 7010528451209908797478) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 801731996895559718) (lf 155653)) (node (lf 7181033515) (lf 112160387203096) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874249) (lf 7527136373262611120182) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032777) (lf 7674593206973476683784) (lf 8121032777) (lf 8121032777))) (node (node (lf 13490004103) (lf 3350935) (lf 8707800044979138199594) (lf 13490004103)) (node (lf 64324987412517) (lf 138549069316126) (lf 64324987412517) (lf 64324987412517)) (node (lf 131405666967751) (lf 1098994316682887176) (lf 131405666967751) (lf 131405666967751)) (node (lf 8657952877) (lf 8707601870102859120652) (lf 8657952877) (lf 8657952877))) (node (node (lf 12013723795) (lf 3449251) (lf 7674701321951836094524) (lf 12013723795)) (node (lf 35737953542169) (lf 139651399532616) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827015) (lf 1062972118612672548) (lf 1827015) (lf 1827015)) (node (lf 17114783987) (lf 6936723447322287325198) (lf 17114783987) (lf 17114783987))) (node (node (lf 999903581552459918) (lf 810740302842593320) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691372703) (lf 819747495050919976) (lf 106115691372703) (lf 106115691372703)) (node (lf 1056849) (lf 1062965523153518652) (lf 1056849) (lf 1056849)) (node (lf 139104664527037) (lf 8781397866791225835556) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335443) (lf 3293455) (lf 9445579733737291612198) (lf 1335443)) (node (lf 7315365925) (lf 7600815246673852039192) (lf 7315365925) (lf 7315365925)) (node (lf 8560226109437932765320) (lf 954868679756480570) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117020815994978472) (lf 936823494652919816) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 2885804043) (lf 3440975) (lf 1098976173398360114) (lf 2885804043)) (node (lf 99517816152213) (lf 475182) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465225) (lf 1004407179904008204) (lf 5436465225) (lf 5436465225)) (node (lf 8255348851) (lf 8781415867995595816972) (lf 8255348851) (lf 8255348851))) (node (node (lf 117110136283269) (lf 3473791) (lf 8707908141265799938108) (lf 117110136283269)) (node (lf 33539064487979) (lf 756691601904173086) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973286937) (lf 1153037514224697382) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445145505848) (lf 9445804900524521013262) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3557105701) (lf 954870335466537012) (lf 3557105701) (lf 3557105701)) (node (lf 4362575929) (lf 9372062974519473537064) (lf 4362575929) (lf 4362575929)) (node (lf 1990891) (lf 1044951125986181200) (lf 1990891) (lf 1990891)) (node (lf 141304358985967) (lf 7674647265562168016932) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 8560090984400371990570) (lf 11074084997)) (node (lf 11142328850567594852390) (lf 7379517368183718068248) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 9298276011418640646208) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742797) (lf 7674728314962298044424) (lf 7315742797) (lf 7315742797))) (node (node (lf 1171471) (lf 3408225) (lf 9445777898717966041138) (lf 1171471)) (node (lf 31339772796951) (lf 136351522422836) (lf 31339772796951) (lf 31339772796951)) (node (lf 1990867) (lf 122605076414478) (lf 1990867) (lf 1990867)) (node (lf 112434676557187077582389300) (lf 7674692288364302270476) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12282159251) (lf 13087604776) (lf 9445777908613570691140) (lf 12282159251)) (node (lf 68723839311925) (lf 6715425577628246376478) (lf 68723839311925) (lf 68723839311925)) (node (lf 1007643) (lf 1071972721200316458) (lf 1007643) (lf 1007643)) (node (lf 8523833459) (lf 801722101290909716) (lf 8523833459) (lf 8523833459))) (node (node (lf 100616656707719) (lf 138551552344122) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681079912863791333380) (lf 139646432919598) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 1153055659991761012) (lf 7852564517) (lf 7852564517)) (node (lf 70927023841345) (lf 7674692301558441803812) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13355786375) (lf 3326259) (lf 7674692304856976687146) (lf 13355786375)) (node (lf 133602810945683) (lf 9298077831044803428376) (lf 133602810945683) (lf 133602810945683)) (node (lf 130306155323533) (lf 1004393985495842824) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960527) (lf 8707502790911056789516) (lf 7449960527) (lf 7449960527))) (node (node (lf 14026924173) (lf 3162479) (lf 1153025966801928248) (lf 14026924173)) (node (lf 1107989974220161190) (lf 14227767354) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003002017000365523092) (lf 1044951121959649300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461493) (lf 9445669791436188024844) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118757524684936) (lf 13825761358) (lf 9445831973799331790956) (lf 118757524684936)) (node (lf 35738356211743) (lf 9150485867354883948574) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056347) (lf 116012436029496) (lf 2056347) (lf 2056347)) (node (lf 114852675792889672658288700) (lf 8781505944386189901844) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 57728185999397) (lf 1135019269370642508) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 1116991671687921716) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 6272559592575707807752) (lf 7986798631) (lf 7986798631)) (node (lf 1056833) (lf 9002947946860493013028) (lf 1056833) (lf 1056833))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1044926379994841126) (lf 1106053)) (node (lf 11476942986) (lf 138548666662936) (lf 11476942986) (lf 11476942986)) (node (lf 99135754527527676485861384) (lf 7527172402059630149686) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751456828358694338600) (lf 9445480638052814864392) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10268778629) (lf 3506497) (lf 9003056036550084984874) (lf 10268778629)) (node (lf 64325524332597) (lf 100066832859176) (lf 64325524332597) (lf 64325524332597)) (node (lf 131405532717199) (lf 950340894631034892) (lf 131405532717199) (lf 131405532717199)) (node (lf 8657952849) (lf 6272640659568023879692) (lf 8657952849) (lf 8657952849))) (node (node (lf 46730922074117) (lf 3219847) (lf 9002866895261339729980) (lf 46730922074117)) (node (lf 66524279119897) (lf 138552156323916) (lf 66524279119897) (lf 66524279119897)) (node (lf 1630359) (lf 950352991003951142) (lf 1630359) (lf 1630359)) (node (lf 16577781943) (lf 8781415869095107444750) (lf 16577781943) (lf 16577781943))) (node (node (lf 532511) (lf 107214597963822) (lf 532511) (lf 532511)) (node (lf 105565935550622) (lf 9371765736944066543656) (lf 105565935550622) (lf 105565935550622)) (node (lf 942183) (lf 1098994320172548156) (lf 942183) (lf 942183)) (node (lf 9445872513900345131196) (lf 6936741473815424745508) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 872488965) (lf 3227925) (lf 9445588740936546369574) (lf 872488965)) (node (lf 1351139265865875468) (lf 819738698689396760) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 1663051) (lf 1117002666804314170) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261412394) (lf 1152996279987929096) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13624254603) (lf 3391829) (lf 8560136024794692288562) (lf 13624254603)) (node (lf 134702859460773) (lf 13825065006) (lf 134702859460773) (lf 134702859460773)) (node (lf 663629) (lf 1044951121422778380) (lf 663629) (lf 663629)) (node (lf 16443662515) (lf 7010564465713276665868) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230218758660702340) (lf 10201096216) (lf 8781713131959281877052) (lf 7822230218758660702340)) (node (lf 94905178124558541550665754) (lf 7600815249972386922526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 122606955462698) (lf 14564368537) (lf 14564368537)) (node (lf 141303956283609) (lf 6936714443421567451156) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 125906229469349) (lf 1135014320561684532) (lf 125906229469349) (lf 125906229469349)) (node (lf 11806492703664705601592) (lf 1116991671687872558) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990819) (lf 1153037517043269712) (lf 1990819) (lf 1990819)) (node (lf 141304358887615) (lf 9002812838871671652388) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 9445534699940041080874) (lf 13221601413)) (node (lf 1573032) (lf 9371765728147973521432) (lf 1573032) (lf 1573032)) (node (lf 59928551661581) (lf 9150503904843137646664) (lf 59928551661581) (lf 59928551661581)) (node (lf 1024109) (lf 8707800026287440527368) (lf 1024109) (lf 1024109))) (node (node (lf 9961593097067773902854) (lf 3514795) (lf 855787287454646328) (lf 9961593097067773902854)) (node (lf 65424767508519) (lf 105565330604086) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 1004407180038225934) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028083) (lf 9002857861673805905932) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6715326495144419672198) (lf 13087703092) (lf 8781695128555888640080) (lf 6715326495144419672198)) (node (lf 12886450356) (lf 7379517371482252951582) (lf 12886450356) (lf 12886450356)) (node (lf 1810635) (lf 1153044111562899498) (lf 1810635) (lf 1810635)) (node (lf 17114833147) (lf 9002812830075578630164) (lf 17114833147) (lf 17114833147))) (node (node (lf 1035927981128999074) (lf 1116999922857476160) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125907840344261) (lf 1135012667535654958) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 6272523563778688778248) (lf 15638241477) (lf 15638241477)) (node (lf 1056895) (lf 9002857874867945439268) (lf 1056895) (lf 1056895)))) (node (node (node (lf 13356032135) (lf 3408183) (lf 9002857878166480322602) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 9372062965723380514840) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132676) (lf 116007603994632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449731119) (lf 6936642381429482881036) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155209) (lf 3441009) (lf 1044949469739221048) (lf 1155209)) (node (lf 9076653868811560468630) (lf 109964048269376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729111) (lf 950352990869733412) (lf 729111) (lf 729111)) (node (lf 9298276040563618382004) (lf 8781713105571002810380) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 3959644179) (lf 16644333688) (lf 3959644179) (lf 3959644179)) (node (lf 69823350956063) (lf 9298275992726942973982) (lf 69823350956063) (lf 69823350956063)) (node (lf 761933) (lf 129756532932664) (lf 761933) (lf 761933)) (node (lf 141304224768245) (lf 9003056024455457079316) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 128104447402149) (lf 1144030866671910996) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503794375) (lf 9150485879449511854132) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 6125057697579801018376) (lf 15638257863) (lf 15638257863)) (node (lf 141304224751809) (lf 9445777891021384646692) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 1153012772662345766) (lf 1597573)) (node (lf 128654337392778) (lf 711652307900809240) (lf 128654337392778) (lf 128654337392778)) (node (lf 128106595147913) (lf 9298077847537477845046) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 7231889363602151653384) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11342651529) (lf 3195205) (lf 9445804915917683802154) (lf 11342651529)) (node (lf 33538661720085) (lf 112161460944936) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125297806) (lf 950352989259120652) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8657903697) (lf 8560036924712169029644) (lf 8657903697) (lf 8657903697))) (node (node (lf 10182981059645083369476) (lf 3441021) (lf 8707746011679214305340) (lf 10182981059645083369476)) (node (lf 66524279021593) (lf 138552290541646) (lf 66524279021593) (lf 66524279021593)) (node (lf 729173) (lf 950373881725190182) (lf 729173) (lf 729173)) (node (lf 70926621122665) (lf 1044913185855307790) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 319523) (lf 109964249595950) (lf 319523) (lf 319523)) (node (lf 1144019871287656606) (lf 7600923341861002149928) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925349) (lf 1062972120357503038) (lf 1925349) (lf 1925349)) (node (lf 9445872510601273245884) (lf 8560054952304818077732) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1409392645) (lf 3424537) (lf 9445669805729839185958) (lf 1409392645)) (node (lf 34637770743823) (lf 1134990677302951960) (lf 34637770743823) (lf 34637770743823)) (node (lf 13758980235) (lf 1144050653250650170) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 8560136001704948105224) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 3408215) (lf 9445579740334361378866) (lf 11476885643)) (node (lf 1098981675319574692) (lf 17046683694) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14027448521) (lf 1071972719187050508) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 855760899175546892) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 819744752580083736) (lf 9445831947411052724284) (lf 3691192343)) (node (lf 1548349) (lf 810734797835321374) (lf 1548349) (lf 1548349)) (node (lf 761939) (lf 1004407181917274154) (lf 761939) (lf 761939)) (node (lf 1153058410315284712) (lf 9445471637450629873684) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8412526037914533249156) (lf 900819991971561526) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17248559293) (lf 927841584031383598) (lf 17248559293) (lf 17248559293)) (node (lf 7315726437) (lf 1153049062116687976) (lf 7315726437) (lf 7315726437)) (node (lf 9445881521099733975230) (lf 936838887815708708) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7231862348606289805445) (lf 3195179) (lf 936842186350592042) (lf 7231862348606289805445)) (node (lf 63225610018867) (lf 1143997876692008984) (lf 63225610018867) (lf 63225610018867)) (node (lf 100344827939109294114897932) (lf 9372081013107238862932) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590605) (lf 8707908112678497615880) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671480967) (lf 3309923) (lf 1062952873400696888) (lf 10671480967)) (node (lf 93696104730989123407855638) (lf 116560447045686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 1153044109683851278) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664576181) (lf 8707718963693170966540) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759285257) (lf 1597498) (lf 9445795929609149972560) (lf 31337759285257)) (node (lf 16912982196) (lf 9150404802561591132190) (lf 16912982196) (lf 16912982196)) (node (lf 1827019) (lf 1044951123972915250) (lf 1827019) (lf 1827019)) (node (lf 17114816747) (lf 936830091722686484) (lf 17114816747) (lf 17114816747))) (node (node (lf 1384489) (lf 918844288233209928) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 1144024264971190318) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 7231754255613330292744) (lf 15906676901) (lf 15906676901)) (node (lf 8658067577) (lf 8781505953182282924068) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9740061028098481635332) (lf 3211577) (lf 8560145027595900534826) (lf 9740061028098481635332)) (node (lf 33538930286643) (lf 100066161770526) (lf 33538930286643) (lf 33538930286643)) (node (lf 8707854107422429315212) (lf 1004407179635572744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773452495) (lf 6272631652368769122316) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1204243) (lf 3178869) (lf 1071984262045827128) (lf 1204243)) (node (lf 66524279136309) (lf 136352327729216) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777875) (lf 122606552809508) (lf 1777875) (lf 1777875)) (node (lf 2023543) (lf 6125057700878335901710) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 17046986878) (lf 1302559) (lf 1302559)) (node (lf 34638576082975) (lf 92362869424168) (lf 34638576082975) (lf 34638576082975)) (node (lf 8389369933) (lf 140752454680632) (lf 8389369933) (lf 8389369933)) (node (lf 139105067180221) (lf 9445831925420820168724) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11342749833) (lf 86871619387416) (lf 11342749833) (lf 11342749833)) (node (lf 15503777927) (lf 9150539922645040398388) (lf 15503777927) (lf 15503777927)) (node (lf 16040911015) (lf 7010501413119470108680) (lf 16040911015) (lf 16040911015)) (node (lf 141304157634752) (lf 9445831934216913190948) (lf 141304157634752) (lf 141304157634752))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 8560136018197622521894) (lf 1597575)) (node (lf 4093992973) (lf 756688303369289752) (lf 4093992973) (lf 4093992973)) (node (lf 128106595131529) (lf 9298276005921082507318) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425608) (lf 9445498652451324379144) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7379454317793297612932) (lf 3342661) (lf 936846584397103154) (lf 7379454317793297612932)) (node (lf 93091568025198314593337364) (lf 138549740404776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523156041) (lf 122604942196748) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657395038999380048) (lf 7010528436916257636364) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 117110136283283) (lf 3359103) (lf 8707800054874742849596) (lf 117110136283283)) (node (lf 94300641405253634983526424) (lf 139652204838996) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 729161) (lf 1062972118746890278) (lf 729161) (lf 729161)) (node (lf 70926621024313) (lf 8560136005003482988558) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1368227) (lf 139648916504622) (lf 1368227) (lf 1368227)) (node (lf 4362592317) (lf 9298086847040151207976) (lf 4362592317) (lf 4362592317)) (node (lf 1925351) (lf 950373883738456132) (lf 1925351) (lf 1925351)) (node (lf 14093889002893577470014) (lf 9445498667844487168036) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 4630683653) (lf 3244321) (lf 9445804913718660546598) (lf 4630683653)) (node (lf 61027123585063) (lf 7379508360984463310872) (lf 61027123585063) (lf 61027123585063)) (node (lf 8634004080183119200394) (lf 9150485886046581620800) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 9445579717244617195528) (lf 16846250155) (lf 16846250155))) (node (node (lf 1207006482449645572) (lf 3391835) (lf 9445588747533616136242) (lf 1207006482449645572)) (node (lf 1098981675319459988) (lf 109963242962996) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 696403) (lf 1004392886386851854) (lf 696403) (lf 696403)) (node (lf 68727597867061) (lf 1098955282677432332) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10671562903) (lf 1144021517937393688) (lf 8560226106682844512324) (lf 10671562903)) (node (lf 4094124085) (lf 900806791724908574) (lf 4094124085) (lf 4094124085)) (node (lf 680011) (lf 1044951123436044330) (lf 680011) (lf 680011)) (node (lf 1153058410180968664) (lf 6936741465019331723284) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 88858040197222780681601030) (lf 1144021519950659638) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630403) (lf 109955995090990) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1099008066416705644) (lf 7852630117) (lf 7852630117)) (node (lf 2105473) (lf 1098968476816965668) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617368583) (lf 3359023) (lf 1098971775351849002) (lf 2617368583)) (node (lf 92487031319406406334308386) (lf 7527172385566955733016) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 130305886871693) (lf 1004380791356112904) (lf 130305886871693) (lf 130305886871693)) (node (lf 138554371817676) (lf 9445804897225986129928) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 113810124955783) (lf 3260777) (lf 1044939574134423608) (lf 113810124955783)) (node (lf 100617327796375) (lf 12885426234) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406084) (lf 116008409301012) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641205973) (lf 9445615748240659480588) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 84122707067016) (lf 13087801408) (lf 9003083092232709718120) (lf 84122707067016)) (node (lf 35738356244527) (lf 7379562407478526738462) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056403) (lf 116011093688376) (lf 2056403) (lf 2056403)) (node (lf 70926889492541) (lf 7010609506107596963860) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 31338833174537) (lf 1135017070347386952) (lf 31338833174537) (lf 31338833174537)) (node (lf 7822338331541218279556) (lf 819754092120686644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 9445363544462503018504) (lf 1892455) (lf 1892455)) (node (lf 8658067521) (lf 9445615761434799013924) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9740205152083657170950) (lf 3391803) (lf 7674728333653995716650) (lf 9740205152083657170950)) (node (lf 33538661834789) (lf 112160789856286) (lf 33538661834789) (lf 33538661834789)) (node (lf 12322920481182758551622) (lf 1044951121154342920) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 139654017663182) (lf 7010501415318493364236) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 82814444134824463330082835) (lf 3252619) (lf 1153051255569743928) (lf 82814444134824463330082835)) (node (lf 31339772715033) (lf 113263120072776) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777815) (lf 950373881590972452) (lf 1777815) (lf 1777815)) (node (lf 16712130803) (lf 8560027918612425900046) (lf 16712130803) (lf 16712130803))) (node (node (lf 105014032031887) (lf 954870333990141982) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216672815) (lf 1144006672784932904) (lf 69823216672815) (lf 69823216672815)) (node (lf 138553297895628) (lf 950373883201585212) (lf 138553297895628) (lf 138553297895628)) (node (lf 141304224653533) (lf 7231871364596804927524) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1044928033423917192) (lf 100065759117336) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874309) (lf 864791188308705334) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 8707601867903835865096) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 8560054953404329705510) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 6936777503711955402790) (lf 90119)) (node (lf 3959775243) (lf 113259898847256) (lf 3959775243) (lf 3959775243)) (node (lf 99135754527527676485877828) (lf 7600923349557583544374) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8121032745) (lf 8560036922513145774088) (lf 8121032745) (lf 8121032745))) (node (node (lf 92919001325703) (lf 3375425) (lf 8781587021274110623786) (lf 92919001325703)) (node (lf 64324987412501) (lf 139648580960286) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405666967695) (lf 1153037512211431432) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976913) (lf 8781388846397831544844) (lf 7449976913) (lf 7449976913))) (node (node (lf 12013756563) (lf 3473785) (lf 8560145037491505184828) (lf 12013756563)) (node (lf 66524816023605) (lf 113263388508236) (lf 66524816023605) (lf 66524816023605)) (node (lf 2023647) (lf 1071979317867429924) (lf 2023647) (lf 2023647)) (node (lf 16577880247) (lf 765690005736996878) (lf 16577880247) (lf 16577880247))) (node (node (lf 999903581552427150) (lf 1135014319756378152) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200686117047) (lf 7527091329569755938856) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585337443753328720) (lf 1062972120223285308) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 139104664395965) (lf 9445480653445977653284) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597587) (lf 3424531) (lf 7674701309857208188966) (lf 1597587)) (node (lf 7315169293) (lf 7822176175558769311768) (lf 7315169293) (lf 7315169293)) (node (lf 8560262138234951729288) (lf 1116998268757737530) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 1044909887320424456) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 3457359) (lf 1153019369732112434) (lf 9597722763)) (node (lf 134702322573477) (lf 12885426222) (lf 134702322573477) (lf 134702322573477)) (node (lf 663631) (lf 950367282910494732) (lf 663631) (lf 663631)) (node (lf 7852679219) (lf 9445498654650347634700) (lf 7852679219) (lf 7852679219))) (node (node (lf 810731505810817156) (lf 3506559) (lf 8781695117560772362300) (lf 810731505810817156)) (node (lf 34638576115755) (lf 756691602709479454) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901657) (lf 1153044111294464038) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955257345633878072) (lf 6272631656766815633428) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6778429477) (lf 1116991674574110772) (lf 6778429477) (lf 6778429477)) (node (lf 70922862567481) (lf 9372080988917983051816) (lf 70922862567481) (lf 70922862567481)) (node (lf 1925315) (lf 1062965524495695952) (lf 1925315) (lf 1925315)) (node (lf 141304358985919) (lf 8560090981101837107236) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 8707664936990316838954) (lf 13221568645)) (node (lf 11142328850567594852366) (lf 7527091320773662916632) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162573) (lf 9372062987713613070400) (lf 59928820162573) (lf 59928820162573)) (node (lf 893035) (lf 8781532959386884407304) (lf 893035) (lf 893035))) (node (node (lf 43433863536651) (lf 3440993) (lf 9003074055346641010738) (lf 43433863536651)) (node (lf 65424767508531) (lf 138550545711156) (lf 65424767508531) (lf 65424767508531)) (node (lf 1728659) (lf 950362884998135822) (lf 1728659) (lf 1728659)) (node (lf 112434528969722038816768052) (lf 8560136003903971360780) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10671546503) (lf 1335342) (lf 9003074065242245660740) (lf 10671546503)) (node (lf 8389140541) (lf 9150395795362336374814) (lf 8389140541) (lf 8389140541)) (node (lf 12765696388744587329562) (lf 1071979318270083114) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 8523833451) (lf 6936777493816350752788) (lf 8523833451) (lf 8523833451))) (node (node (lf 127005875314855) (lf 139648916504634) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115941660810297348) (lf 900825483422728238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 5460866824533992112136) (lf 6778560549) (lf 6778560549)) (node (lf 8658083961) (lf 8560136017098110894116) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 8560136020396645777450) (lf 11208351879)) (node (lf 133602945163411) (lf 9371864807339775852568) (lf 133602945163411) (lf 133602945163411)) (node (lf 130306960629957) (lf 950352988990685192) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960495) (lf 6051198665889813790732) (lf 7449960495) (lf 7449960495))) (node (node (lf 1171593) (lf 3285391) (lf 936856480001851448) (lf 1171593)) (node (lf 1107989974220161174) (lf 16643981370) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 729171) (lf 1062965520469164052) (lf 729171) (lf 729171)) (node (lf 139104664330421) (lf 8707908114877520871436) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118757524668552) (lf 13826023502) (lf 9445831974898843418734) (lf 118757524668552)) (node (lf 69823350956087) (lf 9298077834343338311710) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956932425629850) (lf 127550328823864) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852675792889672121417788) (lf 9445588731040941719572) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 57727112224777) (lf 1144026468625399884) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302198343) (lf 7379562419573154644020) (lf 5302198343) (lf 5302198343)) (node (lf 6912794663) (lf 6936642379230459625480) (lf 6912794663) (lf 6912794663)) (node (lf 141304359002361) (lf 9445669804630327558180) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 1062940778772758566) (lf 1138821)) (node (lf 15704875170) (lf 139648178307096) (lf 15704875170) (lf 15704875170)) (node (lf 114912455614661) (lf 7822320307239519846454) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915977) (lf 765686707202113544) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11342520453) (lf 3522881) (lf 9445777894319919530026) (lf 11342520453)) (node (lf 31339638464533) (lf 11274764328) (lf 31339638464533) (lf 31339638464533)) (node (lf 131405532684431) (lf 950349690724188172) (lf 131405532684431) (lf 131405532684431)) (node (lf 8657936489) (lf 747674507715854348) (lf 8657936489) (lf 8657936489))) (node (node (lf 46732801155093) (lf 3375485) (lf 9445588753031174275132) (lf 46732801155093)) (node (lf 35737953443865) (lf 139651667968076) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023575) (lf 1004396186532397094) (lf 2023575) (lf 2023575)) (node (lf 9372063017957968363702) (lf 801718802756026382) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 532505) (lf 10939220014) (lf 532505) (lf 532505)) (node (lf 139650863194294) (lf 900812289283145768) (lf 139650863194294) (lf 139650863194294)) (node (lf 942147) (lf 1099000917242314812) (lf 942147) (lf 942147)) (node (lf 9445872513900345000124) (lf 7010528450110397169700) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1409359877) (lf 3277077) (lf 8560226090190170095654) (lf 1409359877)) (node (lf 34637770743847) (lf 83566776401944) (lf 34637770743847) (lf 34637770743847)) (node (lf 5302231115) (lf 1135017065582231610) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 7010609499510527197192) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403045515) (lf 3424597) (lf 8707709977384637136946) (lf 10403045515)) (node (lf 134702859460757) (lf 14227767342) (lf 134702859460757) (lf 134702859460757)) (node (lf 663625) (lf 1044957718492545036) (lf 663625) (lf 663625)) (node (lf 16577880243) (lf 7674647252368028483596) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087049461892) (lf 13087473688) (lf 9003074060844199149628) (lf 954862087049461892)) (node (lf 94905178124558541550600218) (lf 9150341752166807830558) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885001) (lf 950362886877184042) (lf 16711885001) (lf 16711885001)) (node (lf 136905641238745) (lf 7674584206371291693076) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 810740302977712260) (lf 1144013272338382900) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12953575613) (lf 100059450884142) (lf 12953575613) (lf 12953575613)) (node (lf 1597603) (lf 1062977069569114216) (lf 1597603) (lf 1597603)) (node (lf 140204578824383) (lf 9445534696641506197540) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11074183301) (lf 3227943) (lf 846770192461004842) (lf 11074183301)) (node (lf 1466419) (lf 864774695634288664) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947140) (lf 9298077857433082495048) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893005) (lf 8781587002582412951560) (lf 893005) (lf 893005))) (node (node (lf 9961593105863866925062) (lf 3539297) (lf 882808885621522488) (lf 9961593105863866925062)) (node (lf 34638307680295) (lf 109963377180726) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632900) (lf 1004417075643023374) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641320661) (lf 9445579719443640451084) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1253401) (lf 12215148598) (lf 9445777915210640457808) (lf 1253401)) (node (lf 138551351550132) (lf 7527091324072197799966) (lf 138551351550132) (lf 138551351550132)) (node (lf 2056413) (lf 116010422566962) (lf 2056413) (lf 2056413)) (node (lf 16980599027) (lf 9445534687845413175316) (lf 16980599027) (lf 16980599027))) (node (node (lf 1035920284480454790) (lf 1135012670153392192) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 112713432342661) (lf 1144019866924613678) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 630578718380752904) (lf 15638241445) (lf 15638241445)) (node (lf 8658083905) (lf 9445579732637779984420) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 9445579735936314867754) (lf 7305658333200028598407)) (node (lf 1089970077883973778) (lf 92369580261406) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8117504253868195217548) (lf 122604673761288) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438094895) (lf 9002677717688710758412) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1712269) (lf 3457393) (lf 1062963868517138488) (lf 1712269)) (node (lf 35737953558581) (lf 112163071557696) (lf 35737953558581) (lf 35737953558581)) (node (lf 974919) (lf 1004396186398179364) (lf 974919) (lf 974919)) (node (lf 9150688575524852891828) (lf 9445795892225754628108) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10671579283) (lf 16644595832) (lf 10671579283) (lf 10671579283)) (node (lf 34638576148527) (lf 9372062969021915398174) (lf 34638576148527) (lf 34638576148527)) (node (lf 1024093) (lf 129757338239032) (lf 1024093) (lf 1024093)) (node (lf 141304224768237) (lf 9003074038853966594068) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11342766217) (lf 1135043458626453624) (lf 11342766217) (lf 11342766217)) (node (lf 13490512007) (lf 9150503893848021368884) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 6272631650169745866760) (lf 15638257831) (lf 15638257831)) (node (lf 141304291885304) (lf 8781713118765142343716) (lf 141304291885304) (lf 141304291885304))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 7010609516003201613862) (lf 1138823)) (node (lf 4093992997) (lf 7526983234382605828120) (lf 4093992997) (lf 4093992997)) (node (lf 128107132035269) (lf 9371864823832450269238) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899561) (lf 7674611221371986198536) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13490135177) (lf 3227973) (lf 9445831937515448074282) (lf 13490135177)) (node (lf 64325524299813) (lf 113260972589096) (lf 64325524299813) (lf 64325524299813)) (node (lf 8781650092566125265038) (lf 1004396184787566604) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380159482921549904) (lf 6567806579146423091212) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 10182981059645284720644) (lf 3473789) (lf 8781532987974186729532) (lf 10182981059645284720644)) (node (lf 94298575369917379513745432) (lf 139651802185806) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 5973385289) (lf 1044951123167608870) (lf 5973385289) (lf 5973385289)) (node (lf 70926621122617) (lf 7010609502809062080526) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 352291) (lf 112163272884270) (lf 352291) (lf 352291)) (node (lf 139650796011678) (lf 7527172394363048755240) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990885) (lf 1071972722542493758) (lf 1990885) (lf 1990885)) (node (lf 2089087) (lf 8707628904894762926116) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 8707908129171172032550) (lf 2483134469)) (node (lf 61027123585067) (lf 6715425574329711493144) (lf 61027123585067) (lf 61027123585067)) (node (lf 15772278987) (lf 7527172407557188288576) (lf 15772278987) (lf 15772278987)) (node (lf 16846282987) (lf 8707709954294892953608) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624500363) (lf 3424599) (lf 7674701316454277955634) (lf 13624500363)) (node (lf 1098981675319574676) (lf 100067638165556) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14027432137) (lf 1071979316256817164) (lf 14027432137) (lf 14027432137)) (node (lf 66528306159701) (lf 882782497342423052) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3691175955) (lf 878301993096364056) (lf 8560226103384309628990) (lf 3691175955)) (node (lf 35738222026805) (lf 819741997224280094) (lf 35738222026805) (lf 35738222026805)) (node (lf 761931) (lf 950367284923760682) (lf 761931) (lf 761931)) (node (lf 1153058410315284696) (lf 6936723450620822208532) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1026919682161262724) (lf 900827140072210486) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 140750441922748) (lf 1116992771199516718) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852597349) (lf 1153049062921994344) (lf 7852597349) (lf 7852597349)) (node (lf 9445881521099197104318) (lf 1044925280483213348) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1105927) (lf 3309867) (lf 1044928579018096682) (lf 1105927)) (node (lf 32439284424723) (lf 7527136356769936703512) (lf 32439284424723) (lf 32439284424723)) (node (lf 130306155323595) (lf 9372081032898448162936) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930598604) (lf 9445777875628221857800) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13892706439) (lf 3342691) (lf 1071960072789655608) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 136351656640566) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771093) (lf 950349691261059092) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104933028069) (lf 8781505939988143390732) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3825410057) (lf 12885426211) (lf 9445804936808404729936) (lf 3825410057)) (node (lf 138551351550132) (lf 9371765731446508404766) (lf 138551351550132) (lf 138551351550132)) (node (lf 2056415) (lf 1062965522482430002) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 1062930883168108564) (lf 2072701) (lf 2072701))) (node (node (lf 31338833174565) (lf 927851487487967304) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111747289221) (lf 1135043453861691438) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 7674476113383164837896) (lf 16443547845) (lf 16443547845)) (node (lf 70926889590849) (lf 9002866882067200196644) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9740205143286557491204) (lf 3277113) (lf 8707718980185845383210) (lf 9740205143286557491204)) (node (lf 31339638579237) (lf 10603675678) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898083468) (lf 936823494854443016) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983758) (lf 6567779557548658819084) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3422724115) (lf 3195253) (lf 1099005860212703288) (lf 3422724115)) (node (lf 35737953558569) (lf 138551351017536) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827033) (lf 950362886474530852) (lf 1827033) (lf 1827033)) (node (lf 8523817079) (lf 6272631653468280750094) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228112399) (lf 17047249022) (lf 4228112399) (lf 4228112399)) (node (lf 69823216705583) (lf 864783491727212584) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832804045) (lf 950363987596787772) (lf 14832804045) (lf 14832804045)) (node (lf 141304224719085) (lf 6272640672762163413028) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15637749925) (lf 92369177608216) (lf 15637749925) (lf 15637749925)) (node (lf 8486430125394151096454) (lf 9298276004821570879540) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 7231862342004387381256) (lf 16577781927) (lf 16577781927)) (node (lf 3162371) (lf 765703199876530214) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204363) (lf 3162383) (lf 8707709970787567370278) (lf 1204363)) (node (lf 7315365931) (lf 6641584554839210524696) (lf 7315365931) (lf 7315365931)) (node (lf 128107132035209) (lf 9372062982216054931510) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425576) (lf 6936777487219280986120) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1138699) (lf 3424585) (lf 1044932977064607794) (lf 1138699)) (node (lf 103915996995749) (lf 139649252048936) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436465229) (lf 950362884863918092) (lf 5436465229) (lf 5436465229)) (node (lf 1657395038999347280) (lf 7674611223571009454092) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 99516071190661) (lf 3383707) (lf 8781587031169715273788) (lf 99516071190661)) (node (lf 94300641436780481642561560) (lf 138555109113976) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 991321) (lf 1071979318001647654) (lf 991321) (lf 991321)) (node (lf 113643749955258445950943320) (lf 8707709957593427836942) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1400995) (lf 819754099167117364) (lf 1400995) (lf 1400995)) (node (lf 4362592313) (lf 9371873823335123632168) (lf 4362592313) (lf 4362592313)) (node (lf 1990887) (lf 1044951125180874820) (lf 1990887) (lf 1990887)) (node (lf 14093889002893577404478) (lf 801730897383931940) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 4630814725) (lf 3277089) (lf 801734195918815274) (lf 4630814725)) (node (lf 61026049777679) (lf 9150395792063801491480) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 9150512907644345892928) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 7674701293364533772296) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758472331) (lf 3440987) (lf 8707800049377184710706) (lf 13758472331)) (node (lf 1499191) (lf 112162266251316) (lf 1499191) (lf 1499191)) (node (lf 679955) (lf 1004393985898496014) (lf 679955) (lf 679955)) (node (lf 66528306044981) (lf 1152998479011184652) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10268893319) (lf 10940039198) (lf 8707800059272789360708) (lf 10268893319)) (node (lf 68723570860085) (lf 927828389891784734) (lf 68723570860085) (lf 68723570860085)) (node (lf 1007699) (lf 1044957720505810986) (lf 1007699) (lf 1007699)) (node (lf 2056315) (lf 7010528441314304147476) (lf 2056315) (lf 2056315))) (node (node (lf 88859811120685952419553314) (lf 105564055535674) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663171) (lf 113254932627502) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1153051261139943532) (lf 7315693637) (lf 7315693637)) (node (lf 70927023841401) (lf 1153011673150717988) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 1153014971685601322) (lf 4765048839)) (node (lf 92487031301390908245950482) (lf 7600959361861928157208) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306155323589) (lf 950340894362599432) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598604) (lf 6051171644292049518604) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 927828394254614662) (lf 3309929) (lf 1062953972912341048) (lf 927828394254614662)) (node (lf 135801968418983) (lf 13422362682) (lf 135801968418983) (lf 135801968418983)) (node (lf 8117540287063797563540) (lf 950362885400789012) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641205941) (lf 8560226075896518934540) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 972861642219094152) (lf 13423108168) (lf 9445831971600308535400) (lf 972861642219094152)) (node (lf 35738356244511) (lf 7527136360068471586846) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728667) (lf 122608163455032) (lf 1728667) (lf 1728667)) (node (lf 68727329366077) (lf 8707709960891962720276) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 57728185999399) (lf 1144024269602144328) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412634141899923931268) (lf 7084369478396991160372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 6051171642093026263048) (lf 7449944167) (lf 7449944167)) (node (lf 1056889) (lf 8560226089090658467876) (lf 1056889) (lf 1056889)))) (node (node (node (lf 9740205152083657170948) (lf 3506491) (lf 8707746001783609655338) (lf 9740205152083657170948)) (node (lf 33538661834773) (lf 113260301500446) (lf 33538661834773) (lf 33538661834773)) (node (lf 12322785372643846045710) (lf 1044957718224109576) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 139654017630414) (lf 7231862344203410636812) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10134659219) (lf 3375481) (lf 1153052355081388088) (lf 10134659219)) (node (lf 66524279136297) (lf 116561655005256) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728711) (lf 1004417077119418404) (lf 1728711) (lf 1728711)) (node (lf 17114800375) (lf 8707601871202370748430) (lf 17114800375) (lf 17114800375))) (node (node (lf 105014031999119) (lf 1134996726899245086) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216672799) (lf 6715425583125804515368) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827023) (lf 1004417078730031164) (lf 1827023) (lf 1827023)) (node (lf 141304224653501) (lf 7674593222366639472676) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1400875) (lf 10201022488) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 918834384642457654) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032807) (lf 9445471630853560107016) (lf 8121032807) (lf 8121032807)) (node (lf 3252619) (lf 8707628905994274553894) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 846767993437749286) (lf 155655)) (node (lf 7181131819) (lf 116558433779736) (lf 7181131819) (lf 7181131819)) (node (lf 99135164195684672269221896) (lf 9150449851752004452406) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047028777) (lf 8707610875103090622472) (lf 7047028777) (lf 7047028777))) (node (node (lf 110511187370119) (lf 3408193) (lf 9445669807928862441514) (lf 110511187370119)) (node (lf 33538930286629) (lf 11274666024) (lf 33538930286629) (lf 33538930286629)) (node (lf 131405532717255) (lf 1153044109281198088) (lf 131405532717255) (lf 131405532717255)) (node (lf 8657952873) (lf 9002749775282748817420) (lf 8657952873) (lf 8657952873))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 8707718990081450033212) (lf 7748434236364146507923)) (node (lf 31339638497305) (lf 116561923440716) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826967) (lf 1153037514090479652) (lf 1826967) (lf 1826967)) (node (lf 17114783975) (lf 6936741461720796839950) (lf 17114783975) (lf 17114783975))) (node (node (lf 8191210140077751713934) (lf 98966985670702) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117023) (lf 7822239234749645635624) (lf 140200686117023) (lf 140200686117023)) (node (lf 843877) (lf 1071972722408276028) (lf 843877) (lf 843877)) (node (lf 139104127525053) (lf 6567806592340562624548) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 8560145025396877279270) (lf 7158066364012550996100)) (node (lf 7315365901) (lf 9150341748868272947224) (lf 7315365901) (lf 7315365901)) (node (lf 8560262142083443769480) (lf 1135012667535654970) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 1062924286098341896) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403029131) (lf 3490127) (lf 7010609522600271380530) (lf 10403029131)) (node (lf 134702322573461) (lf 13422362670) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448841) (lf 950373879980359692) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 801717703244398604) (lf 16577896691) (lf 16577896691))) (node (node (lf 954846693886673028) (lf 3539327) (lf 9003056046445689634876) (lf 954846693886673028)) (node (lf 94902964506261946789871642) (lf 7084306415907579953182) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564368585) (lf 950357389318963242) (lf 14564368585) (lf 14564368585)) (node (lf 141303956300009) (lf 6567779561946705330196) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88255274414891845003001860) (lf 1116999922052169780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8657575997) (lf 819754091852234798) (lf 8657575997) (lf 8657575997)) (node (lf 1925283) (lf 1062972121565462608) (lf 1925283) (lf 1925283)) (node (lf 141304358953199) (lf 8707664933691781955620) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10000375941) (lf 3326245) (lf 8781451913285289263146) (lf 10000375941)) (node (lf 91277957943849737030778894) (lf 7822239225953552613400) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59929625468997) (lf 9372081002112122585152) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315693645) (lf 9002893888271801679880) (lf 7315693645) (lf 7315693645))) (node (node (lf 43433863667727) (lf 3473761) (lf 9445795913116475555890) (lf 43433863667727)) (node (lf 34638441930791) (lf 139650057355316) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 1004406080526581774) (lf 1744981) (lf 1744981)) (node (lf 112434676543674628493180980) (lf 8707709956493916209164) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12282224791) (lf 1597486) (lf 9445795923012080205892) (lf 12282224791)) (node (lf 8389107765) (lf 819741997492781086) (lf 8389107765) (lf 8389107765)) (node (lf 1827037) (lf 1098994318964588586) (lf 1827037) (lf 1827037)) (node (lf 8523833403) (lf 7674647256766074994708) (lf 8523833403) (lf 8523833403))) (node (node (lf 127005875298439) (lf 927847081589628992) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115943859833552900) (lf 927847081589604398) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 6051162634893771505672) (lf 15906709733) (lf 15906709733)) (node (lf 8658083961) (lf 8707709969688055742500) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 13355835527) (lf 3424565) (lf 8707709972986590625834) (lf 13355835527)) (node (lf 819754100241744018) (lf 9371873814539030609944) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 130305886822541) (lf 1004396184519131144) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 6567707499954620760076) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026924169) (lf 3375473) (lf 1044942872669356088) (lf 14026924169)) (node (lf 1107986125593821334) (lf 16912449594) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 729159) (lf 1153037513016737812) (lf 729159) (lf 729159)) (node (lf 9298276040563618513108) (lf 9003056020057410568204) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1269787) (lf 14228414548) (lf 1269787) (lf 1269787)) (node (lf 35738356146207) (lf 9150539910550412492830) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810525) (lf 127557509644344) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 8707800032884510294036) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 57728185999369) (lf 1117009268907638868) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302181895) (lf 9150449850652492824628) (lf 5302181895) (lf 5302181895)) (node (lf 16040927463) (lf 7674512142180183867400) (lf 16040927463) (lf 16040927463)) (node (lf 141304359002305) (lf 8707908128071660404772) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 1071947978161717286) (lf 1204357)) (node (lf 128654337392778) (lf 6198817661073102192664) (lf 128654337392778) (lf 128654337392778)) (node (lf 128106595147973) (lf 9298059833138968330294) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915945) (lf 6936741458422261956616) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 92919001325701) (lf 3547567) (lf 8781713122063677227050) (lf 92919001325701)) (node (lf 64325255864357) (lf 105564391079976) (lf 64325255864357) (lf 64325255864357)) (node (lf 8781650092566125297862) (lf 1004392886252634124) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315726417) (lf 6936723446222775697420) (lf 7315726417) (lf 7315726417))) (node (node (lf 10182836929063844724740) (lf 3391869) (lf 7674728343549600366652) (lf 10182836929063844724740)) (node (lf 66524816023593) (lf 116562057658446) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798002143725928598) (lf 950362886608748582) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2039929) (lf 6936777490517815869454) (lf 2039929) (lf 2039929))) (node (node (lf 158333969612824) (lf 105564055535662) (lf 158333969612824) (lf 158333969612824)) (node (lf 1144019871287656606) (lf 1116985074618155048) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 106994141370981130044981282) (lf 1153037515701092412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513899808129212) (lf 7231889378995314442276) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483101701) (lf 3293461) (lf 8707800042780114944038) (lf 2483101701)) (node (lf 25841409253391) (lf 864774695634190360) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893214411) (lf 1144024264971190330) (lf 13893214411) (lf 13893214411)) (node (lf 16846266603) (lf 7231970428395444469768) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476787339) (lf 3490133) (lf 8781496953679609561138) (lf 11476787339)) (node (lf 134702322458773) (lf 16643981358) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912858317001) (lf 1062965519932293132) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846315699) (lf 8707664920497642422284) (lf 16846315699) (lf 16846315699))) (node (node (lf 954862087250813060) (lf 878288798956634136) (lf 9445795918614033694780) (lf 954862087250813060)) (node (lf 94905178115550791936065562) (lf 9297915704756752678942) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564270233) (lf 1004406082405629994) (lf 14564270233) (lf 14564270233)) (node (lf 141303956185305) (lf 8707601874500905631764) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1026919682362613922) (lf 1144021519816441908) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 141300197744829) (lf 864791188308672558) (lf 141300197744829) (lf 141300197744829)) (node (lf 8929278100447367282850) (lf 1062977070374420584) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204310388927) (lf 846766893926121508) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221666949) (lf 3260711) (lf 855777391849963562) (lf 13221666949)) (node (lf 32439284441139) (lf 900803493190123544) (lf 32439284441139) (lf 32439284441139)) (node (lf 100344827885064449117683724) (lf 7822347338732888768584) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501005) (lf 9002947931467330224136) (lf 8389501005) (lf 8389501005))) (node (node (lf 10671480971) (lf 3162467) (lf 936852081955274808) (lf 10671480971)) (node (lf 93694038668630720082395158) (lf 112162400469046) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762089264516544363790356) (lf 1044957718626762766) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641320629) (lf 7231979437793722482700) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1677893641) (lf 13087719478) (lf 8781713142954398154832) (lf 1677893641)) (node (lf 138551351550132) (lf 7600878300367170224158) (lf 138551351550132) (lf 138551351550132)) (node (lf 1810587) (lf 950362887414054962) (lf 1810587) (lf 1810587)) (node (lf 16980599019) (lf 846758097833099284) (lf 16980599019) (lf 16980599019))) (node (node (lf 8486322021408760414342) (lf 1135014321366990912) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377215173) (lf 927851479636181038) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 6936606350433440595976) (lf 16443613413) (lf 16443613413)) (node (lf 8658083905) (lf 8560145024297365651492) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 1122313) (lf 3522871) (lf 7231979454286396899370) (lf 1122313)) (node (lf 1089971177395601554) (lf 10603577374) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8707800064226900869260) (lf 950362884595482632) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110621361574202983892762670) (lf 9445399575458545303564) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1712265) (lf 3482023) (lf 1071971067906097208) (lf 1712265)) (node (lf 31339772813353) (lf 113262583201856) (lf 31339772813353) (lf 31339772813353)) (node (lf 974871) (lf 950357388916310052) (lf 974871) (lf 974871)) (node (lf 9298262528114529304756) (lf 9445804899425009385484) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671579275) (lf 16912769148) (lf 10671579275) (lf 10671579275)) (node (lf 34638576148511) (lf 810740295393460264) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820749) (lf 134154579509304) (lf 6241820749) (lf 6241820749)) (node (lf 139105067245805) (lf 9445795896623801139220) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15637749927) (lf 1144052854756982908) (lf 15637749927) (lf 15637749927)) (node (lf 15503843527) (lf 9298077846437966217268) (lf 15503843527) (lf 15503843527)) (node (lf 16577847527) (lf 738665109437841416) (lf 16577847527) (lf 16577847527)) (node (lf 141304291885248) (lf 9003074047650059616292) (lf 141304291885248) (lf 141304291885248))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 7231970444888118886438) (lf 1204359)) (node (lf 2885984269) (lf 9297870665461944008728) (lf 2885984269) (lf 2885984269)) (node (lf 114912455598217) (lf 9150512902146787754038) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108474212521) (lf 8560054936911655288840) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13490266249) (lf 3260741) (lf 846774590507515954) (lf 13490266249)) (node (lf 64325524299797) (lf 116559507521576) (lf 64325524299797) (lf 64325524299797)) (node (lf 8781650092016033906830) (lf 950357387305697292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395038999380072) (lf 765688906225369100) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 99516071190675) (lf 3506557) (lf 9445615774628938547260) (lf 99516071190675)) (node (lf 94300641436780481776877608) (lf 136353669906516) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 8120901717) (lf 1044957720237375526) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077753) (lf 7231970431693979353102) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 417827) (lf 116561319460910) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 9150485872852442087464) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 1071979319612260414) (lf 1876163) (lf 1876163)) (node (lf 70927023726655) (lf 8781415881189735350308) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 9445777892120896274470) (lf 4630618117)) (node (lf 61026049810447) (lf 810731499703140376) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893197963) (lf 7600959383852160712768) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 8781496930589865377800) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 8707718984583891894322) (lf 7453250302387237781643)) (node (lf 1098977826827436180) (lf 12080070708) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912791199944) (lf 1098994316951322636) (lf 114912791199944) (lf 114912791199944)) (node (lf 66528306159669) (lf 1044912086343680012) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 3691241495) (lf 954870333587488792) (lf 8781587032269226901566) (lf 3691241495)) (node (lf 4362575931) (lf 86865311285278) (lf 4362575931) (lf 4362575931)) (node (lf 1007709) (lf 950373881993625642) (lf 1007709) (lf 1007709)) (node (lf 1121531563521933528) (lf 6567806583544469602324) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1368103) (lf 918841538581725238) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 1144014369366392878) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1071986468652433516) (lf 7047258181) (lf 7047258181)) (node (lf 9445881518900173848766) (lf 1062939679261130788) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1006706695) (lf 3391789) (lf 1062942977796014122) (lf 1006706695)) (node (lf 63225878470707) (lf 7822284261949826400280) (lf 63225878470707) (lf 63225878470707)) (node (lf 130305886871749) (lf 950336496316022792) (lf 130305886871749) (lf 130305886871749)) (node (lf 138554371817700) (lf 8781713103371979554824) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13892837519) (lf 3178857) (lf 1098981670956531768) (lf 13892837519)) (node (lf 93696104730988573316399126) (lf 138550679928886) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007206549) (lf 950350790772703252) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028053) (lf 7674728317161321299980) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 84628054252196339615170568) (lf 12886237248) (lf 9003074085033454960744) (lf 84628054252196339615170568)) (node (lf 1564735) (lf 864777994169171998) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 1098994319501459506) (lf 1826971) (lf 1826971)) (node (lf 70926889558125) (lf 1098959680723943444) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 22542605918217) (lf 954873085252239432) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377182341) (lf 1144050653250650158) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547813) (lf 8559919828922833928200) (lf 16443547813) (lf 16443547813)) (node (lf 1056893) (lf 9445588739837034741796) (lf 1056893) (lf 1056893)))) (node (node (node (lf 9740205152082650513412) (lf 3309881) (lf 8781505956480817807402) (lf 9740205152082650513412)) (node (lf 31339638579221) (lf 105563719991326) (lf 31339638579221) (lf 31339638579221)) (node (lf 1695823) (lf 950373879711924232) (lf 1695823) (lf 1695823)) (node (lf 139654017663206) (lf 738667308461096972) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3422740499) (lf 3277173) (lf 1153049056546455608) (lf 3422740499)) (node (lf 35737953558553) (lf 139650862661696) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777863) (lf 1004406082002976804) (lf 1777863) (lf 1777863)) (node (lf 8121147447) (lf 738668407972724750) (lf 8121147447) (lf 8121147447))) (node (node (lf 10551816850382935736334) (lf 107212987285534) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 69823216705567) (lf 1116985074618056744) (lf 69823216705567) (lf 69823216705567)) (node (lf 16980353237) (lf 1004407183125233724) (lf 16980353237) (lf 16980353237)) (node (lf 141304224719069) (lf 747687701855387684) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 128104447385737) (lf 10200924184) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 9372062981116543303732) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 7674584199774221926408) (lf 15503777959) (lf 15503777959)) (node (lf 3187075) (lf 6936741474914936373286) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335435) (lf 3244303) (lf 8781496947082539794470) (lf 1335435)) (node (lf 7315218445) (lf 7379454317788934766616) (lf 7315218445) (lf 7315218445)) (node (lf 8560262142083443769540) (lf 900825483422728250) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1049465172316979368) (lf 7674647250169005228040) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1006739467) (lf 3391821) (lf 1062947375842525234) (lf 1006739467)) (node (lf 103915996995733) (lf 12080021550) (lf 103915996995733) (lf 103915996995733)) (node (lf 5436465229) (lf 1004406080392364044) (lf 5436465229) (lf 5436465229)) (node (lf 1657395038865129552) (lf 8560054939110678544396) (lf 1657395038865129552) (lf 1657395038865129552))) (node (node (lf 117108257235077) (lf 3408255) (lf 9002947960054632546364) (lf 117108257235077)) (node (lf 34638710399027) (lf 139654620758136) (lf 34638710399027) (lf 34638710399027)) (node (lf 729113) (lf 1098994318696153126) (lf 729113) (lf 729113)) (node (lf 113643749955258445950943288) (lf 8781496933888400261134) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1466531) (lf 878301994975412276) (lf 1466531) (lf 1466531)) (node (lf 70922862583865) (lf 9150539916047970631720) (lf 70922862583865) (lf 70922862583865)) (node (lf 1892547) (lf 1062965523690389572) (lf 1892547) (lf 1892547)) (node (lf 14093889002893308969022) (lf 6936777502612443775012) (lf 14093889002893308969022) (lf 14093889002893308969022)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 6936777505910978658346) (lf 9463472261)) (node (lf 61027123585039) (lf 819738698957897752) (lf 61027123585039) (lf 61027123585039)) (node (lf 42336231399437) (lf 9371873836529263165504) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 8560145008904202862600) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758472325) (lf 3318163) (lf 8707908135768241799218) (lf 13758472325)) (node (lf 34638441930803) (lf 113261777895476) (lf 34638441930803) (lf 34638441930803)) (node (lf 1745107) (lf 950352989393338382) (lf 1745107) (lf 1745107)) (node (lf 66528305913909) (lf 7010609501709550452748) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282175639) (lf 13087522846) (lf 9445669822222513602628) (lf 12282175639)) (node (lf 8389107771) (lf 1134993975837835294) (lf 8389107771) (lf 8389107771)) (node (lf 1007691) (lf 1062965521945559082) (lf 1007691) (lf 1007691)) (node (lf 8523849851) (lf 9002776801278559600660) (lf 8523849851) (lf 8523849851))) (node (node (lf 88859811084653856798556166) (lf 136352529055802) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 136347495383086) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1153051261945249900) (lf 7315693605) (lf 7315693605)) (node (lf 8658083965) (lf 7010609514903689986084) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 9597689991) (lf 3162419) (lf 7010609518202224869418) (lf 9597689991)) (node (lf 100617462112403) (lf 9150485864056349065240) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912724033677) (lf 950349690455752712) (lf 114912724033677) (lf 114912724033677)) (node (lf 138554371768524) (lf 6272532573176966791180) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 9597722761) (lf 3342697) (lf 1071961172301299768) (lf 9597722761)) (node (lf 105015642742935) (lf 13690830906) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406036) (lf 1004407180440879124) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641074869) (lf 8707800028486463782924) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118757524684948) (lf 13423370312) (lf 9003083094431732973676) (lf 118757524684948)) (node (lf 69823350956091) (lf 7600923336363444011038) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056395) (lf 122608297689144) (lf 2056395) (lf 2056395)) (node (lf 114852675792889672658419804) (lf 9002857866071852417044) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 57727112241161) (lf 927853686511222860) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 7527091336166825705524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 6936615357632695353352) (lf 7047274535) (lf 7047274535)) (node (lf 8658034753) (lf 8707800041680603316260) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10268778631) (lf 3522875) (lf 9445615764733333897258) (lf 10268778631)) (node (lf 64325524299827) (lf 116558836432926) (lf 64325524299827) (lf 64325524299827)) (node (lf 12322920481182758551566) (lf 1062965519663857672) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1144045712696983758) (lf 7674584201973245181964) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10403094675) (lf 3408249) (lf 1153055653616320568) (lf 10403094675)) (node (lf 66524279136281) (lf 136352864600136) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023635) (lf 1044957720103157796) (lf 2023635) (lf 2023635)) (node (lf 16712130791) (lf 8781388847497343172622) (lf 16712130791) (lf 16712130791))) (node (node (lf 999886538786652302) (lf 1135014319085289502) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216607263) (lf 7379508369780556333096) (lf 69823216607263) (lf 69823216607263)) (node (lf 2089183) (lf 1044951124644003900) (lf 2089183) (lf 2089183)) (node (lf 141304224522429) (lf 8560036937906308562980) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3959808043) (lf 105563317338136) (lf 3959808043) (lf 3959808043)) (node (lf 57730333745221) (lf 1116992771199549494) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121032805) (lf 747672308692598792) (lf 8121032805) (lf 8121032805)) (node (lf 3285391) (lf 8781415882289246978086) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p40684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20bc47b87ff112e0b2c16482c70d66455c1ff83f91c850ffe1dc80510bb20f721fcc5bb1bce0fdc60b8e2303ba16d463a83b7077e00ec1ff83f9078e13c445888b51016201c46088a3124219bc72584470d1a1612337c8e3119e177c2da81930ba61964312862d0c66163c7268e15165a1a8c34391950f3619bc216847ca2af16ec6f3843d22ae390c1db803b078d455e71182c71c7a16ec6f38c77077201442ec83df0aea137c29491571c96119c6ea803322ce04528abc68d0d02394472683b118f31eac3f84c17898e132c72188db877201442ec83de90ef388c38b85b5233a387c2dd8de7033223643fd88f50d921b0c26384cb0d42390c1dc80510bb20f840da829d1c6221dc7258227043a1a046ea8e151c9a02a433e48779c620af42338dd5043609bc70a801d042520a670185bb1bce388c43b81d303ea39242da87170bbe20a426384cb1c860ee402885d907be0fdc30588db0ffe21d48cd48299c0621dc0fa8e490bbe388c38b85b503a6467470f86b3032616ec6f3819918ee46d472183b900a217640da829d2372182c1fb83df07ba15d426f84f709f214a460b831710e221cc3fb87fb109220a42148001000e044260bce310772380c72485df1c461c5c2da86b3032631e41cb915707321fcc3f88e3d0eaa1e943d586c90f2239342fc88f308ae45cc3fb848f04c2212460b866b037946e60c988d711b21fdc3fd8849105210a40008007022546d62dd8de700760efc1db887703ea39242ef8e230e2e16d40e98193236a1fdc42481bd233621cc3fd889311ea0f148dc86c8a337466c71151b98eaa46e43258e4aa37714a427051b98ba6195c3168633165946d61db85b5112223cc1e386c9087a19243aa91ba90ef16ec6f38e230422390c1db85c10076132c8da8e490e2e46e4364875510ee21243fb8891078e10f432491bb8cb6392a43bce2303ba064c214800710ed04468b3811090ef379c711824b072e0c5c8b388770222200c41751b983ba23d43fd8873062e0e5c12551b39baa06648d951b5a33a387c0cc85cd036206bc024829d1c6246d48dbd1ab1ba946d62e6919d1c3e06640d7829d036201246ea8e31001a46ce109821b1c2946c671885c1076e388c72887590e2a1b2447b87ff112e0f1c113821b087a392c70a91af8c6619628d5c2271c9546760c985bb1bce388c07a86a50582097442f87f7112223cc8ce82111c860edc2e0803b09961b141e2870f0e2e0fdc3108e48a33b388c16081930d4a16ec6f380f504ba217c3fb887103a607d472487172337459c18d45bb9c46066402685bb1c96174c0d881b503a607a40fa827105520a8c1578e031c9238c470f8e4f0326177c16085b50d4a46743aa86570c5a18cc7268e1504620c8c0de825b1cfb212c5f6c90b10c116ee0268e2303322fb46ea8e7d04e20aa415182af1c62387c727875d032e1a942dd919d036216442c985cd1c921c5c36188f30fee212442f91ab1c0646b412d8323233638528d6c2bd039546ae0cb81dd058246aa8cec6a5032e46b47114e7d97da37540268e23033206d40d685950bae07a47278e031cfa38548ce82791c3e04046fa812d024a04fc8d4c52b02c546760708de1045e2a7a73ec1991cfa2fb46ea919b8152083a5f6c641009a066405c91af036a06b48ce85950b9a17642eb81e91c8611bc225919b1c9e388c724871717da380c70f82c123522f7a8d7c2a9044e38c28d6c1d303d207d47018e4905821c5c36188f30fee212442f91ab8852001c12e51a98e020b9c27d873688eb0054107446f88ea152c23751a79036225647d88948c7b01246ea800d0332164c2e98e4b041e087c70a4211833201442ec81b0816b18f405a8210a34b1aac136519da33a379c71191a384ee0a4470f8e4f2343175c8cfc6ab04da003c0da519d809a06d42ca85d71c46393c13c8e1f233704041365199a32a37828cbcde11c9a02bc33e465f84ce09a400785950369196e32d85930cbd46560ca805b045e06fa41ac91d106945962e5861aa2bb17443c4515b8ac211b28abce311ca20e947114e45a2b639148ab868322b9456e722915aa2bf01642ef81be9c8f0edc01e83c70786391c1fd84cb1bcd391e72783fb1c8d3916722868d0d024592722d15f0d0e458a709c4f509e602b4058856496c702bc109c63304252ca648089031111188e3118b290c0a2d8a596cb2d046239341fd8e44965b38541fd8e128c47181c3018b2c8c43188c2c88620a2f715f48bd44198832103c28751938c7219e2650cca11946143a8c8c63b041d463e8ba8187231b05bc01344298bbe0702211c42909ee108a8c5c3b909b217541f046378c6e18d42b251898a5e05828c3c52f02c546164619183922222aa8c0c16f016d45fe48888c2914f06640cd81fa90132024453517d8afa0fa421784af092145ee1f48494a2f31abc136467d8c72084a33dc67d0b3619ea41cc53102c5059641c88cb1249056e0b284fb02b545de12481b1001a083a8bac14102da061a8b9c6510ca616ba8b8c2ed06b245be12782d2a2db093c19a829aa2d70edc25684ab078545a629282ff0e41301e344868522452f9e8b59169180e0bc45f3516b94b229241768a3ca2d30c0c17b8be0a2cf379c0a88e22814f029c05585649cfb169c2c9804d036937d6080826a9ba737d401a802f1ba537d673e802b1be9) (ReplayFast.packedGroup 6 0x210c0de81bb0b0e00040d351eb873a0c528f4c19f23cf04446fb8219044a38546ea91e58152082a8edce230222476c6fb51e3833e0b642f681ef039547460cf91d0a3c3175437451df8e2a1b0a137c19f04dd47762f681ef1009476e138828d051e379c72791d98d56468a8ebc0d70cf547562f38676a3a7388c0cf8317062a1c548b38e4f23a3040415391a4a39f37844028e02a39b1c048e5c52d0c321cda8e4c0af041d391e1db844b078d11662b280a708b20302721ce471c85471e45f8898a38b1fec41f51c38182470622d84690ac946fe1f58426a37b29c48dcc18913f146de0808047024946d611082150446375470a8e4b236702a410951b187da009a8d6c3b709960f128d5c01704dd468e08091a1833e09b28cfc5270a1d46762e4861ea337013c26c812ca31701ac0e7473b809e462a399c73309f21cea8ccc62d0cad20664858818a32f15e43c65157923a23f23fac7f5001139f60c982c104b51fe63fc80089c3f174c32b4c75898e132c72183e18772119c1f04c17876e170426583c6965b066402682a9036923e629384de91e7119422b856490bf242442f48e38f560e323c9c55f08e11e2e3c5854d0f2523561dc83e090ef01ac28748618f5619da429c5e70c3d21362f3861c907b0edc1e3882f8d8e20a644b880b91ca23da403c199009206b2402c065039918f60e481cb002a18f2401c5f31c991ffe0cc91a08ffb163c425890b11a1197e0cc865e8ff7242442446a3833201442ec81b28cdf179c394861c8b771ff4426458d8b1e201446a442991ca20f2033c3bb00ce12342f883f487f318bc318856486ab18b433b41c78b5e009c0e385af004e1c2c18cc14905d10b260cc85d70d5606d4007826a8223066471185bb1bce044413891a2822316ec6f38e2303320b240f482111c860fe43fd87f71c2a0c6471e83550362002c0e681c90bda0af416c8e491c3e16dc07a8111064638c41558e4f09961c5c35286a304b9044616487f71c2a07a418c8e3d03320d540d8800b03920b640248dd5057a1fec1fc82111c8616ec08882ab043638c218cc2c90ff607a41fc842906310d562dd8de70bae393c16481e9042217342118c171c46392438b85b10b221fdc70a87fb07f2390c01d83b70332072c0e6805500ca3784051858d06aa38f416c8e1f01ea1a9400486c50cde1fd22c6c2bd0b76379c2eb8e4f059207a410885cd0846305c7118e490e2e16c43fd83f9063238f416c858c8fef07a40cc87f68ff707a40cc81951c2a1fde3fb81b10b2608323fbc00b001a073431ec59b041d10a60f483f903320d5470a820d0416164c00681b086ab0c84192835487f306640d7863d03590c6616481e903320c640068015036216440e643559c3e0a7471843198b76379c16481e90422390c1aa8e4f09961704711819907f201240d885cd0ba63924725871708520c64718829d0b1b387c352858d0d471b1442f866f921223ca18ccde70996170471183990eba1b2447a87fb10e6459c18c44298b220b240f4819923590fe616481e91c4606641fc82bd057e387c14e8e31236e174c0d8800b03910fe62dd82c903d20844721835502220a7471891b3236d04466f38e4f099600ec70f80f50b1a217c3fb882702210d5616481e90332175c0d881af001a01241558dd51c62089c10d8e4b04263852164c5bb1bce388c0cc8e0303260b2472785d706aa38f416384291c620aac0d781b503a607d4006800f1c92177c1fc823b037a212c3fd88610b1a469470f458d81ea096211dc22d047638521fcd1a51c3e0c941fc442986aa38f41648e4f0bae0664214831f1c3e0a948cf44298cde38543518dd50ffe380c71183551c7a0b1c1648e4f0bae064c2dd8de70332003405781b1036a37840e981f5054a016c7248e1f085203d42c647ff8332083c31991aa847708ec11c91968d47380c71183551c7a0b1c1648e4f0bae064c2dd8de70332012405481b1036a074c0fa82a51c92387c2ef80f504b221843fd884b037a08ec10786391c9919be71183551c7a380c16382c91c9e175c0c985bb1bce066411683210436375402481b1036a074c0fa82a51c92387c2ef80f5037a163673e825886ab0b2472783551c9619bc718858d043a38522c6c2c91c9e0d543378e310bae380c0c985bb1bce388c0cc86a3036206d40e981f5054a392470f80f50582082c04e80af015237846ea805b006610a442587fb0ff22184004858d04b91a8e7258049044e3752337ce4b0bae066415581b5001a01246ea821f07f3082c70a43558592393c1fc8e3105561e0c1d6835487f30b2472785d70332111c70a821b1baa01240d881d30592393c0cc85d70436375402481b5054a387c1918e030326388c16085bb1bce03d412c88610ff6212c0d881f51c92177c1fc91988c4b217c4848870888f18cc10642c99c0616ec6f38e230332467470f8829057a0b1c71e82cb059239240fa85cd042206c472180290092132c6ea91b10762092a164d19d1c3e0af471182cb1c62064c2ef81dd05921d543ae8e4b0ba6195c312862d0c66393470a823107f23784051919510961fec429833f04110fe6070821b1ba90b2671181dd0bbe1c5c2da85bb1bce21dc30583f7182e1b2447987f710920b22165c199053a197a164ce230e2e16d42dd8de703ba177c43b860b07ee305c36488f91006)) (q (ReplayFast.packedGroup 6 0x12ec26743cf89b6488c1e78658a5670f94204523b8a5248ea90dd21b0f154ac60cc82b2a55f1f94955c6fd0e69200615992ab0569002600488bf10014956372925489bf12fc2bb84dea55b079c6fe52ab809a06c2954c50b02b922be46588ae9143247445052a78db21e32950c6f525414a9694f869c8427067410952a386f64a3a950c6690d3a1e7c94fd1f711cd4a764348884a47712fc91d5223897e488a6f3c4bf1bcd23b647788eca53713ec2868734a53315e43c452978c0a1c8a94ac57f0fca1bf43d948f9897e15dc37288f8a4771b5c91d5255897e15dc92a5291827616040bf816302be033c94852938af21e3a948c11724d94a3e0dc82d4a51b248c42ec8ef10b94a2e25f9254921f1c84171c2e3121d4a269378720a50f048c08d8026a50b142c28482e4a50715dc3c85281885e159293fc6410f210b8e48888fe85c30b8428682e2a4fb1d0435d927b867a1d8a921d2430e3949e6384925aa4ef04fc93ac52b02bd496e2bf87e724b549ce25d86b909a147fe2a7854723fd49c604a9186a4df460c47f526d811601fc013526b82c6057c020923c8f871bd43e152698a5e057a933c32b10d64996488887a90d324744345157a2ae21a2931d1f711f949861f288b1923a22c4278525f8e061c1c2d744df8a56137a446c88f1119497649188a591de229292dc74b0f65496637285770f19495e35d8720a2df1bdc179916ea4ab048426f52538a4249463018722a49f0dfc902524d8a3612b42c2524b81ae45f2924c5ed0c3d491e0538026a48b1d343c6524389da1022920c7010e6948fe2e681aea47b16041c1923d00be061291ec581070648046fb816d004d48ee2bb84dea473025430f52378ac61e32436c90310d920ce4818832a46b1bfc37d85aea2cf459c48d52338afe0e1c3d98563030148c63a987510b5d48be0238125245b0074060522b89861d4435851bb897e46ea914c0d70921489e25f857509bd489625f84dea4470f2426d5221896210bc236521f8b8e195a90ec4bf09b5232646588c8a43715e490cc62d08e9485e0808266a42b179c909c5c70c3d4846330869ca41f1b3c36e85aea41b1d0419c8762a4171fa41c383b4a413093c85352078a62057a902c6690f39480e17882d2a40316041c191ff828e06028fec531239d47ee0b780cf02fd21be447886e9157478c45551f9918247de48e891aa3eb1be41be879aa3e30db485d51ef8df20d943e151eb87d2109a8f4c911121d22b645687631206244a14dc24f0535476e127832a9c9f14c48ed47c38e7e1f0c727879b23cf243c8f1c911123d476e09d815ea3a7179c3d8517fa2fe243a8e7c13f02bd46d625f86db0c6e16ba8d5c6cb0daa16ba8c5c8c91196241a8b3c91d1109394609f870905c9393e3e18e438e7e1d8a71ec6fd1c471b7c701c5290e6937de0b781809bcf15d41e484dc9bc301dc424c849121220322fac5f70bea143a63ac6390ced23de38487b29133066c2fb918a84db168c2d3810504d921ce2d3859b00c20732438c0470181200e2e3861c8d43172430e44758b8e19621cfc52d0e6908ee8ed819f23d608ec1d6839f053e0d2a1cfc1111bee1a846ea839f1ca211d48fa46c38166159223ac23b075a46aa1cfc23b075a0d2c1cf8e23054247bc72788410e2a242c43984748d430e7c11d8e23033e04446fb91db23ca38548da82191c62392c1d6834b054247bc14f8e4f1082242c43991fb1ca21c5423ace2322ce0ea418e439f8476388c0888df703aa078c70191e31c910c5e296850e85bb17cc31c847503a108ee0cf91eb23b61b0c16e81d3022237dc71e823b1c9216e44018845117e22640cf91e71c96111c70a82171baa0c5c3be91cf0cb60a8414f843d08ce390a18bc1111bee067c8f38e4b088e385410b8dd51c7a388c728839f23b60b7411d8e490e36074c36181111bee16e44018841121621cc18b82bd23e2210c47288f723f2476c0cf826904ce165435086ab001e04047278de718ea1b12401c1111bee06448f781a7005200e46f38101024908ee0e991db1c46067c0888df703de380c163823b10e2200c7188de11ca20e7c8e94de1a3b6067c1d98de11092242441f91ef069537860888df7032206ec02d8de101c2375410b82251c2a2d8c7254803833e46d216ec19f100647ac71181111bee075470181e31c9217b416e91e91c9647cc2e3861f0a5a47dc150873523f70ecc8d5c77d06a10b760cf86ad05ba46ac0e751f7833e473c1a987830e6a1ab416e8268a39f0ecc3be834c90071b0c8ed8e3d23ee38540cf91fb047608d48e788031c0547ee0888df714362dbc10a8e3123f30a7c8b351cf847608cc8e751f7833e04446fb820b041a02a43198dd523eb089472551ef822237dc0c882a1053e393c6f385c30072069a361c19f0d8647ae71891b5822246d46fb46c39c7a388c0888df723d2392c8f58e030d86074c0f18e490b8e17b430f819f02b6461c080829f027e099a361ce2323de39440a691db033e04446fb91f110e6242c47a815b02020a7c8e8826d1c9e16542d186a10b861c5436187550cad47ce2e385ed03de18728f7c3b323dd47c6711839f063a1c3c38d87151c92393c2e382a10d561e0c37451ef8efa0d3414f815aa3db1bf439b51eb829a476c711819f022237dc0ea82c7047647ac438c19110e221d448488e51092) (q (ReplayFast.packedGroup 6 0x4e5e1f292d6a67b15a428984a707824cf29cac0d5004d4e4e1ef85d108e14e4603281d0a71f182495c538d8126056a9c5c7e50e964e2637e87b0a487490c084806f02b54e1e0498162a55313dc95453358df24cd29c2c6150b5d490e44e88bd24854e0e2ec88d4a70314340b1537f914a231a9bec13b02c54dee2109379877e133a9bbc3bf0d6648729bac38903014a2694484d0a6e7012c1ee5371a5ca1d7a9b7c1330df222cc4928798a4bb11ec92e8798a6db14340c0536b913a10229b4c1470e120e2417253678abe11ca9b2c70907121ee29afc6f526bd4d8e00b8124906f229441b5361a59a15929afc6670f314d768b9843108d54d6e38282610d614d6629f8798904b12ec213842307c60efc412918309994d5e00e81248917167437341078286041a21dc637091610ea95bc2ff256d4d561f48490a6a74b343c65351886611b29a7c04507b5490e35c860324854d362e78656a697142c24849018292240297cd22307924be29a4c73f0ebd4d1e8c284cca68b025c296861926014d0e0c281830a1a158c3dc5341829e389a993c5690d7e4c9a99fc48124ba1e7299ec4cf2306230c2c24809901223c299dc0ff02fd4ce60a08026a66f1bd499ac73f0f354cce0bf8561092d4cc61c68184a65f14b430c92a1a5421092083c25f020d4cb62ea83dca657030c07846f1885e123a375c6f10b2a1baa994c5690fa61ae4993c585230a1342992c141020d4c8e2f981d0a64318dc33c52518c821e2a45dc7dd24a1002600488baa63f1d1c3cd423b84760444159531d8e121eca98dc5cb07b90c660e18318a63302a40605313a6261c72413c7f5104d4c5e3e986b922d14c5602885d903694c4e2768404a5df180c3ee8724a5db1d2c3d852d7885a11ea951c619084e4a862848736a49f013c1ee523d885e12428dac66906f61e7a8c7c4550ac945b630c8422a2bf1cfc9274e478b960f6248ec7010e6d24461f4841e9217010402284dc92130524031850e87a70f4c90e4903809a1382480c143004d1b3636691b491f714ac97643cf897e0f3a47ac62d0cb123be2b692d691cb1f1495048e1828e48f241ec5c11079237e2c0918e91a71be495148d185da45b2467c29725dd111e0cd84468c7b067431e48cb833a111a447c5bd1c8d0b760ce82dc84bb077c8af420d833608320ddc1930375065e0cb825c84b7065c12d4259832e09620dfc193037d06f60c981bc8413065410443c3876e0f0a1e2c3b707890f1e1db83c689a312ec26844cd897613320d3c191034d21fe447887e9167232c459482b91f620aa408c8fb102122e648588b88ff3242c3fc48bf921623d2449c90b11252106485884090b323bc42c44f1920613c207dc90301f522f6481890090cf240c433462b922218aa45ac9111169227e488889e90cb244443248579222215a45bc91d116d21e648e887890b7247442d48839106237a44dc8831135208e45f8822902722fc409487591ca21d2416c8e51059163e484858e8feb24243fa48819212220240ec909103918ae470862a8b1f233c2c748bb91a6163a45cc8d10b1d151645e8544916f22e42a248b591761512278c8b509e122ce45b84f0904b22cc27840fb904a03ea988c5df0383064c0e0530fa616168c105801d2341488e293857524454c3609d8180a2d31bdc8b451d38afe474a95ec53125794b1e29792c69bef16046fb5217833e485a60bc03b182d47260ce91c8900b066c4024b63833a2d8a8d2c19f23491ffe15287fe85930a941645191833a46428bcc19f22f119f60ce867c836b06640da41b3833206ca1ecc3b907b10f7e1dc83de8d63130c3584107898a041a0d7c199035d06c60cc81b0835b06640d641cf8336073a0e8c19b03a1082e0ce820a839b066c0e641cb8336072a0e4c19b0391138e25f84e289bb12fc26e44e1897e138221dc3bd08750f6e1dc83da87bb0ee41ee44918afa12421fac3bb07e94c2e0ce820c841f067410744938afa124a247c57d091d12562be8494892f15f424b47b98afe1ee23d8c57f0f611ed62bf87b484d7067c1354267833e099a134c19f04d137d60cf8df4a61304fc41c41858b0206120bfc58102fd06062c081808f6715fc3d947b78afe1eda94ac74b252949e61c29278a4571c0c91551b3833a46ca8eec19b23b902d60ce80b4a2eb16048ba5307827205720c3c581030d4c161f5850ea60712ac3249152a6030fa42598426889b10b422652ff885e11c297ed1fb004d060e2c08182a5f7498c39052f98eea11ba97bc4b508414bd62ce861ca3a71c1c8e952f38a1a057a978c57d07d2143a977c29105323eba976c15f02c6046493651fb8b0247ea975c3bf08414ba604a92e78276461a972c8af122d4b8e0dc9022a5c316148fc879ca5bf033c0698026a5bb108c21085c90bd6187296dc50b084d4b5e28e87d325ad4b6617e86f70e414b5e4878762a5ab23fc38e52d3824249da968cb2907554b3e256869ca47f066491f5167a2ce0eaa966c74f0e9a16ba965c4b108d54b262a785630f212276481889ca58f04ec04a815ca58b1c8c47e891b923a246c3cd52c3a3161c8a960c701257f1b6439a51e38e8e0dc437c879a90f7478c43d52bd8e021ce295dc6d90e6548a62c083e9096648a295cc2fd256f1bdc39152b5a4da058a92ac52b24a923de2c0838911ed136e05f8026899f) (ReplayFast.packedGroup 6 0x3c341248eaf14a21a8492d83490fce1d2c3da927914562ad438190c11706068c1848fbc8e070d243a587e724f21c0c0d681af28fe2f8c02685d70f1245bc9b686bf148d45be87f82771ee5430685f832521c609d47eb50bfa0ba09d47cd4be38aee13e40cc946f036a164c2cb8be29d5f0924350925b0fce1c1c93c8f0d1d5d410e9fe87229d5f072c7d2902b05823aba7d2c2cd057e404a786c7dd14a13abe87182cd202502160478085004d2f8e2bb874b24be1b84a418788971f50fc6fb92b494a349e494a83490d4229265618ae5049e2b5251fc189141128de0f981ac8d431f9c3a587b50d4228ae31c930a90d705a48b7836f10d51a861a492790fce521c12486a11456496a518ca31146e086410b8eae946f3e9c10f8e749457518c28684f9252a2f8c51b81ad035e1a8c381804d0bae138451594331e8528de5f18a3702c628ac84f9391207928de0758b8f146341147c382251d2928ae5158a311492508c5284a2b85e22b52514c01d02591c0e28684f9035a010c026815c8d431c0c124948724b613e493c83490fce518c383850d252a058c0af8a3f008206b4a458a29218e1c6c38a90bf0d424312514c041035a28a410c8fad0e363e92514c0950c411c0e124948724f20d243f3946324b61c1c3819295146e28fc514909f214a3c3451590c10b9a4e42515c5c90d1a4272514d2790fce1d2c3da834928c628ac5144f0d8dda18748604a3fa09640f438d871520861a848244a378fce0d24124929524f2521ca31925b0e0e1d2c3da85770f121b8451f8a2b209640f438d861d208528ae5158a37213128fe1a482490e96521c3f385770f121b840d7927928c628fc786948ba13e4e4610c8f9c9e1b0d2493c8a28947f28a481e4a37845a08cc80193911e1928ae515830b05fe07fc5ed4a2b94560bcc0ff8a3e945707fc51b4a2994560bfc1798a28945728ac1858ba6a90f49e41a487e728c64a543c1948720964124a4587152079522ea319049207a2f8c14782911f0e3cdca44c5d316592f8e5f08be328462eaaa43c7830fce496c93c834928c61c1c94a824928fe200c8608b8fa90e2f8c5ff8b8f03460bbc7ce548783fe2abaa42d485290e3eac1488f26a90f0a3c1468f4aa90b428c7a182991f39430686090a521921c5c86150c1a90a430438a909ca90b1c6c38990a2a90713e4a2f921d0ba2008c012925ea903035c33c547f8ba606baa3ec047025951ee008801324bd21ae4359265064d4e462f99390a8f3013c01354778f6a1edc3839230a63f1bd498f54758ad61612a39c38725bd51c62b584ab0b094fde2a793f709c151be026805109b951b62cf85a50cf151ae2c9867897df192c3268beea8d314ec23d54678a7e11eaa32c5cf0dd1517e90e945f2449518e13486af0d5a1ecaa30d225243a0404a2fc04f0249517639092630f31516e21b80269bcf149c6f354598a4e109aa2bc59b0c355156023804b09b94b7ea1f92df231b50fc0c28183028a4632a29c08d0102009aa28c049280d513e3a08762a89b1294097544b8e8e04baa24c55f08d5511e27d850b0849511625a8422a8870fc406a8490a8830624538543f82da05040c0532582da4c92a1ec169067a1d04933543b90262372a1cc16d0ac950de3e99132a86b10b423f5433962e04345045339828a4ce2933c24f06de499c8b753f18dee4fc2a18c6f70dea2b62a17c4f909f648ca9d9d3b30e454db62a7854d070e4db4a16c3870f6550ae3a086490ec945be09b916ea853168c32c5427849e0dbc19e90a6a2df0dbc8b753f38fa615b49f9542586da07fc83c542386da07fc82053f38d764fcaa10c7c71785507e026941d8bae06d2a0dd417283350641bf8375168d506659a83771759505ea09837106fa2cdaa0ac60311c9504e1bc836d06f62d62a08c04f11a94fc63e293f0a81f498c391540d8df247e63cf91f90b09502e2f585e90a1d50262b484d094d3147c534526fa4de13429f3c5c927cd4f769ee8156825f04bc2c254078ba606d2a02c0d702fd500e2b492889b8736fc3ae8dc2a5f70f0426752e5a5ca390a5a8c73f25f61e6a523ca4703122d42a00c8c90b094ffe39093fda31616129fdc00d041d21be4378926a7f3145c35c857125110a6e19e829aa7ef13ec0c053f5a3ee478a9f9c90f24f94fc697d91e2a7df026448dc13f230d04be48d88c0825304bc0078128a7db4dfc24052518d6649429f5d1e90ec54fa6334879ea7cf171c3c553e58bf61a7a70fc6331c3d4f8e3a383750f354f86054820ea7bf0ef42b253dd80de108a30ac6150e654f6e360927aa7b31c043f492ab070a1ce43d987b70dba4f5e2f39230a7ab0dd490253d3a4621ec29e8c0490369185e30886170b5d4f3e31685aea5571fa4955527b8e8249ea1e5c6170796107a9e6c3130c0a1c929e5c38524621eca9e4c89b108d4f1e33986710b5d4f16912921d0f12047c9e1c5d107b94f060b780d902fd4efe061817ea77b0fd428753bb921a1d7a9dcc4cd276f49bc38e48b78e8222da9dac89d09e2102409893aca76722cc4834919865621fe43f89188d531aa437453b185e61c829d7c509084d4eb60378162a75712cc9d4c3e9091d4e9e09f8162a74b47ec47d53a3a2e64b343c453138aea489c26e86b3077e4c4a9d0c13b270d4e7e04a815aa73b1bec358539b8ac211c29ccc5d507bd)))) (q (q (ReplayFast.packedGroup 6 0xe5c18682a918e6539c631430d83a6284c66f839706a23184639830f061a282428284f50db21cdc15b94eb8b9a35b602481b098e70e5ca738d5e98c3284c66f83970afe160414e8c610722357a630c3970afe160463094eb18c733e40f080eb18e531860758c6103c207546314a13872e1414283835729ee0b9414f9501031a062c2bf858114260d7c50c4ce9aa3a33e266fcce9072e1414283952b074254646b68cdf073a33cc14e82e529ed337ea9583a119d20e5c28185050a0e160427a8d5f1942546c0af8cdf02a2062c4f943a18742357c1d48d9887430e741d08d729adb54741ce8c9b044a35b2a8ec5030a0a141c27a951d194154663be9518aa570e5ca734ce9872e54ac67483a3193608846794ce999d2327c1d18c9a99d333a41cb952b9aba0e74a738d7699d30e5c2bf85810736086c1d18d5f1a561fdc1c9cce9072554a62f681caaa4b1734a9255278e6e1fc2a92c1f71a07010c0d84c7d9a0608941108d8498db31f46368cf29ad32114409807298db31b40f28d68aa4701dca90c8131089547e2cd86589a0733dc1138d02aa3b08946c9551b8a0a141c154829f2a320b943be94f71b26089467c55198afe1fbaa8bc5ed100554565698ae306e22c6aa80c50709ea057aa7dc18913fd53de2bf85812a0253eca7e8b61a9ee2d82a7dd5010afe16045a48c0906ee2feaa7ac58129df282c686c189150533a6282850729ce0ba2630cc6103b633a25a0c57f0b022d04a7794f529f5333e2f981ca998715fc5ec87c717a932ee3ee8bd698b7074c6618cbb03c607846678d8d18b532f665e823d0462330265eccbd046e3432a89c5050a0e0ba2a88c065039153bea888b41a9de2d02a88c57f0b0253ec5ab837f185153fe1b5837d175d2d062bf858116822f0c1b58b36968315fc2c0835d06be2d02a72c57f0b02506c5a094e5176d33fea7f89f698fb31f40f381e119fd31f663e81e318c153fe0c48a6e9b8717b4a7f475b8eb631c26ddc0610399321e6dd8d5c990301840e4475b99021d6c6434d8d80c234462f681cc8eaf34446c68d910eae36126ddcd6d0eb635ca688cdc30eb61d646dd4b9b9a2234943ad8d1a965f15f42c08b791736031c597550f8f821f1c5d0550d80ae01caa71c57f29c654341bf8373172154362bf858116620dd45924cd199a2330411f8d4499a308d41198cd0aa171feca7451c5a38a53a2a84c58114ed541e2c09505831629b2a80c5812a02540e1b5836506be2d1aa80c57f0b025404600835d16a954062bf858106b20d8c5ac54ff839a006c2d754fd86fa0dc45ab54fb8afe16045dc8b3906ee2f32a7cc05929b953de1b78c28a9eb0dcc1ba8b60a9e707b403094f18be60732a77c57f0b020da41b3835b16b153b602c81c0a9d70b641c754e980b608f4a6e54e78afe16041c854e586de2f0aa71c57f0b0253865b98b7b06ee2c8aa6fc15500e553762f081bea9b707b4174541b8afe1604a0d54d980b6177c0df54d7815e19f2a51c6df2945534ea69858114d9535653694d3831227d2a68c15113e938fe2f988049be714c439c44ef85120a347e542d185a2078c0f08e3e85a33f3c0f38df2859f0b4427782cea99f00dc1e191a7a34e02eaa66c06b00ca1242a65c62d0be6121433c54c980ee531e44d8814a98b53147a182931f39531613e827b1e51530e3f592be9f4719b43ce4f538cd6129423f47c58dea1f143cc42df8a1a1ec43d985f305be07427a3c6ab04d53cb67968f531f660a0484d4f2d9e5a3d1c1468fa29e5b09d413b8f2c9f4f530c14682771f4d530e7db8281213d312625584a5095a3122a60c62d0ca94c0e3eb9302a97f14a42bb86d7243952f606c9180a66f1ef499b53618af24d8220dc41b0b9601141ef54a38a62048491394a309c14a8629692a0a977171c2e78730a973146c2508584a96f03fc0568026a96b146ca59c56d0b094f563a393d497672ecc8f18bbca963051c1c18184a95f129433394ab0f3213a42768585295b4dfc23d54ab9246249445288c908f6139c2c254a98a56022c08f815ca94f146c256812ea94b1a9473e54a38e0204fc39b816107bb01142e5841b07b9528631985d30cb1527e301895ea8bb06e41bd9008947f28fc540500b8dea5172712ce051f6a3dfc0ed8df89c0b38940ea81e11c09389671281d72015527647688c6a93715dc2bc88d4a93317442ea878aa92f18145484b7f8c062dfaa4ac63927c1524e1b681b9204d3a5624886789ceb39d4a49903f04423a52a49c215042e3aa273acf871f3e086c73a5491a9223f0c10b8ec2a923086c10a8e7ea91f418c74e82211f21523615d948b820209ba85ec1750c452cce85e8b331d32086473c4b33843e2cca85ecec71f8e085c8334e839d06086c1108f949d073a8410a8e829d5b42a475682272179521e10f911aa907406c7bf82151ff551ee07080ed092150ce006801d024d4ff60058017024d4e4628e84ab17c14db684682151fd52ffe3ee8bfea56b008400980c0a4bf497c95a907504363b4a95ac21d044e3a6a92fd10720be087c75f4eb3a09e432c10d8eb2a4b7174ca3d81b0a2df174c0d8515d895a12ac4e94be18fba4ffa5becbe10c0a2df2860c21720d93c362eb81ae9d5f4f9c30e46a18fce1a841da4b33844a3e2a528c36f06da2cca523cf77201a514474647038aee1b848ae921c8d43) (q (ReplayFast.packedGroup 6 0x337a69ec6f5289534e6a428f5704ea3cc2699c605292534ae33b84969a3b07cc0d84d05a25e431c191909099db158c3c74ccd8ad64e42665c4ad11c932566618c9500261694010859f0b2e006c124861d0362083c0e68ccb199a337c4a1896d293e3814a418df903b63ed266fc3b90776334e2978424999b332c64a82490b2e167c30e8cc3077216a40128349075a46846668cd1a88e461a665c5a50042083c1248597002606c46618c95077a16a401283bb01d6025407780e50922332c1a483ad234233362cf801b039a165c30e82e1129e250c4a3896d293e524c4a94ccb92ca1294663d491291d32561dc8013004a52fc3f58cc30a62325428694c30e7204b40ad81f90b3e165c91c4c9599861fac0b98cc7076a14c41dc94bf002616a4012815f025a32549608394998f14c43f583b9297e004c012802102e2331c1a4812d02bd331e1de84c10a0e143439a87710f0a1592661c189125933060d08b3304463a0a651c57f09820eec4efc709194527564ef849d094e27524efc9df0942274a656c3b9077602542978420994316bc3ee87d70fc61f2c650897112b616bc6568974997b14c49604cb983ea200265ac1f529d532b664a896c99431f8c2d787dd1942256a654c53109820eec3808ca3827e143a650c7d712e21eec00983bd098200940108ca10afe49e4350874b04d60e1c0b885650aee15e4096893f12da252c4b086fd271212aca368189125a056c6f981b503f23cb4259861e99431f2c4ba4c9b828e0ba264ac3490db20ee4a5f8013004a49e4647826f024e0ad2647c6d90a624aba644c1f50e6531c686f8fd304ea42e24f5c9eb18e23ee413d90d498e309d41398fc893d73ea48508287215d27964f289dd078227aa636c0d1086e1242633d4c10caa18bc3d84c5b8a2616122a1c57126e21342194c4d907bd0c9e1948543064d2f0e30793848ed3179c31a85ae8ec31d8429b87689683192c34d4b3f8a3a4ca21f0c04b0ba20f823abccfd0a8f34e410a8d7c8743352c10a8d908727085c64f430d861a2d04124830d07260d5c5a08c872a2631b40cd85050a0e0b9413094e30742316c2a38d2b19da0784a7b81e318ce34f443985c71b85151ea7182331b26151c03081cd0bda1d5c10a821b01d6323a3abcd5d1b02078c67b45478a8e085463881e11ab9151e2be857f19ee34141908bc30cce2ef21d0c30d0aaa0e4c1ab94e31682321ca898c6d0a0a141c172857f0a8e13d41d08d1b054a1cdc6688c890362174c3c88b3f0fda1d5a644c0490086322464a8ca103ce357410d8c9a9943316410d8c70992b32b410d8d809913319c69e81e71a5531b6072824929c6322440291dd0b2206c46364c878afe1604a0d94e5190e504c1b98c00991315f42c08a138016003406e430d87260c345098cc11a6603a4a808d390b06352a509c30d1426540464480e119a60384076858319993226644821b192932266448cb901d2160c6544c95998e364407485831af9284e6bb8ccb01c2086c651430d81860e4c281850509ea0c345098d93194208dc65e8d4b1a5e34cca738cb51a82330c6768221192a337c39c94c3297607bc2f686570cb6187c439846708c6108266fd1f30d0e34f2661cd4b1a561414283858109ea174c0f48d1b03621ce469e804d0e36057c51f4cb58726328411b86831a9532866a28d89045e086c10a821d1a3a32d46828db703d2318a509c3932a0234cc6c98cc2861b364c6b98cdf1b2e199c1c9830d0a0614142bf850709ea2f3412483b11a6635dc10d8a131941365e2be8aaa99bf0e4c6cb8d991b22352c66f94e70436085465c8d251a11365e2aa857f0a8e365c3c686d919771f2c65d4d978fae15fc5ecc7cb17b1364e2be857f0cf535ce1c98d971a8a3624a73821b042a087465a8d051b6e349602485d3049206c268dc5ed03d2173468bc1b1001607321d0c57d0afe17cc0e6867f00160e82661c2371b2d0e4e4658392996307d40d84b3f8afe160459f8bd906ee2f02643c57f0b025394a09941b16a92e9612481cc87270e4c1248c6117362cba1c9cc6107262e9261ec66d187931f628384f5270d2e965a0930b194635dc31982271b252e6e105930b001a0e821c9c8cb07261fdc0ce91e5165d0e4e1c980af815e082a3adc59326150e4e630950129ce0e4c3ad88cb165f31f464f8c8f044632c23adc5470aaa141428384f522ee1e3c3ad815f02c60a8c157952505ce1cd43ab8ad71736334c6928d731b6a07745974b9b99862e6c0dc8d1b0d1a345a5cdc57f2a1e2e923adc5470aaa1e3ca7a94d3190e2e6c3ab81db0bae340c3ad5177833a174c3199176aa0315fc2c083b107210e4e2bf85812a0209241c9550184925402a83c01d0b46083aa80c50709ea07b40b1830d29f65422a7bd4f71a5e08646c254f7842a088c6a04d5f8c7e16ba12ec19304b933e600880c0861b16042bf839707220c3266fcd911a9608746df4c738b9a06c2509ca131b2646cc699821519f2318e024916e942708741118d3319f202a410780490743164c0d8430d861a0e5c1d08b411aed0e861cd83a31abd0c3666f8a13061a5404154952b1abe318c28384f502c6024ca83430d861a284c66f83970afe160463982ab07220e5c282857f09ea0e84a8381f52a4d31ce1cb835129ce0e8467c877d1b2608646998c618152082a186ca1319be) (ReplayFast.packedGroup 6 0x1ae4906436786ce2eb2ae2c42f096211c2ae1c50b02c557063258760ab7f0f44485945528de014a9cbc49b272d49ce2b89272a88b0f2404a9444ab7b128c34e55bb8792149c8d88083084156e6968871eab6f244c45e9542972b18143018b948d53157c2a6922307921aa42e7846aa95b0f9425094aca7ff14749ff48098d3a202424051e189ba478491255b591da2452ad9c6030a4222f439284ed24a5569e1df8422a4d304249344a3585f20c141888a34aa870c24ad35141866a0eaa45bc3c10c06450241ac835026e05a41b788b702ee10acaa155b18ba20f62ad7c3e90966538aad6c30f07554a369468244ab57474c30d48b5885622d29dcc5172771560637a816906ee1d1cac09385123e248493288bd0e3a0a2c13c832aab5316ec40d55a78c0a1c7aad2d10f08963b0aad1c5910cf146c61dd91b097bb0c2c17f8bdca6ef20644074725917a22743929377080922b608688ac8e431bdc17c8720ab43171c30d559f84ba01646f0559d8576173c8f2559b8d721d8a06ac0d5004d56663709224ab2f12cc8bd4f67893e031c7b340d59202070c04080d507e201b241bc49f018e05dc41b8f66ab2b025c21355938b3253162d586e89a67435c1498fba934353147d7909705023d3a48cc91924f5260e0cd8983130e2684699899c8e1b167c2d4870d2a5556462cc85a10c35563e2cb859f0c355636a05861a9a57167c1dd85a5077a34aaac5c5990b421872ac4c5172511561e0f99566ab0b0ba4170870523414e0e02893828a8b13c42a25583a9320f62ac0c6f50e8e0ddc962557fa3a63abaabec5930b361872abdc04d036555e60269406a91b5234159540f8dea503c9c255778b32169c32c540f8c0a503aa14c1c9039601a42fa44538b2a50a2227c44f0a6a114a9a0cde9268155d627c84fb05cd2dfe3028b7ea637105498d52738a2e49caab9c7fb037555c62e886310ca955be27c84fb05c9554e27d84f905ce5394aa9556d8b26168c3744d898e7e362298ec385263955ae37b86f5171555a62c985a30dcd559e2eb8d6caacb43c47db81e51c4d37a60a881551bd1558e2ea804b11a9558613a8f48aabf1c243db53bb8e8222dc9dd4d899b124cda27ac4f50ac94d069a08f54aabb0fb4213555b893a51d2aacc0d12729555e3a5878eaaab15f41f4890eaaa7070c01353dd877e132c9ee554f8676553a9a3c51d0ad61afc9a3555182a2364aaa7c1a31f9954f6a9e890caa9b0dd4097554b8d724d1a98fc377263d55268909087043a454aaa3c3872a8b035c0c155438186125aaa0c73f025d50462e89410aa7f0fa463653b18dee4ec29a3c4a707824d1c2c2553da3ee4cdaa9dc199056154e635f84d0aa6f07fc19643cf8f22149c1e7544b86ee512aa9ac90b02b9540e171871ea9070d8c1ae8c0096b3540ca418b58aa670d0c35d8762a2a319ac7b388090d353d9e33594348c8f45447b384cb2279190e3238643117154c60548026a7cb4f940fd552fa1a6415c191909eaa5b1bdc37a8c089e133c7477e82151e1142dea969075216e0c8c883552daa5a419c18f9044aa5b0c9419090acaa570eec260850eaa4f193434d551b8ad64932a8cc57f097e15dc3a580a6aa27062c49f53078a560464983550f831624f2a84c8032a03171ca8f54ff89e614040ae54fd89e614040af52f389f24bcaa7bc13d00d953d6a3f81af0bae1e22a72c19f03360b9a6dac4ff098646841734cdf812a36d466f548386ba520aa71c4270842534e2e588d4a983247c932832aa97b259c4b48026a95f253c4a68026a92f180ca4b407d82424e3203dc07b000201f238fc71f09d21c9245bc169116d529609f93869a97145c6a5497f85760ac4355826e92fb25f44bf8026a92704f4043815ca6ab12cc9aa54918dea1d1c333925ca91f0cdc1d5453da3ee22c429e9384a5f715bc97d4a1f8c0a180c50f548386b20d7c5aa4dc38336370a435c24f10d550ae2b9942aa4cf05a493353cd8a4a4f3245dc51b11754c9e28e9326a5df146c977546786ca53f2a0cc37f29fd19be2e4866ea82f09e4a5251b58df246d20a0c14102fd13be14884ee94d3147453452b7a8321e54a0b515f8f7e457a25ec525256d03ee25e80faa8031f24a0051778afe45da702c3491c09316e2b48c5a86531754194545b8bce200a16fc06905bd507e21b94bc946f010c51b5375828e4dd2447c037111d506e35685a30b3a19e435787b8a8270abca0f54018e8e0d7c9c253918cce519c3ce53858dea1e6a9b8c49509260fc4a2d5329a49a12b48cfc8c711da1a7a487c4bf233d11ee25083e508f510ee2b280b10875104637a890f1c85018e031841107e9479615d82b10d561b9a4e7c13b02c647ec93649cb939e1f6c3e989ca939f273c3f089eca2ef13041dd85310dfa143a850c747295d3ee619c942a9f53434c758844b219936061dc83bb0b3e165c2938d809c0b1fac6fcc6d90f1527a64f48df905160a547db4df9a1a644b41478fc69b6f192c32689e293d343e47f782872259268e4f489a30d7226aa6dac59f0b2e18724f4c6bf0d7627a26ccc0930c3d22b636088ac9b2f500448b4d938a2615c435c87d3115b22b42684d89923e1d7e8f4875e9b03107c21080970c3935de37e87e91be535ce25a8cac9abb0ee42d485970a56137490e81210dd1352e35c85429a8b14c49554d418132))) (q (ReplayFast.packedGroup 6 0x1afc62d918b25dd15be7248fdd03ae40b2204c4090d5253ec02e9255079614840c5895b15962bc44ab81370dee12ec2b4924d1182231445888bd07c60f9429e8aef271a5734258842f18da045c9ca4409a9f615bc049808b00de1aa402e9255079614841fb857903162bc454785690c1212b492688c5113a4acc2048aef07c612c43a147458c064ca235ed605123d15bea7d815b023a045c084813f27024e9c27b86a900ba49541e585210af2062c3878af10ad2180c256924d1186460c26886b30e8a15bc2588aef095a1af23a2c95b29ca572457786bdabe62a922b7c4ad07ee1884547914d21d639243f881e10e963f7499482a924fd129e9db84d0879715bc1e5926f29f60254253818b0d79126e55c8af118722a3a1e5d4fb24de025429795af274e1aa402e84b51ae6129c0c596111596255c2b481370e8a042408e849b18fa49c4280850b027a109c1e580270c2210cc05e93610ffb02b4078449b8dee145c25d8a8f09360bf4b0993b311fe0f8c8c1937a8e8b145c4ab80950a5e4e9c56595af096a35cc9c6949325522a3c2109613079a241c01388c9288a316c2528aee8e8710bc9c980df09211af655c8acb15e21afc17986f70a2e15a4afe92888adf53ec09f927124dd129ea7d805d03161aa4387852b24de02546b984b524460f2496e895726b905de280813d248d01760c58aed0ade05dc02e818b268e2bc20bbc18b15da14742b5805d094e16142b7818b02ee231445e8acb0dee0bcc45d456f831615bc55c453dac362b2a0bbc18b15da15ac0c594fb00ba14aca52856f02ee0b5457b86f5094e14f41848a8e8a7b14742c288c5117a57ac39142d583162ae20bbc52b027e12fc2bf87090a1e0f8caf58aed0a3a129c2b58585118a227429593ad081105960b2817680bb228c937818b15da062c412856f2586074c2b5952d0a3a12ac2c288c1118a21a48fb88bd15ee2b2c55c895912aa04dc1be82f3236a47d49d8853d05aa1e7c3a287430d7a0174a6e85e10ff94b0e41292c2a4df062c57548a3831653ec451809515d5228e4518be4987314742b486bf24de550a5f2c18b15d9228e4518be50ade062c2558c35021258545784c35a71a53ea5f2c18b29f615bc4518be515d653ec295856b0a3a15bc0c58acb157212ac37b82f30b0a230446288a1117a1c8c2fd93012c2d2f969f794a5271a2f942958109186a4c9c61c48a391464b0e0c5856b0a3a4b0a451c8a30ade12aca7d815b0212062c9789615a64e2ae2978c18b15e1228ea7d813f0a561c2425f818b15d64bc42b5851d15de12ac2c288c1114258522b7c56f03162bb4a7d86a91146062c290856b094e1614462889d012601bc92a8af1078257ac205533d8e8e4b12451d4fb0d5249540c5933d02b5101e451889d080d586e9c78a8ea67b0424576933d15e1584e30292b8ab5f04e408b815c8adf53ec354818b2c2212ec28b8aed15d615bc25580950a5e51d49d388c11186231456588a1230622f409b86f711620f8cb0995aeac33199c57756138a5e025428b9612ab5f062c35494fb012a14bc9d38acb15da495495c8a8f2b9a56bcb0bcaef2c2b3d9c55256138bf6126c212938d077e04242675611a4aa2bc2b07c01100460492b06c0a701814d762bc84b5012e488c1e486d1084618449ae8616ac174894271852707fd58261df844cac0f10bca214c35895a12ac61a5605a4ca0cb2b01d591114d58062e888d4abff00bc2df81a6a72b4e5424855c9ab920352194c04f065157e60e1806c86cf0be418889fa86c70d8c1b355bf87822b3a9c0c4f927014b3e30192cea58b1bd496254c5809a06b2a41d35b22e61e42a22d5af01a245f2989c2f9060a2ad2975c52f023e56fa941c19f03360baa1b5c36b290549eea4e869c9447286c0638a22a487181434e4b3f8dca4a0a354c18b0d522bd248dc10927192096aa594fa8d5349eca7d86a90a2e15c40c5882515d612b49268b3f24862312412c5170d7215c425a80950a5e246c56581370dee20942fd92712772142c97546a9831653ec578870f24f61aa4295818b0a3a15b4a2288c5117a2274a628acb0dee2bac30184ad11764c4c179812115711aa625a86a8a98b14ac96994a515722a3c35d9542a88b1614926849915d61aa66f3811f0242488ca2286a90b925312354c52b0aea12fc6f383c9012a1aa408c84210a0646c405384332bb9126e3028a8e880f0f9424d8406aa9704fc938527b83162bb40c4927b2bf2062c578954b012a12ac59f95fd8212056aaa5c56d0a3a2bc4aa58aeaabf3062c4ff527babf2062c28e856d15da2ae435d84ab0b0a230c8f4927b15b557ee9838026abf306240c589ff15da14742b6807d25a64b0e2558a8f1596161430286f705fa4b0a947c13706f24a3aafbc6bb276157d625195f387ca031c3358808abe3011c09355ef8ba2195a6f4c64b1bd157b629282ff0dee4eca91ec4b1247953ee0c594faabd7182454755e983122952af3c59b0cad313e25684a5189d579649095e3917a1c72455d337115649caaf0c5a70cad57061a395c0abbf0cfc3b248ad8ae222b2aeec4b5079211b2aedc7ed0769569ead384ceabb309340db82e6abaf14bc25a8426abab022c0ad538f8a424e3aae9c6031401574601781a6ab9f2c6458083c116154e4e9c9846cab9b023cae5c11d02b557262588c6cab8f) (q (ReplayFast.packedGroup 6 0x1b548e885e70b5e0b9c0f8887290d321a4167566589022302b31c34305da0eaa2f4c78d0e661cd42f492cc810f04f40439186acc344bc7e6965f843241b2435c33b10d54cf636e91c58b8e1cca858c37526790d363a5834c9f971bf43db4fab8f5619ea7a5c5ed100910e621c863f0ac602da6afc4c1098615642ad8d5e8d9317043644e838b960f7a622c44107fa0f0a414c41507b11b2626591ad10521b2244cc59b0c3d0a5e3ee8c44839f22640e780690a1d0a4e8e281a684fb1f84821427b84fa0a4c741829504f63d2a13ed0b104fa3f2c1428f9e84fb09f414b8faaa1633c9c795827f1e613a0e1498f4505063d7a149c29905260a048584b3396663a0c113821d1ce559763528196acb7170c14c8039034d2156066882310a959662dc81a697e70b045f9565783aa069ab2ac1472bbe594e2b18186aca314bc8d88027010e1082b27c3870d4159368fb93d4a6a304f4069817ea5d7025429785750792379c25a92eb084204648d880bd26a13d367a6828d050242927a6cf5904ea3d32b25c0f5021d592671d8401222d591e01e88930c9a0f0a21ac435092d31163f18c44ac8b03fc0b856438ad215ac58356318fba1f5c5d050438a3a410aa40ca89117a584a919c06103a12fce3fd885f29da162c0cb49a98b6e100403d8983a98e0f0a047cbf317e226a41c3923309f204ec0b1808f0126562c4c1523397e613e45f8813b070e06042a7943f0d42017c97980131aba04b25f9cbf113521f74047813b070e06043508bf31292252c5628ab5158215b437b86b923162aec297805ea3171474301924d23161c725fac9171192316a5f9c13b070e06042b187b90aba153c6fb943f0b0214aca9a850f00ce17c48d885a729012fc609d87e90dfa48ca4d4c13b070e0604b188bf30d4226a43eb80d717e2129462d88c3135747a436d49a997ea26ac4d496418a62017e0b1815f00be0104a5b563f808658f62e681b2948f401c7fa821d042a086c523563ba4ca0c9ab1bc4c5097e04b2b1ac2490391023e09d9201070605bc0b681852b0a066c03296352c6e009c047804127020b948d0859d174958e63dc87ec811f48040b7816d02760e0c0c2958500ca066cb1a9637004e4bcc0ad82e5011e46842ce8804ac6f16a400991a1025a4bcc172563582760e0c0c2920102da5614032855d0b0214ac2fa9633a94a0732b18c9a5134e4e9609d93a4aa6b14ac08f9534ac5f1aac134557b855e55eab16c0572c5700ac03b56298b6e0974b13c3c31126212a945c52b25155896b128fab21620a1c8515625ac4a3f2c13a90d6ac4b09cc13d8fbaac470cec0ff903eac430bbc0dc824f2005587e0ff833b049e40fab0ec33b049e068c7cf4481914247dc240561b87060ed2b0bc5f3049219f400a81ccac2b14c439a56119e520a147dd56058bea4ef251ac397146a2f9a31dc63b261524462578910abfb1be43e7812e9ee73dcc87f828d1fe557ce07f8124abd712fc26186eeabc70da49f4528f8dee0bf494755df8e121ee2240c48108fe13b49ac55c988020f0aab8cf4f1eae0a547945291a52205b44e753f38a3a4fca470c13f230e0244470554386660ed26c4c56d0a3a1bd43e89337025e3624490868f2bc554fe0a482e498831f2c6204bcb8fae2f2a5acc13f0e025392309c6130c1a48c236dc56d0fae22c21e9c6db0a520f4a1b5c36b16b13ee63ec8fb8a813144ca0452fb88ae55c228ac51525f505060b68140a76b14849da53c58aee4f12a53c7cb294d2f8628e8be0a807145ca0153cb8e124f2a850c7cb21413ee62b98fb8aa7757bc23655398dae488aa49c529292554b615286ab0ddd524e3f586d7248151162f98c74a7bf18341f5841ea76f149c21253b38c0e4ca293ec34724f94eb602681b4a72b183439c537ba82655e43c85347877a0ee423952ef8e7e1d92961c4c5098609aa959c4012651310e3eb8c42988b1f2c6224c478f961f5c623528987de12425fcc7cb0fae2fe2469c2fb11a54a063e58a6a98ab1f5c3e58c54a4ff2dd40638b92a4fb192c3b2526f8a52489a61ac51d18692f765ee8a3905e6290292bc4b32a7d2fee1b98bfaa48f15b493e51f5886602da8d4d4830da616bc3719482a1d713049ef46958c061a526bdcd7b042a34da816cf9b1fe2087c7444f13833e54ea724c4d10d661c5c3c886410d2d35962588c7d885e124a61cc6bf276130d62b49538970b45fc3b248d9898a130c13748b18e82192caef48a3860a495a412c57d25011d0e1ea84dc8e4b379c8e892228d5345f430d453d8a1201b2299d4c90785126e44988d8881310bc25793a887971c241c287b682630c4c17f8b8480bb10240c58ab903160f2ca7d8131012657ac1fb870f0c4201745478309095a43ac25880e715de3c4c0638aa4826310241e5818b0a66126c61a81308a6714f4098840907961aa402e857929f6062c2959307271a047c256895b12ae14cc258842f2886009c05e87428a6714845658ab915de04dc37b860305e60f9439293b3118a14cc926474381a203c229ec13108120f2ca7d818b294a4e34295849b82122ae457884ad264d04c620483cb00ba53ec0c5874302b6042424d852b02c604c438795eb07ee18842908acb0a7a2ae437b82f3120e12b48758d65116612c41f28aee8e8753ec0c583cb08122a3c09f91a915722bc4304c4ad0612) (ReplayFast.packedGroup 6 0x1d1c4cc4989928a26244a396ba93132604263813b131230e4298920702c6022c99d972f804a04b261ccaa307062a844c0838706ae30e45eb86f90e8e15a4289972d270f1f2c0974b518f7a2d4261cca9f070e2acc61c8980a13715a44ccc7c7025d26264c08383070e266c4c4898d130e426c4cc8c398a2e30e284dc02300222604263813b025a481a61cc7c723c6498c61c4981955a5cb409d91fb070614ac9c3815f02c6048490b894711f626244c68981130e03bc84d458d832617842c6572dae5a04ec9388bcf895a12945e7572d893204ec1c380d702fe15840b68491092613dc1dd83ef139e169c33b572b9f4e3d527a7d72b1e9e05546f2572b82a2053c71057298c0a5ca2804c1b920115ca62529042ae3704ec41c555b8af220928b8d4b907ca4fb2275c4ad18b5139e25286672cc911f61b882d78df25c6c8f142d38ad6093c8f189251192248c452892110da0dc437c849d085a556ca5584eb09ce45c416982d708fa063c17794e90b7620eab93c17f0ac248a2b92c60325895c8e36b878cae43109c21183cd23615c7e1b49414ae3b00340da571b90de480e099824f24055c6609084e0ae2f0b4486d54038d7e1bdc1799402ae2b0484b61571382765c461c68180a45b011c9168126ae1f0e24aaf570d89f21ec2b02c62d2b4623d2a37d46f283921de43b9604a8731314a1c4d8d83e23632b85d1d105cd0aae1558f0cade304cc469560f8aee12fca5f86d724761ccc70183b90b96013cb0785050dfe1becaf985af259a5bc2a45d48b04de0aec0078cb0997332e415951978e9a465c22957098b3a1c2c8d082e4ac370d24b0d5479812a49c4043815b027251e2b83c3ad0d41572601895c88297006c012814b2a555c161c282e8ae0714a439c57018dfa14b43098738adf755fc7005003857a06e4177824f2df6400a84dc24f05de426ab7fc109273d5bf625a8470a7af1bf47e593d70f655bee2bf8ccf2852156c9c456f988ba4f0a383c1cb199e1c1c97656f7830a060c286856328595bd60e595110392167c005918ca1d70084012817121d55bcea3f8f0d0f1548261ac9208ade30fe43c4565d84f25972b77c22f00b64654064882310a15bb64088072a637117c98d44598096116242ac5cb26e50826051823708f2215410456eb901a01cab74c52b2439209e413964aadcf220c30556e58ff6237440a94ed0c160bfc03c56e3880200c43269628a35b00ec8d64bf381ea2fcab70c0590bbe077c0e0431b85820c6a924c1ef24915b7e2bf87f0adbb131c3624d1d80863472b6dc77d0cb550ee305943b00f15b66155941c9073024c41c56d784221382a9bc3372a6d5b568ee8732a67f0f9499f56c9ad921452b69d3750ac64d92b68d3390a1d5b3e3808531257a467439a56cd8e120ba2b65c6fd255e1d2c9c587e50d961ce43c7862d17854cfe336933eaccb599462d4b518d721bd45a85359a97219b446088a123ee4d6423d56c9915222849cb56c78186060ab62c5290dbe4aaab61c6df24dd5abe30c96aead831bf48e556bfa50e4892b5ec5770ac95aee2989290ad73056c979841d1be55ade0498160ad6b14b430f55dd876241b2addd6b30ac2153c25a8de72bba4bac07f95f3017a56ec94356b38ac2153c25a83cd017e11b2b58c3750cda1d1c3d040df885e45f41f4846d01be1082b57c52d084d2cc6242867a964b2c941b9837516612c96592837f172155ee2eb957aad5b067c0cd82e0ad572a1c54d83750d422a72ae4c5b72b915aa62c581c08827140c27b850b09fa502c0fc84130c3d41ee832901b045e3c6a818d085045e40c22b7d07b1efa077c2b7507b834207942b74e15a0f6100470a4dd38062374ab53c575079211aab52d13120da08c4811431b84f20c6a3e1c5710d721f0ab51c099230d5a8609c8117240d310e3ee8c42ad3f02d431986c3041d5a7612782f104d2425a5b5c4c323412da631081f902b5269e09d817e9347268c4d34b6796d22dac3608b6696d31aec35f8b68968f168c1374b3586c65a745a3835b16695a761ac8361166d312e20094ce93bf15fc4ef4b95972a2a643038c4a86c70d741b1569b8896533aaf3c5912bcd55a6ab4934caba3170cae849a793ce269c36089ecad332ee459c836f175d5a5e09f813b071505de09c8176ad2b18ec51587b0862f187c30e8701062d301eb4a8c0722321a0488d5695a23a4494347912aad2703840bf56918a5215dc2f4568f81ae52c2b46d0d91f9a0754811533b8276058c4e780e526755a2e0b7817ead131bd4af2931ead0f003c1375685870609bab41d6830e361c548935683a2661c5c894557f83c2076c7bc55718bce18b46504d338e9655fa467d571119e34ca7cec2951f3909fe13f9624ad035a0413c828f1f3d5a067d78283212d59fe0fa923ea2f30e143848e5122f21eca312cdf30b92351218dc31b0c4a597224dc02d0b6a100426583c50936182a96bc8a123ee4b5c2768798acfb1f2c37a918aacf71c041725679827e0b92b3bd1fd2612010409656758b2217b4377873690f70dd4b38887b27c559ce301927aa2ff45fca3a5641ac820612a60c24f2982478ab38c741067e54dab37c3ad0766438a902c73f240959b647b966b8ac64dd2b34c06b03994fce37b93f292331d04127833d1231599e98491fd027e14c437e874b0fca4abc9c492bd0d96))))) (q (q (q (ReplayFast.packedGroup 6 0x1f84660915d096e256c4ec82472b1e259433a89790cd6257c1dc8603227626541e0899692f3091c8ae84b72b1e25e4301946d2295264ea38937f272d25e68ae84b713ae274c62d88c111422594a1a85a50042167c00d820f132619e41ad8f67206244dc4bc838903a119d68ae84b712ca0ee42d2859f0cea1fc48aa913f0cce2792660c96912be256c4ea89d90ad21f842bc83b9077a180c6608cc388e603b42354cc18c824ca24ecc24712d92756123896d12e22594123895b0fe62754252851d0b5216b42cb85a50b3e328400980250042006c2b68585118647a490686b92979275612389650b4a16a42d6859f0b2e32844ea89d913da1294a5a856d195b230c8f488b093ab16a42d685970b4a167c65082472b1e32b42ba949f13aa12dc8a64cad831a091c6ae892c974b04ccaf64b338dca04924eecff11dda085c8484939831a24e24dcc35b2a6d26de2ba8d5c930313041dd852b13bd24d63a590ea92630e24b2a492f8ec647a496a486d871213960a3818485a70e2447b81472ca5091e123897505a61394496886d11a5052e3f48013004a052c71e812490db1fa42d2859f070e19e47e5414b8dfa1fa42bf83b90a5213742a687b3285a0e140a5467f9a72521413c82832c210b4e169895a848f0b4c4ad82470cfe004c0128021003624fc5d294ae848f091c1b886f90a3e1d1c4b285a50b5216b42cf859712ee3284a264247848e1394498467f89ca330a123c79509ca25942d2859f0cda19fc436892f136e030c5d2866d06ea16a4012826f126a1be4b58892310ba07fc2d28021041e091c4c09046936f1694010820f0b5200942cf801b296209bc49a81d103fe411c7ff898185824162497c4e5198624ba436c7950b3e169433f896509ca21b4469c189127d21b6336837511a621b4099894e91a716040098025028e0e0ca1090df024e05447b1486d86ea253c37c96b1124221b490188d31296260437c96b1124a23241ba874707720eec28f897712e21f04a5c812f1286257c24c852d0c32107a4daccc11665262e81482c121bd24eeb12893b1f3a5a0249dd62505165a023cdc7e91f9513964b285a50b5216b42cf859719421e6c46084a509ca316c4c544e592761e6c46085a90b5a165c2d2859f19422594169895b094a16149268c5b09ca26d404a8d7325ce54b44ba8961127e351421686490d664eea4dac9b913b924ee3cd88c10b5216b42cb85a50b3e32844b284a518b6262c92690a1127610b44da813f24e2257a4dac9b51ae626da4c5c56d2a5924ee8f184a518b6199c2d6924d295610b44b4896125d6257a3cdc5a90b5a165c2d2859f194225943cd893a92ef15b4656479ba3ee14c48f1879b27aa0ddc4c5933b12ed24ee169895b127635cc4ba89b98b3e165c6bb82490c3d24ee2d485ad0b2e16942cf8ca105a6256c29884c1004a0eec49d89b912ea1fa46a289df1c7a3d1c2cb85a50caa008410783531b6e34126dfc169127d26e64b282d312b612944dc87e912e926e62cb85a505a6256c49d86550b5216b42cf8ca1004a00844dc820f1b6e36fc8489153195212dc1378095230e5ae4863929b06460ab489749b9802616a42cb86ef2e5e4a6c903493b8772004c2d2859f0b2e52fc3f586591c0a5cbc9c692f302b648e46f9493785ea0eaa169c2d32a251bce1af879a85a706348bb963f031a259449b892d0e821604298813b2a560b4c46091f70de6478c4ba42d38ada52e41698c5b09325b22169c56d2972160465481730ada0ce41dc8013004a008400d897512d252bc4af91ef0d663eec911894b05a6258249bd63f0b02063449b89f1127232a44dc91e3124a232449d8cad8ad254b249dc9652972276c49d8499195924ee62d952c926f58fc0c68965077252fcafe893b126e1d1c1af971918b623048fb8fa312615c662528964abfb25942c08ca900260094010801b295e0ee4a5f8013004a008400d94bd06b2144c2b489750e8e57f424c84a12d9332b44af563f8f9e25d40c69177925a26ee09d9176880f0f0428c96c9272e053c203479b8e8e199c3ce46f38de61c044dd835f0f3554b61dc8013004a008400d94bd297e25c2a45c3892529508629487012a55503e36f8fbb8a565c6269cd4851a7209dc1408fba83ef07dcb1f53db870a0ed25d2c59f00361c040a38383174a0ba29c3c7eb2c36260299dc7010b02051ca9552db8ab6155428752b1900a0ba293ace771d2e086475c4ced8a9e33b28d6c57724393aee75d871b1dcd426e38087090fe130e602682a903592fd614795d097af100c03d4bd38b6a10048d64bd1a30e14bc96d4bbf8bae54b25ddc04d03612eb62b68bf527b52626090927493030d244cc42d7930227dc5d68a9f070e2acc4c48bbb06ae0b5c5514bbb870e2ed63e58ab2975b0eb45d68ab10fae26241c3835715664cd448f91e90db62a8a5d6c249070626644c4838706ae2abc54387dd0a3a0bf45518ab30e8e503a4ccc7eb0db2381499e8733232e0924a458801a56220024c4c383154126061c1838706ae2604b96898913322eb45db8bb50e8e1bd428b909a93332624b96813b24e226041c383570ad2144c4cc8bd117762efca108c5b118a22f49c7824916e52f461ab8387027649c4b968989130215a4289899917ae1f7462d88c5117a4e3c1248b7a97771be43a3938693332f4c5dd8bd10df2) (q (ReplayFast.packedGroup 6 0x11cb1b40078f0647aa000c1b7000209c46da81ba8003075425f8197108a204c00085c50b7e170c2dc8d351a7e351c69d83e10836324c632803500b201dc03983f702a60ca466c40018002324c0cb81bd1a6a00f4422881303aa03ac632805901da01dc1fe8d368003065c0de8d35007a2114421880b105a20fc42f87fb0002075412d8221238e34b40038d470b16349c07b8cd902a2592a07bc041055a58da003cd2d06ae06dc25c84ff0a02045466c877905ce349c160965d0d4a505c07b800701f207042f085e5078e178c6a184c9116621f4196874123be35241d788e2878f0f1c21f84490d8e1b143a087110e3215123bcc4c3098a0a7c8d0411582a2132c08a458b8986131415091a084b7065c0de8d35007a211440981d5109e31920dec1bd1926096c1108d2c882f156425f85490b15096e4228813037a324c3bc8001097e096c5aa8c650836105c9a78d3b07be11742c885931a7e1a346a4868110c2350a5aac03503aa213e02c94de84b706f4649803503aa096c3bcc045009e319466c831580b235a212dcd37108e220c42288130ab212fc2a4825b1a76177c18a83f70b174e4c1ed43158c161a4c34786890e2e352469f8d431a8e1de42e7919884b712fc20d8e8318ca0fdc12cc05900ed06f64238883108a204c0ea84bf0096096469b81bd1a76106c7418c6507ee00bc02c815500f1096602584bf2636117c69d956307b6177c6a383f70e2e182a0dec4bf07c21a3c69f4197832e595c017803518ca03ac6494197897e065a000c4bf0002065e2e285bf0b8616e469a8d3f1a8e34ec1f08c93044234b43c1865b235255a422e8d430e5234dc3458d488003000442788751096210427f8501036e0ba40dd8d31058e075425f84c52cae00a401c8cd9073a0c540a68126800313fc28081b705d206ec69882c703aa12fc0cb885f107e000498881c11a76161cb2b803d005e34d420d8c648003075425f800100b2595cb2c8c650b8a34ec20d8d34837709c413a92c31a4d065e69882c703aa065c0de94ed047231940728cbe832f09646968d31058e13fc28081b705d207542ae855b0ab215242c5825b1a4e065c73e800703760dd41ad837328b20ecc3d98e6716a951662ae850103022d2212dc4ff0a0206dc17488d884b334c416384ff0a0206dc17481d509861314143826f1a4e0c7c12c825b000e5aa24cec2c113395136a1a8d01043a33aaa1ac223042a34faa10ccdd02a631ba27ac4f309e935a60eb802f051a054c6b49656a7f72fcc40653f388f2208ea748851104603329eec44b1b3547ae2e795eaa27f16442c986769ebf11146cf40998a5e02648f547af8a121ebc24748cf919e3b6c89f8445228d3cc62be84fd09121592467c8cf22a6110c77648cf8882112c77144ef919e3cc42778f2b051e3d7a360cb1d0d822c5a13fc27f2d02589249dcf411c36054c82e427f84fe24ea798c8cf09de0a1c1458f30a78b3b247e4822522554eee3f887ef0e521e429cbc101024d4d7e9e3938a9c97100472543c588020f12364c03b0d914bd659a9698a5cf00c4b1449a9806226a296bc5c52c8d362639f8d88a3171f748c552d580565432923c3872ded490e09f96cca4731c24b4a4c458b7a3112902c7d3248d189637e8624a4070bcc9f951ef8f9a578a6dac4c51b6943ae2e290ea97eb07845fa51a98c5a487a6e9c06f1ba534ae695824687a715d41e951778af246a28a8c5792905146628c93dc838f5ab40e343cf8aee0f3a253c517094d127e24f9150a2bb14ac9e2514b8fb22d023a2c7dd0e89228e3ea88a2a2771f7c9214db58a0236d289bc7d52a650aa6154804d024943ae01e83c6a1bf1a7486ed49d18b5428637f85ed1be5411e2c8859d0dfe183cb8186eea06304eca5492dea053054c03c4fff80960f842339459278509b613686369f3b068c6f78f679f6a077c7bb47438aea1d0a7b1d09f059a4372734c7e90c39399e2c085650a0206026dbc57906a535ce0d781ad0b264fea660c0af1981357637c94a69a7339a473682791ccd34162808564812314bc048815c99bf1c043f64cc1830605bc1054b33828e56124f2ca8903722ad24ecd4fb14ee06344f949d78b2a4bd24eac7d906d248124d7c53126f9267e0968027027a23ea431c86304b5259690e82af09b91c3604a842489d315ac21694ab25ae1e6446084e90b0911fe2968424848f091c4a9427d8f821202123c24712da2594123827d12f211fc4b884a50a3a15b4656858488ff129428e89af1182161462d85670a6e14d464a8969126a24fc4ba85810cce4d7ca48892307ca22944af847f133e149c061813b030a0e0c38649afa3ee26bc4ba89d3ac9e325449f49358afe24d24d7c74726bd24d6b278934933f149c2bb83b90026009426e8b332439265637a88d18a3a1d1c3e3954c90cb0e1c98646758d7224ba13ec9d90cea256c123896500260094010801b094a09f4a578865125a14bca528cde90cb06344ad427d932a0be437b83b9077614bc04a8d73084a25842fd856b04f91bce3e686f28ceb091c4b6895b13aa19d44bc85770772265c295925509ba487408486b30a3a2194a4f87210e3e1c7418286f5135e26044cf486580260094010801b11fa23fc8fb8865280225d44a5898111a252ba4cbc95b132b063449649798b4a16a42d6859f0b2e328233ac95b13b2) (ReplayFast.packedGroup 6 0x7947bc4665866a2b9a2f2c339156d178e2628b6a8b1721dc174458985da0ce42a2c24f212d04ae09593dd1b4913262e58828898356743ba82ba8937126c6d644b999ca36e42658d9e893736e438b8d6a887f1d746d843c78c5a173c3ba8656874b00d40198cd4863b12fc27e84f32c0256c402284268257110c7af411582c6095a03cc50109e6058a030c163025500060308c65000233ac28084f300f2504c66c81151a5205840a9831d13e904560308c65000233ac03c941319b200b40e981e903ea342c6948d3b00b2177c08a8d35080240a440687fb03820af416082c91a4d045602c800119d6504c66c802d097e236c98a83f704e20a9481493fb1a4d01e6030800119d612fc27e84ff09e6351c1d2811503a607a40fa8d0b1a5234ec39b85b50e2e01e49c188db0bb2109c596845d08be34b469f8227192501e669d85df18ca01640008ceb09fa13cc69a84250062100430588d711ba1fec40981c100f20bc41608beb0546349a08ac00119d601346a38c6509fa13fc2798211036234d469485cd1a761cdc212871703ce04521d2cd2900c2319466c802d000233ac25f850109e6054c0b083a503a607a40fa8d0b1a7601642ef85b50e2e126c69a88db07ee50ea1d2c06118ca054c0008ceb097e084469a84cb144a0c760ed81e71a16346c69d40619a52000467581f30ab613fc2a484f300c255ec6a38d1d2a4a30e42c885d31a761cdc69687911a7e1c5c3ae8ba103ba36ec685406199b234a40008ceb008607cc25f84ff09e63474a9282110bae34ec69a8d470e6e132c38b8b9f03ba01846854257897e131409340398bce00e2000c0011a51018626084c503360184013855d0ab203ac07280b68323100497340f98f8e2ba201cc4c30982171c9e7400181f20004685819b098613040c88d430be653cc632802f03c200e41cb82570c5a16bc2d885c70b9e069c69d8d4710861c5c43a8155063900e601c8d2d0746000468581911a8653cc63285f30336130c26084fd09fe13cc12b862d0b5e171c2e785d11a76351c39b8d35084a1c5c2008c3a84af00e4a1a8d2c832f18b433c41918002342c0c891dd1a7603a43448d368323095c0cb81910cc200e469680011a16156427e8cbf092e0f1c69d85ed1b7631940f083a4878f13f42ac8661092e32fc12b8197032200e469681e3074b0e8c93f425781f2000468581d303da07bc6328d3b005e59644228689102634dc0748cbf00ae537a0cbc197032219840008d0b0ab613fc1d88d310f7205d465f91dd1a76078c1248173164a2dec1bb8b72832f064433080011a16156427e850109e6065c0f791dd1b1a32fc24b8c6502c607840aa8a22832f13cc6a48197074a13fc69d873903c61c6c1248a98832f065c33080011a16156427e81ef23ba125c2a24197897235220c8c4fd0ab219841e38197087e162463281e10992162463281e1032e10fc2a286610002342c2ad84ff0f720ec40c88d3b2a524d94591866b165506462c48c6503c200bc0cb80391a5a03e40c885b92cb220fc1d182568b13065c21f85450cc200e469680011a16156c27f8dbb190217b469d81e309921ee49b283b107462c9a2a2c6610002342c2ad84ff09e635243d885451b7617b469d873903c61c6c5d145458cc2156c27f87b118ca0784264cb9d0cd62dea21fc0011a1607bc69d843f0d0e352221fc0011a1607bc69d81d301f207b4632802f2cb220fc2dc81970cc200e469681910aba156c2ac84ff0a02152427981630746055412b83b10f72399c50c42578bba19842ad84c3098a13fc21f87b909922f1c4c88b390cc6163c1c48baf04de095c5dc44c98cc213fc2ad87b909861314332866b138e2d7c2c78389180a09bc610825784ae349a21fcbcd0cd630fa0cbc6610ab213f41e381970cd2199c01c8d2d07462f1a1d2c0391a5a000468583a5087e13242f681ef1b7631940f08b750cda2e4a264c7bb09fe13cc69d87390e3630f45e4443f8cc210fa25cc6871a75065e0cb8d3107621f2c6a441978cc2157428083570302065c1ba843f0cce2cf221fc55909fa0f1e24b80e9091d065e3348b36807300e40cb8047097e1314093825b8a0213cc0758162832f00e42ae850119b253f40a880eb18ca07840cb81b7ad2627620cbc55d0a020eb40c0855909fa0384a3d8249197e288c507403981f2324c01a819718ca078401c8d3b2cb221144098d3b18ca06f465f815517ae03a469b4039832e31940f08c93006a00e407c80011a16477465f8057013e06dc0dec15525a906de0c8880d101e21040d395d10b12351c3fa82a1055a349c07a8cd8832f0004685806103da065c0008d0b007207b4030819b0aba156426084c5036e0ab40208027037a477405b41bd9a8e13fc2798d3b0e6e06ee38b8a98836f3364a7e94d0822b10045cb4039822a33640a8811529fa0004685803918ca018407c81ed143a065e0f18d111a7500e608a8cd901f20004685850109e601bc0f0815302c2287401c81ef1a8e13fc2798d3b0e6e1c5c51e403981f213cc08a850100de058466c815303c200e40008d0b000e34fcaff88451026065c64981b72a1a32fa0dbc06f0336130426284fd09e601940528027009634d48ee8d3b084a100451d4197800e089469f4115897e04a428084f3098a04b4020816281f3130c138828d04ea33648d18d2681ef))) (q (ReplayFast.packedGroup 6 0x52c4ff8ab915b61d2c40585e50d82093c565855b13be04fc384857f05ce17d403596328d832ae45798adb067a0d3c3e990b28bcb0d0c0a589ff12b6255c2f286c10ea21b1c13446c18bca0d0c0a589ff1572202c56d833d12b6255c3a5834f0d8e2b2c12787d7216517961a1814b13fe2ae44058adb0e960d3c2b187a50bca1d4441682688bcb3944565942705374c3453b414b8d82202c1a1814b15b60cf43a5834f029a1d442b189d926ea5a74565414b85361fa43a5814b031229d41c385e48e3f1d2c2f246cd831229ca0a5c29b0fd21b0440585630fae06240a58019033e007c0088023128a24f49ba94af070e1d9a0a5c29b0d821fa440587d70e7a0cf428f88ad0312217c294814d029615b438f86b30ec6245c464924d0b0a51c425286cd14f229f453d861307922442366c7e90dfa15fc1c386cd1f95217e3a88563155a29fc9ba838704d22b4c3b3c24f23e11c7e3f486fd1c051ba60c48a7e8d8351040a6857f12920a6c1a18ab90fd21bf44a586c1070e3f2c366812910161d443a9874b0ac61f5c9ba8a9f1296252455b8269156a0bec1b68a891eca42ec5e1815305821ccc720902b208e48ca360c29b06862ae43f4880b031229c41c386c10fae438a360c18914e22adc54f836d2cd62ad2185c10d15e10a6e0a6880b0686158c14d8af315b62ae49018acb26ea276214dc29b288259ac14d818914e20a6c5618ab505fe1bdc0a6880b156e1b0439e838710be1acc19f88ee85371b0428f814d10161d443a585630abe153414d830b03121c7c3b3838710be0604a1f86e90baa17242e784fb23c20494a2a890b08e6511c35d886715922b7c37b8ccc90cf1f4c9019205159e2b3448984ab2b651d9e539920314e91c7e40587d30d7615b43a9874b0ac6157c9ba8a75240a245c48988c9117a161438f84990c0651c453c883f14f50a6e0a6856305360bc456a9375147d0a6e46b880b15ca0cf4360856d029a1d443a585630abe1cf42a68ad503122a041c388e30d661ba42ea85cf030250fc27d91e10212049414d945510ce11cc4898b090c9e1d9a471c14d10bf158c2a68181287e13eca2f46c1829a202c3a8874b02521bac42f826911c6283c56a8a490d820bc48514a0f8d760c2c4e390a315a6093c57148e38ea209a43a586eb10161cf455b8ac315822ad437b82ff0fa61ae447790ff21461e9418f90e090bf158c42f818926ea29c242fc80b11ae158c471818910bd238e3e9851f0ac61cf419e88ad03124dd453f48d78ac606249ba8a8090171d2c46b8a0b11c6202a4e3c30b021a1afc7ab48e38e96158c0c4937515050d8e27d83632535202e405874b15ce2b5c12788d714161d4413488e30ac6062454189c70f46060c06b8ab116260db433590b8938f1d2c47183430bca2bd2471c74b11ae282c1a18af5070e343246bc74b12de25c4573834315ea202c3a887530ac61cf44328a8311ae1e941c2826915ae2ac44e38b1d1aee14c45e190031535235e3a5856306862bd44328a8312de25c4573880b0e7a235c4c88b1d11c60f2c56b89c78676499a471c3430e962bd44b8896f11ae26442b188651506202c3a8887511c526463a88fcb1aee18943b448d78e962b9c405833b11ad238e58e8ae704d22b5c1b7824f05e6426246bc74b06862bd43f48b1d0a3a1eec2b1886515062b9c40587510e7a15349338ad7027e39448d1884f163215a435f815f02b614bc0378b010c0612b48c5924d09db13b49b588c49167172c2e4921c8d9b158c2a685291c061ce42f386cc90fb1e8c2f24875a48645e4728810110c353cc0ad483fad4e4d34911480b8e962b122f2c35307690d0e3a58343158a0d0c54f874b072e0d3c1a185e50fb6202c3a98563156e151409d883f0f4a05fc8e481ff20d920fe4058343107e1512405c3430b1306344fc4545831629c21b1c5c90e710d0e1b1854506861d2c1cb834f0b121f541828875219516263a58397069e151440588610ea2158c9ba826915ca162456a48758f4a4362430c80b0a8a0d0c3a58397069e21843d287db03162a0418290d890c3202c1b185450e960e5c1a7834303162a0418290ca901715141a1874b072e0d3c3a8880b10c2276443a882d04d248240c58a7290eb544ca87839713b21e94363838a90c3062c53a480b8a8a0d0c3a58397069e158c2ad857f26ea202c56487db031a27f498685312e361e94546942925c62a8a405c7510ac64dd413483630a8a0d0c3a58397069e1f6c0c6880b10c2482498689fa90c3158c9ba87530ab615fc3d290b3049e2a844fd853102765c6c8fd9429041e5a92362c6c52035210e936815c86c7158c1b1937510860e5c4ec484383160d8c421856310bf4dd453a48438ac60d8c9ba854506861d2c1cb834f0ea215341ae8843234647f442786eb16ce0e7486b484f8a564782421c36306ae39421b1c35706c60d6c3a58397069e15141a1875104d2482455043638a8a0d0c56482ed06c60d841ab874b072e0d3c2b1818301d2035c86784a517790d8e1b18a74907f158c986482d8ea214c4414c13f1ca2468c0af480b8f5a1e8c8864779845e08dc80f4711aa76196a332c23d04623c3c8e4903e8a8b1d2c3328397069e1d44573871104d22b5c17685448e3321e44424711acd61d2c0c58a828d8f1d443a9855b0afe04fc29892bd2e022f0ca0596ce8d8b) (q (ReplayFast.packedGroup 6 0x29c4384449a0b641743899054874b15dcacc431d86020eaa12bcbc30e65045629892be807316f401b83c2800f143c25f80e901ca03842248115000e15bc6464007874a001c07080e518ae03a4008804f1916053c12b8039195e0c74653868f19550c762df91dd192201646b48c98807300e418e425781c2039462b804f1916053c2a4801101d2329c2ac8471079a00e45938caa80732d8c000802f23ba00e46488cb300b2075c1188073109253e2003c0e101ca315c01780e90ab2152420b8a3d07ee109c23891dd16c63244000805903ae01dc406880f1082095c645965b196e001c10a8c9c800f001c64c827105422fcc64b43a581ca058a08ac4490a1e03944c883a5009e04521d2c4bf01d203942b792db02ba0e922b7c8db042207d421343a58a920384074855908e22d8c00080e5074a4774213856f1672286410b8b2b19f528666d1814f095a28021d2c54901c203a42ac847116c6000407283a50adf085c62f43a58a920384074855908e22d8c00085d101ca289431683a5082e109c2f381970cee035c4ec85e7049239a450c87b2874b0e945b18001014210f400883cd00722cdc02c856f1673085c66a456f829e280405d84ad103615bcb764b3799ae344c68a8b2b829e2c9e2018a00944b1bc4512821719aa053c2528a049323112428780e913212c8e4fb866b1409264625f93831322087c10b89c919f63404b6d85831a0d29a6576818d140528f625f94e3082d289610b8cfa94330eb44e4c217043633d2224c0e101ca03a428785590a9210842368a19144a366c63b8449049227246d18401147a04ac6d28b950c961a3462687eb1b5528f65b18001147620146898a2f1b52085c47a85d319f528ee2c8951e945f077c118890a939303a407280e10ab215242368421145e27240954a2f81d24774689824901ca28ba224c0e501d2143c5128c771b36286407085590a9211b4210844915f210046d180e501d2477468980e10ab2152423684211392369451781f5044a33ea517cc7702c6358c0aa81db144127265b18001042e33eca80887c88930394074850f144a366c50c80e10ab21524236842125b604ac224844b01ca03a463b84c3097e28bc20083c12652368c3dd87e31882171c4e495710f6128be5178aeb031629e2517c0e90aba060406b8a2f178a30dc33596051b5128be3f18dab1f5636a457d866b154d289628780e101d215642a4846d01ca1084511c4ad141d286607080e90ab2152423680e50842329c62b8ca507fa283e2558af8932302bc000493d87fa2be2497c6cb0d6124662bc8470921700acacf48ef8a520f7a131c2630d61238e294850e91af0f7c456c57525fd21f62e681f50c3d21d63f18a2e90cf17340fa861c90bf1f743f18bc8909f15e4236483f8a5a108241ac7e3179520b62898a688c271f5c3094829a8be04a2405c879065d1d9e19290be8ebf59bc7eb827521751cf627791a304fd1b1688686c521651c7e00593628d8b0c9483646bb9f7a09dc7d64613895645fca1545118d8a38021a1c1c505d10a6e006935683e304ec9a892fc8297202c39e814b05360d0c55b89fd0ada1f5c2888ae50d7614740f88ac90dee0bcc9d8871f17c223fc347875e83e307c41a18ab710160a6c0a589fd0fae144457287510e961cf42a683851ca2468c42786eb0c26552c56e46138d761f5c2b68603249a43d47b588c305124faa0f8c343156e202c14d814b13fa1f5c28887510e7a17ec38f8ac9070a490c72891a30c26056c29781f10c411c7e572851d0d761f5c2b686f7068e24ba288c95312a21d443a98d770fd218945e193d715462a346e18385159206e417790128687158c14d876710ca14441a1880b0ea61d2c2af873d0e3e20a46a287e90f361acc1ab833d0ada1f5ca278917119249344168919129a253cb808acc905b05a46df893d2e0229e2414c33d1052093c9018a8102d20dbc1958879121a1b6a414c7d70ada2b54414851d240a245c9c688c9115e042492694710b0a49cc5668acf093220fc56948298fae2b5454586bb2b6e481238fc7a30f5a1c7c14d47678ea21444134880b06860cf414d814b13f6093c9018a090fd21f5c85987690f5a1d9c4fb4769875a1e6a288c14b0a220a6c1c2834310161d2c2af887d0fae15b43cd8a090a3a481448b88c90b0a493424c84a514024ea4502451185360e141a1880b0abe1d8c309882d0f761e8c27b85110a5e14ac2b68769175a161458b88c323d248123b4c499095a12942478afa8ec721d41e545e5970a16121a1c29b04922a7c1a18ac31512181440587d30a3a158c14d814b13f2219453885e5157614bc3098ab525721b068ab928e8c271d441c288288bcb2a24561860510161f4c2b6864b26510d0e2b1829b029627e44328a71101615b44a589490ea21d4c6a28d770fd22a7c30985fb0b922f0c4c88abb24621da46e183850a3612b43eb85eb156a27942c295f51a42230441a8abe8537052c40583430ac62b6c55c89ff0bca2bcc36087a50ec62b2ca1e829a8ec70d0c36087630f4a052c72889fe8ec71b043dd83430bca2bcc3a8856304d24dd4363c05d14ed1b061a18ab91016179457986bb15b60cf40a589ff0e960d3c3a8854d0d82468c42786c68d831d2c1a1880b069e052c4ff8ab915b60cf42f286c115722bcc35d852b0d8f1baca1b46c18686) (ReplayFast.packedGroup 6 0x499c37492f10f96552c57e84ad24ea2c64a5a927f918247dc93ed3d5155949d6aa58afd06ee32f458b94151559499e58d8a7f0f962b4c8f1891f031647a45789243162e48cc92ecb190ada22c2921c7cb23c6248445e851d22f148ce3f58a7f16362b4c37c8169155a0e54aa18d36a41f2bc48f8c18d140d23464688aaca3d70bf454b51d58e320caa69ac38902761c2494191d51a6a06128f0c58116b232a4b5d51df8a621cdc0b08d8d05d147561c492df26ea022c2b193090fe623da864c6f91a6d218614f8860997b1fac2988cbd24821b2c8ea4d99812a3662651c53116b2328c86451d58e024af409f8531294a481c5fd91a305cd21fe458887f2ce1470e2bc874b06924a9a629c7cb18a545fe8bf88c4a32324848bfc8bd22f3584c8abc249152d442e2fd90ff896a2f42871c18b14fd43261c285310fd24f645d04b878f9646d2180c30105da2e1a85fc5cd0bae1cda852c497048d428e256941489031294240427d8cda129413e44db817a136a823c18d15e140ae9258b0ea0530e1c5d04c538fae314a812c14707061c04174967b240205b40c287eb2c364694b6a501191ea4e2a805c5f31c7e483c12b47a1812a1e82801d00320163f141138e80a017088c1128ec4a0073b947f38221224537fe0ec8dfe8a77497429d936e933b09d44ce4fcb92a225bc19c89569ee7067c0cc827a9ed70764803430b861627fa7b2ce6b1eba087c79d4f5f9c763f340f291289eb73b348978f57843e41b27a6c7cf0fb62c8279ed1ab0f153cce826822f1e213ca6023804101e13c3e10f8e269c5338a40ef90109da7510c2178db48b7f16fc82b9275042e3eda73ec18d125139a66a4947c9ccf1bdc8214e41897e5154b064a3d947a42947d6828f2191378e546824f151528f651e8fbd050643fa6e1d2b71a5936fea03941d0f1536d60058015018103e607c8ae4816f152c2a780b69b570eec1de848f048d36a68c8878e9b4b36542d74da3831229b26cdc8cb0c761e3a6cac5770e9a1b443c642098c5208226b4c0110046049c7894cf9803e33e26a4c01d001e0302664c4bf2d791c160008d95046e3322358c5ab0e0a1ac401346e98dd2281a358c2650d6134b66a38a84865b0044011812c8553082c9858015003a166c2d181cd23420b820fecd2d1a921d1c1548349066629c40b483771ad207f41969265123e1f2c9ea8a9e9ad3352469682a9069229c41bb83b3153e07fc1d687cb20f13526b838d489ac7005c005812c9a930d245634d47831228326a1d6ad2d1e34fe12392de9a770134aea4d318a5634a2659ca292c8912a629892350e69113e25483c1089d261e3e5947085530eb44c3834913f20d24b2782a9030606142ae84fb028e1604563824928522ad454f8a8905f65172154c3491a5a593c0578ac7055232cc54f42a98692261c1248b332c9e2b1c5d3951101d2038406b80af287e04941548129009e15dc424878328be13ec29381810ac2213c6248a9f13ca4092659c1ff06ea32cc0a8904e97ef2fdc0a781511c192fde6f181551e71261e4c383ad135e04ec0728184930f261c3e5964f06921f745fb4987875a261a4d6c20b015e2696059817e930f04ecb278d2d06920ccc0c0818502ce34d469889ad134a1bd44c38d378e8e07fc1ba86bd27c534d606b82469a6334c41a48a9e9a6334b40ff813b1bee082c0c08561030a50fc1a492df2062035c97495d528fa013c07483b3109e31248434d2d86922ada694c577262a51bc8d64d278aee138a690cd211e72416c142903c9a43348479f82772091348614882791e6d2cb6596859523453456985820b0b265c72689d46f2439342e380929b05d12f6e0828170975318b48ea4ba797b62ea41b88ba697b70dd41bd8bda99d7003c08291c299b35584b9546bb9e9a1aec7994ccd86fe2a8a514c00d145132fe7b98cbf051e0a447994cbf9eb20a647de4cb383fe0dd479e4c93ac1e04a263bc10d060e3ca2632c5d727a1317e1ba837714dd313602181ac98832d9c61fc531248130f6134950704cd122e2c8848a98771bdc8c54bfb8bda36ec5fd4c37870a490a610d70d285130160238a2497f704fc98491870c412f8617085f317792f5e384814705d22f2eb698e3f03092f26090815a978f1f7454c47bf95361efc54e4bbd83960734384953e9773432c7df8bb9051e0a3488591d11eb52ee68658fbf04ea429a5d7c1290cfd2e465c28a9a966750fc0a3818516665c244024b8b8dfa1eca592cb2529c12e0e5c18b7116e60dc45bd4b8397060dd41b68b8a97072e0c1bd8b9097431bf40a587b2973f15d4294921c973b04ecb20930c970b2e145364b9398da2a525c2ca8b151a15b43eb836f02d222c448688792ce22a1a5bac18b151d2dae5448a8d1516480c54d47a18a5e4c020b2c48f0922198406181650f412d9e134962f0d5a58525abc5610a9e02fc25880d708da01140784b55885e4b2a59ec097265d2ce637a851d27fe14dc8054b378e961f943c74b358ada1f5c93e4085810a056a595c2d7261921de43b82e6964f2b0c19a8ae4947b09d413c8ff28e1b276428484f90e19289609493970565286628684f901de058a4c8cb3525ea26441b6837916ad26465fd8b48909321244c88f8d043e39ea4c8c22504323a6a424ced31fa2085c83a430f95160c3c56a45bfa4ea087c1128f888adf)))) (q (q (ReplayFast.packedGroup 6 0x47342c553d796b232a447d53bd82da517a9d1c05108454dbe24882469ec73d8c8064903a62a240a3e8c6490fa14dae29486d7255d4d8e25a93dea6af0fe432b534f89f605fa99fd2f505d1266e4cd8947004d4b9629892e4a67b0da43e6933c90ef04ec2c08531139e21dc0b69404a67b46d41769166a65f1c04b3c531ba5ea0b9a986c57927454bf609e807f02c548862bc9220a5eb143c978c5f52cd14b9e91a873690ef04ec298870123c247f4b3b92e9098a040443b519d8e6a467439c52e581ca4df2971d2e509a14b6e2e39248a597090caec8326a58704fc38494e50712326c0c28bcb01ae091c2b9440b8c0e102a95fc70720454a9e2e884229a7f035c69f528f841e00340d8528383de326e3848389193549fe3be87f2a4fb1c241c483008f6f179ca35884c86031edc18087b8934b19f4a6b89a4a4bb005c09c93bc856f049c15b4c538b3a314a918d231271148ce84b9007059a432a8eac55d02fd45e62a7817ea2af03bc237504785da47526b2c24305820c9a629c5a30cf12e9606b8d6492d3035c91e48e18c0e1a72468c0d7030910ee2bd843a906f19ac23d47d189561a6a06dd3c101b6009a2f2c6f523dd15cea5284f7271a024c09f91fb2b9a045c96f9553004e0b64276c0d300d90c063a587f284c31bdc17f86030946494c1f288fd174a2284a34405f84c225a44b384ed14fe2b8c02f8b9d0706497202fcb1709da29fc5718301160e017c58c964f163615ac25586f511a1017e13084ed14fe2b8c1808b070ae61d043e885e515a61bdc02f851d09562c6ca8a812e8bcb0c0458386490ae609842768a7f12ce25a4470874515f913b613084ed12ce25a41808b0715c605a42f287bb0f961f7458d8b1724f21a849c58d450c4a2b4c1ab8aad0d964f1c09b8837161d179657185e518a62b4c27687eb04c205cc1808b0720e248cc5608b672716189412788f50c9a431a629c4ed197a09822f2c4ed06022c1c255856b162e14742c288c1118a47dc45e85e524f2411a276cb1915c613b45698aad0fae455a276c26115c645e42988301160e2c642b9954b2612328ca528afd095601bc58d8c53152e146ca8d944b0c0e13b28bccae3162e2c641808b070a3a45e28f5c60511c941c629887eb1c0a530c95d8a3b267a36649c0502999522e72430c08b2b951d8e09f8709070a5c14728955f0ec621841da500b8b42169c33c426184c2402c58c86e92c9e1f2c58d500b8fae0986503851f15c647ac1808b070dd20984569947120e223049fa8b1a84c31ba4503851f15c647ac13090292015098628f896712d20984805cb1b06022c1c93f947084c30e0c0a3967b04c21c043f4942d0796158c3a9900aa0531fa481452758a96499e2af878ca3d747ac3ee8b16a487052c98e51eb95c647ac4168301160e2c64a3888c123ee490c93e8b1aa487593c37451eb95c60c04583882d22f30cfc3095047a2f22b4a815c2d7173917a61a485790db2381432985e88ddf1ccc37d86ee82cb05a43a3837702c9402e0a382e92016061a627ca2b0c764e2238cc605062642c22f2cb1b263e2c5a18ec56d0e820cf42f2430195c6313c5699047063a2bc43f1835906022c5c28e82f9031629fc55691eb205614e429b948f0e3254da8eac359066a093c8ea83aaa05749348158584a3d70be41ac917f919a2234a4748698a3a1f8c2b6874106720eac4438889111647a445e88c90eca1c8c347858486031f8c8718ad306b2259c4b496bb2e3649d45568ac1152e0c04442824f037221a218ed047189e2b4c18e917f0f761f743eb8b171632323c9c58aad15822d9c515824f2e0e588a8bfd047189e2b4c18e805f14fe490c58b917f163215e43f38aad03fe21ac0fe8d9b049247ac82e517fa08e313c5699243162e14744b389690ada480c560917f249a161457e84a50a5e02549cf8b0f2b5e0474aac917ca4870c746278ad3208e017c53f87e9155a455c58c8c8f271628ac5608b6703fe093c825515786de05a42b6887e80bf259c4b4813b2c9e0e1c9868bf1030a2c642b18b1700be13e429787b915fa198425696732969411e50386e9208e313c569831d12ce25a4b278b190ada1f5c8388b1705fe1bdca399157208612b42528afd161e483eb599546a2af18148ab5071ac9e2c643eb856d12ce25a43f486fd285a5c049334c4fa4862bc4871920f027e490c578831d12ce25a41c48aad26ea4b7c0c289ad06b62d5cb5981ff189e03a4838520fa486483a815c4a520562bf2921c31d24f22c642b687d72486552c933cafd195b12b465694b4a4871ba418e927916321f5c4b3896928e64dd4a58968f2d662ab40618b0f189e2bf48c8c66b07ca4fb4a5a431d96361f2c9339191140e0c74569951523c6249c446924315e249d458b82f9291d49d64b389692d765c6c5608a97066a24da921cb1b063a2b4c9339191140e49749218b16a4bb2ab4569896712d2393c4d796bb2e362b0490b8a971902588218ed191140e499c58d87cb24ba2bc41af8aad27aa249c446831d162e49d49748afca4eb12b4b8f431da3c25c6c5608a97066a0c728c8d191208e4976933814716361d1c3e5896712d20e0ca58968f25be060455680c3161e5acc1ba84a5267e2bf28c8c51f24ce2c6c3e58ad323c6063423e891f15e22b048f49191162e4e1c92e5191a322478a933cb1b14fe) (q (ReplayFast.packedGroup 6 0x3b3465a95a8ab3b38ec897959d2b531a04894559d8fee408c002843d196a07d47668211005611bc0748f21013e02ec40d85bb2b8e53a26d2c1dd21b1345e0758ecc927b53a442ad5a90175205e015809f2c5a073e9bb80ba800b00140e795fd000a073c0758ecd2b323f3440b912110aa44a410b906d2ba6445c2e891ae90ab3f3400281cf01d63694766481781de073e0028e3b10aa174c47a91312b3a3b340e791211b5624f41fb95eb222e4e0c108852703ea07a4213912920460fac51788170c6641b20e7c00510aa567476685d311ea44c471d865b294228ec83695b72252073c1fb8a2f204607a468b55e3a706496498a41cf90aa00142e9865b147656dc89486590c625284836959d1d9a23d48988e3b1b1e36441ff84b72c9203a45178497204613dc28481e9039e51fca4b92c115fd56de3aa81f510fa59fc43381b104220fdc138870f0db2013488b91330d923d82acec5d311ea44c465a80ed2252557e344912090ab00147e688551d9a557c6d29128aabf557c89088551d9a0014acc95d3222e1744b0c4855aabe448400280e110aa567489484230ba223d43449130ab3b3c848908005243244c48bd8479141f12ac5824855aabe448471d8855141d557e71d8fcd000a03b4766955f07ee085cb0c906d0b9e171c5b191331ebe3c84b16880f10822fd486c555f800a03b476695991c763f34ace84b701d211dc7908057042e196c83691af2abe2a44b168249101a2bac40e818b019536962e39610927b0ffc88b84431279205e2e981991b4a1972002d12f2c663b3440b9121000a56f40f995fb2b6d00168978817224258fc71d96472b7a0fdc40b91212c663b3489781f5000a56de1089116800b07d42e6802b0b7a578c6228005113606c440a804d2b6e01d2b23d12f2c663b3440b9121088a12b457c481781de38ecb2388172ca759048944817ac663b340748f21013e44bc40b83f7082a445cb25c5bd2d35205e0748f212b7a58cc766912f07fe12dc88b84770896205ab23d6331d9a03a4790809f2b7a38ec015912f2c8e44a4625911707fe0fdcb16880f1032193405d5647ac663b3489781f51526112c88b841507fd59060f390d8ab7b58cc76695bd225d58ce89780ed224258cc65a963f8d1e44a2b19cfcd043241b4054867d0d0a44c2b14c81100e95896a4e9470ac43038479056199f9a584610b91af20d957f62e98d1cabf7087c68e952520da164c89491c91e4257b604f95d2abd756641df83f72242108caf181f52cfe170432d95090db244caaf1c443299d57661fd83c2aba70fec22195cb8b6e533a625c5b30896312aae3c1db21b156f61128fccab33028404f959920d9205e04f8e3b00ae00ac05d881b102e204440e80cb03124b5486c81e103b63f3468d9022a6e717449b9485588060ff48948855222d557ea4c85c72abd56de0a78f60ab3f078c86c559d9c763f347af81d70b8e4924811513783e607d4aaf42e385c644daacccb631e41563e4fe958583fe27daab8caa503fe2b6aab1d61915ed5536ab1954d15460d64550556395b62a941b68acaaa3f547cab0d56106b60da4574556195460d7c559555fac9244a2aa6c35b06c22b22aa1d5370cce19a4555553faba62822a9dca810c0629e2a9bcab30cd62c52a99c2171d9954ae55789f705fe2a82a8fcaa515b60dd457b551595e61ae457855038d72540aa86c9f70cd22832613d0d91f9a5a340f094f31c75168e2ca85a30cad19d637a873f0ce9308e6118c250d72309aa83ceb11f5e085c82655019d623ebc11290d2a9f707f41a954ed989a06b4026815a92073c3448181aca1434284b67546f8a564c54a3796e8a9cf0dec99a52a58c0a4a92531c64b0c9a298aa70cfc704ea42b2a3ec10128f934a67e48ec9042e41a2620c7eb0a621b5c6948c41147953461e99436827b02f447d8139027a136a935c13b24d5050ea30945f028659eaa60d5852e120732a55c3b121b152a6a739708a92311c4078843324d9523ea1a84208a771a2425e45238946148c37c866707ca14eaa42cd9504d242caa41d43f234940a61c196ad0b0240a21a1c70b068551e64809554a8db1bdc17c8722a7d305dc0b152638dea4fa49319612812304740485469848e035c6955167860a459ca00545d822e097c9925459a95257eaa2ac5752515512e006944a859f06e41675227a44e0ffa240c6670901291652183c114892ca63ef9613165224da390c2f925a21c82a25c433272547be8f78669251913a624e84e8a84f2d64b3354158e8e509a9b8cdab26e1470e3f591c297af0e245eb4b2d85462cb21e2c5b707893d362b8941497e709dc5f94b518a2e2d42623cf4d188d00e62258038925f1bec49743638a1a0d8a622c031188918963f4862495e3017c578544180563782a1ec3572d5550ee2ce9674a86f1b5cb485435877251e20bbc50702ed50ae2e39570a84f0dc4a6049938a36264aa0ac7d52b8d2fce0ed8bf2a81f066cb7a540581465bba8cbd1970f15037e25980dea7f746c421353f59bce0ab491140d9804e036446f53ed82762622459c8b30c354fae1fa801502e14f8e9928843827647ec42150a587760ef485253dfa1aa413411b8f10a2db025c8b643dd8a621b7c0909715281e056c97983dca7bb19acade53d98a521b7cb5f43dd87ba1cda8e6c3d109c1162e3808529097e) (ReplayFast.packedGroup 6 0x44aa610c3cb184118d62f98e3f199e07341c2870900d61ecc2af86351d2959260ea90d2ac8f1f2c5bd4b798fae2de2b20d04d21a608647d74bd58fba1f5c5ea563f8be21242b19d01920c608c488e49cd8fc61f5c4e6511f851e447ab14d48d04d1589eb1396fb200d589eb1381d72afe3ebab13cdf103aa3882b10d62122361a3488c56218d221a4c8915619ac324474341911aac331a2c348912aa99b10bca66555f8b06572aa75d4eb2abe43440ea8fc4ac233ebc0eb9006abb3002c2c881cc87f70fec88884031c5d08ce11995d887f70fec1fe8e329e673ccc80355a5ab4a448aafdd1191f8607947184cc5800233141178d0e846708cc781822d1e0d08ce11c82331fed57ae6f88e350432383a7a2c275051a3d12aeccf15202a08bc82f55d39f163de41178ef8aabf557ca7555cba182446aaded5bd2b8f3f146f881e71f5d56f6ade81e103c638caaded0d103ca3882adbd12520ca08dc78d55a9a0be3efc10c9106aabf07740ec8faea997072c0e48591001606c2222c4452236532c7634511aabe14429bbcf1d1cc2089477c5137a26e4ddc112912b047a3c723d8c63b0f611ed631d87b4a38f471c80e4f579eae4072ad2cfc504324192aafd55f03b2077c6f8559f9df2086478355999c1e38dc11b8ddeaabf3f1471981d72035238e25f88e2a9d7406c7bc81e3200d532e2219112a6ef3f2411e8ef8a38f3a3c1128f78a26f3b2411e8e60a267446c7e182251d851116ad2844508823b0288bd117203e3fdc11b8f02a22f445c3bc82311e3d445e834823d1e0d430683182191f853d5e7bc82191fed3cd654d8ab103722b5a788caf51d9b06345054c4b813e312a6d2c7cb15ed18e631c919324ae083a6c8c7d715e9026e00a800d0135310e1ff88ad11b51f6e62187e10fb5345e2f385ef0e71309ea7581ad03621b7439949018b025b4242ad339030d211600a820e85bb48e416e481992020b9a3edc7db1639205e27f855b0f6117e627b84f90bf24f4a2ddcb0b0f822c32257d021202e132c79a445f95ea2bcc3de8af68787362c6bc84cb19b900f60aa8f10800b0f0c22f862d007a57f42e98e3b0cae16ec894800503a6077c0d89023001653c2002c3c308be00f42e9862d0cae16ec89495fd1c76001421e84af1d9a56640158d172046016440b845d2242100c05d937700ed205e002843d0786117c01e95fd0ba618b432b85bb225212bcaaf45bb8bce56da257d5fd1c7610f42338cb518c6445c89481e9226e16dc01895c92046436444891c7113601642ef96e4807b0f0c6138fcd007a38ec257906d01d654ca01ecfcd08be0014037803d204616ec890881720da54cc02c802f087a119c88b85c507fa14ca40bc45f078600146c78d91033a2d8c8d98213016a3c8476680210166205c2e385e726c246a22ddcfcd08be00142318ecd218212be465845e807b3f34017806f0786117c00285f3032e10bc25794cd039a07bc89490d9088e41b410b8ecd007a471c422965917ea0a3413a91331ec2474485944af88be0f0c2f98197000a118ca6584af1d9a3c8496d881688bf0f0c42a912908be206422f88552ca5117eade8005078644bc42a912908be16ec71d81f301de084423745bba25e21548948f5710aa44a46d290230bbe00141e1912f08be3b34015843d01d23c8404f80bb103616ec8ca8a2b20d9369600283c310aa44a4ade843d1a2d117e22f9641103338eca798da488bf56a440c8fcd087a345c811845f1eaf1a3c890445fa92a41b421e845f222e064411796209a2f01bc2f981e9039a084402a91172c92572401894c890ab0f0c42a8ecd225e345c7e685cd03ea3d5c7afc639251d345e1e18855127b3b34112912e90ab44bc65a8fcd10335254b2f43c3800a10f48988d17078657f471d88192252567c81181df1ebe3b34acc802b127a3c845b196a510aa53e249ec02b1279567e40c91291a2e0f0cafe8005087a07a463182112abf3b3488b96492b32572a40ccd17078657f471d85d32262001421e8cb503ea3b340d882112b3200ac02691171ec22064836955f20465a9402c959f1096571ca7c559f832a0edc44987f9182e03d489987ff2165557e1e18d170ba607d40d8804d1ec257f471d8cb51d9a00acacc8005087a47749248f2107ee015c86c80bb02a658a440d48198786345c2e981f50bef06c400682128787345c89880051f9a0f0c89485f71e422d8caaf45f79f9a0f0c89485f72046076468b9131000a10f4a74884b1032224c01e8ecd2b3200d405d403d8b7210f423184672242445c01e95d88bef44c41e191291f9a345c00285f72abf41b410b8ecd1ebf118caaf45f7878644a47e68d1722622d8c79091b3016a3b3440b81ed1b7617dc24b80ef224211e4acf8a94902f44a4002843d1c763d7c40b84032c92117489043c39f9a345c8988005087a0f0c81195d320da5a9410b8ecd08c6119c89091172b52171401e81d700b20ff4b1394dcaba7001468b8fcd0786408c898843d16c63c84ae98ecd2b3200d405d881b0b765a34a7455d3a366345a1e1c5c7226210f48ee92491e420fdc223906d042e08dc0518ecd08c6119c890911708f200f42e283c311222074ace95a981d638eaacec0570199345e8988d172b3936966d290229a2f44bc68b95252b51345e8978fcd044a345aaced131225e56f4ace906d043e))) (q (ReplayFast.packedGroup 6 0x48642bc842f22fa12c43c695a117aa1b5c5e6801127251cb6b0c901888ab08342fc872d0c5a195c8d4851108aa0924a7591c52c611cb610685f90a221154124862d2616286c07080eb2c4e1cb4a2d8b77143a3cca396c20d08aa03acb1380e10c5a4c2c93c874b04921b2c8e288f50af2470c233878d04d252fc3968d7702522a1c79995d31e8a2a22396c5e7242a1cb406f81969437144410685f90c5a4c2c50d84551d29287683d871b1531286e10685f90c5a286c32d86570962568a50dc0ed01de03a410685f90a221154124862d2616541cb138a1b28b62a645bb871b20f5286e22a80ef2c4e03b4316930b2a0e49e407482490d96471447a84b5238648541348d771cea286c88b95d326a609d40aa8a1c94372dc450d82f116dd1156124857f0c5a174cafe8c631ebe51fc10881b111ea195c8e1922100160034007843d0e96593c2bc945b02e2037407884550aca343c6bc8d7f198a06446374b778fba2dda91ec19d071a4632081c10304cd14469338511041a17e4316923d175219ec33b913f0bde039407086571476488439c969503f5499e14b82490a21445e7478e611196563a598d1191c62100488745118a2208342fc862d222e48f45b18b3101c2499c74a523d841a17e4316867b0cee0fbc91e8a3aa6a7383c10b8df0a4cf174c9a98656a4b7419410b8fc4a22f08345d485f88a2308342fc8bc718aa516c316867b0cee0fbc51d84b1085e1244a3d80e5244208442884bd587760ef49b74bb5a38a195a2fcc20d119617e22fbc5d30bed17e6b29820d2bfa17e4106965317aa496c5da926704921efc5ec911701d259a2947ce3303b6434292dcbb5041a594c2e9865b03ea195c3df859b251e21f425a8bd90d1658ca5dad267049217e4b29820d26a60834b298c6324ce17e4108925b01d2445c5da525bacfe1b6492d8a3b10fa14b441f850929854d4e95d947ea4cf0834b2985f917aa36963f18da4a4b715e4933884e97ab174c2bf881727164e242a6856326ad1ebe7358ec109963b2a2fcc20d2ca6174c0cc85f901d236ac5ea82490362002c006963d28ee0e1c06e87af0c6210bc32c4bd5a6a617e610696532bfa174c0cc90a5222e20d41248c6304222f54b238cbb25da17e4284925b084a03c43288435096d1ebe24787af07de4f4ab29d6530492597c41a56678d261a2c89249c98002272464e46cb8d96465a8e2c5cf2389594eb298b792cbf445c5bdc0e101d23a525bccb790fba1f2c5bb938b16f559567e28ec5042e419282fcfbf20be085c75f5653ac4e03ac0778e94ac8f171c4018cbb0b3634cc32b563dacce32ea940c7dd25014d4eb3a88349d2b160c6634bcda3564d4a41ac85f106a4e2c3f18bcc984f1734222d62b2a5108360028445184e08342f982dd18e90836222820d03de3a528ecc8412cb209c44f48275051a42b48ec8f5cac5717b4688806b2cbd58862c888458b2621140e6420d888a309cb108445041a309ab10d621039908362cd820cac4300541054d5f83ce434a613c445184e26d40f48d5f0be607340058ccf0362092c9ed913e9abf111461389b51abe3a52ab3d67321a1471e0f48d1d0b2236ea6afc19b0bda17346af81e91a2254a4005806b00d258f41868316984f309cb2350c18e121c1a613c445238e309c2f9824901da07346da85f3039a18d4a66867a984f11148e3824901da4304ab3804929961e2c61383cb18a9471e222824b03d2471aafdc5832bf5471e07690c0888b1114002453d8a1a14f2222d1c7088a0924b1080ef2c56594cb2a9413271a59cc34693412cd559ce71981552cd70ea44ff56558f161ccc3ed562b83f61112a43d063290e3b0aac7c22f1d314f163a59292a183160c86051c7888a07d49e291c701da160c80c53c5888a07d4b2a81f92b1e074c9e280e92c554f164da8e3521a64ddc5158ec7278a06f6a748851102606f2b2ad58f2c8f03b4b15c5832235586678c822f20c5563e22281f52b1e26d43418a2b2789563eac7949501da5862ac7c44503ea1a4407695caaabf0e1c5c8513780b258aa222c005088a557c0779137136a28acb0c5137aa4a5882222c4450496563c89b8bc72cd60ed41c38385172144deac7955f226d563e222955f136a589cac78b792caa471aac7ca2b189e34cc74a45bb9a3a5494b404445888a03bc2dd87bf2abe589c89bca65226e087c5cd9672a51f407c86a81db1c6d44de80e8e3503b6434a2ddc78b0b765bcc36c91370fba1f2c5d151378f165bcc36c85d71a3a06c4abd8861226e3d7c947969b1d2944deb398f4f2b1d29967478eb103b6373a2ddd55f136a111407480ef238e589cb238a2b226d1116532955f2d32084423784450b755a6e2cd886694cb1e2caaf969b0422175cabd846f088a34740ad8f4f0f962992b4dd55f2d3326d4b0c963f816a19ec63a94d72c7d5a56294852d11b51e4e2a68792a6cf15349b3569182fe27625e6c7cb17995a360ad89d89b231f8c6c8539b8a9e4e6ab40c5d70e6559d60749666ace73fdc82681db1c1d59ae3c586d92de5557e630800501da557c65a962097b31f5c5ec56698b06406486781dd2231599e2c19632acbf01a418b565594565952b2ec5cd10a5595e7078e35043e373ab2ac0af226d31563ee8c549d2b3a54b2a5421a842356ab2ad1230d064492b29d0d30d1a434274ac6870d1a) (q (ReplayFast.packedGroup 6 0x21ae2b6896d12d61f5c36d89171192493457f852f10c2025404395af1792009c02f925718b61294588476182160ccc435856d0c961d8402f8121273e1d1456e47618fa615b435c8761122e2324457924d24e65bfc56e486b82160ccc3a08b79273e4e34435805f13124b4c09d8b7696f304240908d9300bd2dde5c2851d0fa615b432586db12261d1445e9613159921ae085851d0fa615b43a083330d72364cacd8109122e244c9cf938d119222f4a4b871d0dee21ac9268acc914704240908d4b00bd2206085886b87661d8a085cb770216282c4538a83070e2b9c4b8896f28e62ac466081ff10d62b5c9b48bd7053e02345fb410b96ee0ccc0858a0913e627f43e988758a3a15b436d8613122e280c4648585249a12945008873a49628122ffc36d2cdd042e5bb8333021629d4572895112a615b432594730e8a2b742ff86b30d72017c42cc1230a4e47322ffc7d30ec2244c45e93cd099b0924546410b96ee0ccc085896b12da2a043eb86db0a3e15b448b861311922c242c2924d094a2bfca39920f1621042e5bb87d30ada1494138879506661b6c309891711924934085805f04520e1c660838103fe21ac1d9824920ba59b443a8130870321cc5544229914629ea085c5250fa615b436d89171192161448a8859122622f4457864b0e820ccc35c8d4b070213349e68151021607fc16f82290bfe069c9e4916a87031f4c2b68525072e0ccc98b86b91a9613340a8810b05be17fc8b5966f112222041c04b778312282c4fe81690db6243443c89f716e30dccb384b6f81ae25a4285818490d70bfc1b6904e861f07fc43542f5861e0bd417c8a9896c32f841e547b594561ed220ec7330e6a10749c042f785ee27e417689fa8617042491d830a85ef0bdc1818ab496931cfc3a38ae6914f0d2458e436b86d6229a22fc60713e9111e22f844715e50a4e01a8292888f2bdc39f8af1088e24348fb951f266d2cc63018acc94b3180c5754a418e022902526c30914d929068e7813f0e59287626d846e94372f745f342dfaa06111a106c20d05bd26762c99456914f229c5b08c08914f506445348f9a4ae51e2453d4671691228e9fa8a7890eb2b349fa8ad290e72ab49fa8aa68e5b0a7c172471ba5a251b2354c0db02fd1a4e39481fa8c6b4a7c5a042e38e7e1bd417188a28a2f145c35c857125c517b66e68f0f1c19111e2b8959a88232abc58f866d16210fee28592f0872715c435c8517082108361068219042e3baa16fd08f1d4608947cb420d9fda087c742419190a2204ca6f400580ca0012034c5c711ea179c354819680cb0194034820d16c62dea032c19100d2083403281e9049501960f488050b36174c32b81e928fe532c40285d303620034631821100ca28ec910961b01b90b761fd8b3080d308340c882dd00d2092c16f80ed01d62f541c991b318c657ec3968b788727066c2f685c71a22187c8f9806b107e0f8423394370cb501a631a82dd03220834034824b102e15fc1e58c2110ea072c2a685630b224d5a18bc3171f9101a631a82dd0322083403491f3178e32ec22395b727be079c0f19599238e34a418bcef9046e3e2a034c63505ba064410691c5088e1c6c1c98bd90f7e195c9ef859b10e60734acc800b00d601a40f081e7036233d467b83171f890e4e0c882dd114e18d410691c50e36272469483932c561a4a1c9ccf7072634ba453cd1b25765bca38dc63505ba0644a9494cb0e3521d686092ec906b046c47c46358322083416e824b05bf17cc3168677199e065c93c86350962196a16ec191041a07bc12482dd01da46cc16f88350e5b56dcb33868722390b7e16e80ed049206440f6820d0c5a17cc33c867705be116ca66947b03a213dc16994a513b10b7e0c8820d0cb623d43a585cf05be49d43c6947b0a9e13dcb49816313b10b7616e819103de07a410684470e3734a4349c6872ca917e678382171df112166248cc685bb06440f781e9041a18b42f986790cee0b74b2a848509621a4c6634511a6a6373a242c19103d207bc2f9820d0c5a19dc16e96552a0e1c6c12488f5238a1f8c57943c580620f1223fd1c52461115623f84b6875313dc28494ba8323064422a824a816f02dc936419188aa06442fc820d0fb618b45da4191875203841d480eb041a17e41d480ed292a121421e84670a22160c80c91190e5a38c40c8910e8a2314443a583a9090a15e43c6820d08b6194c2fc80ed17aa07d42f3819722fa51ecad0850b0a121b2c9af86d929ca160c0cf90191f86433c4ce90a8890b08342fc845501da525447a96052432173c93a947b09ee1424a5d885f20f61a4c39643a98752039407484850a221d2c0e984550bf208340fd88a70ba623d421e85790f1a504c9c689d901a6033c06b87ff048e4c94013805110ea1a4cab34875a23238c488790cf02aa26a21d4c20d0bf20ea443a95fd14563a5243ac0f107531214288874b08aa08342fc80ef143658142bc878d10ea217c465907b03f63ccca0983a90e364e347a78a5890eb0834465848501de17e41068a1b2c0a14443a585790f1a1b6431686790bde164422a851103f637cc9d6941d13b23d3c0078c9b04ce21d479983a914722904b0f8a4c943703bc24285f9041a12c447a85d303f5121610685f90bce065c50d848516c607d474a4a1b841a17e42f381970a221d2c2f385c70c5a) (ReplayFast.packedGroup 6 0x4ec55881ff06ea0cbc4d6838320f10e7e11494ef02160e7c62a822916422b9c45386f507020ccc9008167075f34dc558439f845253bc150c22902162b9c59087cb05420e06558832f86664f5433481ff06ea247c491966f15ae499442e8d6485431c040a382a084fb47eca34926c845314ec11482ad070214ec197827d0bfe2b6a13ec7c10ada0ccc4fe81890c9629d497794b12d1e24340618aa304fa2b821c0c53b04520e04156c531021647f452082ad187e0ebc3f743818a7608a4380832f0f82042c1998381072e1fbc0c6839f27aa27da1cfc7c10ada247c49291e91192390c92686b3073e28021c0c32f07020e4e3e086db121a47dc9ea8cfe870314ec1148701028e0e04150c383030a59ec17482a1072519d6b478aaa87270eccb6a43818a7608a4380832f0f8215b408583330fde2a949ea891f124a47a44648e43249a1acc1cf8aea84530cbc3e0853b066608a43b0813f0cea4b4c572838106d20e741c98aac8ceb14ec19782290ec204fc39f87c10ada0ccc96987b500be144c5728b790d7219d40ad91cf25e659f46c486050a5e0d5ca6d8b8c8f6b4b4c09f856d184a308cb3e9271183d1d862ff873f0f8215b41998adb15ca1bd428e864b25de243448b891323ee232445e87c50b0a19a4344872304922dcc1898a2c84531d8411443818ada1cfc37a87c3294e49c457e4229865e1cfc29d856d066608a41c092d300be111c4358b790d72473cb3e8d890a5e0ddc1ba8b3a888f0e0c4308d42870308a4197853b02164b4c57995152a3e3622114c32f0f820ccc2238229070228fc36d890d23ee4c7c9ea8a1087031f0443a8a0884530cbc3e0853b0666147c0c4822900be0e043da8a8087031cfc3e09551072508a619783330a3e184c3e0856d03120e0465682288703131c29d832f0666147c30987c10ada48040b387b50dea192c43d874507011ed63da8975ad1e2c42223c9ff02160cbc39f856d0666147c309844715e62bb437a93f515d6547ca53432f8a76042c19783970fde2ba44ba818d141a30fc15691fc92eb1f5c2b68333163e14743098b0d031a283409f8975241a245c464924d24e22c0a4bac6b30d72515458d432f82162ba429d810b12ea0cbc4d590290db6243443c8a8516e22aca197c9750a76042c4d58d2d06661b6c48688790e021d040a3838305ca09349008167065e07fc55949ab82162bda4bac7410fae14ec2b6810b066625d41a88b1f16f21b6c48b88c9249a473c2978b0292eb2bdc69687d7028e0e0c4ba8a6b0a3a1ed4b478a6692eb1f5c28f818501ae1ed458a48a3831a27ea3cdc18d141914ee3b0853a8f334ba457f453b821614ec3eb8ae90ada0ccc564864b25de2434363d1f7170e2a8a29dc53b0d8e1f043cc86db121a47dc9ea8aa08f331f044d546c78fae042c363856d15b22a140b4836f10fe2aca363c10b0d8e25cc4ba96ba8d8f15b40858333141a1b6c28f89170c261ed44648b0d162a49342179229160514ee3cc879b0d8e2b240858c5515d22b9437a873f0ada0ccc29d8a7506fa529c4fe8add16f24e7a3cdc79902163154363879b114614743a0856d0666184c4d587b50db6243448b91f711924c7c3e2924d169a2d3c33084091695228e4d58ad48f372c7c56c87410f36192c50688a30a3a1b6c48988bd2c264e345c2479b829a34b2363c10b0f3231543638af28f33042c62a879b142e15b4199853b14961cfc57286f50a3a192c977890d122e47dc46487990b0a1a2433a805f27da19a45164a4b8ada30046198a530dee04ec4c4927100be30bc35c918a8a772ba45728ac90e7e147c2b683330df2192c977890d122e244c8fb88c9117a1e6429d8584942f2b6c3cdca17021631543cd8a4b0e820ccc56a86f50a3a184c36d87b5121a47dc9ea879917662ec45b0c6611749292e2b68a4b183a4ba4325874518211e6e50b810b18aa0d44124879b1357478c4d5891e8f372d8428e879a96c315b45d18a6b0c964ba49d98c50942f042c62a8b7b0a3e285c56c86db12262a2c56a88bd0dea28ce1899296942f147c3cdc6db121a244c8fb88bd23c62c7cb098a9c8dbb14e429b89b88c2b1b7430a4769827e4cbc15091de8ec30e5c1a847538956280a2ffc18d13f9042e08583510ec2351415686251aee4e349cf88530ed10f2e09c940a853b3df481782251d21042e085879b17b9042e1a8810b0fd238f402f8b7b0bfe0e1460483cb263a352c8d485e70cc2157c3a9923916c219e414f82a1053a4aac68584f71c7e36ec248849928f621242df8b77179a28cc1b98a16979b1f5c5a04b779bd234322ffc35102161fa471e805f0ad22dec3cd85ff16ee282a2ffcda3031234343eb8a7314de0bec2ff4b778fae2dda3cdc35102160e1c3cd86fd0fd250b43a98563285e1ce42f38bcc9e1f1f5c3da4d4b9936352cb874d97897e14a497a4d4b9c7e0b4a68dc1b903fe40025a0cc5b293a2d02662c4a50cd6437a610c07115d530263f483850e121ccc39c82a12add2dc60b48b7097cf1b7c294891c97c31b3c9ad4bdd93fa062453a4bcdaa8e19e25dac1ff17ed2dee124835096ef27cc0b489fb13ee0dbc43f48af83121614440c4ad14f121a617c86f706b621a23d8ca2b135a14343d847b58ada1b6c2528d968ec31d8458e876111022b5c3ee8ae7075a0ecc3da942515611d86085876115ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28d450d45178f7a145a4a9c7e9189d251e1438f44925f0904a7d4927829257e2489c52d26c5242e1208d6884fb1b8413e48e5a4aa34c2453c241167d21ee1208db6869b09041a648778482496215cc24105710ad612082b48577090415d42b384820aca158c24105610d4e1208352869709041a5434f84820d3a43ac46726e521ce3a6892e81ef090407b486b848228da42fc2411e25216e1208806861b090418647d1933e04922f4c7eb0bd1189631290108f9f007467547c3848232e23dac24122ed1ec612091508f3334c45f1477f827e4f5a3b0cb5910ed1cb6262925c8e372feca9444c18482130236ec6ff2875042e08591e48d7b178c13646b18b521ac2307c3831a8514ee0ef890a880f1f1c59c43d7866a4822167c2fd059d0e7e1bd926287231f5c3e843498a3a498a032c7bb00c90b162bc80b511960b12197c42f0962510c412816f02da2d5c01342c5a616082c63080b308e6164c0068cc907bd0b0e28696970f650a7e289851f140d09f61eb8d26848704fca724241880e09f40c582410216090c6478a810fc229d4537835b24aa07fc1a4829f012a14bc93893a70a1a5a5c539830105f228ac827429f950229fc2b48a792a7649343a28cc5118e19043268a7d11da29ec25892cf0af210bc97f866101c2124a121c10b14ea29bc1ad834906660e4454287cf04862a04a008927111a56b41d58a6d05f2024c1978a72848729d4537835b03fe0ccc1cf8a7323c6247c491892724ca2174446832707560b043348242848309f4203810b24aa09045518ae312a6254497496bb15ba2b9416284ad25865c7c574424182160d2492a829f191e4ba4961853b2a9a04ec4d6833303fe090428e87e105862b4c57e860305f21c6a161c2c3058b15a43f0851d0c0649343a28cc5118a231c32688bd11da51b49678acf16c22b42161c5690fc21474974814d06662b3417c8b2907562a44443888911164e340499183117a2324706810928da51c44d484ce848304ec085925506662c5c3cc8ad50fc612ec2898569249a230446288cd10b621e4446832707560b0416182c50482090c2789261018619841f19333162114ee42f8aad155e2a9c55085690c0612b417c8e66853f042cab0813b135a49541a492e923f651a429d82970fe2183c35e81ff20f2092c1c6938d27425734a2e829f2aa51af65568ab3154e15a43a386f5294d183e58f8aaf09d707fc275453b821604ec29d427d82160d2413e8adb080e0ccc3078c8f14ee2bcc3ee805c8c1f2a94ab88af72a3e29dc3e585738e8e4f540b486bc84fb101c974827d0c1e042c1a492550ae62bc45798aeb097615a430187dd0e8a33143268aef15da035c2178603095a49343a288c5118e193447692cf0cc2124c24b84b109ee0f8c60186f7276915ce0858349154909f620392c30c1e101c36e810b06924ba413e857306ea2bac8518af28ae751a4085834913a215ca13ed2e928ba042c1a489bd1852309460f827d095a180c197835711c91b760858349131e251c2b9c5730495183e203813b0216323c29dc34923c20e349728184880f042c1a4833313b2101c0c689fd13ee0d6c29d8a090a3a1f8430789fb05f20eac4428889111621e445e88c90dba51b42c289d9095654fc252887314d1183e4fe89f72b0a051c4d68147021627f41ad834909d62834b368389193649fc0c28bcb03d20384424453b8a76042c36c89fd2b0a0d2419987e30e5a1f9437e860f04965b0471187331402281c2fd81f5095a15a4994908701da0ab2396c9fb13fa27dc1ad8a0d071a1be486491ef02ce5b1a29dc10b13fa56144fb8147291628343e784eb8e8e0d6c33493d5123e248c932885d137209140b393be880f042c1a4840713b213ac396853b15e62b2c17f8af70c1e5534ab88aa50fba4174085834915e62b2c17f927f0ec11da621784b12b8a510c26d4761a09e415c3d5864d20b229a4335868515de12c4829460f8e96160405a87b1135a082c059877f1a09101e08583490e5a276429d8af72716198437e87e50f621d2cab8895712b61b6412596c10c2a388c3998aeb15e2183c0fc8bf7053e24bc9af930d15de101c576472d82160d244ec84eb0f2a0e3466083332a3e2b6c552957115961e543e58669219241dc0b395450cf513ae085834913b2051c4d691fb09d614ec57b895b12ae55c49ba838919361c240b6872d1796514c5fb453b82160d244ff44eb89d6042c1a489d9028e2b6c19987950e8e547c5529571052e2bcc37a8d3702ce05fc06180d704aa2bba275c10b06922764275948b15ed13ae085834913b2051c3808adb06661e543e5951f154a55c433493d5123e248c932885d25950ebe09d8b8e873f04fc380872d0ed109f609f827c865f04fc9c0872d02b50ab675282251f350956336928d1f4503ee12a80fa854347dc98f8a3e8453192c34b410b82160a841148a8303162bd2085c10b04522c841148ae702160a846238229055a0cbc57a8b1d2802249446493ed25d22c641c0c4eb16010cbe298896f12e24a42156c2291e220a86114810b1642042c1568c55054208a45738333114e2a0c37a8169075d0ab6114810b16420e7c156822915ce1f2c1c042a1873e08a408582a113de27c443083ad25bd0a8608582a118aa1fb41cf8229065e30c45e089c3138204ec430927125be30b41ab90a2865f) (q (ReplayFast.packedGroup 6 0x15b439b85fb10b20d1c43f93291223552c581487f8ada4bbc486891723ee23248af924d2a962a9a42ccac7153e457c334892311da08a22c5c06b0a5215b42c586b310b229c454289f314de570428f8669122e245446488ed22ee22bc1148d69094a17ec1e4891114f9216632591b9068e097c6a3458b80d614a4380856d0e6e17ec2c58a71150a29bc32583470cd24bbcada82288b1701ac32591b9068e34b412fc56d25de24348fb915f1a7d0366563864b269101ae2948701097e1b7c5f38bc110b216041c18147267659ec174850f04be01ac53381eb0b160aec09180d890b31b7c5e094a32d8a1c042b688591a5a06245ee8c5f13ee05a443f48598ada27cc49f8a750a3e1b6c7878917025e232442c88ae8d832a6c5418b1d15ae2ac43608b0098bf317c6668a74a3af2a745428ad9163e2acc3608b0288fb11f45724f5187823d421bdc37b06da2b228ead1d5156a0c2456a51d585de0bf456151d3a49a51c457c4f458a3a1bd43ca8a030ea654342b591f89a87350c0c48f44949b293457f8aaf15321c6625687190cd2248c47688e0949b1474a4b91cf0e8e560452692c4a39f2a8c56e8a8d239b12b48f551c7a806328499350a198be0c1cb374da38e0204fc850970b187d0dbe6d18ad906de2a128c2c51b0c2545de28f94b2a2a312ac549513989562b7a793c4ad152135766ae8ab49b03003c0128101103132862568acc8ae322bc0c488c108175934537412f940a062453e406f80de017cb2185131942360462d88c5113a04bc54d8b012b9e102a097c05f18b623048fb85130ae21cfc09786f922be2a826c0c49918923024636926c994335146c0457180be15c4542873f1941360658193b3153932865398d5d14f129765918a05141a2974b3248f98966360242cc85911f130ee5648c3b15b92686b17924504d1251e4d08947051209cc79345ad8b2e167c2d685a51941445e3e58a9ca1eb1f2c56350df8f962a125b6ccbb16da0dcc07c50c98ab61554a0592cc8e334f5457245258a4a29b4537871914e9404e922897e946714945194f85a3ce457a714d38319a1382e8098e0b03c23e125a9ce2921e92d0e5a1830905de2d4a5a1cb4305fa2d12860cac905fe2b9285cc27f242e13ba377c6ef0e710226044955ca16354f490250a98576040415950a3ac2238825bcc2fb16f140de3eb8ae69cab39540ed81e1206e219c7c24e559c1639540ea88671bf92cee2968b3aa11f1bfc296939497570de41778baaa0f707546fe4ccd86ee333283ccfeb21ee078472a50538fae1f2c590501186ea47aa804cc2724851076298841c9ebf53cca788d639ac6056a7a2ca6f14e60e7c5424f3389ee570a789c6f50d72579499b4f118ab64b342f88900867b093c19e90b29c8712ac733447d95aa282423e8b1e8ceb52c4061851d0dea181439190b111fa120433a4e3f8dee38f63ee8a349bd3019489446c18d824e3a6dbc0652165368e1bb837114e5365e1b6837515410dee1b68aa106ea2b621b6cd9706da0dec5744d9795460dc4559408f811e2ada6c4c7cb141935a60c48d65895629ea63ac49109260fbc63a4d4b940254345d847bd8dea1ef49fc4d45961a1924590426b8b2a09aa6a1c9fb13ee28241a4c37b069134fe0c489f690df29ccb78837b10de4cd21bfc37f06fa2a82698c6c12c252fae3ee87cb163d2e063ee87d716392dfe5bf8b810c0e2faa533c70114cd341615d8d05056904c60988b9889c30a8c91384e09a0b0a8cb6b4ceb88d646cc2364a53870a294a65cc4ad2b6532b62bf813f186e1c24a5292f4828714a40a14b6d8f961f745b64ca9ac2a1ccc9f3923498a304fc3808531265e0ba48fe91d10e362472619c6691761047608e815b185f010c02082ba985b199c8fc45e98a6217a2614c7dd147d309e12093da8bd317a48384c2587d2495ca4746dd8a624bf4a528b592cee1c048fe801d001e009408088190dba07324e0c11d138130768c592510e8930463f28ba38e962e8a604c59f0b4a19dc6d542c7a0360b1c8684c0391b60ca415946ad8d5a210a600c34f0fe600124dec9bd24f92fee908927c97c731e45b74bcb827647eca2e946902b6217c9364bc1833e06641594bb3804e46c42764bb1a49a12b4303927a974704ec41c86fd0a624ba439c91d323392e3e0c291d722711dfe06b97268ec304ec8fd85810efe32a43b04b8da93a267a5c2cc5b230a50225bdc13b13122cfc5bb4b7986da40225bbc13b030a218469f40178016005c3e84b73808620025b0d53500bd2d3e2c0951123aa50a2356c13b0b0205b4992817f04d2035c2ce86ad0e592d2e6ed8ebd03ce3ba259fc19f0b3206642d586e705651beea618e050db21becafe897e96771bfc9824b3987061fb41a983b494370e0c2238a1a965345d48d04a6b8a5a4922533cd9705d1297625284ad14b9298625584a514c1294e3f48ba094970d2c0324a418af225a427e8824946b12b43019042931719a41bd898b217128b61c18a1b84922cca50bc54f246d284636c874d0e9e25fc5e181ab25cd27c63a587e527161e3490d873293df1b9469382110575274675e87171de1270eb4190d8938306a415d49bd8cc2267a4d5c24917ad07ae0f58c26933f1f74967426d848209b24bfc24129192006120897e8477090411d416b8482200207dc16b01f5139e3e584e6931f) (ReplayFast.packedGroup 6 0x260425f852b13be0cc424583f1074a1d2c2bb857f24ee046401393712a3210dc2b280b308725ba4b7c9279066212fc29589df0c1e0fc44c0848b04da0e9493b8119004e54642bf874b0aee10dc2b280b308720d2c3c844398dc21b443ba84390b5d0e9619884bf0a56277c1f8874b091615dc4c0848d09123cc4a5b80ad09be0e9436887750b5e082c31f4067a4fa0e2403388de8c27469426f460f897e14ac4ef848b07ea15fc3848909274d09b64c0848b0e9649e42bb84bf0a56277c384857f11ee4bb430786370ce209b439693ea84db1d2c2bb870925da260425f852b091649e4381860f0afe184c136813f27de4c6a33ac06302b5184e2bb878f1b2a4f3a307c52b0e0616bc1a58d948c130374078448b8a565294122848b24ed15ce19d834115b5122e92a813f097e14ac08c848a8ae34c2c4da448b8b3a468c24545438a863dd411b8ef28a8708f41188ef489171c2ca54931a824749541d68122888f02f4219891888172a3c19a8a8c86eb376c74481e51dd10cc62bb813f2a690916035812f24f2091465e8bea860f0714aba42e1843a3bd212ac2551cba089c77e4255844608847314245825e49e40358beb204a437c0c48d88840b39cc74b81e31d3d04be03587bb2012414a035c24900d501c633481ff27aa0dd4946406b80e249e4035812f153a2ba41c19025163e18145598a1b198207fc506831320aa5a3c3db953720b101ae035812f00e2051c1c19025030a2b9455780c30e8e07fc1ba825512e901ae0978147070606140618a1b00d627dc1028a8680d75a3c0358245040a28144fe84a520210916546943d152a1d1c0ff8254840b5a3c37a8a33062623f433a848115c104be102807124f20b845ee8d2d29aa317c0978a3f0fd6524c02f829f0ad20914960852d0ae2352a122d4d52de6553c8de412f9a5a1d1c28e8605270a4b14491831310ba23b44f989f72b0a54347a28245133e030c0638a0122fa04ba170c07124f232f4aa582e1153a2a645488b25150e525c66542e180e2552c3109279060e0b845748c5f239d0c1e58f8aff0e322aba170d54b00e249e41708a8514f229bc62f91cc85c301c4aa5949724f20b845598b0303fe57d42568b15060e2c342b5864d0e890c1e2be84b1054e4202170c1692a96525c28e8c5f2b025a2498f86b3123e248c492926511da23243a3851d2a9601c4a3882e115762a9c57c925503fe47ac33485790662129434b824d15f6190415a8c0316a90b8637a899f095a529c3348c5b0ace2a7c945805e854f18ec162420580e208140fe833324f22f7469694d52142317c4fb89f32b0a15ca102c3ad00e249e41208cbd2a9607f4091805f040a2c7c54e86091605081662f8a4c824704fc93b852b02324bf4a604071849201c44d5806b024653ba038c12300e201aca778b2100be5a3ca588b130186139a091c06b15ce048c2238a83040a0e146518b1d2a961884a4b872515620dcc0ff9072840b01ac590807100be15a40358a9b2a962c046198ab0824701c402f806b15362b9c1a98ac506761b745628b1d0dd60c2435f90d680e301ac03892d3024608145eb806b00e24b4ca77420580d60d4ca7783832bb5048e035807125a614a436f8d050246183ca77407195362b9c1a98ac503460cec1538a0b060e3ebc1088d73189a06b40d7947f219a413471080490b6208140388eb11f52533a153cae7158a0cec54d81a312e225bc1a9852b24d6240c5418faf1f9a0c2458e8a5316420ddc1d88bb884bf04a4277406b80d61f04153825f0482184c032425f80d61d5412f42a780d61eec3aa92430482019419f903684bf0d4c150806480d7097c4d5825f0706051c0c0855d0eaa0d4ca5880c319825a3c2c0806b00be286c15382491672038407287012cf60ba42a195e7167626d452e82a305bf2fdc9a0821d1e9d0a9e516825f84be0b84153806b00be09245ee8a3f29aa1d0419f86db0c0a364c48682df02a221e44f98b7113ed0b8652987e9184d0a9e12f838500d6017c3aa856d2a96328c7288c3706a61c94124858b0c42525c35c840b054e449c845833f043a0b82153c48b054e36ec0ad440b82963d7caef425f8fda192c5ee8d2d067e1b6c12f840b12191fb63aa83532a9601ac02f8513115e576c3f68357049218842c594971e26184c89448afaa9604fc41c92071b460ec46284859abce171c6cc4613867e2ba22a1c8050309149639f864b0a850a861a3833f156d01ae124806a82931af433c406b829201ac5eb875516710526124885900d615b451f94d517ba192c28e860527661b6c19f8613121a245c48a88c911da52cc45786970a4e0a841c287090292299a150cbdd147e34b4a8682a10a491c96515863b2bbd138615284e085c34ca456e41498e4a0f2425a928505c20b9420f81491a21299e6b48a02915f22bc5004911a62a344a43fcabb133e2b0a42cc52b00d612fc3aa954b294a4b4c9d394ed0c4232b43f6835301d6162ca4b8feb22520884774458b8ada2a6457f864b2765050e54e8a992cfa2a4206ccff322c60894778406b81b20e0c0a3967b00d6520c1c1902923fe050a06cc06b14a601ac2b6858b01b229c4542864b068e4bbc48b88c9249a552c53c40d98b1601ac2b6864b10b21acc06c83472b8221fc48b88c9249a244206ccac7153e3e1406c48598b16192c03585290e02))) (q (ReplayFast.packedGroup 6 0x14dc06d8add06f65c9206dc33b2829009600980db00be4fb401240db810a1bd4387810f048a15a401d80db048e0ee456e8a3505fa13321dcc0130dea1d1c1b894a70872257425584a515f22bec4b484f725210cae27b93a0848f2ad455b8abb0e8e0dc46ae40db8a3a15a435f967d18762b3417993f0810b1c3c087813b048a036c042943115b22c0c4308ac705e628d42b3856916c102164308013027621942a7953500be0e1c0c2964f06a6003c008800d0e1e043c1228267011e1bac8e3810904f60214a76410f9702593c5f540db848a036c087943115b22ba45818ac705e60cec1279253146a2acc47e85390a6e07fc405410f8e1e04ecb27838710ca0d4c6fb8185287e153c0478267021e14aca378013075e564c85c410f802604b43758f7304f602140d640db80261c3c9f680db2c9e0e1c59f92de81b7004c9f6805f0ad2090409d824528622b644b98b030c0628d48c582fd15661acc35c8a9d198a2c843a28b15271a190408b92c90d5100ee122879515922b343a38d97294d006e00d803b1236495415e805f0f8e502445491f723c6495402f856914ea04ecb518c3a8077006c92a805f0ad21f1c37b803b02125024ac488a905fa47dc8f18a8c8077006c92a82bd00be15a43e3815b0076036c15e8b7281b720040d885950dc6122201dd25500be09c40a683970dee03cc09c815f0a5e063ca4b883b2772129c415803b021d006e00d80db0f8e147402f8569156e478c48f8921230622f426892d902124e3454440db802629c4012c9492749006e00d87c70a3a4ec447e91f723c600943ca832b271a4b1c8e740258f8e14749d888fd23ee478c53a401b803614743e393b111fe460c084940900bd006e3e3851d276223f48fb91e30232047c53a80130f8e14749d888fd23ee478c17987950dee0af409d895115460dec3cf93850cc219b429b8ae127fe036c24c93708027004c0128577003624d435e401b803625e412383bb127e25a44b0856b0ce9006e00d897900b900962cb85ad077a1b742d28655004a25c44b086490fe60ee21dec0130b5a23e412343b9803625e42d6859f0b2e186ca4f9158804b25c4097801b0a3a25e400983b90b4a0eec2cb894f077a009432e896128e2231445e95f72c26252c4a182410c1e16a449684bd0bf6527c0f993b68b5301f40094025802616942cb8024877b004c2d6824707764ad44db896911a624b2012c5750c25006e2d6896c80270ef44ad86970a3a18dc2d6863f077a272c009866100362584010d6250721006e00986610d2e147431b85ad0c7e0ef44e589e328e212ac46388ed22761a744cf89850bf6276c6a0893880271a5c2d6863f077a272c85285a9048e004c01280210036035c02e897c8b5342946d585ad077a18fc3f985970c6e169432a8697139616a437382470b3e035c259861b00ba391435c897a8d2f18dc2d6863f077a272c4f389ed13c2144ca3888c323d23ee44df4637877a256c34b8246877b1c0c32585a50b2e18fc32b897900261c2c1de8249076618da1dec247077a0eeca3d470b848e0ef41dd947b0b5216b42cb863f0dce16940108eed22c6268c120912f0436083c848470392e218fe31f8979127e32542d6805d12d918fea34897900260094010801b297a15a431f86758b5a25b428e8247077a0eec4b480d72452125c8e9895f0cc22e3231fc9d30ce918de0d8860e8b5b1af42d68703256a16942cb8659002609240d886370c7e4a52381c5ad048e16942cf84b11b5619dc36e857912691b7612384b10b4a2f541dc85970cae038423745ad92b6091c2d68697877625a4a8945ad8d2e1d542d489610b5a54b42558c5b118e23b435e86fd0fca4bb433095268d7b30240748d2a8d2f25dc12383b90b4a165c32a86970fde311c4b089710c924c0c8a384b301de257c9598e588d2f265c4dd8675aa26256a31fc3ad0c1d18de2d2859706a6197430746138cae4d1a307c5a50042083c4da448da1963ec410a904e874f0e9c032448984de0ad2243c3350d7e1c82241c74b0fca5c8a21cc51d1a7905963a386f9026e05a445a816485d304fc61b8cdf05d10a567d8829521c10e960ea901a86bb0ee43f59499286d0cc612086d913e10cae50d837a859f221444588791192161429c8537065509b6ad6929d059d090e2b6954081631bdc45d4067acc2019c7f8821d1f35019e10a82232121018e03187090485018e2458577097e14ac4ef8709027e019caaa835d071202c403196450cea13720b0c40b1511018e25f852b13be019c2bb8981091609b405880b306ba1eac056951908725ba42068709027e555403180f0816309b41ae87ab0e1204fc03395550a562604245874b066215dc25f89df0afe332405a81612362546405884392dd2018c9d34373894a283a0b0c48b0aee04fc295811909ba018c0b0435d8e12019c09f95550e96577c24592550aee15fc33c86bd1ca1019e13687e50a562604245874b24f20cc492a8577097e277c2bf813f1166183c1f88067074a1eac24184870aca39441ae81050c250d762bf84bf0e9615dc2b287e524aa0464b229519016646948d196e90b2a493c92a857708e21df447283730912331c2568add14f20d7482f4489964e10dc2568603073644d221bcadd066a2aea1b9ccc706e6417c2b98ab886e712b460f8bc506e62d6a1d2c26d0c1e) (q (ReplayFast.packedGroup 6 0x19fc1208a2904150c7639991c52d6a4902171c1ff197509a61208269049251fa134c2e30482114c12282690cb607f43c18787076628f418e801b0cfe28a4b83964517d64714b0a865909fe14141fc431d83fa09045d742e38cb61e1c3c1877307660cf48ae832d02e60c741208453048a09a417183b303fa28f412284ab0f960ecc0fe8a3d2e0e2ba40fe83b3075a5c1c56c836f17d6093c20e90b4867b0cb40b9865b0f0e1e0c18e824108a6091413481fd076628f4b078c28865b196c3c38783063a0904229824504d20b8c0fe8773076612ac19e85d10cb218c451e87dd0692006c1964349a1be4dac540433d8cb61e1c3c1831d0482114c122826905c615ac0fe83b32dd246b4a5f8527067a043c51e433d94e627cc540953b05e21bdc3ee9042865b09042c0810f199214a49de431da912582a171c65b08a6090456f824504d207f41228acf049e0ecc1d69707161a1f2c1b890ba859f13e4284842508ba109a00cc1c70032255a116c56d0a3a0b8a00cc951045a25bca87822d063a071c2d380230022007c0cd819f00320ce44a482cf05d60d3ca57833d07ae093c3d590af200a19944a242cf838e0c744a4822d033e1fbc167834f06790b3e0c689292a1e252419680230022007c00c8973295e42c4167432d86b20d7c4b982eb129908b6116950e859f2d644b5422d92a2252411682cf063a071c73e8973066a25ac5ac894d282a059cb89422d859e25cc1af822c859f25441a48577065a0c744a4950f066a0c1428e82eb129a0d64127818d125204ec29583ab11120b3c65c84a512ba1dfc4b1434992a20cb44a483352a1e0bac1bc834912cd0de60118011003e00641ac94ae86931afc17583050a3a0c740c683ab0e4256e444389330c06460c09d89b324d230d2196c96b0fca4dac4a4831d0332008c008819f025a1aea193c1ff066e41b218ec1c712920d0452542eb8e12066c0cf8389028e0baa116c7c9066a459a0e3c1c70766071c11681fd033a06640cf8245063a28f43c183ad0ebe0c9c7d6904b0432431a193c19d0332066c3b38fa513610c76122894d038e08b4b83831d0f96271218ec1fd075a5c1c0ce80230022007c0cf8019049e508c18e837113350c761d6819d0332067c7d090410b06085c85a80ed1d5508b61a981c792920cb40ce819f06920de42d381990b32071c18e83271f3e086432b90b6838f004c0cf85ab0b4e06640118011003e066c2cc822d1772071c4d882bf24650d26196894907620d241bcc34712dd0cb64a4832d12a20cec1d883498332067c0328fcd216609d4a55432d865a2542116c19d033e066c853903f200a08b44c6432d929206740cc819f06760c741938f9f043242dc03286c50eea09fa193c31d12920cec0cc832517710c764a4833b033a06640cf903f1f1609d482642fd802618b42f792cd0b5e1a9c3c642d58b2251aa14ec54d289101fe16a8a70802f006403f801702b505ae0b58245063a14ac124829d25fa072214ec1fd048a252400d8ab5153e2adc54482fd14a207fc14e431d82d609245448ab7153e07fc12289e5156a006c5388379129207f414e81c91902358a14ecff91fee0ec41ca94ed148e40047ba91d504462d9c439938b1aee50ac7fe416b848a02d41248d730c7a05ac04a80eb01de03941058a2b1196111c2498c49053a0bf64f28a9e82d7082c0fe88cb0c7609246b980b5015202cc5978cc91452056a0afd36d2251036e704900f03c23e0a047c065221902161108f92802f004c00a801680e33ef4a55821520b900ee1208245133100964bf816b2d0e06c200dc03b021e091400d8ae515920094009852f12a204ecb5183af151a0e1c16b834915d1006e00d803b021e04ec1228071011e036c5638ac3010a478c28e96a32902248206dc013048a00ec00d8071011e043c09d80db163e25cc01282f30a5e5a8c0af83af29da485c1ab82fc811f04ecb27838706a60614a1f808f04ce02bc19d824f2846425c1798aae85fb2b1c54e966f2c3901c601d824500e22b5200dc2450036253417e401b80760bf49f6817312d62cfc5e0964f0d66006c4b942fd80262184138803b027649c4a398025010a2c7a038d2e9004900ee00982450a62393c4d78bf1021200ec1ee86fb00be414c28996bb12e62f044b786b30a4900ee122803b25d201c206dd1e3123e49941b8833b049e036c193816703fe2caa01dc0131c9e485c5f8813b15b22ba44b98ac7049e2e7481589ad007501c67278245242e02143e5807118820bf45648acd19422b5c28d864b06390bf63e586f905fa25744a8896f0a3612b41b8824285fb004c1a98b490f9604ec81591b5135a247c8f48b352c3e2b9a038c0130f96393c4d780410276091402f812d065a144c2b480ff287e40ac0bf83570cd2030c0388add159212b4a064085802600941228085129a2b5455a8ca1205614c44d783dd0cd21bec02f8bcd15ad02160098025010a2b9455b89512d7502163e5802523c6247c49291e911921b6c0428aff158612b49f68c5b00bd0216009892f0f9609144d78085048e2524562856b0ad21fac55e94d100bd0216298824507ba1bec1c0805e80770eb4b114025810a1bd4387810f048a009417e8ac900760cec29c8d3715410bf637a851d048a0bcc17e8a3515ba0dc48f1833b049e2a9c48f81ff2c750bf617987950a72) (ReplayFast.packedGroup 6 0x8d41bc83710a62025405287330e724bcc194865d0f060d4a1bcc1d309121c6c83c837903c607947154379a55a3ef21b8c013046a074c12094ed00320ecc1d680950116039431092df06a607f40d18fd71fd642f478042358026090400c83b3014a0eb41b88235095203ac07780950116039432e879306f218dc00e88fb27324a641a946378026090400c887b29210de6009850d02720de42ba9490895308d412083ad07664e0425487b317d512a60a58bea86f31e4c23787b3273218da11ac01304820064052853125fa08d407584db0272058a11ac0a510f608d211fd3990e6508d61b883b3014a08d42af879326ce5bf40778a1902b60ca4b0a42358026074c05283b306e21954ae284a90a624bf41d6824100322e74a768b8b17b20de433d81a30cda11c405a84331092083406e823f046a3bd2336d2fd03a60904a7680ef01d24e9c0e4930b0a86083232ac5310b3610c4b7e866d08e112a6298824100320ecc05281d30af212a43b886550b3610c433296fd123219b650c919c8ccb004c07580bf27d1195600980a50766090400c84a90dae1b5429892fd197a58d40fe81a30af20eb43508b9d03a653b48d5930b246a345c8478df30caa2d5432e815b02c628a409c80dd09b616fc424820d05de4adc2a18bb68cbb03ac8ab46559d060ca4aea44a9802615e429887890e661cd43a78a19246a172c14e43718026090400c83b3014a0d4c3c186510ca612a41d6837106a518fe9b394f48c6f4a6462a461b83a6525c3038afe8c27004c50e460f8f5644fa161c1250252013c8d641038b3e143427d82710c1e1dcc3c3877d0e6a184c14b81030cfe03f416188288c27167c3be8271147a485c65f460f86a6167a2f7c50b09f64bda2d6d1d51f390d1e1a3834115e916ae11182271ced16a633e89b485170a2c88f8fc285170a1c1458fe28b4b0fdc30f459f84e242e214acbb9052a0a2c1438fd48b2f06344fa452596ea29b2283c5310e6d14160f08e1689af42547a084cb20fd134625f95e70b46173ca3284d526ae14148ce428f9c06585409442838506416c13a904885070a3c141903c899b17cc0cb43fb81da03ac211821101da03ac6788cf307f63ed40768fb301d6108c27b8fff0d1e3eda1fdc3fb084d129e0f48d6c8913382c24481db20f5122671581d71f7910761d883ad083911f67cb82211d45107620e843988720854a9944399f9a086c74443d787ae3f3474482271fe10f5e49e822307ad10761d883ad1d4a3e6c11095dc87af088477643bb9fbe088476f435f8c960d7a134c64b1a1902961eb83b304820294b3f8733125e4c5413483532e0e10741dd8d27138e017a20ec92f029a09145f5847c84d309040528269049253b2134c41d04d10f5e1eb80a4883b193450143dd82a205546e24269814a09a41ebc24905550ef6200853a84d30ef449780a504d20f5c3dd8241052221acb3f865f02b64d04399924325010f5e05283bb849230e2148c3bb0522427c14290f885230eec148827721890ef649780a504d20ecc87d83bd22c6504c3ff8f6f04ee431a1dec29104f23dbc59690c687773db47a482791ea90e061208ba0814b0294497437984822fe206cc64d0c96304a052c0d9014a09a412083531a9236d41d991a1234a099c35792430f1215dc73483ad049232fca60929b17d503660528241261e0362196c1ef088903660528269065a036413483b3205a0eb44248241048a099ca31943f16d903662df83ad10920ecc120828f051a0e04009801923a2485c8d180d90b2a167435793cb18aa2db48ff8788865b09a42df83ad07660294120832d051e0a341dd91d106f10eee120838187020ee6122962e87033cfc10b8e6c865b16fc1d983ad048240b41c0832d06a604240a886a11b1247f45b343818b7e1acc148837906930d2479243798e66485c8d18d0b24821654535437787023e62196c32d069247441c043499e5e087c732432d9e4a47447cc40a584d20cb40528a310b7e09d413b827906920d4c13485bf075a212415f824106ee0c941bc86d707033fbc10f8e8686f30eb4350826904820de47978129197a0dea1bcc21f1cca04a465e864d17f90dde00986a1109200647ca8e731e4a3e6439d86d71f1e04a42258cbd173a2ff45a6837718290d26134832d014a0ecc51885bf04ea40b413c83ad10920afc1208281064a3e641a486eb06e31a845f5434986a609a47ca83b3205a1b8434686831f260834124884c850309145ff412382460a041468fa7043240f2091ccd904323ce413a8f36814b02941d6826906920d4c35080ed01d63cb4055c15b1b121a449a040a580260eb419683490f76090400c922f1cd221c402383531b6a4e9429580a52a3202ac2bb824901d6048cb1a81632702142c0bb947b0ee219ecb0a8b6d178e32ec63881a30a850d26009824100320eb41d9875f147a1aec91780f71cd221c4023811906a636d426b87710492029c0bb94c1190d0cb619683490ee20d4a1a4c0b5075a0d24630837103460cb4120820b198202cc1a987851992159451494fd049253521b8c5070a0a0b941348c872a390d261d6832d016a09a412083530f0a1dc4630824904160aa400680b306e20d242b24371ac6e33c466a827719dd0dbe67d8cfd0ac90d7e3268b648693321c674432d84d20d4c1d9832d0aee0cf631d8788865b)))) (q (q (ReplayFast.packedGroup 6 0x1884ac595291d5e14bc04380b70bd60f2a209ccd10c36400c98c835e87f701ac150806f046a1eec1da838502b62f2404581d307f6504451d950919a2072c20943fb80d601bc11a87bb076a0e1404581d307f634cc38390ff0827186c71243fb97d601aa1c2c38517d50a86045806b0f7601bc11a82a102d62fac3b181d31a661c1c2d642a1970201aa045cd3b03a601ac3dd82350362174c2eb878b170101ae037823503a6022c4308bc902b6045c03586212b161c6c2979271010e142c1e58c73016f02dc150957f1be2075470042a1854207840ed8e71044e086c7c088cb1ee90a861508221044e086c6fd88cb1bd90a866e381d51b9102de85185ab054202dc6e643cb802603b426d94e2854316ac05b8e7703ae3a3205bc2210436105c7db406b85420ec4045806f046a074c03580b70796104c0ef81e52b8e3ec47bb819b16ee0fec73b85ab0436559420bc8cb1f110fee07083fb217a3bda209cdef1c42085411082231c1a37348d99564879702dc03582a10762022c037823503a60b440f381e303ba37c46f5819b16ee0f2c6fd88cb1bda086c6e380e101da37745e890bc879708d40378df1044e08746e38c611bd902de035806f03a6084405b406b81162184037823503a601ac71281b10b26174c172837f03b643c48688227043a3adc9f0905486ff394c7198227043a375c9f08e1685cb406c81a8227043a3a4c9f08ffa80d70a841d8806f0116056c9c0823503a6066c5bb82e52e2e0ba412281cb0c7a07242c8859b06be021c035865686eb085428242e9a1a20ba47e2435f86be3f9c10a908886bf088c10e8f9285cb0a8cb3c94ca8543022c430806f046a074c1bc81b10b22174c2e682a12252456487b821d1caa1fdc84642a183a6022c0378379042221840d885cd016f334430d408b816e022c037823503a653b41bc83b10542571c0d182e521a20ba60f08e3285cb074ca76837516fd02de045801300de08d4002815b27020ec40e988070032005c05b813d09b651f409c82e524e20724310861b058d02de11a806f002e056c0e988071cd214ac9d381c923aa428a045c2e901da02dc0378bd1016e186c04542e9816e022c037823506be0ba41d8861b06eb01bc0ad823503a6552c6688bd125d212d439d859f02d62df432d8bef0c0a55945a28bab05a10d7e0e98211298a4aa4669861a85d30dd421c83d70442232c7cd40b780de08d40e9967f0c4255f405b82a108720f5ca84921f096a05ac07881a316c63e6a150c1d30c42552cabe967f046a15c4b3f8235243e1dd42cf816a816f074c310852f13ae59fc037823501da056c938850b027210848cd873d054205ac562408b846a074c04580b705d2201c7f542e98342088c9b691b322b102de03781d329da02dc10a822305d20784ab291b320a90ba672991b31c2d02de0098019076201bc0ad804725be074ca76938101c23ed47e78efb02ea2d0c09f93a705ca14aca3e408b83a653b4801808b040901be11a80eb01de025407280b700de0dfc17495fd0762186c0e987eb0fd2579c6dd83a506be076473b83bb83ba39c20ecc1e303b23a321d2c3a503c63daa1d2cf7903ba3eba1afc21b04420d7c7be8ef31eea57b431995ef1ef50d7e0ee8fb31f623e2477b80b518ea08e45e742e9abfa0ec41af82e886ff01bc05b809503a618843f5885886bf57f40e9814d072e08141af82c704423f3c7bf8efb0472016c0ba809f0192063c214882086bf32046dd95e70af2122ca2582130116496a102cec51d020854465820485d3074c32d8a3b0fd6200c6dd82c701163a0475b81d51d250b1e86883a51f89022e10d822111963e4a037c08b012a03bc075823500de26d405a82c70cba11c42ba875b07bd0b1e11a80eb01de01bc11989b5016a039404a8c49047f28ac2494233877644ca037c013016e0ec43dd80e50116025407781d30332084468e8a372a4a4b7c32e85910bae3eec6dd82330a621fac3f490bf2d42247489f850926e2312411f835f1a8a0dfc037423fa29240bc0ee90ec8467004c0e98d1d0b2236ec2eb8211146e3eec075865d016e0ec4045819925be54940728095046a2e6c3dd81d324be08cc035c6a100d6317c8eb42338f76074c174823f0466186c1638aa0847f017cb2186c1067e162c35c8c3a816f025407780eb046a074c05b823f0796084468e865d0bae1e2c5cd8b810c42233c5ca908d1dd2086c89443cb87ae01942c183ba847f232c11a80eb01de0ed4afe8e95083902de07780e50116025407582350b7608fc8e280b70cb223d48d786310926121205bc013046a025404580ef047e471429880eb016e21646cc85790b4253449c9944b0ab2154c1e5926c816f08d404a808b01de08fc29883b501ca03ac0e987330e7235dc28692f3065202dca5f89890aea456c26840b7a57a14c439c850d016e15840bf8394816f004c39980950a621ce49798329238a213c23686570dde169c31996a1016d08fe2dd80e501de03ac1eb89b500ca02d44a98c750776312432e847106e215d411f43bb8776088c1138e7e86e303bc075865d08e215d420d42358026074c12080a507660064a76823506f203ac0778095011603941b88531095218dc32e84170836172c2ba84131b3211c4a4886ff0aa604e42874637876609041a981fd0f0632f45b38a3c89530ecc0e9824129da) (q (ReplayFast.packedGroup 6 0x29443d806f01565c1c1d68041076607f412087832b8a19ec0e380b504160aa423996fd001a0a6c61e93990d7648ec5f541c7838e212410687971a5902ae12080ab07720a04055810100de0904403970700820ecc0fe81a3997e53545f581a32476362463b805e81570a042628c6101da03ac03780a510f60904403970700820ecc0fe80ab025203f4b078283147a063c17180f88507090409480190f06135426c86d10dc24b7466186210aa610c411485f529aa28fc1848f9c815703b40758241100e5c1c1d980ab03f90a0605280bd017e03b40758241100e5c1c00c83b303fa185c14080ab8cfe1aec796878301550a0612080a5017a006405f861710f6201cb8383b303fa468413391a50b3a1d3465f8789063a2faa020c2410032010405283ad024b02fc20b4041875a3304b278241075a1b9c37581fd00821e0c092818f85063e1c7cc82791f11049612083ad0dce0eccb2786eb03fa01043c18a3d024601ac0ff806f192632ea035c783048200641d980a501f219443298637051d0106b278241075a1b9c37581fd146216fc13a827906ee09041d686e72c9e1bac51888490b7e0afc0e381fd02460104192806b0dae0a02020c241075a50fc8cd86e7146216fc13a817300320e5c7398f8f1f2a0d2426384d5111e0ebc44b8125085201046f68155031d0d26120806b80d604a2091c67f0f0628c42df812304ee0d22375c3b303fa090410882ab1a2a51fc91f8c4d298a53b469387331a420a4402f821f1a72043450689f514121f1c5a546e7a87e2ccc13346e380ca44ba36ed523034d1b6e1c1814729624804aed80e901c24e6c38095e72561004e00990c88dab004c78846c580264f8a0f8c01303e11b060098bb28d5b004c35646bd802632a2197c013065d1ae60098a10875f004c1d746af80261da223fc01308fd1aa6009923c8d4f004c40c469780262402348c01310a904f6009813c8d1b004ca2c467d8026210a33ac013274919b600993d889b7004c26d465580263cf231bc0132469095e00982568c4b004c818461780261f422f4c01328a516ee00996ca8b5f004caac45ad802656ea2d3c0132671166600996ba82ef004c0bb458b8026509a2c1c013286d15c600994728a0b004cb2844d180261ed2254c0130f61122e009935c81ab004c06a448580262f0a238c013139d10e600993608837004ca5b441780264b7a209c01323190e460098616870b004c9e3437d80264b321b1c01324d90c3e00991aa855b004c943427380264a4211ac01322e508a600985ae804f004c01341c7876627748168219055905ae21c906d1d4a08847cd416980de53ba0a1ce310d1238ca09cc15521a5037e50f8a5f0c0e289a045c91f1246460c4768e4880df0924035c0130116017c09c806b003609142898569128229b4545814302d617a454c87dd0dee05a43f38a9d06fa2a1c334806f23f214bc793406f8026022c00d806b14da0914545813902d21f9c54e837d1282050c0b585e915321bdc3ee813700be15a428984bb236a19a449091f909e2454425284ad07c615e454a8a9100de50d406f41698026022c0358245151604e44a0814302d617a454c86f70fba21840fe805f0ad2144c60e8a87152214bc04a939f010e3cccad78109004e495c0378a9518b6331446185fb23064de4668414380d60914545801b14da04e40a18333151a05a4b839117282a2a720a1c14304e253b4122806b151a42e46f1833b2c5e36da0a1c08b00d60914545805f0ad204e43dd87eb0fce2a64a0186bf02124e7c0a1408b8026022c9d2813924aa05ac0358a6d048a2a2c0e3936b151a2a1c1878a98838f022c0358139048a2a2c92a816b0aee14ac88b8a9d18822a6428e82f3150e2e1c490892519722324548898725d62a4a09cc13900d62a6c3df8a9d0fda006c5458a6d06fa1efc54d8a9d15162a1c5c386690ada1cfc37c8923294e23b45488391045202548858a9282c71d14548413980d60d4c09c87632abe0ed209cc3b10fd209140358b9115322dec5b5408b833e06640e38121056101be24c84a5172501ae0e9823500de01ac298930925fa058c9c0815b039204e41539627070a0d8c04581a304e6530c0b542738026589c110821507f6136c0ec8205243e18cc6e581e11d2d022e009836300de01ac29892fd02b64c240e981c902c604e49c082a7046a589c1c2827307f6136c045821b06f218cc9a6921f0a0d0fee2cc95e086f337b47ba81db1f1109ce009836300de01ac29892fd02b64c240e981c902c604e49c082a7046a589c1c287eb0d96530c6fa801902d6232c26d8e75011609cc10d8f8886c701bc035853125fa056c98481d30392058c09c9381054e08d4b1383850a16196c3128a3b08a61fac838816b1bea0d8c94d919d06f223d439d883f13d612cc3e59536870b07541c2804705420f2e1138fb71f02076c6fd41d584460f2c71381d51c0d0f2e0f081d720190e1600983cb07f6076c7db85ab043a0e147c443fb80263e04113821d01160e147ba43cb802637ec113821d011637b41c2c19d2a610a9e85f8bba8543022c1118dd903c23ae2045cdc71ce2076c73b406b80d62e04150806f10c20c34045806b0f7608d400283fb0f160e141e590ff0c360a9c1af43cb82b61cec209438580d60a8403782350f760ed41c2815b022e2f24430808b03a6) (ReplayFast.packedGroup 6 0x9040d185790102004c0cc86d90b321b2c3c6878b13fe08d43a785d304ae08445478c631a06244c610818e867b02046d241f18abe15e43b786e508e65bf446d41a38af2004c0d18d9a8103041c04041a384823452083c24917350206083867b002602040d1857920a6550c84980e11dde086c1a980048347020412480e101d20844055812f88de11b42e984310cad02060838199002652c40a084d5010213ec0a285a709b60134021874301e2092424c80ab299619ec02f90532a862d0479a903a810313540a081070cf601bc009817f030a153c2b08081096a04bc026804900a2010c23983ad0492001405595e72426414caa1818f03463bba097c17f0ac2153c12482110362174c66140818ac2153c19e812f0102084468185d308d504be2b0854f01e20924631821108d5004e00981078962035c2178969288631d40a084d5067a142c8bc40138026550c1d98013020e02ac0cc812f0762049433d837b1736442476a821b20ed041e1248013820e1fbc009805103e20124910804d001e15e43dd81990fe21364219877d08de11cc24c842b08be13842148485095d138662d91f0890b2304450847b0cce1e6a22fcaf115de2bacab194ad18b510ce3f78013020e01440f8804924421eec147843315e22bdc5778aeb18b60f9446088a123ee547c9c8443388661eec3f7801300a2012491081f1020e01341838199001e1fc426c8485031a117c50044d98a6219f2254cabb0c0e2a22242c05100924884b8d81a923e20a3c1f98c5b1186460c46088a10af21a6c320847326ce10ac3c886b328121214500810d1575121623d842888671eec3f7801300a2012491081f1020e0134183828f001e06643f785790fe248843dd869f0d3a1904ab193670f221cac33e83f38f36199c2144307851e23c446488e71142316c58d8b0f15fa199c926853508f50a3e25684a515f5041e3f7801300a2010c007800b033212d4b5985ef0692184c21187f10ba6183430c8235035e2f84b8840e3894a2c3a009c7ef002612d43f8852d01c61b640838211012e4a8a083c4b501c61b640cc828f167a45ba071d31522da06b2009c0130fe20664083828f283a0d2c2bc80e2851f15e412086d901c71e44964829d26ce038c05e85a702fd041e00987f103e206642e986510eea1db4a0381b1051e0fcc2b08433020e009c2f480d3060e12a2083c199280e174c0d886510c6e0a3c1f9859904c61214083828289530e3434843f38af216041f9856502de05b4013428f89e6130c14743f381a60204183838d082d0c1e25483f3124d041e2e981b1280e13ec8fd84f90332105c2b0817f01a6009c1318235020e4e5c183838c820f041c1c641f1a97e1fc2009c1990b02236c3f787f10dae5a5493784d9003a02f4067816f23ea07c416180130d51136646d87f12d2a1fbc2ec81990b02169c2a693150422004c27086b910e6229c11a865107e613622a6c19911b61fbc3f886d724de5a542ba84bf0bb216043368027036605b40808873051e166c218843889b318dc47144d5817a05bc8fa44af831a2802214c18d14090ee698a846a875f06344fb439f863e2b6c19f8af4872b045c9c6437f855e2efc99243778b0250e419ec199004e136c19e43498abe1534024833d80a211b2192c199055a1384992431f868a0cdc573431d80ca363a184cbe514f50b9606b8a6082cb13c41f1816480270f4c36f8529097e051c5f38013281612a2171c06521b10b36032906c857f3c843d58f1485534d941c4813b287e061406b8c532342394214dd68b004d0a3e24282838c6e1cda140c965122104c60988a2084fb1faca8b420d8c0a28fa0d1c21b20ba24ec84681e713e9063e71d8e1b0436376a0b1c2131b51048e8698717224502ae0918245299601040558b9b02c65bcc3c594130bae340c0c74163876202ae055964f024609140cc8041082e2e6c024837b24bd02ae09180410156340c2eb878b0fce091403783b101d62e6c6e1925e815707f40918245299602ac108804102c6531402682a3282638140d8878b0b22164c2d885cd0fce19dc0d141fd80de53520d1c3b100de28fc30282e506fe076c86890db21e2439c5a9909d21e619141db86a5063e0b342c6886282c72e6c0ad80ab237a0914a6581630d421f9c0c7416382b627bc02f81a329a9048e12294cb0422174ca3f8c630bee06c4681804d03fa01041da87750fd61a844f78641004a275c229820d0846058c091805e841b01041da87eb0d42017c25a81630247186c091837b1da2086c839416380820ed43f5805f153215a40b141fd8762063a0e3c21b1d19068e01d8d2d1852144c6a18a3e831f056c0c7839529aa0cc451f8bdd19fe056c0ff8bf713f61f7468d418f82b627bcb27938705ae20b40c78a8d176a27d20c7c18f01f22b24574839f15c9063e0ad81ff021e2fdc68d89fa82474a3c25740ab84e206bc0d694c50b2a003c13e805f234209c40d6800d035e164c78694c5100e51fc0208211041e0a44690821d043e1eba035c21128fe201c31f404181560ecc12080a510f60104108947f0c7d0106052887b00de02acb8383ad008209041d981fd041a0a040e3806b0346485c094871f0202518427d94c080d70ecc052887b050207f41208123147a063c094806b2c1e0b8a0e3c0a510f601bcae2867b038d0a06465833c841b))) (q (ReplayFast.packedGroup 6 0x1dfc46188c702fe050455d918311da153c2ae856106c60aa41978661157a125c95483f102121a3428a8ac089d31f8c09d8a9f25d213a22f8c5130ad2316c66288c30bf6460cad344e98cd62aec15484a991ce23c445088c9106e14d492642a98d3a21fc41c84a8818b1f8c54f82a9156a2e1c49288c9048e031455f44d98fca4e2c9578d170ce20c3a123c13b0efe17c455d40c58cce2adc55a87cd23c624944648747003212942748c5b157a2b049758247157614d406242a9828e0aa45638ab709b22a7a154c14b055216222f8d3c10032546c55e80d7096210bc0bf814128862d5c0134265a15209922f4c74b055116b6275828280431f5c010435d86ba52fa121c7c104851656138873c8aa701bcb89454d80de34d21d6c3050759145e04a95d686670ccc4a34483a5862f2a09ac577090503ee09a80fa89db242c00c44eb97820062273c85f003113860cf86ab045113663e684ea89ab006430b448b898a1f3a242cbc10f850e66455851707321ef2240cd81004d11ae036802688bf0a8cabc443f8d46201ca3f846e886759042198f890446415a219c215043a3eda218d44d0002360c10c8cf486ef156c2ac8377087e35fa132c73d2172099413f442b820a0ad2214cd5504ee33921d6c2ed15a90e5e62b8c590ac90dde6d78dad0ac90d4628e87150e2e467ca38434f8db20aea1a6c0e113690d2e09f87010a624cfa1a4c2f3159501061a9834b0492010219ec531271a52946fa431f88c2463a18cc4a516bd0bf6124834a82cb4154878821f1d6d046608c8026828b025429884b3184904de98a847281cf1be409b891f02ca2482062c6f30cce248c452847a811f09044978ab9072e0d2a040c013011e1eac17e8a2b0696020403580e722ea092c3f9971b03e21e9c3d1831f0ffe197c8d0831918a61ac425880c48103004c04787ab05fa28ac1a5824b0f4615e4040937b18a605140739407001e46849c6831e828b004c04787ab05fa28ac1a5819922ea05140c2431fa6d255340d190cb209e42642b98323156d05160a2813b028e136c0d1954d1d650bf6009808f0f56066412581a9082d023e0098199011e174c316806b0af21d2c0408679069628ac2f885f30f1a07c4a0987ff264a0bf418f85e91a050c7e0cc83070352092a183c5a709da009a17ec34b000a0bde2b98ab9066e2ada047c01305ee023c1208351069a2e842bc80810f121ecc62985d70f321bb2047c013278a0bdc00980e7073e0b4caa6808e85ef004c3d6834b25260e7c00241f1819e13520d1c2f713fe2ae41788aca830f5b0c46d40e781a6066420b943f00a203a430940e38f56105a062c19900a201ac3094081885e12c4a2180130af21d2c520816f06ed004e0098661174a550a035c5d32331004e0d18013010201ac62380e315ee15b406284b101ae31f42178969245217c45818677095a18b43259152818b2acc21e867b162a12948aa84b501da03a40778b031dde3c8c72d8bb1018a00ac0c681cf25a9038e0d18013010201ac62380e3030e19ec57784a501ce455428d84b515d5061e62384b101ae31f42178c75245244fc57584ad06a24664aa440e78ada1cfc25283070b09038e0d18013010201ac623819901ce038c28589690cf60d3c1a2913081cf1cfc623951f0f3a2494464834f0ac215b4926818d01ce0c7c2d68a0081cf001419c92e915b9038e623856d030e230492682fd26a205fc8fd80c301ae19ec0f880e3051e2bf48aa80e70d19038e25a92eb01c6455217ec187118206342b6924d140212d43bf867b05fa28120c3c73f23ee1e744ea8357030e030c06b848115550c7e14f831f031a4934a598a01094a0c969148a04863f1cfc183c8c123ee547c3ce42fd894a45520f8c4e725d22bea0d1c08100d62c8457a81a30a9e15d458c818d141604ec0bf80c301ae139c58941a3802601ac0408c4715ea2c840cc8ab10cd2068c05e835105fa07c433d913f096210bc4b4944324522d5435793d109ee0c9217ec5d3233207c618f91308347004c0358081188e2c84558866903463bbc1a89131044e086c8b08e1f2125068e33d913f23325712035c0810696004c2bc81f100d64c5417e833d034636fc0268049008648840c78005068219ecaa1938d13f23dc40a990fc83e3004c0d1833d03e219442e986410af2090417e8199000a0cdc57483070f1a49d48cb837d0bb60d2456e83ad0ad22b8c47285fe875b1d149d98ae504ae2a321a4c173096a488c914834915c62b840d884a509ce074c0f49087280a40ca183c6b3055e1b643728ae515c61bd42b4918b15ba4b1c2ff41f1848215e40cc878f0f1633b40f89693017a02fc2d342fd81022bdc1d6833d05fa068c2bc80810026066498a806b060e02fc1a58dbe860f2ae4910956315de10c42528af32e3652fc18581291cde3da47a0821f096a0c1c34d42fd81022bdc17e83ad8e8e2b6a17ec081075a2bcc0d185790026066421481a9035610c425880d718fa10bc4b4944309ee142417e941f08550bf64b484f7085e48a425894430482066405e82fd09b60c9619288da8863147457b956315de1f142528923124a22944648c5b0b0a2bc429a848b08f62baa17ec579033212c406b8c7d085e25a4a218b5505fa13dc215c6d506ed10a62bc8211151e10a49108c6316a910a657b956315de1f1425292a4875b) (q (ReplayFast.packedGroup 6 0x22c07080eb07620ecc00a95db049204bca58940f01361dd4368409b802a022c07083b1030615840c2850b28f619ec2b1854f049252c4a0783b32bb604bc27587910b3e0494229897f2c522b1c54f898b1569022e1d883b3002a576c124806f025e026c3ba80b3013a022c599859f03e1022e1d883b3002a576c097806f0492026c3ba84eb0166027420b877b0eda1eec617808b03b209f405b408b80de13ac20b800d00160aec156882d2bb6017c08482b3048a2e0c2468a9909d658a446c956b08a60cbc2b49543153a022c3cf41f1802a0ec41d995db025e01bc12480b3013a2ccc3738ac7153e39d45d3814b149247ac544409d813a026a0ecc0852b7a07640f182150cbd07660ec821b0a8a079c6e341d98cbe079c6f6409d8eea1db41dd80852afa18845d4950908120f3c25a809d01be42a426093fd024e037479440df84be46f2059c3b107660054aed812f00de092404d87750ef61db405a821319820074059809d09ea517c1868cc8813b50cc26084ef2379026e4da930b198255f41dd900280ab10fc1194015849204bc1d883b30fd2015400a957d2615005666086a101be3184124806f2006084c319865b2bce005404e8657087a07342d885d129aa08141638e250442026c7ec83f7299d037e6608249078d01563f483b10d420924037812f0766015407680e9136a196caf384b1096a065c401808501be4d0c31140df8312037a02ac7e907621a84124806f025e0ecc13281d901d603840f881d52bce065c40183bb0c2607f416882e91c4a0dd40e68f931fd23f7477d8055064208220eac3bb29aa0d7c0ea82452a5107c607080eb030606142b184fb0a1614343dc87b7084e402c092865b18921ae20ecc7e907621a84124812f076626d432d83fb0b46579c40180850daa50fc5eb81f1082e072c00581d90c3e2a644bf8b6a8dab26d435095e7100602141e3c06f07770834a6a42658fd20ec43508249025e0ecc13289b50cb6579c2178b6f1006510c04281cd03b207f2132c3b101c209941dd954684cb0ecc1d8812f04921fa407580e11da61a8403786d50cb60fec63e84db078e099485491bc8dab535410681d51a220d7a368c3790d9b07545c146778922124c1f7c3ef0ced197678f86479dfe0854785463586f6550c83b8ed5042e3f4a30fc3fb078e4d34ab4956d2da60ab440045458a8a3ac2271d13f11e910fe34786890c890c4e2d5900303c6079c6e395bd044e37ea172d0d3043e3ac20e3c0e10921060626280ff11e504be124806f015608441d887bb004a060450589f50c9615b49d98a01096a04bc32e846f196a108a0c0c3b30762041c122802500de1eec0c081c715160bfc54c87e9002653520e3c24506260bec56a87e900261b320c0c245299602ac10881c715622a84543864b0ada4ecc55384b5087e04bc32e8f6305464d02097c4b50422318c03595fd0ba604bc20485ef01e206c42a781811425071e17295fd0cfe2ed454695fd0cfe2ed42e981b1001e02ac2d18c63048a09bc56481b92466071c7fa42e5848a08440cc865d03120b7c026841703fa29cc5bc8a74804b01bc3dd802505ca1fa427181fd147e27dc122851d13f634c44f944e3815601bc12281fd1a1a062451f820d0ada29ec53983131c850b9603782e501560914a6a94ef1a5a33fc0c4886e85cb02ac1228a0b141a1d4c4fd89f72a1a18d4a734025848a01bc05583b30762066420b8043009a041c32d82df14c6009416490b713f900961d983b10332105c021804d020e02ac32d804905be01bc53182110f76138c02f86d505ca142c012850d288e1cdc06f86d0804b08440cc8417009a138c02f806f0156298c02185cd2cfe191c30f859d0049191e2fd84210932437434f42e587620844055865b0332105c021804d00de0ecc08382df14c6061407482e50c8d1b5627d81850302035c07485630c8e312421186d50a5a1eda271d3f709c509a61348a628797089c9a08a0b16462f3209bc0b5079604da294c5290b591b5627c852d2c710eee0c2856126950e9625684a517d106ee6ad81bb1b1507661d281d90442086c32f81dd1ee907662a281d907751b4633e91228d8735ac0ee8d1888d7140427e84c508d5127627b84fb00d90de624e95a885c33c24acf822305c10756219962703aa1aa41bc81db043a3e0235cd5cb0d5f1abc10e82231f211abe84182151fbd1aa66f6821d1bf50b861708f088d47448c6af8e348d3b3b7c10d90828bf317e430b46918eda4d5a33fc5d3177519f633e8e9f044e422233ec21d04363b92309d05521a2086c10a8eb718c63ed22d5c5ab2a010216b2a80850436184a32fcf891d2e088482646459dd644ac1108fec8c7f360c65782211a01185e72f8e5d042a3982309c2151d0117de32d863124ea173c32c435f86be56922fac5f51dce3adc38a8ee88beb27443898eba8b5716ac75c82211f6d162610e8eb88a8b3a5c10a8e768a2b270cb4190d10e26435a274c0b50c761b0c10542a18542589a042c0851d3d095612a937684d706b40d7800f04d5127624e821d042a3f4224ecf8d044641d201fc03f008e056a1e5c213001a501a150c2a103aa0f2a226c0c515710aa624e844c818b03142a2424785ee0192062c589018a052e25584ad094a2af455d924b157d03160628ac702961f8c09d91fb003213a455f824701ae) (ReplayFast.packedGroup 6 0x32d46bf8717097e009446d8d791856100416bc0eb18dd0b4627f84f3196a1cdc2ad85490f220bf400084bf1aaa126c6c18db9064630c41a28759184604bc6de42b585fa000465a8049097e009446d82b529fe0b5c6cf8d6b19ca355425c8dad18fe5b64200815305a20c8c52742d785ae087416842b5ab0e0ad451b42fd80920664174c7f701524f8405785931a3a11aa16bc2fd10b50b4665a84bf004a236c27f85011ab60f0c6bc8d4f1afe175cac384a729fe31bca1082e71a1e10041608a42858f152425f802511b6156414ac47305290096163821100490b1e01284bf270607d410242af858e360c10f8c9c8543090498a427d996e089c6dc425f8bb23472102c4fd09e612d4aca41f7996e325c6558c9105821c5c60d40d989fe13cc39b8d791b16356c6bf8c9d1a1e112c38b81dd173100960fb802505460abc27e84f304d21094afe84f309fa07dc01282af054609a421281f309fe1cdc120825f01b20814113821f1af2362c6ad8d7f0002112c38b87f717320774687420583ee009415782a304d20a841208d83040a0b1c3fb800084d31734242420583ee00946b582a31aaa346416084ff0a020b9c15784fd09e6109439b849b1b5a07cc3618b8881b307dc01282af0ab61524120879105420a8c12f84ff0a02327464b8c99195e0b1c00087f705ce324416080d8804b13f4279827d084a32d42ae850104fa462427984fd0aa213fc10284f309fa09f4210842503ea009412f80ab04d10b1e10e821b195d09a625f805f00e2126428091890aba154427e84ff09e6001c259817f04d20f2c657402583ee140413e918909e613f4212824104be15742a884ff03ea001c0bf8005004a276213ec27d0bae347213ec27d054313f42798cb501d6109213ec25f097e09f458384f309fa0a8421285cd03ee09041638da1196e362c22582d11b710b1e13e81f7048213cc27e82a1084a097c13883f7058e0a540fa85cd0cb60b443aa950919ba0b5c6bc42c783ea322c65282c70cb61d54a8482d78e1e1b22163c4bf0a92156c3c88caf058e2c6213ec4f309fa0a8421285cd03ee097c174827d04be07dc27984fd054210942e6824105ae0f0a174c241078632dc16bc29505a346bc10d8000854357f415042c7897e0b1c3ae83c3160d0b1e156844b1b421d746bc42ad993a1d7465b42a184be07dc12082958ab615243c882a1078612e414a8227196d0a8625f8b0716322bc432783451b050a561e184b9044e09f664584cb194909966458cb7050a325a0fbc4fd09e607dcb3f842483ef13f427981f701de107a12fc4b509fa13cc2109525083d083612480790aba08262a884fd09fe14042798205800e5a420f8c0c5147107662a2821b0cbd05f610a8c8c826305f47c68221026107561108e8a8307185c1108ef482fb417c10d813082f705ec10b821b1e5505ee79d82211e4904c682f8e9b042a39ea087cd071a121592038c8cb00e104160bd8d2881bf041407f82b4813b02b420d842b02e101c604e80a50cb601c400a80db02d5027609880a500ca28ec32d8071013a23d40bd80df021e1a2c0428cc71476092490984b32a85037e052806502f64e2c12486870c3a021204ec071014a1eec2fb809d08a6196c2e385cf010a285c087857f24f21d2c664897f00de037a087c071014a019434384e302f502760528071002a027432c85d302d64714087417b88fa086c10a8e84813b005432d964f014a114c03883b5070602743c08131083a25fc2ca90f48263196c06dc249015502760528015076a18bc2fb8581013a05ec0be84f507f213fc27e8006813b01c4052865b002a0ed4316809d05ae0e0cb278a3b049202ac0e5841d01b61a1c3459543010a331c259921281b7191c23e822f04360854738409d802a0012038c0eb1a4a09148d980db1476196c0378db50492200c0e680712c9e02740fe4071814a00540768db5049228ec0e685f701b6038403784e309262fac1da848900e204c4255954322a9036e51d84530cb601bc67c80a51a9236d43f591c50b0617dc47a83e1245a11fc076824901c2124c0e683b501b612240fe9685270e1aec54440db8fd600140c191172a86036c87781db1c99060e3f58c490a5a1084284873529863d1c19990f481673cac0a78df08137501c1dc408b8b361644294405580aa0fe49ab86590eda470202ac77b08d2196a00ac3b3076204bc00a808b0fd6015404d80b2816f013c2d740b380de2f74a7783931a59026e124809b0cb60fecaf38b6f0db604940cb8634813709244da837901d60384a58940f0d9901561d88cc101161fac037812f0766015432d82130c66195c9a683d328660aec06f405581161fac00a812f07663184124806f29aa0154b0b963f01de0a8202ad4d5165e0154134863f0c8a026c18982a12c42111204dc0b501ca03bc63a954280ab02d404d837101de0154801409b86260a84b108f4b249212d4078408b8116318404d409d841a389204dc3b107660054aed812f0492022c07580e101360274059877b0eda02dc24682950306138ca8482d115122a1c18682bb0e0a15ba0c1c249013607f404580bf07660ec4097809d016e0a54246824901d6026c059806f05a2188491191bd144a130205bc015013601bc1228dc2816701bc0ea409d8136022c07583b107660054aed824900de04bc3ba81d48137))))) (q (q (q (ReplayFast.packedGroup 6 0x101c56e86b32446017c2b4837b23f109f628e824515922b7ca3886c7118109e613c8add15d21f2c4a8806f096a27f45ee851f04d62b842528ae90cce1f2c1228ac90df20db433d824322aa1fac573427995d21f2c1228ac90df2254403789fd17ba09ac57085230a6e4d64551426b802610bc2588ba501ae2dbca21814109b658fc20e42098dee0bb41388019117638f447e85670a7214dc29a856b0ad221e4450820915462b7c5718837097e0cbc5704209866a476a08fc209151d046608f811884d3326c8ee893084cb20a4297852702510976015807284a70eb41a48af284a313dc183420d95962bcc71f8aea84132b2c0dc8aa48407188c02e8aff0c0e2a62100c347089904be20085df025e182a0fbd5e916b9079e0cf801100460ada0eed06b042e3b2a098c13120bd07668378e11080241ca0e6c5c500b21b72021c043274506eeaf586a90446085470c41b79fca088477141af8bea086c22441ada1f6089c75e416582ca06b482b82271d2d06b610d858882cb0b94826415183b2541a047c1dd03ce37aa004c5bf02ca054400485ed10d6023c74b821d1d61023e10f8227209900260a881bb0b7e0024047821f044e3fd482681e9048206bc2c8880518963c12047ce8d1d2e07a410e8eb1048206bcaec81ac801305440dd8031076e16cc2df81930bbe0164b7181b72dc20af40e68e97043a189c1008eb1011e0b2c0048ea6839b05440dd805903be100401894c9007106ee2df81bb043e089c82882a1209906ee2df8eb51d2e0a8410e82e4836f212c449864d2b9105462df90571d72086c05090d3011e21ac15085ed21d2100401583b70b6e054487c82ab03a607a48068059288201642ef81952dc2097415e82030592427c004c25104a600220a8c21b21a60a8487485b7011e09043598151187206bc0d68f55052216440058bd304d6224415e87fb2dc2073480641518802086c869808f076e06540e981e9201a177c097860b0d7e1adc1e288910ff6163c101825c825f100446e8813226d04ae2db85b50b66451207bc0150769036636c901280c312fc030805f01b203ac03c812f01b3157428084f309fa13fc2a88025097e236c06c80610ab215242398b0701ee001c0bf80ef00f2276207bc12b194a32bc2208ca681b303dc06c8cdb2bfa31ac0a795fd29fe018425f8a0681ef57f406c94ff00c212fc07b8c5d02a2281a07bc0d92bfa53fc03084bf02aa281a06cc0d92bfa190403084bf004a236c27f84f30cfe55e4a0981f503d209c415187370fe61d5407b81b70376367463d8db11aa600c4352883d09560d420ddc4ff0a020b9c03084bf004a236c0dd87171aae368468f8401058230320dbcd6118d635346b78d670d4a170441783c481ef018425f84ff09e6504c33f81f50e6e2c5a06cc061097e13fc28080f7036e0a5c06c8d710cfe55e4a0981f503d20a8c6e08db31a460b9c6ac8717058230620dbc02509fe13cc39c87352cfe21f436c95e681b357f4a7f80f701b2001403084bf052e35c467381b70746295a07bc0d900c212fc2ad85010a9213cc40b806b0f1a092ca0996b723e22bc206cd5fd01ed018603095fd01b203de120820d28fd036603080f718c6092406c41b79ae2054c64240d980c203dcafe80d929fe04be2ae8501036d03de06c80612bfa53fc25f802511b607dc097831d1196000407b821b0ffe326464b83dd064627f20fbc0d90aba0184afe94ff041103de1e1821b194a07dc64540d980c20134afe84bf098a01e40934061897e131403080d900c212fc01288db0ab215241328269054a0a5413284bf004a236c0308269054a0f0c07b819900920874174800084d3178c030426580c209042f141f7899632da07bc061097e009446d84c501ee12e415291a481ef12fc26280d9809a0a8c096406180c235ac6aa80d9011e10a413c94131b7103660308d551ad612fc01288db1b3e15642a480f708e613fc28082af00021fdc1738d19058256fc566406181ee01840f487f700020abc0478c390556087c1324061897e131428084f3058e013406c81f7048201820fbc0d9058e13fc28082e70ab2152425f802511b603dc239855d0ab60ad416882d728260b043c881f7044e35e46c58c6f089609e46058c1317be1004134837683ef12fc01288db194a0ab460983c1181d036616384ff0a020b9c2ac8549097e009446d80f708e6156c279886b03e655ec3c8952505ae0a9c06c827d044e1d740fb42c781ee0bf443581f3058e175c68142fd8ab2152425f802511b603dc23994ff09fe140417384bf004a236c17e8241011e59fc1898d61193231ac66d8d67089610040868a5a86270c4c17883330642325a199c2770582335a190c4bf004a236c6a88c691aa6112c2008a5a862712fc01288db06260c840868277148a3542190c4bf004a236c6708ce318ba112c2008c0a862712fc01288db194a322c0868a4485fb53fc27f850105ce15742ad85590a920ad416882d7058227eca1082271916054c1cb42d79932089c6ad42d19a9e089c64b42b59a1e089c64841bb98d61c5c64140f7996a12fc01288db09fe13cc17e8001056a03dca09873705a208746ad8d791afe362c38b831303fe0b5c0dd8c6f08025b8c5cb81e91a1d06ee07b8d5b196a35fc16b84ff09e6504c39b81f303750b5e0f382d686270bf4000821d1ab6) (q (ReplayFast.packedGroup 6 0xcc7e380031d8e075c057912b29d2214440980cb82724b52057c04100663f1c6c28d83065a40740eb80031d8e01ec78e885307ee1b8cb16866f101e44b44f488412ba1023602d823d104500ce0208d831b0a00cc2e681eb011a4072019c04100663d740269123015e023480e81e9036102be02080f3015e01ec78e812b1c6a015c04380031d8e027c2ec913f22261004b16880d103a072406540af88ee02bc079c041225604ac71a80031d8e01ec78e80f3203a023411e85d90b9a444c1de912281e70104895808700f63c740f487f720ce08dc54340af808200cc7ae804d05aa19ec046901d03d217cc0d982a3015e2ef2046c04100063b1c0958e35005601ec78e805700663d7402680870362504c0da81f5225a09c415190d30246448c856812f0bbe16d416086a522260704046884b07ee22fcb6e88da807f016c11e93f28067010401981e9007e03cc07794f3180d03ce01981e9010e010471a8109029e056c4fa4033808201ec78e81f1223603bc71a80031d8e021c0a792d5101a1fec084901d00b6064c019809f017607d49c6826b224627dc4959311045e1fd415e906701e60b420f8c00300f61264078812b83e602ea043c1d3017500fe02085cd1b0636142224003808203ac01f8cb50d4601040758e3501da446c03d8f1d00ae00fc0958cb5224607c4001802d00623d74889941305461764869912d215a129c0438717063640720f8c3210496010403d8f1d01d638d402b80ed223600fc65a9123080601dc40687fb03d240742ef83228257010465a91230806319498a8807225a04ac88981d303d2048c01890d329be407440a85df2dcd00fe020807b1e3a03ac71a805701da446c7e3802f21a60784a6f880f10822fd489680bb068e09c4a70828d003207c43558f5d007e3ccc6fa8101124e4fbc01384db18da31221a3c0410176434c0758e351f8e00bc03d8f1d00ae0784a6f880f108220343fd9659034e448c2c381ef203a0c8ea7491952256525483341f1808203ac71a90d302aa0c840f8804121a63f1ca70828d236e3d720e4c175220e02be3d586e280f702bc02080e1136a03a488d80e51c6a01ec1fe84032226448c02885d9196101ee02080e1136a0394074834700f6108c0fa80bb8642092a03dc04101ca38d407089b5010e01440748199223601ec9c180bb06464c1c2d783728177034c06785a70d1a1d4a043c041027101ee02080e901c20d1c7639067014226d40728e35005610f405d881b102201ec1a4832280f7010471a814d010e14bc03d807503a6016480e93a703910d2602086e3064201440cc80e91b0636140098081019e169c20b8c070f5210621a3c041136a446c1a3911318860a3a1a3c0411d8e446c1df844308de2be2199c3ff27060ad4487432393b20c8600a80410dc50c7602085030afa35f4b578c488627010468382151b1d0c2e07080eb09390bf602086310c6618bc1b782fd0a8e0fe217ec0411af50bb6020857d061a12dc62493d10ead0bae0208fe52242085484342e985221a845c042e58082019ca4a83d6831300c462294c729bd04d66d282910fc604d41c58a770312162c4ff413580821b646d28291026a11343f18adb07122b2c127962f05ca04a418581a31e850b966d287bb17450b5e6d2874b1b210b465a3930a8447010431f8223044e3232166c041074d0b261649091044e3a92164c21b043a3bb2047c08f05910b2e3f182c6859338941648dff1bdd0b260f28f66858f1f7457942bf83ea092a15ac4f9275d0abe3198656855b19ecaa18104855729fc0c58af0854f2b9419b8af28543521c34e8227043a3a72148c7bb07020a4214ac49107520e12148c065252a03dc1cf42578ca21b2c36c825684fb5254249427983fe54bc82282c11ff909ae8698f5d215a407471a8bf3005a0164b754263867e006a121c45708ba23cc664802527250906af882ba83c73864750908920fa3ff4097c5b7025d023e71281e3011d06ae76f8edd0d023b8207cc7ab199e409a071c05d14f1029604993810a0d023602c8de12dc1007e00f8199035215c407c81aa803f0cc4515801f014a038c120800b001e0234991880103f6011c8d489b4803f0924120819b003e273427583fb0b52019c075869281c709041248331073e038c00241ab866206640d4857103561bf42c08a2b010207a41219345070a19cc33883ff09861d44367939d04c60a8c8dd857b2c1a21f40f9941f04a216b2121ca2b066206640d4857101020e7c20b824100ca0cc40d481d30dfa16040b983570f561eb415f82cd1c46408c6c7857b280a58342ed81971eb503e637e858101a6033ca6b80d701f206640d48081004e105c19884c502da1eac3d68e23087503e612080e105aa0cc48cc89b4814b0baca45838926d2051c20b8353068650fc4d2818501ae506c0cb91a103520d3200dc015003601bc07c80a52c9e2f72052c01b15ca03e41228ac90dee01bc4fe90c115ce1f4c2b68bdd248e092406b8a8d2e522b8200dc26b014a2b9c1228ac9003627f428f827d15d209e437c913906f6090a13ec0a506a6482a052c06f014a25441ae805f048a00ec3f58ab7159227f4094810d05e23d643e58ae90312593c53a40a5814a09e4b27826b80de2f7207ccae50a3a03e4574824515921be44a8806f13fa2f74860827d04d62b8433384a504c2) (ReplayFast.packedGroup 6 0x119c03684da81fb010402f81270eea005c15990a90ca216842ce83910bd604143f8813f01fa04944ec413f8b3a09a413741258082005c02f81270eea42a426d8063021e07e48f9876d0f76194c320830d0af249544e0813f004e5634a258e1309324f9447888c9024a057c2a1823d046e07547fb415f98b62ab2092c0410c2e17e410d812481fb017c0fc815f10ea115c22e848f01f9057e00b805f024e1dd415d81f923e61db42bc806d244203f602f91f313b20104a7b80e9051e331a036c00b01c20c2c036921d01f9052e020865c822f1dd405f84eb0eda04c42339223022e57c42604131861a03fc0984117861a141408b813189160ae2093c05f026225ac093804102961f740b5414b88c6119c07584230fba0bac256895c824f0104098896b0046004402f80172b1656440fc84eb09ce1b9409387dd02d6119c0a54149812607ea098c05f0ca6005c1868041000a0a9c165816b0002118c23380bf017a03ac07082eb00ba04c40af91f3029229dc19b8a748293169c0a086c104a25632098c5fb084654ec0a0812d851e3b4c26d41258082060a031c04100c5017e2bc805f024a04b4020842f136a03ac07080ed19864d540dd82e118fa1ae4073916506be31e4201837916de05d453c412d8082049421789b5002e15e436c879125921d3409696930a1651ea092c041136a03b40208579002e049436c87910e9a4b244da86b9053a012c09680bd01c25a4c4d385a7051e54e40f3412d808226d407589d9261225fa092c04100be1eec4da80170af21fc43a588a7024a03b44ec86b9051e14bc332896b2a1e017418c412580821fc44da80e101da050435c828f25d257c427688010712049202fc041002e15e4aab80671bf20a5a00bc04100be091c00b41018a5a18348df40e7885e4a2203cc04106d60e3c09840178082052400b807901ce331c25882ac81cf01040a48079136a1db43ba8651021e005c0738019093213bc080842f28864884aad804f083619da080c04101ce01e44da877509de09fc08084990af20a3c97c8265025a0254027814b8bde461a03cc04101ce01e43a6876b0b2901e6020807901da1ae402f80170fe2039c00c85790f224eec39586d706be1994219868f025205dc0014079802e017c3ba845b08c61db432987f101ce00640758573029615f4a21947b09b613f403c80548297118c3ba801902fa0a3c0a5417d8082119c231876d0eea02f405f89130a5a108411a83ed0d62167a0a5c0410516433a0a4c04101ce017c033816b01da038422d82eb000a0d0425684a515d64d54577400186260002087c0410002272410d817c81cf031455c805f80820524073876f002a06cc00b857921ea05ac231845b05d6043c02f84bf1992029c0a596450325039e02080150366005c07390f502d5039e020801524ea06cc0a4801708c6039c87a82ea81cf119c231805f244646b41d284f7038d017e02f84bb21ea2b1c55b8245029615a42528513156a29c455f80e723c506ce00a801b067600120c9c46708b6379c26e828f09ee51ea0a4c041002e00540338065029243d20bbc289050e3cbc10e8f24821f01042ab83a1021d005e00b86a10fce00140378387237a0cec5ee41498676006a03cc041091603fc13d40638716264409840178afe1d2c0a480790af20064031801704a6113203cc04102a210cc075807880c7018c1254079817e02f40ad807909aa03fc8e040638082018a0a4c041002e113417b80050fca05244c78432800b0104002414980821dd42cf40178af21d2c1258149002e27620a4c57f07124d940a3936916de0d0c0a440178082092c00c8579002e018e29885ba802f010412580930e9615e400b81c3038a05dc4da938d003208d426185e90e9615fc2bc8063145232cc18f88250c1105de020824b038a070c0f780930afe0064076825b09b6056c07f82f7238220949908c06802f092c0498709003205dc05e80bf02b6005c240417784961c2404981fb027e0b9c0bb859d0c22468c5b441778082092c4da809303f64fbcad04159808213ba09ccb8515e104be07f81270dca57ca07ec0fd024e05dc0ac9602824703a40c240f39db6086c83f40bba11a086c77440af87ae3184033408780823d5a03dc0411d1e087c7fb403f82a600d611894f910a2204c02c8072806711e4ace4003808201ec001803f1c6a021c05791231d8e00cc7e380351e3a434c0aa92d523b2203a01fc041010e000c01989b500f63c74763809f01de446c05d81ed203a00fc09140cb80820192057c041015e1644065901d03de000c01988451369032e02080f31c6a02bc2e4912d00663f1c065884117ea434a065c04100f63c740018ec700663f1c0798e3503ae203c065412b87fa110c4c1962c81e701040198fc700f63c740018ec7013e03bc6c6911b203a04ac079912a8257010403d8f1d1b1a407402d80ef223602bc2e591130b62000c76380331f8e00d416a8477025608e4883860f0dc504ae04f80cd103e22548b540f3ac9200fa057c041000600cc4da8d831b0a0cb480e80af03a607e471a90d301e6048e515912a81e7010403d8f1d000606f476340af808236146c1832d203a00cc7e39649008202bc71a80ef223636146c1832d203a000c01989b500f63c74763809f007e44ac2f3863910a502be020807b1e3a36146c1832d203a))) (q (ReplayFast.packedGroup 6 0xb72156c0410559095e0208256883f0104b2b441d808217e20b2c04102c90416020810485c70104171441b808237a20bdc04102f5054602081508543010415040b3808202ca0eec04103b9021602080848833010421841bb808206ea12ac04104a905ae020816a85bf010416f4417808216aa203c0410a210d7e020835e87db010435c41638082058a1eec04114c9063e020818e87af01041eb43d3808216a21e7c0412b7908ce0208232864f010419341438082050a1e5c04113410f1e020859e87870104a4243bb808214521dcc04124e90ed602089c88767010492d43b180821b2a1d6c0412b6d0c5e020831687530104af1403d808200f21d3c04125910e9602092be87430104801439780823d921c9c0410ca90e3e0208a24870f010459b438580821de21c1c04127750e060208f4e86f70104b7943798082301a1bbc0412b050dd6020954886e30104597436f808252621b6c0411d590dae0208cc686bb010492f4353808239d21a8c04127cd0d360208e8e869301047bc4347808233da1a1c041193d0cee0208c9c8647010476243218082406a18fc0411d950c6e0209020863301043c6431380824412174c0411d7d0b9e020901485c3010476042d780823c5a168c04121990b2602091008583010471742b180824182153c04122210a8e0209016853b0104887429780821e42145c0410f150a26020878e850f010478c427f8082445213dc0411b0d09e6020911c84d7010471b426980824492132c0411d91098e020913084b7010478f425380824422128c04121a90926020901e848f0104795424580823f22120c0411f1508ee0208e78840701047e041fd80823efa0f8c041136907ae0208df083cf010473541d580823cea0e5c0411d51072602090aa838f010469741c58082440a0e1c0411ec107060208de4837b010484b41b3808238720cdc0411ae9064e0208e2c8307010488c417d808238ca0bbc04121a105d60208e3882d3010480c415f80823b0a0a6c0411b9d05260208fc2827f0104718413980823c0a098c041200904be0209006825b010470041278082433a092c0411e35045e0208ef8821f01047304107808241a207ec04120c503de0208f0681b701047fb40d98082419205ec0411d3102be020906a81570104826408f8082383a041c0411bbd01e60208eb080e3010471040678082432a032c0412241006e0209022802f192c0014015802a00141318065002e2ac40ff801a802f036c00b40658492019400b8067000a098c055824529963cd4800406f80820b247ad4067820e005e020801700ca02ba00bc065002e0054465800504c6006c122806680db421c10d8ee280cf2b5c1248ab11536579c0e58d1a80cb019400d401780e21944985801680cb010403287bb0676092403380ab00da01bc122807900e215e406c90f480f3381487a406f97d601b6020806700ca0cec3dd8249015649e4383806d2c9e1f740378a3e80db010493c8c4f000201c43c58e05156a2af4b178a9f0c9a09e2033c04100ca098c82982e9070e05a2031c7172129005e06d80018082005c02a8015007601b40318beb00ce0004037804101ee119c186857900f21b4c3b791c1014e020c158848b2d0a2f6a041c047025d01e602080f7002a15e480990a909d60aec15982d92be2487418584da80db01042bc8e050db2119c80982bb297e30fc60240638076015400a801723860104350838724f209240758d3303fa1c1c047403b80aa005400b803b23860104350838700de09241dd8d33010900ee0208055002a05ac00b803b17d50156020801700aa1b6402f865100c601b423394bf215213ac15d86bd2be101b60208579002e015436c80630f1a0b5c0b54063802e015436c90a90082018c02a87e500da4884156406d802e015436c82bb009e018c087830d00be1db4479845d08ae13ac3f2865100da510c2d780e7004e13440b7807880db010403180550fca0ab2031c01700aa1b64275805500be119ca5f80170db2194c328863700c6141c1204063802e017c02a8467297e1db436c85790e5e0aec33295f080ab017c3298017024e1dd43b6806300da118c23380bf017a015407e92230846025404181e7004d03f600b805f0ca6049c3ba876d00da015405e845b08c6018c3dd857901fa045c05b89d9040605240cd866502e213d208bc1170259015618684c50262015208bc96b00ba220207ec46708c610f407e828f17c62e9207ec04101d602dc07e81250c36053411d89a9221e0e8c87240b78082446484082151fb901b60208117016e01b40318085024b0634a9f4117808201b4031808501fb296457940b78082092c0e9806d00c6021402f81270eea1eec3298017087a053492a89c101260f7c15d81512442042414780b7054e0e8c38b8138816f010428889a91d82418410b8fc080db010425a8cc700c602140368689020901b602f84b500c6092c04b842308ae01b426681fa80db026491489d880c7017c0938775002e018c2f395a1032e01a485484eb057610bc1f4947b016e4882031c04100be049c3b687750ca2005c03695a1081213ac26880fd020a054403192e92a5619ac5778367162101b6036824a81fb12d48f98653061a02fc05e80eb01c2045c235805480db17ac2d0859d00be47cc093876d0eea194400b8579072207e485482bb01fa) (q (ReplayFast.packedGroup 6 0x645658af3049e180c86140118022038c03e81310c061c3c0678337083504c638780cf00321d2c071857f00fa180c09882cb058a07fc846413180fa0ddc148914307822bc2067c74b06a256aa008c0150e961d540678af300224e24330819b0262035c3a593890ce219cc18783b90726006462783b10cb20a542e980ed02d5066e00a874b0afe02041628054826305b400c807d13260a42090c24f1661038e098802100fa038c573819b02422a8c56482f903462b840dcc7e10c0612a49ee41a382422b2437b874b12a2035c4d38e3d0a9e15742b5832f15bd066e2ff813082db00545774163802a27fa098c01515b5038e00a807d0a3615b400c8adb00424934301870f118a231c45e88ed28da26f4564402181c600841478019019e01f40b18aab07ca005455183390ada1d0428d94b3118647a43b2944f0d66231444e8131128a05b43408405077e2e7c5568bad075e1664226416381c6008414780cf00fa058c1a280190a3652cc466888d02da19ac570835b031a5b4c5918ad12e3624dc0b0416d8a3652cc46388ed2295058e00c8021051e033c03e851b2966231c47686612295008607180cf00fa00640108ba50ada493446191e902c622c456f41638ada493446191e91f7219249d9818d02c25c6c4fe413195462aa419c9184804304c43d58661068a00640b1851b0ada12b45d88021038a05840c684b12e36280a0b1c01501ae1394aa64131868a0012091d71b02c104665d8816081c7033c00a8aaf0eaa1f6c0c68a0902762b944d687f3064d033e00a807d031a0b34067811912de282c298813b2e3616642a68ae70d5a3cd45a780c50402038c56b4119859a063400a938b0cc2522caa6936b00fa30444fe8a070ad249345d888cd02c2223400f80c503464502067cb1d14122b9455780cf1622048456a81190a721504926937f106d048696185e8823300542508119118252e462d8537162e411c92a844c823321e445088370a7e26e208ac66b094223845d888e70a6a228441b40cf827647ec3a5896b01ae269c0a084ad0a9e15742b08363065e2c24a8d88c711da549c3308f33092d01f6067807d15fe0adc5808add0672048c581895d031a062c5008a792e36166409d854d0a6205845a780c5154e2b3435681b901c7093c90b8130819f0adc0918b0300fa2bfc16686fd0fca058c53c948b154e2b340c68a01022a5c6c21b816103720e9203ec015056e1f7c0718aa700fa147415b816d018a1f7c4ae819b019e034c06b8121159a0d840c68a0115ba10dc243872115fa1acc08c84de8337048c581886d056e01f40b680c5060a2b3456e84370282093c13381bc80fb00540b9870f02460adc5818b0100fa035c3f982d3154e2b744348acc82db048c581874b12ba05b41478a230af225a427e832e82db005415b87df02462c0c0cd8a0124aa4b0c56e954d15fa2b3462d82f922fd048e15b818d02c6280453c82b702462bfc4ae87950a621d84238816d0aa5066e0c682b682c7062c15b4123802a062c257870f0f2a0b3453c813b23f61fc456e812316020ce40544123802a14743ca9401124a2324a388af90af2004c0b1805482432b7457d819b118204845818389051e051c19b8aa706b6048c0e2419b851e006462d8afd12ba063433a8a00824347dc3798adc81530054600407d94f212bc03e80a9159a2c0c11680c525a6120c57e8109073102a603e8b0312ba0be41b28b510cea2bf203ec95d0faa02a457e852b03362b3456e833924060d6455380c5024201f43628161049a09b20cdc95d07121892054cadd0a3a1f547a6891711920a3ca5940a7814e02a4012841882cf06340c58a0925d22a020b0c0150a4a0054543842b02c22a744a0818d13ea059c3b0859915162a24205933c82cf2a640b3892311da10ac0c689f502762a1c0b08a9d0cd2267c9388a9082cf10ac0b08a9d0bca2a1a0b0ca87002a1494215819b15160d84104801912822a3421989f502c22a6c3a085991512598c823888502ce150445089a70186035c7a98a9482c30054104843313ea1f9464781610009066e104842b0afe0bd41c4948b151a0e7c1ad819b0696165a104c0150412149217ad505085508262158a99086627d45eb8a8b05ea1bdc1b08a8d10d22a6c3a5843b151208249748a90887749549748a97152215a471e4433831a10ae00a8a8e873f00545468a8f06722a6a1aac44b08020c8a165c01515490b1e00a8af4856f00545754291802a2bb20cfc015073d04d61b58105051e1a2430c808481cf039c1aa8c7c80bb005402e410d802a5a32011d38d0851006600a82cb002a364400a80190af2032c3dd8da50e960c6436c82f680330b3408640118e96067c0088023033200644b58c8f0db221dc15b410d802a3694086842b0f760b1c148852d026a10cc36c92c1077248a41c54135802a0b1c21d842b0f7604d4b02828a887700543ee842b1b4a1d2c3dd938915e5043600a82cd021a0b1a198c01515e50436215843b066210fc16687bb085610ec9b583770e96110421488f7002a04a44ff844d03462bac578810d1ea11106215843b002a1bf43dd81352c2910fe00a82cd15d910ee00a8da48867006426c842a88633a44113902e885700546c84429802a2762212c49708a90b8e2c9889885bb15943b79356835b06b417141c38386089c7b740418082) (ReplayFast.packedGroup 6 0x85c0f285b92cb6211c441860b0e2e02aa035c343038e085c1a34025857a01ac15b85d108ca00141628025011101ae03585d1057a001415b808981e22d8c0009199035e102409a81bc80d7174415e8005079a0adc0cc81b1036a07d416782cd00d6102407880ad035e03ec8e580892e420dfc06e42d3804e1274b90412f80e201e4055812f04a228bc0bb42cd83ea07a40cc80050eea037c1668089093a034c13142cd8ffa009a162c55b0aaa158c34842bf89fa130c1c88426857b0adc2e888f50cb246bc9c1863106d64ea41b942b78ba2119c43a83e10a4e196c51d957704f60df407680051c820a6c0de4023808e008a154c72900090a6e18e81c483ef020450141a38c9a07dc0d140fd85620ff407e42958af20a5a04ec09d036909ee3bd800484e7036420082b084db049420082d684cf29bc0c582ca82cf059c21441f7831a07da131c52f0851098609682a308020c82020c423008201f20d1ca150316068a0b3c141053505160b386610cd605b4acb80d70242006402e8055028a10a2129c4a502d90616200807c818b0b640c2407f8c96031200ac01500fd017e00a805e849f005415f424d802a0c220fbc01503ed092e00a82f6810300540404103802a040a116c0152ac5083e00a8300841b00543864209802a2642100c01514d107fe00a838283fb005484d41c5802a5b7a0dec015049506be00a87f28347005452a419b802a1fba0c9c0150fe1055e00a838c826700541c5401d8c66083c5b1800d003a4dc2012d315004a0c3447940638bea0eec10d81af00c602ea07dc52d11dd009625f802511b500ee00a89ff05fe0af4387820d118247dc01d811f236a0b2a01dc01513fe0bfc37b851d118a22f439185fb22d216d44618a330bfa058404b803b02da1dfc27d9300807700540b080970e961acc44f89ff05fe04cc37b851d0b0212940c98af109761ad427883e307ce03ec0a784cb02ae29a42bc84b5040a0a5cb4f84231ffe044401d41578c9a0aa207dc01507ee20cc8c1889f026625544ac8157099e146401884b500ee0a44406880f15b610b42c7864301f61d24331862b08a202843fc41938aee149c9118297235a0a44320960882cf00544ab4121802a29da08fc01515ed03e600a933081c74ba400840cf802a1132062c3450005015602a8b1106622abc4b5818b059a06345408a0901ae04ec4d3877f15ca153c2ae856300fa00441978b1f1612546cb2688c080ab0cc40c58054816312848b8405580aa2a0423b84110162004202aca8100aa02c60b3833080ab0cc4557807d0022128428d8b1f0fc60da402a847b0a7e14d49704055914222944608923297214dc7d14021885e4ea403e401f8682031200dc01511462b2a008c0150022038c03e80190036008438787f3003e0ce47e580552cda2b5a02ac603095a0be47338569031a2c6433a8a0a803f004400d80210e1e02a200dc2cb00220b1c00d801f0c9602c200dc01500ce015400c807d02c2181c5eb8acb023e033c190812f00361884397872905de0bec275844d04e627fa067c63d199e54a41d640b1802a019c02a801101c6092c054801500061134b8d89ff03fe232c2d180ab05e22b2c1c48b2926d1007e0338011058e005c00a80e300aa004403380a9003e24c4aa6857f0162196c5d2828f02da19ac129827b04f21e94230969f03fe041a058c01f0dfa006430a826318ce19ac5d2816c80cf0044071833f058d015606b80c300220064163807d051e46440b64011802a019c16580110fca2bcc058807d0c06006402a828f02da0f9433580cf002a01f400c8af30c0603e448288ed27b903e600a807d00322bcc565866b04c227fc4d386f70a42180c38e86b3074e1904254869480ab005407c80110fca019c57980b1159601f4301801901ae015425e812113fd015603380550522006403e890702632324a8d4055802a2e940408a2b00a9048609d89a7030a15843d5832b092d03e600a8067059602c4aa680110fca2bcc565807d0a42180c00c8161023e188495c80f9120a241c47688c927ba05b45d2951b052102c600a80110fca49f40338af300fa180c00c80b1051e05b41f286610712051c0c280cf81862022058c389028e2342033c0b10042004403383890f5601f400c8121118a22f40674121895a546c62d8b07155a2e940dc8b0e819f01f43018521003251b45698aa10ad206e43a28ad10c9a2e94567406781c60cdc010807d0c06005400887e50032038c03e80cf00ce0d6c256812118b6231c4768bfb154104860588aac80cf00443f283130c42074c06780b100fa008400c8067060a0c4494181f503de07e456981fd05ce064c2b48059005e4ca403995212bfd033e010813101c502c603e80210032038c09080b1019e04c61ac8130819f005403e80e3003200840678121016212b42bb84bf00221f943a5857f03360d6c0d1899f0d3e1984320927d0f720a5c45384f90a1a1b84989958d02ed068e25688eb031a0e74ad9852b13ed066e03e80190042033c09080b100221f9418986210aee4a0c0cd40b18aee0d5c1c480b10337066c1b392552625066e25683ab031a22244fd852b2b6502c617c92d1016104c617c806682430cdc07140cf8042180c03e4011802a00643a580e300fa23dc008936b0aee21dc067844d079604c40108335083604841e14131802a)))) (q (q (ReplayFast.packedGroup 6 0x9841178037007f05dc02b803e805b003c006824f013e00a402b802b002a0094016807d04e60984117803702ee00fe0aa81db00e620343fd881d29d206fc06682690bb600e623b8196806f015c20081df29b22144409807302aa0b42016c00d049e010400a84b5000a196c3ba92a08053232c00ac1bd049e00340078025000601040028029002a100419180e9024a027c1aa803104c201640e9817702aa073c0394015801e0094006824f0006005402080050052098402c82e1054e00ac0ef80e905ae0b440aa8073101a1feca748a2b04fd00a601482e105460a9c03e80e9096614ec34082d7047209fc7d582c8805301f407484b3005200e444d8815005a049409c81df226d00b604f964a8053043c191834d2dc61a0411c82651f560ba200ac003004a003c03d801503ea05840ed8164802b00340018029001e010400a840100fa12d4a2392710c9a0802014c2e1043e0ac200ac0d9043e0c8a007c00f080e0054096802583d206f200ac00f011e065420f84070ba6003416083b7029a00940d9802902ea17043528015038255e433f848503a601c4020817d01d2177c041919510962fb445c8207282d00560ba86a5001a0b042e085d3076e00dc07a8285002a132c21e811311ea20c413586290b1900a601281b3029a003c04780a1032a101c00682c1076e00dca098029049e0102014c071038209dc07a80e901060e0402d8826804b003c0478407083e003422f8025054a59fc02080e902b6020c1c0822f13ed00960078407083e117c0e085d3011e0034160814d02ea132c00a843d11ea09ac118865b1a4e2ab200ac00d058205d40508037234e305a007c8cb029a000c007817d0d0228ac135400f844a093c0f5400d801a03b400780030c9a005465a8379292a0094a09815b021a0b7c0fb4025800a003c0408029035d00560068005037a03b4025800f000619343258015161625bc0d7803f004a172c30c801107be04f4214402580060de4a4a83ed0d1e0d7a00ac00d000a06f407080ed001e009400a8777005a111c1058000805b0014025800f01824cb414d80a6804b157c3a5874f0c7619dc02f837307d900560258295052e03042bb949b29a60f6c2c8859306f2495c33c400d801e000c012802d051602040f8800d03261d2c14a82970a9615dc05783a10d0201aa006c00f004a00b4040828b00061f940448295052e152c2bb80af07421a0400a83d3001a44fca4d40afa9a61324723800d0466103c1e9848f06e5022631d81f081030a2c10880510bb207d4a4d82970e961d3c0c980fb0b5900b6002800f0006192c3268b0b004a06bc01f8029005a03a425a84b104aa00445898a83018e099a016c1f1000608cc3478685074200542e585e707a6464c006925711ad00a610881f52d2a0222012c00f005207c40018025005a01ae5158014805b1a0434183a107ae1ca40d74029801e000c325864d004a2c2c98a821103ea504c014800514560de40d784b5030d00a610881d3262a0a94a0981f503d2014400780030c9619340128b0b0012107c1cb807b02a600b402c80a900e65b0c406939917e612d41b6868f039100962ea800f004a066498a821100a207a40fa82a50dca526c9cc88d5000a12d4ae296fd06f20ad42238fab016a0204353820906b90096007800303e200943b58a2b07ae1a0c00a4025801e000c0128029002a1a143408233074210541948011021900a651581f0804b003c0f88003000a1ddc0ff83a1079e1a040b081fb288a005613282250489003e05985d1015e19640128029001e0adc00a804f07a248ec03e899d00aa180c04240158ba202bc32c800f097e009413d82b7005202cc03583f92aee114c9e18527000a1dd491280ff026a0b0c9be8015274e0f1a09ac527097e4954214816f23621a5c0fe897e823705bc064d1b1060d02ce01285d1015e55dc51d837d0cb223d413d800f097e0adc98a821111ca0ea402881e903ea0ffc18686e50a4e20d41fc80b301d202b49fd40b381e21034059850d0a7a059a059d1cb121e064c1078179085102be0128029001e0adc2e8845d07920f54000865100fa06c40da88e503ea1b9405784d3023616b402a86030306066407885af051d02be91d80050326004421440258052003c15b85d10cb6579c97d83fb2332195c22e83c907aa18bc012832909a6022443e806b06d6060414785af0925022600281af23da00fa012c00f0cb60f5422e85d1233200a415b8025080e09ac0d881f502850096007865b079201f41ea846508ba174497d95e700520adc044887d004a00b40178246811302240da96c3015102261b58403010900fe0cd8004805317448d7845d16c60adc078400f856e174400788db07be0f640068029009e117423284570426009603e836b0002101c2018711233202144ce82e3020a4b6c0a881d3004a01d401f815302f6079a03ac0db042e0d3201fc03503aa0c542e182a9015d00961238241007e0d22007c2b70ba20fdc012845d11ea105432d8a3b2aee19648d7960128224e0c13d837d0c620ed4006800f005201ac2b2808904760904050840701d2107418b80b300ae01d4406881d019205cc0b840898cb646bc203808511ea0fdc2dc81e50112079c0748005083a1dd402b81dd05321b72044c105010a1774203865b07ee05ec10b8089015e03763ba80048113) (q (ReplayFast.packedGroup 6 0x2e411982a10fee10c408881f502c2076c876403f807e00642bb85790ace152c578829118b6193446188c7113e23b4228844f0d3610b403e8661275605b202bcc8900c60152025ced71baa3b742118184807f15dc01f804b21c500fe00c85770af2159c2a78057134e030c06b805915522c1433580b1007d01663268059155a127c58740598c9a316c461889f089e00fa02bc0190aee15e42b3854b053e1614461889f031a0804503864d089e114403e842d0649012e214801918b6231c47688c3113e15e42b3818b049a193422784510d3e01f421685fb0f4229f2020c49d0a7a1cda01ecab1007a2c2c255856b058e062c541818d14162b9c1ad80e302760064590819b0cd226545c780550ec2055a01ec2c703162a0c00c8041162600f45d280d70962066c00980e705c901061638ab103162a0c0c68a0b0032010403e81b9022a048c02a4041894a0b1c558818b15060634505801912de025496392eb096a04242f88b18807f4ba403e403d858e00443bf813b1d9900e60bf8428806f0d3c0674035846a3522002c01900aa064c02e800514f604845428a7d0ad614741cd86f5185900c6a3a8200805f0fcc116402d803201746b2402b8c060152014ce4b2279009684282151fc100560ad800d05be0594007c3a302c50036007800d002a32d40124015801e003400a802503de06f200ac00f002a5254015802d0066003c00a9495005600b40dd800d000600bc018808700b20ff4622889b102a00a2016c5c7005900be101821905610056007800d004a003c07680152366000c017826b0d0a04fa017c015001e03b40de91b30006074c006802f006a1a1414e40358062000c07080ed03de1a140b4828700b208f401f402f801e0384076800d04fe09e412d8057037a074c8d982510312000a00ac00f001a005401a826b020e09fc01785c5005603b4070827902960ff402b81bd00fa074c0f7861900ee1b7412883850492015440682f32ae500d6007800d006a0094047800f01da038409f808308f2028c0de81d303de02340964035802a003c006802f006e0104070803505ae0a741588479014606f40e981ef011a0a8a01ac00f01c2003402081bd03a607bc01c813901ee00f401a403980ae00e401f83fd08f201f48bd8aaa807f05a4093819129b900e611e823701b500de076800e802b0054122403381da0fb2015c00d004a003a00ac00d040607ac00a800e804b03b40204015802a03b40a44015806209041fe801501c2045a00ac057046e028c019881f102200a2007c03701e20054025802b001e00dc01f81170482027c02b8025037a074c02d81ef02a20d240aa822f25aa20343fd881d232a53a406685db0072091202dc0150096003c01b803f001a080c0128085080201f425a84b3288e05448c3960502aa0c5c4fb403f807e012e4658024807f00ac10b800f007e0784055403f8056003c01b8015083a009401f843d0cb605440aa92d5101e21045fa80dd03b900fe015800f006e005420e8217001a0ac46e98025015617140aa89a925aa0ecc40785c71082224c5fa81a721d60774138828d04ea131c0bd835302c204a4355833d0dd900de0128b630056003c00680151ba606f40e980e900820dac0f78037020a05440aa804b042e01d401f82b101fa0732025c241006a0d2201fc1a5042e01d415880fd00b2110c299402b801a00ac087803f23ba012a01fc02b021e003401f804b81d2010201fc00f002a08ec1a681d700b20094015810f16c602f400682e10b8a374c01b82650bc208c40df884b1082069c03c8bf5051a09d418f81e723a2072a01bc5c711ea46642f39221032d00b647a8001233100ae0078057001a0b8400a823b0b8a00946e9932b005a074c01b83f7096a12cc01586dd00ee196cb0280050646203c40a82650eea224c44185dd063e0f1435f860a806f074c02b85c500fa100419185c725b60d3403c815500e6203440787fb108253a45fa81a704ca0c7c13a862d0bce13840e5402d802a08ec007816103c201e2015c07d0b8e015c061833b068606f419681d30c320d3403b8069101a542c1324025801e003400a8dd3000600940158041046631141fe889b102a00b401b825500ae00a60148076806f47740de834d03a60962016c003188a226c40a83fd044a00b412a91dd037a0d240e99136805b16f4014812a8057005400181f1001e00ac016822501d2095402b81bd03a607bc1a4841702aa097440687fb29d201aa016c00d002a000c012800f1ba608ec01683f701d2095402b81bd03a601dc96b880e805b003c00a823b0056001420b81e103e200346e980e904aa015c0aa8073101e21045fa831f0e522674985402b801a00541d0800f00060094200807d288e07c425a9187135a068a014c1d303790096170822504050056012800d0052005402083dd03ea058200ac4990342005432080290456215c474800f004a0d3402c800d05c200c4074810f049e0c8c20081df00ee203406587fb29d21a6a014c00f004a0054014824f001a010401580e904d900ae2e9807d01d212d416b8125027246bc47a83bd01ee08c412d4029801e00ac00a85d3004a003404f8029049e0104016803700fa12d400280a911ea1dd4097804b007e08f4117810680970c8418d871700a900fe04f802b0a7600fa01bc00d0052003c00a802504e6) (ReplayFast.packedGroup 6 0x3b3c2008dd0806b0a042d6805500ba180c5378a7d198a0aaa018c30d00c2119c8e080df09b60c2c97e828127f9004e015801b000257f408680118022004a017c02b00360004afe81f52cba19fc310938b00bd00b603e800700b6012c3018051003e00fc02a40238056006c01680008037006c011802dabfa0096125800c8047006c01181a90379008e00d85d3036207d40f4800500c255dc51d837d0046196431895fd0056002c01284b701d2009c214814123020322013c8e51c51009600c801b0ba619640308005061a0fe4abb8a3b06fa008cafe800d0056001c036877501be03c4056802701a605c2011c04928a20c34b06401baaee114c51d802b0016001c00280630f761db43ba801b01da00d407580e1001a06f4b028025005a00bc0c98023014900be9c5805500ba019409d96a3002100b6b0280eb001a03b42298429005e16044988011049609bc01682b905fa15742b74023837a001c00d80ed0056002c6da80630eea1db451d800508ea171c30c872f0e4e0bf417683f50aba5834287856f0046051c08180368037001c005802b00c61eec1b580e906d612dcb0282ad020a4e2c02a805d00ca24c428e92e91646080400d8031031a15ac01d406584ce19ac53e40638056001c00c816b01da0baa02fc0130219014e0338412808f1b64786402b98c2232c0de8007005603bc0f98232805700140de8a2b000e0034015804703ea014c0d582271b4e13a2029c0050c7628ac0068047037a07d40158289016a03a40298503061a071409b93150849014e00284e8808f00ac1b884e880570184111400b801628ac01580e9001602d42be8005092e13f4274402b801600ac31d8007000a011c07280d716c608cc14b94130219011e05a823e805702d407080ed04f9002e0de8005001603840768ed30056016421780bf0002136c04d8141072a10a2015c00b01da3b4c070857d000a352467c802b00c2012401393712c1a31b43a7874b07dd00ae0058cf91a9206f407080ed01d600340298007000a02dc357804711ea138c31685cf0e9600b418c807d0fca00aa023c0ed01c203ac24a9371092613dc28580470ac25a4c0ae842880a7001c0fa80010d5e11d490c86310925002e0de8007001617ec0fc81f5001a00041b581f102a212cc320807d00321a7c1d188f102620a42005c1bd00be12c425980e901de01f400c8063010a07c40b58603147655dc3ba8055014a1f94214941f00a6002c027923b2b61002ea5f800a80a705042d380d501f1002e0058053025207ec15981d105b60312031c05f01de0034259807d01d212c40de81e907fe019403180678352092a032c00d03a6002433e83a30c060a4432681e3043637642008ed880c706642298a3b0ba623d411484350a160fc4799816680bf06f42be800705420dac0cc81f30ba6003402f83e92602108c021801909f601b419987752c0e003c8be89690139017e00682a106d6174c02d807d0c06015400c806d0fca012c1ff8051085e015a025c00d00b6012c10d8e1480b7060c76e821b2101015e00c80590542213c03686510eea064c01fc0fb0505001e00384ad00f9007e46d86e52629003e00081f50846115c23385d90086018402c8005048610e416e874b058a04045f58056800f06f404b8499001e001c00081f50846007c22b803f013248a4214403f837a025c01f800c803f003c0de8097001a001400f95c5007d007e00781bd012e0034070917d007d001e00781bd012e003400f80590932001405a8ceb079a016c279850109fe13f410282bf000e07bc319844708d5016e00281bd012e0034274801f8afa0c3400f405983320674000401f803e094a01fc4a515c20cdc0b6402d8cb211d4953400f800a003c0de837326aa15842af855907d215f424c8097268a03c402a8459005a4d3c210400f86e6035c0de802d268a0152002c54b0af2001424c837314464d5491483e901ca00b40de96af00a900162bb85790a9600fc05c8059000a003c07780e9001a016c1d1841680b7003400c829115e20b2c62d88c711da549c33086690cd6047c0b6814500ce125c01ccf330851003e01f805901de003411380050172006401c87772826070c0378e59029e1fdc81c805b271a003c0d6405b803205840ed81ac807300fc02c80ef001a089c00280190aee00e42fd85cd03ea59fc0d8804d0d3e23c4464811d2682316c503403980b203a402c8005051600fc077800d044e15dc2bc93830ace153c02d8161007200649d9807c80b74e0c01c807d00b610a412680a500aa22dc155405b82fe004427d850d0e6e064a01cccd1288e00e2002c05900b603bc002405b8ef600fc05c80190aee15e49c1836f235e05aa002c03f001a08843c0877b00b202e400c85790a9e016c0b58dfd1fb618cc5b184751fd6100403e84b3288e05fc10682630e620014b0292ec80b700fc006821b0f021dec05c80190af21d5402f805b294228ec84a886710fa07d4b3f870f07ee19fc13886c91e81017ea5080f280b7174c01f800d04361e043bd8059017200642bb85790a9e46bc0c7908d080201f4a23805706f619fc0d880e909ae02440bf86e880b300fc05c80190af201643bd8065036e52840364059807e02e4119805903e606f202cc5770af200fc05c8233270600340888227227a016421181852291016601f800d044e))) (q (ReplayFast.packedGroup 5 0xdc0de81f503f20004119803d0946001c0b64005801200dc002800f03f200ac2e385cb08dd003e0028001001200dc007846f115a172c0058019009e0144018802507ae1ca4085400f800a000401e8037049e171c003800f003e00841b54005885e000401e8009006e006c237846d0aea009c0038af1095a00145e686610039009e01b842f003611b42a780e50922142c0bf8429006e10bc00d846d01ca31f433085670032002404981188037006c12f80e518fa01140048037037a024c01380291159009e0138034803700ec2e8801b006e03c406b80390de100ee01b80f101a2035c00488ad0076002c0278051007e1bc49548428807f00dc1e9403b806e03c42c985d9239207c2004c1bd0012003201bc0eb001900d61c78030804312b4010825280670b2c335816c8063056415d80ce805f1b7c0134017807a092c00b402d8ba6007a015c5a50bd6179c37840298ba2006a00ac0150026000a006c0150019009e2ea800a8047000401e401d833a007200fc001055d006e0009198802b00040cf40138002196a008c0012bcd003e00091a880170fdc1ef4009812e01f2003c34500190016211804b00f90006003802b000200440198011000a002c075800c800b001c0158001001e004c00a801101c20664004807d000a03ac30386030052058402a931507fe236c00f81e90082111c336400b800e00ac000800f00260054004807d0016001410e86030d02015484283870cf500568409149043a060a009c0ed0023003c004807d000200ac00382a101de003433e80110c0e0582008c00f000200ac00382a103e203bc006867d001201f4005860300aa004c00884b6802710a4086941301490026000802b000e0014007800905420fb402180e101d6066403084230032176498a808106ea129c18694130ed6029c086960d02820b4a004c00f000200ac00580ed096a03bc07481f1001a00640cc806f0026002401383a308520a440b681630596014c326866b02aa3eac72b4013801e0004076802b01de003433e81f102c208443028055008e4a82007c0010056001c00780ed03e207d407781f10b9a06c40268014801f0a8465a83ec800300ac00d8001049e004c00d84b500460c3401580012bfa194c0038043036207a400784b50846115c23380010086003432980590032015c036877501be046c214851725520fac22f922b0469004e03e80230056006c00095fd001a0164003802f037a004c12b80550032180c05d80ed2299004e0de802b0036000401181e9005e01f4afe800d0ca2194c02c800b000a1eec3b687750026117c018802d08ba004401a9575041204cc0ec821b1da2) (q (ReplayFast.packedGroup 3 0x192400140018002001401e400380060052003c00305210016001801300fd000e00180ef0019000e00484ad0006000401e80050fb2001c2fd864100121a7c47888c92969001600385fb000619040028009059600cc0b684a30d3200642544007800600140048037000e00cc0b684a30022065c770827904360884842802d1fc1001e00484ad0006000401e8005001200dc0de81d30022001c1a2819701ca07b404981f304f2060c093815f050e05a459181490c020c0c149400380120014007803708de000400b803d0c96000c1a2803302da128c8a4914f04660a84301919305aa014402a800b005e022a007c0050012) (ReplayFast.packedGroup 0 0x80030045000600080068007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40684 : (runProg 6 (evenMask 217) (s40684,get4 s40684 0) p40684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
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
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h48 h56 h72 h78 h87 h88 h92 h93 h112 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40684 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,Z7500,(R u1 Z3 1)⟩,⟨(R u22 Z1045 22),(R (R Z4912 u14 14) u78 78),(R u22 Z1045 22),(R u22 Z1045 22)⟩,⟨Z1853,(R Z5662 u93 93),Z1853,Z1853⟩,⟨(R u56 Z2640 56),Z6797,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u72 Z173 72),Z3606,Z7618,(R u72 Z173 72)⟩,⟨Z1315,(R (R Z5070 u14 14) u78 78),Z1315,Z1315⟩,⟨(R Z2021 u47 47),Z6016,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u56 Z2841 56),Z6941,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3860,Z7769,(R u65 Z440 65)⟩,⟨Z1424,(R (R Z5163 u14 14) u78 78),Z1424,Z1424⟩,⟨(R u107 Z2234 107),Z6334,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3035 107),Z7081,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4258 u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1597,Z5349,Z1597,Z1597⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6584,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3201,Z7407,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3386,Z7537,(R u65 Z30 65)⟩,⟨(R u22 Z1112 22),Z4944,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1885,(R Z5710 u93 93),Z1885,Z1885⟩,⟨(R Z2679 u120 120),(R Z6839 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z3680,(R Z7694 u92 92),(R u1 Z200 1)⟩,⟨Z1340,(R (R (R Z5103 u14 14) u78 78) u87 87),Z1340,Z1340⟩,⟨(R u48 Z2054 48),Z6070,(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z2893,Z6967,Z2893,Z2893⟩⟩,⟨⟨Z501,Z3883,Z7786,Z501⟩,⟨Z1468,(R (R Z5192 u14 14) u78 78),Z1468,Z1468⟩,⟨(R u43 Z2250 43),Z6397,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3075,Z7144,Z3075,Z3075⟩⟩,⟨⟨Z883,(R Z4426 u93 93),Z883,Z883⟩,⟨(R u16 Z1635 16),Z5415,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2514 113),Z6646,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3237 u47 47),Z7436,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,Z7580,(R u65 Z63 65)⟩,⟨(R Z1169 u24 24),Z4992,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1955,Z5778,Z1955,Z1955⟩,⟨Z2734,Z6862,Z2734,Z2734⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3758,Z7725,(R (R Z298 u78 78) u86 86)⟩,⟨Z1362,(R (R Z5121 u14 14) u78 78),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6120,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2965,Z7002,Z2965,Z2965⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4126 u14 14) u78 78),Z7823,(R u107 Z551 107)⟩,⟨(R u22 Z1530 22),(R Z5234 u87 87),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u45 Z2310 45),Z6436,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3115 45),Z7226,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z960,(R Z4546 u93 93),Z960,Z960⟩,⟨Z1742,(R (R Z5540 u87 87) u93 93),Z1742,Z1742⟩,⟨(R u49 Z2530 49),Z6710,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u48 Z3267 48),Z7454,(R u48 Z3267 48),(R u48 Z3267 48)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3555,Z7598,(R u65 Z117 65)⟩,⟨Z1284,Z5029,Z1284,Z1284⟩,⟨Z1983,Z5972,Z1983,Z1983⟩,⟨Z2787,Z6892,Z2787,Z2787⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3803,(R Z7746 u92 92),(R u88 (R u72 Z382 72) 88)⟩,⟨(R Z1407 u92 92),(R (R (R Z5141 u14 14) u78 78) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2205,Z6206,Z2205,Z2205⟩,⟨Z2989,Z7024,Z2989,Z2989⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4160 u14 14) u78 78),Z7850,(R Z615 u92 92)⟩,⟨Z1577,Z5276,Z1577,Z1577⟩,⟨(R u109 Z2326 109),(R Z6542 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3180,Z7264,Z3180,Z3180⟩⟩,⟨⟨Z1003,Z4640,Z1003,Z1003⟩,⟨Z1782,Z5595,Z1782,Z1782⟩,⟨(R u49 Z2588 49),Z6742,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R u48 Z3283 48),Z7476,(R u48 Z3283 48),(R u48 Z3283 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3337,(R Z7523 u92 92),(R u1 Z18 1)⟩,⟨Z1068,(R (R Z4918 u14 14) u78 78),Z1068,Z1068⟩,⟨Z1862,Z5671,Z1862,Z1862⟩,⟨Z2648,Z6803,Z2648,Z2648⟩⟩,⟨⟨Z177,Z3616,Z7623,Z177⟩,⟨Z1319,(R (R Z5075 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2035,Z6032,Z2035,Z2035⟩,⟨(R u56 Z2846 56),Z6945,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z459,Z3866,Z7773,Z459⟩,⟨Z1428,(R (R Z5169 u14 14) u78 78),Z1428,Z1428⟩,⟨(R u107 Z2238 107),Z6348,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3044 107),Z7103,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R Z4374 u87 87),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1617,Z5360,Z1617,Z1617⟩,⟨(R u49 Z2493 49),Z6592,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3205,(R Z7413 u92 92),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z35,Z3413,Z7543,Z35⟩,⟨(R (R u22 Z1117 22) u24 24),(R Z4966 u87 87),(R (R u22 Z1117 22) u24 24),(R (R u22 Z1117 22) u24 24)⟩,⟨Z1889,(R Z5716 u93 93),Z1889,Z1889⟩,⟨(R u49 Z2694 49),(R Z6846 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3707,Z7699,(R u65 Z226 65)⟩,⟨Z1350,(R (R (R Z5107 u14 14) u78 78) u87 87),Z1350,Z1350⟩,⟨(R u56 Z2061 56),Z6080,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u113 Z2924 113),Z6983,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4050 u14 14) u78 78),Z7790,(R Z508 u78 78)⟩,⟨Z1488,Z5199,Z1488,Z1488⟩,⟨(R u107 Z2271 107),(R Z6410 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3089,(R Z7192 u92 92),Z3089,Z3089⟩⟩,⟨⟨Z923,Z4462,Z923,Z923⟩,⟨(R u16 Z1644 16),(R (R Z5510 u87 87) u93 93),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2518 113),Z6662,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3244,Z7441,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,Z7586,(R u65 Z67 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4999,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z1961,Z5789,Z1961,Z1961⟩,⟨(R u56 Z2748 56),Z6869,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z321 u8 8),Z3762,Z7732,(R Z321 u8 8)⟩,⟨Z1368,(R (R (R Z5127 u14 14) u78 78) u93 93),Z1368,Z1368⟩,⟨Z2169,Z6138,Z2169,Z2169⟩,⟨Z2972,Z7006,Z2972,Z2972⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4138 u14 14) u78 78),Z7833,(R u107 Z558 107)⟩,⟨Z1558,Z5248,Z1558,Z1558⟩,⟨(R u109 Z2314 109),Z6446,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3125 45),Z7244,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z983 u87 87),Z4566,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1768,(R Z5548 u87 87),Z1768,Z1768⟩,⟨(R u113 Z2550 113),Z6717,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3271,Z7458,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,Z7602,(R u65 Z128 65)⟩,⟨(R Z1302 u93 93),Z5044,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z1989,Z5986,Z1989,Z1989⟩,⟨(R u56 Z2796 56),(R Z6907 u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3827,(R Z7750 u92 92),(R u88 (R u72 Z389 72) 88)⟩,⟨(R Z1411 u92 92),(R (R (R Z5147 u14 14) u78 78) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2213 43),Z6296,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2994,Z7030,Z2994,Z2994⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4168 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1581,Z5301,Z1581,Z1581⟩,⟨(R u48 (R u45 Z2330 45) 48),(R Z6552 u92 92),(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,⟨Z3184,Z7282,Z3184,Z3184⟩⟩,⟨⟨(R u88 Z1016 88),Z4688,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u107 Z1815 107),Z5618,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),Z6760,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3297,Z7480,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R Z7529 u92 92),(R u65 Z22 65)⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z4923 u87 87),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1867,Z5679,Z1867,Z1867⟩,⟨Z2664,Z6810,Z2664,Z2664⟩⟩,⟨⟨Z182,Z3632,Z7629,Z182⟩,⟨Z1323,(R (R Z5079 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2044,Z6046,Z2044,Z2044⟩,⟨(R u56 Z2854 56),Z6953,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z483,Z3875,Z7777,Z483⟩,⟨Z1432,(R (R Z5175 u14 14) u78 78),Z1432,Z1432⟩,⟨Z2242,Z6368,Z2242,Z2242⟩,⟨Z3056,(R Z7128 u92 92),Z3056,Z3056⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4383 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z5372 u93 93),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2506 113),Z6600,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3209,Z7417,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3420,Z7554,(R u1 Z39 1)⟩,⟨Z1161,(R Z4976 u87 87),Z1161,Z1161⟩,⟨(R u109 Z1924 109),(R Z5750 u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2713 113),Z6850,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,Z7703,(R u65 Z233 65)⟩,⟨(R Z1354 u92 92),(R (R (R Z5113 u14 14) u78 78) u87 87),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u72 Z2079 72),Z6088,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2942,(R Z6992 u92 92),Z2942,Z2942⟩⟩,⟨⟨Z512,(R Z4068 u87 87),Z7795,Z512⟩,⟨Z1492,Z5207,Z1492,Z1492⟩,⟨(R u107 Z2278 107),Z6418,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3099,Z7200,Z3099,Z3099⟩⟩,⟨⟨(R Z932 u86 86),(R Z4470 u93 93),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u88 Z1660 88),(R Z5524 u87 87),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨Z2522,Z6682,Z2522,Z2522⟩,⟨Z3258,(R Z7445 u92 92),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,(R Z7590 u92 92),(R u65 Z71 65)⟩,⟨Z1257,(R Z5009 u93 93),Z1257,Z1257⟩,⟨Z1967,Z5815,Z1967,Z1967⟩,⟨Z2768,Z6873,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z330 72),Z3767,(R Z7736 u92 92),(R u72 Z330 72)⟩,⟨Z1382,(R (R Z5131 u14 14) u78 78),Z1382,Z1382⟩,⟨Z2178,Z6160,Z2178,Z2178⟩,⟨Z2978,Z7011,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R Z4146 u14 14) u78 78) u93 93),Z7838,(R u16 Z577 16)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),Z5252,(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2318 109),Z6506,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 Z3143 109),(R Z7250 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z988 u87 87),Z4586,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1772,(R Z5556 u87 87),Z1772,Z1772⟩,⟨(R u113 Z2554 113),Z6723,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u56 Z3275 56),Z7464,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨Z161,Z3581,Z7606,Z161⟩,⟨Z1307,(R (R Z5060 u14 14) u78 78),Z1307,Z1307⟩,⟨Z1993,Z5996,Z1993,Z1993⟩,⟨Z2827,Z6932,Z2827,Z2827⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3831,(R Z7759 u92 92),(R (R u72 Z401 72) u80 80)⟩,⟨Z1416,(R (R Z5151 u14 14) u78 78),Z1416,Z1416⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6310 u92 92),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2998,Z7036,Z2998,Z2998⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4184 u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1585,(R Z5328 u87 87),Z1585,Z1585⟩,⟨(R u45 Z2335 45),(R Z6566 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3191,Z7291,Z3191,Z3191⟩⟩,⟨⟨Z1025,Z4732,Z1025,Z1025⟩,⟨(R u107 Z1828 107),Z5635,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2613 113),Z6784,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R (R Z3315 u112 112) u120 120),Z7485,(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,Z7533,(R u65 Z26 65)⟩,⟨(R u22 Z1102 22),Z4936,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1877,Z5695,Z1877,Z1877⟩,⟨Z2674,Z6814,Z2674,Z2674⟩⟩,⟨⟨Z187,Z3639,(R Z7689 u92 92),Z187⟩,⟨Z1327,(R (R Z5085 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2049,(R Z6062 u92 92),Z2049,Z2049⟩,⟨(R u56 (R Z2863 u24 24) 56),Z6962,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨Z489,Z3879,Z7782,Z489⟩,⟨Z1436,(R (R Z5181 u14 14) u78 78),Z1436,Z1436⟩,⟨(R u43 Z2246 43),Z6386,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3068,Z7139,Z3068,Z3068⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4410 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1626,Z5394,Z1626,Z1626⟩,⟨(R u113 Z2510 113),Z6628,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3232 u47 47),Z7421,(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,Z7563,(R u1 Z43 1)⟩,⟨Z1165,Z4981,Z1165,Z1165⟩,⟨(R u109 Z1936 109),Z5755,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2720 113),Z6854,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,Z3733,Z7709,Z247⟩,⟨Z1358,(R (R Z5117 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2102,Z6100,Z2102,Z2102⟩,⟨Z2958,(R Z6997 u92 92),Z2958,Z2958⟩⟩,⟨⟨(R u107 Z542 107),Z4116,Z7816,(R u107 Z542 107)⟩,⟨Z1523,(R Z5225 u87 87),Z1523,Z1523⟩,⟨(R u45 Z2301 45),Z6428,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3103 u92 92),(R Z7217 u92 92),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z941,Z4508,Z941,Z941⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5532 u87 87) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),Z6694,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3263,(R Z7450 u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3531,(R Z7594 u92 92),(R u1 Z91 1)⟩,⟨Z1275,Z5018,Z1275,Z1275⟩,⟨Z1976,Z5956,Z1976,Z1976⟩,⟨(R (R Z2783 u86 86) u120 120),Z6880,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z341,Z3794,(R Z7740 u92 92),Z341⟩,⟨Z1397,(R (R Z5137 u14 14) u78 78),Z1397,Z1397⟩,⟨Z2201,Z6182,Z2201,Z2201⟩,⟨Z2985,Z7018,Z2985,Z2985⟩⟩,⟨⟨Z593,(R (R Z4151 u14 14) u78 78),Z7845,Z593⟩,⟨Z1573,(R Z5267 u93 93),Z1573,Z1573⟩,⟨(R u109 Z2322 109),Z6530,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3171,(R Z7256 u92 92),Z3171,Z3171⟩⟩,⟨⟨Z993,Z4612,Z993,Z993⟩,⟨Z1778,(R Z5586 u87 87),Z1778,Z1778⟩,⟨(R u113 Z2558 113),Z6727,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u56 Z3279 56),Z7469,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨Z165,Z3589,Z7611,Z165⟩,⟨Z1311,(R (R Z5064 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2006,Z6008,Z2006,Z2006⟩,⟨(R (R Z2836 u87 87) u120 120),Z6937,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z423 1),Z3848,(R Z7764 u92 92),(R u1 Z423 1)⟩,⟨Z1420,(R (R Z5157 u14 14) u78 78),Z1420,Z1420⟩,⟨(R u107 Z2229 107),Z6320,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3018 43),Z7073,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z762,Z4220,Z762,Z762⟩,⟨Z1589,(R Z5338 u87 87),Z1589,Z1589⟩,⟨(R u109 Z2363 109),Z6574,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3197,Z7402,Z3197,Z3197⟩⟩,⟨⟨(R u88 Z1034 88),(R (R Z4908 u14 14) u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1840,Z5652,Z1840,Z1840⟩,⟨Z2626,Z6788,Z2626,Z2626⟩,⟨Z3319,Z7493,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,(R Z7512 u92 92),(R u1 Z5 1)⟩,⟨(R u22 Z1046 22),(R (R Z4913 u14 14) u78 78),(R u22 Z1046 22),(R u22 Z1046 22)⟩,⟨Z1856,Z5664,Z1856,Z1856⟩,⟨(R u56 Z2645 56),Z6800,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u72 Z174 72),Z3613,Z7619,(R u72 Z174 72)⟩,⟨Z1316,(R (R Z5071 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2028,Z6022,Z2028,Z2028⟩,⟨(R u56 Z2842 56),Z6942,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,Z7770,(R u65 Z446 65)⟩,⟨Z1425,(R (R Z5164 u14 14) u78 78),Z1425,Z1425⟩,⟨(R u107 Z2235 107),Z6336,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3037 107),Z7086,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z774 u80 80),Z4262,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1604,(R Z5352 u93 93),Z1604,Z1604⟩,⟨(R u48 (R u16 Z2455 16) 48),Z6586,(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,⟨Z3202,Z7408,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3388,Z7538,(R u65 Z31 65)⟩,⟨(R u22 Z1113 22),Z4945,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1886,(R Z5711 u93 93),Z1886,Z1886⟩,⟨(R Z2680 u120 120),(R Z6842 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u1 Z206 1),Z3683,(R Z7695 u92 92),(R u1 Z206 1)⟩,⟨Z1341,(R (R (R (R Z5104 u14 14) u78 78) u87 87) u93 93),Z1341,Z1341⟩,⟨(R u56 Z2055 56),Z6072,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u49 Z2898 49),Z6968,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z505,Z3884,Z7787,Z505⟩,⟨Z1471,(R Z5194 u87 87),Z1471,Z1471⟩,⟨(R u43 Z2251 43),Z6398,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3077,Z7171,Z3077,Z3077⟩⟩,⟨⟨(R u22 Z894 22),Z4448,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u16 Z1637 16),Z5416,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2515 113),Z6654,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3239,Z7438,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,Z7583,(R u65 Z64 65)⟩,⟨(R Z1170 u24 24),Z4993,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1956,Z5786,Z1956,Z1956⟩,⟨(R u56 Z2737 56),Z6863,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z300,Z3759,Z7726,Z300⟩,⟨Z1363,(R (R Z5124 u14 14) u78 78),Z1363,Z1363⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6132 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2968,Z7003,Z2968,Z2968⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4128 u14 14) u78 78),Z7826,(R u107 Z554 107)⟩,⟨Z1532,Z5235,Z1532,Z1532⟩,⟨(R u45 Z2311 45),Z6438,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3117 45),(R Z7238 u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z970,(R Z4548 u93 93),Z970,Z970⟩,⟨Z1754,(R (R Z5541 u87 87) u93 93),Z1754,Z1754⟩,⟨(R u49 Z2531 49),Z6712,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3268,Z7455,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3561,Z7599,(R u65 Z118 65)⟩,⟨Z1290,Z5034,Z1290,Z1290⟩,⟨Z1985,Z5976,Z1985,Z1985⟩,⟨(R u56 Z2790 56),Z6897,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u72 Z383 72),Z3818,(R Z7747 u92 92),(R u72 Z383 72)⟩,⟨(R Z1408 u92 92),(R (R (R Z5142 u14 14) u78 78) u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2206,Z6214,Z2206,Z2206⟩,⟨Z2990,Z7026,Z2990,Z2990⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4162 u14 14) u78 78),Z7851,(R (R Z616 u80 80) u92 92)⟩,⟨Z1578,Z5282,Z1578,Z1578⟩,⟨(R u109 Z2327 109),(R Z6546 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3181,Z7269,Z3181,Z3181⟩⟩,⟨⟨Z1004,Z4644,Z1004,Z1004⟩,⟨Z1784,(R Z5605 u93 93),Z1784,Z1784⟩,⟨(R u49 Z2590 49),Z6751,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R u56 (R u48 Z3284 48) 56),Z7477,(R u56 (R u48 Z3284 48) 56),(R u56 (R u48 Z3284 48) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3341,(R Z7526 u92 92),(R u65 Z19 65)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R Z4919 u14 14) u78 78),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z1863,Z5672,Z1863,Z1863⟩,⟨Z2652,Z6805,Z2652,Z2652⟩⟩,⟨⟨(R u72 Z178 72),Z3618,Z7625,(R u72 Z178 72)⟩,⟨Z1320,(R (R Z5076 u14 14) u78 78),Z1320,Z1320⟩,⟨Z2038,Z6034,Z2038,Z2038⟩,⟨(R u56 Z2848 56),Z6946,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z474,Z3868,Z7774,Z474⟩,⟨Z1429,(R (R Z5170 u14 14) u78 78),Z1429,Z1429⟩,⟨(R u107 Z2239 107),Z6350,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3045 107),Z7104,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(R Z4376 u87 87),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨(R (R Z1619 u87 87) u93 93),Z5362,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2496 49),Z6594,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3206,Z7414,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3415,Z7545,(R u1 Z36 1)⟩,⟨(R (R u22 Z1121 22) u24 24),(R Z4967 u87 87),(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,⟨Z1890,(R Z5722 u93 93),Z1890,Z1890⟩,⟨Z2705,(R Z6847 u92 92),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z227 65),Z3708,Z7700,(R u65 Z227 65)⟩,⟨Z1351,(R (R (R Z5108 u14 14) u78 78) u87 87),Z1351,Z1351⟩,⟨(R u56 (R u48 Z2063 48) 56),Z6082,(R u56 (R u48 Z2063 48) 56),(R u56 (R u48 Z2063 48) 56)⟩,⟨(R u113 Z2928 113),Z6984,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z509,(R (R Z4051 u14 14) u78 78),Z7791,Z509⟩,⟨Z1489,Z5201,Z1489,Z1489⟩,⟨(R u107 Z2272 107),(R Z6412 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3090,Z7193,Z3090,Z3090⟩⟩,⟨⟨Z924,Z4464,Z924,Z924⟩,⟨(R Z1647 u24 24),(R Z5518 u87 87),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u113 Z2519 113),Z6670,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3246,Z7442,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,Z7587,(R u65 Z68 65)⟩,⟨(R (R u88 (R (R Z1249 u86 86) u87 87) 88) u120 120),Z5001,(R (R u88 (R (R Z1249 u86 86) u87 87) 88) u120 120),(R (R u88 (R (R Z1249 u86 86) u87 87) 88) u120 120)⟩,⟨Z1962,Z5793,Z1962,Z1962⟩,⟨(R u56 (R u22 Z2749 22) 56),Z6870,(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩⟩,⟨⟨(R Z322 u8 8),Z3763,(R Z7733 u92 92),(R Z322 u8 8)⟩,⟨Z1369,(R (R Z5128 u14 14) u78 78),Z1369,Z1369⟩,⟨Z2175,Z6140,Z2175,Z2175⟩,⟨Z2973,Z7007,Z2973,Z2973⟩⟩,⟨⟨Z559,(R (R Z4140 u14 14) u78 78),Z7834,Z559⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),Z5249,(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2315 109),Z6448,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3134 109),Z7246,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z984 u87 87),Z4580,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1769,(R Z5549 u87 87),Z1769,Z1769⟩,⟨(R u113 Z2551 113),Z6718,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u56 (R u48 Z3272 48) 56),Z7459,(R u56 (R u48 Z3272 48) 56),(R u56 (R u48 Z3272 48) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3574,Z7603,(R u65 Z130 65)⟩,⟨Z1304,Z5055,Z1304,Z1304⟩,⟨Z1990,(R Z5990 u92 92),Z1990,Z1990⟩,⟨(R u56 Z2797 56),Z6908,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3828,(R Z7754 u92 92),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1412,(R (R Z5148 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u43 Z2214 43),Z6298,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2995,Z7031,Z2995,Z2995⟩⟩,⟨⟨(R u45 Z637 45),(R (R Z4178 u14 14) u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1582,Z5310,Z1582,Z1582⟩,⟨(R u48 (R u45 Z2331 45) 48),(R Z6554 u92 92),(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,⟨Z3185,Z7285,Z3185,Z3185⟩⟩,⟨⟨Z1019,Z4692,Z1019,Z1019⟩,⟨(R u107 Z1818 107),Z5622,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),Z6779,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3303,Z7482,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,(R Z7530 u92 92),(R u65 Z23 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4926 u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1873,Z5685,Z1873,Z1873⟩,⟨Z2668,Z6811,Z2668,Z2668⟩⟩,⟨⟨(R u72 Z184 72),Z3633,Z7631,(R u72 Z184 72)⟩,⟨Z1324,(R (R Z5080 u14 14) u78 78),Z1324,Z1324⟩,⟨Z2046,Z6050,Z2046,Z2046⟩,⟨(R u56 Z2857 56),Z6954,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R Z484 u14 14),Z3876,Z7778,(R Z484 u14 14)⟩,⟨Z1433,(R (R Z5176 u14 14) u78 78),Z1433,Z1433⟩,⟨(R u48 (R u43 Z2243 43) 48),Z6378,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨Z3063,(R Z7132 u92 92),Z3063,Z3063⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4388 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1623 u87 87),Z5375,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2507 113),Z6616,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3210,Z7418,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3434,Z7556,(R u1 Z40 1)⟩,⟨Z1162,(R Z4977 u87 87),Z1162,Z1162⟩,⟨(R u109 Z1925 109),(R Z5751 u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2714 113),Z6851,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3718,Z7704,(R u65 Z237 65)⟩,⟨(R Z1355 u92 92),(R (R (R Z5114 u14 14) u78 78) u87 87),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u72 Z2082 72),Z6090,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2946,(R Z6993 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z522 43),Z4074,Z7796,(R u43 Z522 43)⟩,⟨Z1519,(R Z5222 u87 87),Z1519,Z1519⟩,⟨(R u45 Z2298 45),Z6420,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3100 u92 92),Z7201,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z933,Z4478,Z933,Z933⟩,⟨(R u88 Z1666 88),(R Z5525 u87 87),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u49 Z2523 49),Z6686,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3260,(R Z7447 u92 92),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z87,Z3519,(R Z7591 u92 92),Z87⟩,⟨Z1258,(R Z5011 u93 93),Z1258,Z1258⟩,⟨Z1969,Z5862,Z1969,Z1969⟩,⟨Z2777,Z6874,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z331 72),Z3773,(R Z7737 u92 92),(R u72 Z331 72)⟩,⟨Z1383,(R (R Z5132 u14 14) u78 78),Z1383,Z1383⟩,⟨Z2196,Z6168,Z2196,Z2196⟩,⟨Z2979,Z7012,Z2979,Z2979⟩⟩,⟨⟨Z579,(R (R (R Z4148 u14 14) u78 78) u93 93),Z7839,Z579⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),Z5255,(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2319 109),Z6514,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3145 109),(R Z7251 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z989,Z4592,Z989,Z989⟩,⟨Z1774,(R Z5558 u87 87),Z1774,Z1774⟩,⟨(R u113 Z2555 113),Z6724,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u48 Z3276 48),Z7465,(R u48 Z3276 48),(R u48 Z3276 48)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3582,Z7607,(R Z162 u8 8)⟩,⟨Z1308,(R (R Z5061 u14 14) u78 78),Z1308,Z1308⟩,⟨Z1994,Z6000,Z1994,Z1994⟩,⟨Z2830,Z6933,Z2830,Z2830⟩⟩,⟨⟨Z406,Z3842,(R Z7760 u92 92),Z406⟩,⟨Z1417,(R (R Z5154 u14 14) u78 78),Z1417,Z1417⟩,⟨(R u107 Z2226 107),(R Z6312 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2999,Z7068,Z2999,Z2999⟩⟩,⟨⟨Z724,(R (R Z4186 u14 14) u78 78),Z724,Z724⟩,⟨Z1586,(R (R Z5329 u87 87) u93 93),Z1586,Z1586⟩,⟨(R u45 Z2337 45),(R Z6568 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3193,Z7292,Z3193,Z3193⟩⟩,⟨⟨(R u88 Z1027 88),(R (R Z4904 u14 14) u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u107 Z1830 107),Z5640,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2614 113),Z6785,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7488,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,Z7534,(R u65 Z27 65)⟩,⟨(R u22 Z1103 22),(R Z4938 u87 87),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1879,Z5705,Z1879,Z1879⟩,⟨(R Z2675 u120 120),Z6817,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z191,Z3641,(R Z7691 u92 92),Z191⟩,⟨Z1330,(R (R Z5086 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2050,(R Z6064 u92 92),Z2050,Z2050⟩,⟨(R u56 (R Z2864 u24 24) 56),Z6963,(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩⟩,⟨⟨Z495,Z3880,Z7783,Z495⟩,⟨Z1437,(R (R Z5182 u14 14) u78 78),Z1437,Z1437⟩,⟨(R u48 (R u43 Z2247 43) 48),Z6388,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨Z3070,Z7140,Z3070,Z3070⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4418 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1628 16),Z5401,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2511 113),Z6630,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3234 u47 47),Z7422,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3471,Z7565,(R u1 Z44 1)⟩,⟨Z1166,Z4982,Z1166,Z1166⟩,⟨Z1939,Z5758,Z1939,Z1939⟩,⟨(R u113 Z2725 113),Z6855,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3735,Z7711,(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1359 u92 92),(R (R Z5118 u14 14) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6112,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2959,(R Z6999 u92 92),Z2959,Z2959⟩⟩,⟨⟨(R u107 Z545 107),Z4120,Z7818,(R u107 Z545 107)⟩,⟨(R u22 Z1524 22),(R Z5226 u87 87),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u45 Z2306 45),Z6430,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3104 u92 92),Z7218,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z957,Z4512,Z957,Z957⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5533 u87 87) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),Z6696,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3264,(R Z7451 u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3536,(R Z7595 u92 92),(R u1 Z100 1)⟩,⟨Z1276,Z5021,Z1276,Z1276⟩,⟨Z1979,Z5960,Z1979,Z1979⟩,⟨(R (R Z2784 u86 86) u120 120),Z6882,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨Z344,Z3797,(R Z7743 u92 92),Z344⟩,⟨Z1400,(R (R (R Z5138 u14 14) u78 78) u93 93),Z1400,Z1400⟩,⟨Z2202,(R Z6194 u92 92),Z2202,Z2202⟩,⟨Z2986,Z7021,Z2986,Z2986⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4152 u14 14) u78 78),Z7846,(R (R Z612 u80 80) u92 92)⟩,⟨Z1574,Z5268,Z1574,Z1574⟩,⟨(R u109 Z2323 109),(R Z6534 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3173,Z7257,Z3173,Z3173⟩⟩,⟨⟨Z997,Z4616,Z997,Z997⟩,⟨Z1779,(R Z5587 u93 93),Z1779,Z1779⟩,⟨Z2575,Z6730,Z2575,Z2575⟩,⟨(R u48 Z3280 48),Z7473,(R u48 Z3280 48),(R u48 Z3280 48)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3591,Z7612,(R Z166 u8 8)⟩,⟨Z1312,(R (R Z5065 u14 14) u78 78),Z1312,Z1312⟩,⟨(R Z2017 u47 47),Z6010,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R (R Z2837 u87 87) u120 120),Z6938,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z429,Z3854,(R Z7765 u92 92),Z429⟩,⟨Z1421,(R (R Z5158 u14 14) u78 78),Z1421,Z1421⟩,⟨(R u107 Z2230 107),Z6326,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3028 107),Z7077,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z764,Z4232,Z764,Z764⟩,⟨Z1590,(R Z5339 u87 87),Z1590,Z1590⟩,⟨(R (R Z2381 u78 78) u112 112),Z6578,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3198,Z7404,Z3198,Z3198⟩⟩,⟨⟨(R Z1039 u92 92),(R (R Z4909 u14 14) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1849,(R Z5653 u93 93),Z1849,Z1849⟩,⟨Z2628,Z6789,Z2628,Z2628⟩,⟨Z3320,Z7496,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3328,Z7513,(R u1 Z8 1)⟩,⟨(R u22 Z1050 22),(R (R Z4914 u14 14) u78 78),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z1858,Z5665,Z1858,Z1858⟩,⟨(R u56 Z2646 56),Z6801,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z175,Z3614,Z7620,Z175⟩,⟨Z1317,(R (R Z5072 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2032,Z6026,Z2032,Z2032⟩,⟨(R u56 Z2843 56),Z6943,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z449 65),Z3862,Z7771,(R u65 Z449 65)⟩,⟨Z1426,(R (R Z5165 u14 14) u78 78),Z1426,Z1426⟩,⟨(R u107 Z2236 107),Z6340,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3041 107),(R Z7097 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z775 u80 80),Z4308,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1605,Z5355,Z1605,Z1605⟩,⟨(R u48 (R Z2456 u47 47) 48),Z6588,(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,⟨Z3203,Z7410,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3405,Z7540,(R u65 Z32 65)⟩,⟨(R u22 Z1114 22),Z4946,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1887,(R Z5714 u93 93),Z1887,Z1887⟩,⟨Z2681,(R Z6843 u92 92),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z221 65),Z3684,(R Z7696 u92 92),(R u65 Z221 65)⟩,⟨Z1342,(R (R (R Z5105 u14 14) u78 78) u87 87),Z1342,Z1342⟩,⟨(R u56 (R u48 Z2057 48) 56),Z6074,(R u56 (R u48 Z2057 48) 56),(R u56 (R u48 Z2057 48) 56)⟩,⟨(R u49 Z2902 49),Z6970,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3885,Z7788,(R Z506 u78 78)⟩,⟨Z1477,(R Z5197 u93 93),Z1477,Z1477⟩,⟨(R u43 Z2252 43),Z6400,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3078,Z7189,Z3078,Z3078⟩⟩,⟨⟨(R u22 Z901 22),Z4458,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1638,Z5417,Z1638,Z1638⟩,⟨(R u113 Z2516 113),Z6658,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3241,Z7439,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,Z7584,(R u65 Z65 65)⟩,⟨(R Z1172 u24 24),Z4994,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1959,Z5787,Z1959,Z1959⟩,⟨(R u56 (R u22 Z2738 22) 56),Z6866,(R u56 (R u22 Z2738 22) 56),(R u56 (R u22 Z2738 22) 56)⟩⟩,⟨⟨Z316,Z3760,Z7728,Z316⟩,⟨Z1364,(R (R Z5125 u14 14) u78 78),Z1364,Z1364⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6134,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2970,Z7004,Z2970,Z2970⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4134 u14 14) u78 78) u87 87),Z7828,(R u107 Z556 107)⟩,⟨(R u22 Z1534 22),Z5244,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6440,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u45 Z3119 45),Z7239,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z971,(R Z4550 u93 93),Z971,Z971⟩,⟨Z1755,(R Z5542 u87 87),Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z6714,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u56 Z3269 56),Z7456,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,Z7600,(R u65 Z126 65)⟩,⟨Z1296,Z5035,Z1296,Z1296⟩,⟨Z1986,Z5978,Z1986,Z1986⟩,⟨(R u56 Z2791 56),Z6902,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3823,(R Z7748 u92 92),(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1409 u92 92),(R (R (R Z5145 u14 14) u78 78) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2210 43),Z6218,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2991,Z7027,Z2991,Z2991⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4164 u14 14) u78 78),Z7852,(R (R Z617 u80 80) u92 92)⟩,⟨Z1579,Z5290,Z1579,Z1579⟩,⟨(R u109 Z2328 109),(R Z6549 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3182,Z7271,Z3182,Z3182⟩⟩,⟨⟨Z1005,Z4648,Z1005,Z1005⟩,⟨(R u43 Z1789 43),Z5608,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2591 49),Z6755,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3291,Z7478,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,(R Z7527 u92 92),(R u65 Z20 65)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R Z4920 u14 14) u78 78),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z1864,Z5674,Z1864,Z1864⟩,⟨Z2662,(R Z6808 u92 92),Z2662,Z2662⟩⟩,⟨⟨(R u72 Z179 72),Z3619,Z7626,(R u72 Z179 72)⟩,⟨Z1321,(R (R (R Z5077 u14 14) u78 78) u93 93),Z1321,Z1321⟩,⟨Z2041,Z6042,Z2041,Z2041⟩,⟨(R u56 Z2851 56),(R Z6949 u92 92),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z475,Z3873,Z7775,Z475⟩,⟨Z1430,(R (R Z5171 u14 14) u78 78),Z1430,Z1430⟩,⟨(R u107 Z2240 107),Z6352,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3047,(R Z7118 u92 92),Z3047,Z3047⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R (R Z4378 u87 87) u93 93),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5364 u93 93),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2502 49),Z6596,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3207,Z7415,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,Z7552,(R u1 Z37 1)⟩,⟨Z1159,(R (R Z4968 u87 87) u93 93),Z1159,Z1159⟩,⟨(R u45 Z1892 45),(R Z5723 u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),Z6848,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3710,Z7701,(R u65 Z231 65)⟩,⟨Z1352,(R (R (R Z5109 u14 14) u78 78) u87 87),Z1352,Z1352⟩,⟨(R u56 (R u48 Z2066 48) 56),Z6084,(R u56 (R u48 Z2066 48) 56),(R u56 (R u48 Z2066 48) 56)⟩,⟨(R u113 Z2934 113),Z6986,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4052 u14 14) u78 78),Z7792,(R Z510 u78 78)⟩,⟨Z1490,Z5205,Z1490,Z1490⟩,⟨(R u107 Z2276 107),Z6414,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3092,Z7196,Z3092,Z3092⟩⟩,⟨⟨(R Z930 u86 86),Z4466,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u88 Z1653 88),(R (R Z5521 u87 87) u93 93),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2520 113),Z6674,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3252,Z7443,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,(R Z7588 u92 92),(R u65 Z69 65)⟩,⟨Z1254,(R Z5002 u93 93),Z1254,Z1254⟩,⟨Z1964,Z5794,Z1964,Z1964⟩,⟨(R u56 (R u22 Z2750 22) 56),Z6871,(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3764,(R Z7734 u92 92),(R Z323 u8 8)⟩,⟨Z1371,(R (R Z5129 u14 14) u78 78),Z1371,Z1371⟩,⟨Z2176,Z6148,Z2176,Z2176⟩,⟨Z2975,Z7008,Z2975,Z2975⟩⟩,⟨⟨Z565,(R (R Z4142 u14 14) u78 78),Z7836,Z565⟩,⟨(R (R Z1567 u86 86) u93 93),Z5250,(R (R Z1567 u86 86) u93 93),(R (R Z1567 u86 86) u93 93)⟩,⟨(R u109 Z2316 109),(R Z6494 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3137 109),Z7247,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z985 u87 87),Z4582,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1770,(R Z5550 u87 87),Z1770,Z1770⟩,⟨(R u113 Z2552 113),(R Z6721 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u56 Z3273 56),Z7460,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨Z139,Z3575,Z7604,Z139⟩,⟨(R Z1305 u93 93),(R (R Z5057 u14 14) u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z1991,(R Z5992 u92 92),Z1991,Z1991⟩,⟨Z2807,Z6915,Z2807,Z2807⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3829,(R Z7755 u92 92),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1414,(R (R Z5149 u14 14) u78 78),Z1414,Z1414⟩,⟨(R u43 Z2222 43),Z6300,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2996,Z7033,Z2996,Z2996⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4180 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1583,Z5311,Z1583,Z1583⟩,⟨(R u48 (R u45 Z2332 45) 48),(R Z6556 u92 92),(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,⟨Z3186,Z7288,Z3186,Z3186⟩⟩,⟨⟨(R u88 Z1021 88),Z4724,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u107 Z1819 107),Z5629,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),Z6780,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R (R Z3311 u112 112) u120 120),Z7483,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,Z7531,(R u65 Z24 65)⟩,⟨(R u22 Z1100 22),Z4929,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1875,Z5686,Z1875,Z1875⟩,⟨Z2669,Z6812,Z2669,Z2669⟩⟩,⟨⟨(R u72 Z185 72),Z3635,Z7632,(R u72 Z185 72)⟩,⟨Z1325,(R (R Z5081 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2047,Z6052,Z2047,Z2047⟩,⟨(R u56 Z2861 56),Z6960,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R Z485 u14 14),Z3877,Z7779,(R Z485 u14 14)⟩,⟨Z1434,(R (R Z5177 u14 14) u78 78),Z1434,Z1434⟩,⟨(R u43 Z2244 43),Z6382,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3065,Z7137,Z3065,Z3065⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4392 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5382,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2508 113),Z6618,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3211,Z7419,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,Z7557,(R u1 Z41 1)⟩,⟨Z1163,Z4979,Z1163,Z1163⟩,⟨(R u109 Z1930 109),Z5753,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2718 113),Z6852,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3719,Z7706,(R u65 Z239 65)⟩,⟨(R Z1356 u92 92),(R (R Z5115 u14 14) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u72 Z2088 72),Z6092,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2949,(R Z6994 u92 92),Z2949,Z2949⟩⟩,⟨⟨(R u43 Z528 43),Z4076,Z7803,(R u43 Z528 43)⟩,⟨Z1520,(R Z5223 u87 87),Z1520,Z1520⟩,⟨(R u45 Z2299 45),Z6422,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3101 u92 92),Z7206,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R Z934 u86 86),Z4480,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R (R Z1674 u80 80) u92 92),(R Z5529 u87 87),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u49 Z2524 49),Z6688,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3261,(R Z7448 u92 92),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z88,Z3524,(R Z7592 u92 92),Z88⟩,⟨Z1266,Z5013,Z1266,Z1266⟩,⟨Z1972,Z5872,Z1972,Z1972⟩,⟨(R Z2781 u120 120),Z6877,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z333 72),Z3774,(R Z7738 u92 92),(R u72 Z333 72)⟩,⟨Z1385,(R (R Z5135 u14 14) u78 78),Z1385,Z1385⟩,⟨Z2197,Z6174,Z2197,Z2197⟩,⟨Z2983,Z7013,Z2983,Z2983⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4149 u14 14) u78 78),Z7841,(R u16 Z582 16)⟩,⟨(R (R Z1571 u78 78) u86 86),Z5257,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u109 Z2320 109),Z6518,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,(R Z7253 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z991,Z4596,Z991,Z991⟩,⟨Z1775,(R Z5584 u87 87),Z1775,Z1775⟩,⟨(R u113 Z2556 113),Z6725,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3277,Z7466,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3585,Z7608,(R Z163 u8 8)⟩,⟨Z1309,(R (R (R Z5062 u14 14) u78 78) u93 93),Z1309,Z1309⟩,⟨Z1995,Z6005,Z1995,Z1995⟩,⟨(R Z2834 u120 120),Z6935,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3843,(R Z7761 u92 92),(R u1 Z414 1)⟩,⟨Z1418,(R (R Z5155 u14 14) u78 78),Z1418,Z1418⟩,⟨(R u107 Z2227 107),Z6314,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3005 43),Z7069,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4188 u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1587,(R Z5330 u87 87),Z1587,Z1587⟩,⟨(R u109 Z2360 109),Z6570,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3195,Z7398,Z3195,Z3195⟩⟩,⟨⟨(R u88 Z1028 88),(R (R Z4905 u14 14) u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1833,Z5650,Z1833,Z1833⟩,⟨(R u113 Z2616 113),Z6786,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3317,(R Z7491 u92 92),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3382,Z7535,(R u65 Z28 65)⟩,⟨(R u22 Z1104 22),Z4939,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1882,Z5706,Z1882,Z1882⟩,⟨(R Z2676 u120 120),Z6830,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z194,Z3654,(R Z7692 u92 92),Z194⟩,⟨Z1338,(R (R Z5087 u14 14) u78 78),Z1338,Z1338⟩,⟨(R u48 Z2051 48),Z6066,(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨(R u56 (R Z2865 u24 24) 56),Z6965,(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩⟩,⟨⟨Z499,Z3881,Z7784,Z499⟩,⟨Z1439,(R (R Z5190 u14 14) u78 78),Z1439,Z1439⟩,⟨(R u48 (R u43 Z2248 43) 48),Z6392,(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,⟨Z3073,Z7141,Z3073,Z3073⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4422,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1631 16),Z5402,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2512 113),Z6634,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3235 u47 47),(R Z7434 u92 92),(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3472,(R Z7578 u92 92),(R u1 Z45 1)⟩,⟨Z1167,Z4988,Z1167,Z1167⟩,⟨Z1943,Z5771,Z1943,Z1943⟩,⟨(R u113 Z2726 113),Z6857,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3737,Z7719,(R u72 Z277 72)⟩,⟨Z1360,(R (R Z5119 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6116,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2961,(R Z7000 u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4122 u14 14) u78 78),Z7819,(R u107 Z547 107)⟩,⟨Z1526,(R Z5228 u87 87),Z1526,Z1526⟩,⟨(R u45 Z2307 45),Z6432,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3105,Z7219,Z3105,Z3105⟩⟩,⟨⟨Z958,(R Z4514 u93 93),Z958,Z958⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5535 u87 87) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),Z6698,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3265,(R Z7452 u92 92),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,(R Z7596 u92 92),(R u1 Z104 1)⟩,⟨Z1278,Z5022,Z1278,Z1278⟩,⟨Z1981,Z5962,Z1981,Z1981⟩,⟨(R Z2785 u86 86),Z6886,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R Z352 u87 87),Z3799,(R Z7744 u92 92),(R Z352 u87 87)⟩,⟨Z1401,(R (R (R Z5139 u14 14) u78 78) u93 93),Z1401,Z1401⟩,⟨Z2203,Z6198,Z2203,Z2203⟩,⟨Z2987,Z7022,Z2987,Z2987⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4154 u14 14) u78 78),Z7848,(R Z613 u80 80)⟩,⟨Z1575,Z5269,Z1575,Z1575⟩,⟨(R u109 Z2324 109),(R Z6536 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3176,Z7261,Z3176,Z3176⟩⟩,⟨⟨Z998,Z4620,Z998,Z998⟩,⟨Z1780,Z5588,Z1780,Z1780⟩,⟨(R u49 Z2576 49),Z6733,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u56 (R u48 Z3281 48) 56),Z7474,(R u56 (R u48 Z3281 48) 56),(R u56 (R u48 Z3281 48) 56)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3595,Z7614,(R Z167 u8 8)⟩,⟨Z1313,(R (R Z5066 u14 14) u78 78),Z1313,Z1313⟩,⟨(R Z2018 u47 47),Z6012,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R Z2838 u87 87) u120 120),Z6939,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3858,(R Z7767 u92 92),(R u65 Z434 65)⟩,⟨Z1422,(R (R Z5159 u14 14) u78 78),Z1422,Z1422⟩,⟨(R u107 Z2232 107),Z6328,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3031 107),Z7078,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z767,Z4246,Z767,Z767⟩,⟨Z1591,Z5340,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6580,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3199,Z7405,Z3199,Z3199⟩⟩,⟨⟨Z1042,(R (R (R Z4910 u14 14) u78 78) u93 93),Z1042,Z1042⟩,⟨Z1850,(R Z5655 u93 93),Z1850,Z1850⟩,⟨(R u56 Z2633 56),Z6792,(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3322,Z7497,Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3333,(R Z7522 u92 92),(R u1 Z9 1)⟩,⟨(R u22 Z1051 22),(R (R Z4915 u14 14) u78 78),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1859,Z5669,Z1859,Z1859⟩,⟨(R u56 Z2647 56),Z6802,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z176,Z3615,Z7622,Z176⟩,⟨Z1318,(R (R (R Z5074 u14 14) u78 78) u87 87),Z1318,Z1318⟩,⟨Z2034,Z6028,Z2034,Z2034⟩,⟨(R u56 Z2845 56),Z6944,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z455,Z3863,Z7772,Z455⟩,⟨Z1427,(R (R Z5166 u14 14) u78 78),Z1427,Z1427⟩,⟨(R u107 Z2237 107),Z6346,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3042 107),Z7098,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z776,(R Z4370 u87 87),Z776,Z776⟩,⟨Z1608,Z5357,Z1608,Z1608⟩,⟨(R u49 Z2490 49),Z6590,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3204,Z7412,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,Z7541,(R u65 Z34 65)⟩,⟨(R u22 Z1115 22),Z4949,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1888,(R Z5715 u93 93),Z1888,Z1888⟩,⟨(R u49 Z2688 49),(R Z6844 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3686,Z7697,(R u65 Z225 65)⟩,⟨Z1343,(R (R (R Z5106 u14 14) u78 78) u87 87),Z1343,Z1343⟩,⟨(R u48 Z2060 48),Z6078,(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨(R u113 Z2921 113),(R Z6982 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3886,Z7789,(R Z507 u78 78)⟩,⟨Z1487,Z5198,Z1487,Z1487⟩,⟨(R u107 Z2270 107),Z6406,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3083,Z7191,Z3083,Z3083⟩⟩,⟨⟨Z907,Z4460,Z907,Z907⟩,⟨(R u16 Z1641 16),(R Z5509 u87 87),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2517 113),Z6660,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3242,Z7440,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3496,Z7585,(R u65 Z66 65)⟩,⟨Z1174,Z4996,Z1174,Z1174⟩,⟨Z1960,Z5788,Z1960,Z1960⟩,⟨(R u56 Z2746 56),Z6867,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z320,Z3761,Z7729,Z320⟩,⟨Z1365,(R (R Z5126 u14 14) u78 78),Z1365,Z1365⟩,⟨Z2155,Z6136,Z2155,Z2155⟩,⟨Z2971,Z7005,Z2971,Z2971⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4136 u14 14) u78 78) u87 87),Z7829,(R u107 Z557 107)⟩,⟨(R u22 Z1537 22),(R Z5247 u93 93),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u109 Z2313 109),Z6442,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3121 45),Z7242,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z982,Z4563,Z982,Z982⟩,⟨Z1756,(R Z5544 u87 87),Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z6716,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u48 Z3270 48),Z7457,(R u48 Z3270 48),(R u48 Z3270 48)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,Z7601,(R u65 Z127 65)⟩,⟨(R Z1301 u93 93),Z5041,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z1988,Z5980,Z1988,Z1988⟩,⟨(R u56 Z2795 56),Z6906,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u72 Z386 72),Z3826,(R Z7749 u92 92),(R u72 Z386 72)⟩,⟨(R Z1410 u92 92),(R (R (R Z5146 u14 14) u78 78) u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2212 43),Z6230,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2993,Z7029,Z2993,Z2993⟩⟩,⟨⟨Z618,(R (R Z4166 u14 14) u78 78),Z618,Z618⟩,⟨Z1580,Z5300,Z1580,Z1580⟩,⟨Z2329,(R Z6550 u92 92),Z2329,Z2329⟩,⟨Z3183,Z7279,Z3183,Z3183⟩⟩,⟨⟨Z1009,Z4684,Z1009,Z1009⟩,⟨(R u43 Z1802 43),Z5614,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2602 113),Z6758,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3294,Z7479,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R Z7528 u92 92),(R u65 Z21 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z4921,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1866,Z5678,Z1866,Z1866⟩,⟨Z2663,Z6809,Z2663,Z2663⟩⟩,⟨⟨Z181,Z3620,Z7627,Z181⟩,⟨Z1322,(R (R Z5078 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2043,Z6044,Z2043,Z2043⟩,⟨(R u56 Z2852 56),Z6950,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z480 u14 14),Z3874,Z7776,(R Z480 u14 14)⟩,⟨Z1431,(R (R Z5172 u14 14) u78 78),Z1431,Z1431⟩,⟨(R u107 Z2241 107),Z6366,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3052,Z7119,Z3052,Z3052⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z4382 u87 87),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R Z1621 u93 93),(R Z5370 u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2505 49),Z6598,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3208,Z7416,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3418,Z7553,(R u1 Z38 1)⟩,⟨Z1160,(R Z4969 u87 87),Z1160,Z1160⟩,⟨(R u109 Z1918 109),(R Z5724 u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2712 113),Z6849,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3713,Z7702,(R u65 Z232 65)⟩,⟨Z1353,(R (R (R Z5112 u14 14) u78 78) u87 87),Z1353,Z1353⟩,⟨Z2076,Z6086,Z2076,Z2076⟩,⟨(R u113 Z2937 113),Z6988,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z511 u78 78),Z4056,Z7793,(R Z511 u78 78)⟩,⟨Z1491,Z5206,Z1491,Z1491⟩,⟨(R u107 Z2277 107),Z6416,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3095,Z7198,Z3095,Z3095⟩⟩,⟨⟨(R Z931 u86 86),Z4468,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1655,(R Z5522 u87 87),Z1655,Z1655⟩,⟨(R u113 Z2521 113),Z6676,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3255,(R Z7444 u92 92),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3503,(R Z7589 u92 92),(R u65 Z70 65)⟩,⟨Z1255,(R Z5003 u93 93),Z1255,Z1255⟩,⟨Z1966,Z5796,Z1966,Z1966⟩,⟨(R u22 Z2754 22),Z6872,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u72 Z328 72),Z3765,(R Z7735 u92 92),(R u72 Z328 72)⟩,⟨Z1381,(R (R Z5130 u14 14) u78 78),Z1381,Z1381⟩,⟨Z2177,Z6152,Z2177,Z2177⟩,⟨Z2976,Z7009,Z2976,Z2976⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4144 u14 14) u78 78),Z7837,(R u16 Z576 16)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5251,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2317 109),Z6498,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3139 109),(R Z7248 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z986,Z4584,Z986,Z986⟩,⟨Z1771,(R Z5552 u87 87),Z1771,Z1771⟩,⟨(R u113 Z2553 113),Z6722,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u48 Z3274 48),Z7463,(R u48 Z3274 48),(R u48 Z3274 48)⟩⟩⟩,⟨⟨⟨Z141,Z3579,Z7605,Z141⟩,⟨(R Z1306 u93 93),(R (R (R Z5059 u14 14) u78 78) u87 87),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z1992,Z5994,Z1992,Z1992⟩,⟨Z2813,Z6916,Z2813,Z2813⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3830,(R Z7756 u92 92),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1415,(R (R Z5150 u14 14) u78 78),Z1415,Z1415⟩,⟨(R u43 Z2224 43),Z6306,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2997,Z7035,Z2997,Z2997⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4182 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1584,(R Z5327 u87 87),Z1584,Z1584⟩,⟨(R u45 Z2334 45),(R Z6562 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3189,Z7289,Z3189,Z3189⟩⟩,⟨⟨(R u88 Z1022 88),Z4730,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u107 Z1827 107),Z5630,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2612 113),(R Z6783 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R (R Z3314 u112 112) u120 120),Z7484,(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,Z7532,(R u65 Z25 65)⟩,⟨(R u22 Z1101 22),Z4935,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1876,Z5690,Z1876,Z1876⟩,⟨Z2670,Z6813,Z2670,Z2670⟩⟩,⟨⟨(R u72 Z186 72),Z3637,(R Z7688 u92 92),(R u72 Z186 72)⟩,⟨Z1326,(R (R Z5082 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2048,Z6058,Z2048,Z2048⟩,⟨(R u56 (R Z2862 u24 24) 56),(R Z6961 u92 92),(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩⟩,⟨⟨Z488,Z3878,Z7781,Z488⟩,⟨Z1435,(R (R Z5180 u14 14) u78 78),Z1435,Z1435⟩,⟨(R u43 Z2245 43),Z6384,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3067,Z7138,Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4400 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1625,Z5387,Z1625,Z1625⟩,⟨(R u113 Z2509 113),Z6620,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3220,Z7420,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,Z7560,(R u1 Z42 1)⟩,⟨Z1164,(R Z4980 u93 93),Z1164,Z1164⟩,⟨(R u109 Z1931 109),Z5754,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2719 113),Z6853,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z244,Z3722,Z7708,Z244⟩,⟨(R Z1357 u92 92),(R (R (R Z5116 u14 14) u78 78) u93 93),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R Z2096 u112 112) u120 120),Z6094,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2950,(R Z6996 u92 92),Z2950,Z2950⟩⟩,⟨⟨(R u43 Z531 43),Z4100,Z7805,(R u43 Z531 43)⟩,⟨(R u22 Z1521 22),(R (R Z5224 u87 87) u93 93),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2300 45),Z6426,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3102 u92 92),Z7216,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z936,Z4484,Z936,Z936⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5531 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),Z6692,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3262,(R Z7449 u92 92),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,(R Z7593 u92 92),(R u1 Z89 1)⟩,⟨Z1267,Z5015,Z1267,Z1267⟩,⟨Z1975,Z5954,Z1975,Z1975⟩,⟨(R (R Z2782 u86 86) u120 120),Z6878,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z335 72),Z3793,(R Z7739 u92 92),(R u72 Z335 72)⟩,⟨Z1386,(R (R Z5136 u14 14) u78 78),Z1386,Z1386⟩,⟨Z2200,Z6178,Z2200,Z2200⟩,⟨Z2984,Z7016,Z2984,Z2984⟩⟩,⟨⟨Z589,(R (R Z4150 u14 14) u78 78),Z7844,Z589⟩,⟨Z1572,(R Z5258 u93 93),Z1572,Z1572⟩,⟨(R u109 Z2321 109),Z6526,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3169,(R Z7255 u92 92),Z3169,Z3169⟩⟩,⟨⟨Z992,Z4600,Z992,Z992⟩,⟨Z1777,(R Z5585 u87 87),Z1777,Z1777⟩,⟨(R u113 Z2557 113),Z6726,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u56 (R u48 Z3278 48) 56),Z7467,(R u56 (R u48 Z3278 48) 56),(R u56 (R u48 Z3278 48) 56)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3586,Z7609,(R Z164 u8 8)⟩,⟨Z1310,(R (R Z5063 u14 14) u78 78),Z1310,Z1310⟩,⟨Z1996,Z6006,Z1996,Z1996⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z6936 u92 92),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z420 1),Z3847,(R Z7762 u92 92),(R u1 Z420 1)⟩,⟨Z1419,(R (R Z5156 u14 14) u78 78),Z1419,Z1419⟩,⟨(R u107 Z2228 107),Z6316,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3009 43),(R Z7072 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z750 u47 47),(R Z4200 u87 87),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1588,(R Z5337 u87 87),Z1588,Z1588⟩,⟨(R u109 Z2361 109),Z6572,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3196,(R Z7401 u92 92),Z3196,Z3196⟩⟩,⟨⟨Z1031,(R (R (R Z4907 u14 14) u78 78) u87 87),Z1031,Z1031⟩,⟨Z1837,Z5651,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z6787,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3318,Z7492,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3385,Z7536,(R u65 Z29 65)⟩,⟨(R u22 Z1105 22),Z4943,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1884,(R Z5708 u93 93),Z1884,Z1884⟩,⟨(R Z2677 u120 120),Z6833,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z3672,(R Z7693 u92 92),(R u1 Z195 1)⟩,⟨Z1339,(R (R (R Z5102 u14 14) u78 78) u87 87),Z1339,Z1339⟩,⟨(R u56 Z2052 56),Z6068,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 (R Z2866 u24 24) 56),Z6966,(R u56 (R Z2866 u24 24) 56),(R u56 (R Z2866 u24 24) 56)⟩⟩,⟨⟨Z500,Z3882,Z7785,Z500⟩,⟨Z1467,(R (R Z5191 u14 14) u78 78),Z1467,Z1467⟩,⟨(R u48 (R u43 Z2249 43) 48),Z6394,(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨Z3074,Z7142,Z3074,Z3074⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4424,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1632,Z5405,Z1632,Z1632⟩,⟨(R u113 Z2513 113),Z6638,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3236 u47 47),Z7435,(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,Z7579,(R u65 Z62 65)⟩,⟨Z1168,(R Z4991 u93 93),Z1168,Z1168⟩,⟨Z1950,Z5773,Z1950,Z1950⟩,⟨Z2731,Z6858,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z286 72),Z3756,Z7723,(R u72 Z286 72)⟩,⟨Z1361,(R (R Z5120 u14 14) u78 78),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6118,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2962,Z7001,Z2962,Z2962⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4124 u14 14) u78 78),Z7822,(R u107 Z548 107)⟩,⟨(R u22 Z1528 22),(R Z5233 u87 87),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u45 Z2309 45),Z6434,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3108 45),Z7225,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z959,(R Z4544 u93 93),Z959,Z959⟩,⟨Z1731,(R (R Z5539 u87 87) u93 93),Z1731,Z1731⟩,⟨(R u49 Z2529 49),Z6700,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u56 Z3266 56),Z7453,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3553,Z7597,(R u65 Z115 65)⟩,⟨Z1283,Z5026,Z1283,Z1283⟩,⟨Z1982,Z5970,Z1982,Z1982⟩,⟨(R (R Z2786 u86 86) u120 120),Z6888,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z380 72),Z3800,(R Z7745 u92 92),(R u72 Z380 72)⟩,⟨Z1403,(R (R (R Z5140 u14 14) u78 78) u93 93),Z1403,Z1403⟩,⟨Z2204,Z6204,Z2204,Z2204⟩,⟨Z2988,Z7023,Z2988,Z2988⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4156 u14 14) u78 78),Z7849,(R (R Z614 u80 80) u92 92)⟩,⟨Z1576,Z5270,Z1576,Z1576⟩,⟨(R u109 Z2325 109),(R Z6540 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3179,Z7263,Z3179,Z3179⟩⟩,⟨⟨Z999,Z4624,Z999,Z999⟩,⟨Z1781,Z5590,Z1781,Z1781⟩,⟨(R u49 Z2579 49),Z6739,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u56 Z3282 56),Z7475,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3596,Z7617,(R u72 Z172 72)⟩,⟨Z1314,(R (R Z5067 u14 14) u78 78),Z1314,Z1314⟩,⟨(R Z2020 u47 47),Z6014,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z2839 u87 87),Z6940,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z437 65),Z3859,(R Z7768 u92 92),(R u65 Z437 65)⟩,⟨Z1423,(R (R Z5162 u14 14) u78 78),Z1423,Z1423⟩,⟨(R u107 Z2233 107),Z6332,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3033 107),Z7079,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z772 u80 80),Z4248,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1592,Z5343,Z1592,Z1592⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6582,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3200,Z7406,Z3200,Z3200⟩⟩,⟨⟨(R u22 Z1044 22),(R (R Z4911 u14 14) u78 78),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1851,(R Z5660 u93 93),Z1851,Z1851⟩,⟨(R u56 Z2639 56),(R Z6796 u92 92),(R u56 Z2639 56),(R u56 Z2639 56)⟩,⟨Z3324,Z7498,Z3324,Z3324⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40684 ok40684)
