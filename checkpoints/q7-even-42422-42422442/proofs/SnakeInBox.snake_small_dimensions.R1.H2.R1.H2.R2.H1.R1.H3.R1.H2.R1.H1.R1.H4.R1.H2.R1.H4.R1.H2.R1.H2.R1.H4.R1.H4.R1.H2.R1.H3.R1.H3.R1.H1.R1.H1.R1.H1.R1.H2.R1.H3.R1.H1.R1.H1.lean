import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s37133 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 7674701293364533772296) (lf 57349)) (node (lf 31339370061861) (lf 136352529055840) (lf 8707908142365311565886) (lf 31339370061861)) (node (lf 8707800064226900869260) (lf 1144008874627416104) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127393965) (lf 9150539922645040398388) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 6198790635083801870468) (lf 3473761) (lf 81367618945044) (lf 6198790635083801870468)) (node (lf 26941189333009) (lf 864790094165737488) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704738771141) (lf 9371900844932887904296) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 139650862661690) (lf 16443662515) (lf 16443662515))) (node (node (lf 5435957261) (lf 1080971122617221136) (lf 801731997163995174) (lf 5435957261)) (node (lf 34638307680279) (lf 9298275985030361579536) (lf 34638307680279) (lf 34638307680279)) (node (lf 8389369941) (lf 1117005968829251662) (lf 8389369941) (lf 8389369941)) (node (lf 136905775554793) (lf 927853678659469384) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 499733) (lf 1080971125033140276) (lf 1062953972912341040) (lf 499733)) (node (lf 1663171) (lf 83567716024344) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 927853678659469358) (lf 16040911047) (lf 16040911047)) (node (lf 141304358969585) (lf 140751649685542) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 872488965) (lf 3391803) (lf 747674507715854348) (lf 872488965)) (node (lf 127554691580068) (lf 684626312090026000) (lf 8781713156148537688168) (lf 127554691580068)) (node (lf 131405666967695) (lf 7600869298665473605672) (lf 131405666967695) (lf 131405666967695)) (node (lf 110621361578709332567834670) (lf 100062001053750) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 13624254603) (lf 3309933) (lf 1153029266679037972) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 9297978747454954586128) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 974871) (lf 11543511086) (lf 974871) (lf 974871)) (node (lf 68727329169461) (lf 1135020364117164090) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1204243) (lf 107212585041944) (lf 1071947978161750054) (lf 1204243)) (node (lf 66524279136309) (lf 810742501127651352) (lf 66524279136309) (lf 66524279136309)) (node (lf 876647) (lf 819754091852234798) (lf 876647) (lf 876647)) (node (lf 8255266875) (lf 1144050653250650184) (lf 8255266875) (lf 8255266875))) (node (node (lf 319523) (lf 13087014970) (lf 1062947375842558002) (lf 319523)) (node (lf 6912811079) (lf 1135012669415194648) (lf 6912811079) (lf 6912811079)) (node (lf 132506789404841) (lf 136347495694382) (lf 132506789404841) (lf 132506789404841)) (node (lf 3252619) (lf 17180549180) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 1153049057351761932) (lf 13221666949)) (node (lf 95119232770189) (lf 7527028265980833103888) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 92363809046568) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144045712696983758) (lf 1080963973643829302) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 112711552835717) (lf 3408249) (lf 140748494602276) (lf 112711552835717)) (node (lf 33538661834773) (lf 1080969473349779472) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120901705) (lf 1135007173199233078) (lf 8120901705) (lf 8120901705)) (node (lf 139104664461493) (lf 113262583201864) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117108257235091) (lf 1144021519011135528) (lf 93462515351594) (lf 117108257235091)) (node (lf 94902964506261946789871642) (lf 83567715926040) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315726437) (lf 954863182198259758) (lf 7315726437) (lf 7315726437)) (node (lf 139105067245805) (lf 9298113889528636407886) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1026919682631073957) (lf 138551552901244) (lf 1044949469739221048) (lf 1026919682631073957)) (node (lf 1663051) (lf 7822347312344609701912) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 105565196337204) (lf 7449960491) (lf 7449960491)) (node (lf 3424531) (lf 1153011673687425032) (lf 3424531) (lf 3424531)))) (node (node (node (lf 40133852209159) (lf 3424597) (lf 882783596854083598) (lf 40133852209159)) (node (lf 61026184060967) (lf 1135001673762045968) (lf 61026184060967) (lf 61026184060967)) (node (lf 132505178579089) (lf 92365419773992) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107241) (lf 1135007169977778230) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892722831) (lf 3408255) (lf 140748494700580) (lf 13892722831)) (node (lf 93091568025198314593337364) (lf 7822347307946563190800) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810635) (lf 136352328155256) (lf 1810635) (lf 1810635)) (node (lf 16712130743) (lf 1080977173152399438) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677893641) (lf 13087801390) (lf 4026990640) (lf 1677893641)) (node (lf 12953575607) (lf 8855247886883911794712) (lf 12953575607) (lf 12953575607)) (node (lf 15906676901) (lf 12885491758) (lf 15906676901) (lf 15906676901)) (node (lf 141304358985967) (lf 9372062998708729348180) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 100066833784966) (lf 954876383787122766) (lf 140750642249788) (lf 100066833784966)) (node (lf 59928820162629) (lf 9372026936926361485336) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788193594314408036) (lf 954862082686779444) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326245) (lf 1044909887320358920) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3227955) (lf 8781587002582412951560) (lf 1106053)) (node (lf 57728185999397) (lf 139651063988320) (lf 8560226106682844512324) (lf 57728185999397)) (node (lf 1695823) (lf 92363808948264) (lf 1695823) (lf 1695823)) (node (lf 9298240007368015970476) (lf 1116991671688233012) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 756688309946753158) (lf 3162467) (lf 1153019371074240532) (lf 756688309946753158)) (node (lf 1369121227842846736) (lf 810727104206766096) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9003002018649834406036) (lf 1144006672785342504) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 131948912115770) (lf 2007157) (lf 2007157))) (node (node (lf 5436219409) (lf 107213927677976) (lf 91263492096038) (lf 5436219409)) (node (lf 93696104730989123407757334) (lf 756688303369289752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1024093) (lf 1117009267364134996) (lf 1024093) (lf 1024093)) (node (lf 141303956185305) (lf 1080977167783411784) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12819062927) (lf 107214597996598) (lf 1071971067906097200) (lf 12819062927)) (node (lf 55531042086981) (lf 83569326637080) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266164902) (lf 954876376337989678) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224751809) (lf 127557509644336) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483134469) (lf 3178813) (lf 1153014972490792972) (lf 2483134469)) (node (lf 127554691563656) (lf 684626314640162832) (lf 127554691563656) (lf 127554691563656)) (node (lf 936862535504150670) (lf 9150395800859894513704) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140203907735787) (lf 1144014369366425654) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11476885643) (lf 3244399) (lf 1153052356423565332) (lf 11476885643)) (node (lf 133602810945683) (lf 927820693310488592) (lf 133602810945683) (lf 133602810945683)) (node (lf 2023641) (lf 139649520484398) (lf 2023641) (lf 2023641)) (node (lf 139104933028083) (lf 1117009263874179130) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013707411) (lf 1144021517937393688) (lf 8560145025396877279270) (lf 12013707411)) (node (lf 31339638497305) (lf 94568201125912) (lf 31339638497305) (lf 31339638497305)) (node (lf 106994141370981130044981282) (lf 918833285130780718) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17114816755) (lf 954875277631717452) (lf 17114816755) (lf 17114816755))) (node (node (lf 10773348927599102173218) (lf 13087801416) (lf 9002866889763781591090) (lf 10773348927599102173218)) (node (lf 13893165191) (lf 83569326751768) (lf 13893165191) (lf 13893165191)) (node (lf 136904835899561) (lf 1135043453861691438) (lf 136904835899561) (lf 136904835899561)) (node (lf 3416479) (lf 1071984262045827155) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617319431) (lf 3293515) (lf 747675607495917582) (lf 2617319431)) (node (lf 95119165653132) (lf 9150341744470226436112) (lf 95119165653132) (lf 95119165653132)) (node (lf 62127843418185) (lf 92365419659304) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946225) (lf 9298077847537477845046) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918828891648401546) (lf 3506553) (lf 1153019372147982372) (lf 918828891648401546)) (node (lf 64324987412501) (lf 918813493921644560) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368537) (lf 113261241024570) (lf 14564368537) (lf 14564368537)) (node (lf 9298276040563618382004) (lf 136352327729224) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 117110136316053) (lf 13087637576) (lf 936842186350624810) (lf 117110136316053)) (node (lf 94905178124557991190806554) (lf 1080947480969199640) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7852630117) (lf 1135007169977434158) (lf 7852630117) (lf 7852630117)) (node (lf 9445872513900345131228) (lf 1144027563506270286) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368103) (lf 116561319460936) (lf 140753058463800) (lf 1368103)) (node (lf 7181295691) (lf 9371873814539030609944) (lf 7181295691) (lf 7181295691)) (node (lf 15906726091) (lf 1116991671687921716) (lf 15906726091) (lf 15906726091)) (node (lf 3391773) (lf 747672308961034248) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79790579942186610048679940) (lf 3359063) (lf 1071934784022216718) (lf 79790579942186610048679940)) (node (lf 34637770743847) (lf 79168729890832) (lf 34637770743847) (lf 34637770743847)) (node (lf 131955422757008) (lf 1144006672785145896) (lf 131955422757008) (lf 131955422757008)) (node (lf 132507192074449) (lf 9372026953419035902006) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1187857) (lf 3539327) (lf 765703200144965670) (lf 1187857)) (node (lf 134702322458773) (lf 9371873810140984098832) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 116559775957064) (lf 2056403) (lf 2056403)) (node (lf 17114783927) (lf 116561118232660) (lf 17114783927) (lf 17114783927))) (node (node (lf 119307280490633) (lf 6442999854) (lf 134148203675696) (lf 119307280490633)) (node (lf 139650863194294) (lf 819738698957897752) (lf 139650863194294) (lf 139650863194294)) (node (lf 1892455) (lf 12885688366) (lf 1892455) (lf 1892455)) (node (lf 141304358887615) (lf 1144046255204073568) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 126456052375686) (lf 1135020368882270286) (lf 1098992666072973372) (lf 126456052375686)) (node (lf 100344237589254090412032012) (lf 810742502201393192) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639757) (lf 1144013269854912564) (lf 139104127639757) (lf 139104127639757)) (node (lf 3309863) (lf 74770817679368) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 639588116927201292) (lf 1138823)) (node (lf 57727649128457) (lf 1135043458626453624) (lf 1153052359644790852) (lf 57727649128457)) (node (lf 100948774286038799349235726) (lf 1080956277062221864) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574799) (lf 9298239976024551850036) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2885787659) (lf 3457383) (lf 140747420925972) (lf 2885787659)) (node (lf 11216124826914795094032) (lf 9371756716550672252944) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 729159) (lf 9372062974519473537064) (lf 729159) (lf 729159)) (node (lf 64329148440629) (lf 954875276826345530) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 114908697059465) (lf 107212584730648) (lf 1071947978161717286) (lf 114908697059465)) (node (lf 135802505322663) (lf 7600815246673852039192) (lf 135802505322663) (lf 135802505322663)) (node (lf 138553297895628) (lf 136350985551968) (lf 138553297895628) (lf 138553297895628)) (node (lf 1121531563521933528) (lf 1135023662652096584) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1556622) (lf 954870335600754742) (lf 1071986461069115440) (lf 1556622)) (node (lf 117111747289221) (lf 1143997876692008984) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642281) (lf 1135020364117164078) (lf 66528037642281) (lf 66528037642281)) (node (lf 1157564759124410560) (lf 5570527288) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 936825693676208140) (lf 9463472261)) (node (lf 10994520702000933650442) (lf 9371630615761105649680) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1712209) (lf 864791195287994408) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 954868686333313078) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5167521805) (lf 3441009) (lf 7010510435711887654948) (lf 5167521805)) (node (lf 133052988022930) (lf 1116971880478621712) (lf 133052988022930) (lf 133052988022930)) (node (lf 1777753) (lf 98967590010932) (lf 1777753) (lf 1777753)) (node (lf 139104664576181) (lf 136347495694394) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5704425491) (lf 107213658472488) (lf 8781587019075087368230) (lf 5704425491)) (node (lf 11511025036863824265240) (lf 1080958478770372632) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1876163) (lf 1080962874132037678) (lf 1876163) (lf 1876163)) (node (lf 68727329366077) (lf 9371900864724097204300) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 99517413531813) (lf 12885688355) (lf 104457765879864) (lf 99517413531813)) (node (lf 57729796874309) (lf 1143997876692123672) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461608) (lf 864791196093300788) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3227913) (lf 7674485120582419595272) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 78069352497166) (lf 11208302727)) (node (lf 1062944631225090188) (lf 94567664140304) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418129) (lf 1144006672785031208) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695761) (lf 9298086854736732602422) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 43433863553039) (lf 3391869) (lf 1098968476816965668) (lf 43433863553039)) (node (lf 31339638464533) (lf 1080943082922901520) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007709) (lf 138550008840250) (lf 1007709) (lf 1007709)) (node (lf 2023543) (lf 954875284074168396) (lf 2023543) (lf 2023543))) (node (node (lf 954862087250813074) (lf 13087637600) (lf 1098971775351881770) (lf 954862087250813074)) (node (lf 8389107765) (lf 6715425574329711493144) (lf 8389107765) (lf 8389107765)) (node (lf 7852564517) (lf 112155286781998) (lf 7852564517) (lf 7852564517)) (node (lf 1139548161054703836) (lf 1080980466318442580) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88858040197222780681601030) (lf 138551552344136) (lf 1062953972912341052) (lf 88858040197222780681601030)) (node (lf 15772262603) (lf 9298113859841822457880) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 918839889180065844) (lf 16040943787) (lf 16040943787)) (node (lf 3178785) (lf 1153012773199069192) (lf 3178785) (lf 3178785)))) (node (node (node (lf 79791760605869320014209028) (lf 3359067) (lf 1153049057485979662) (lf 79791760605869320014209028)) (node (lf 61026049810447) (lf 954842291477266448) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728707) (lf 7822347321140702724136) (lf 1728707) (lf 1728707)) (node (lf 141303419347153) (lf 12885491770) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 26939175854089) (lf 878301992559493136) (lf 91263492030502) (lf 26939175854089)) (node (lf 134152566636692) (lf 9298113855443775946768) (lf 134152566636692) (lf 134152566636692)) (node (lf 2056347) (lf 138550008840264) (lf 2056347) (lf 2056347)) (node (lf 66528306077753) (lf 1144030866470584404) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 118757524668552) (lf 139651063988270) (lf 114354578489392) (lf 118757524668552)) (node (lf 17181450430) (lf 7600878297068635340824) (lf 17181450430) (lf 17181450430)) (node (lf 7449927719) (lf 139650862661678) (lf 7449927719) (lf 7449927719)) (node (lf 1153061709118619886) (lf 9372063014101892137072) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 22542605918217) (lf 116561319559252) (lf 140753058463804) (lf 22542605918217)) (node (lf 130306155323589) (lf 94569274867752) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823949) (lf 9371864822732938641460) (lf 132507057823949) (lf 132507057823949)) (node (lf 3195179) (lf 140746615619592) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597579) (lf 3211577) (lf 8559955859918876213260) (lf 1597579)) (node (lf 128104447402149) (lf 774702708455309328) (lf 8781713142954398154832) (lf 128104447402149)) (node (lf 131405666967755) (lf 810740295796162600) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438291535) (lf 105565330554934) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5033517067) (lf 3342697) (lf 1098959680723976212) (lf 5033517067)) (node (lf 32439284424723) (lf 7822239221555506102288) (lf 32439284424723) (lf 32439284424723)) (node (lf 974931) (lf 11543199790) (lf 974931) (lf 974931)) (node (lf 66528306045013) (lf 954876376337989690) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 936828446616682632) (lf 107212584845336) (lf 882796790993616934) (lf 936828446616682632)) (node (lf 135252682399910) (lf 9150341748868272947224) (lf 135252682399910) (lf 135252682399910)) (node (lf 12986944728738600517712) (lf 1144046258291196016) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523849851) (lf 138546787385416) (lf 8523849851) (lf 8523849851))) (node (node (lf 794641) (lf 13087801402) (lf 1098976173398360114) (lf 794641)) (node (lf 1026937276495052932) (lf 954868684320047128) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807456308923179341512744) (lf 1117009263874179118) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162371) (lf 129756532932668) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 7674701295563557027852) (lf 10000375941)) (node (lf 15704883371) (lf 6715371526736136437776) (lf 15704883371) (lf 15704883371)) (node (lf 44535523155985) (lf 9150404808059149271080) (lf 44535523155985) (lf 44535523155985)) (node (lf 1144046262788374758) (lf 1135012671428460598) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 112711552835723) (lf 3178869) (lf 90163711967268) (lf 112711552835723)) (node (lf 31339638579237) (lf 918839886764146704) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973385241) (lf 1144013272942362676) (lf 5973385241) (lf 5973385241)) (node (lf 136905641205973) (lf 1135043453861691450) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5704425477) (lf 107213658783784) (lf 93462515286058) (lf 5704425477)) (node (lf 34638710399019) (lf 810731499300438040) (lf 34638710399019) (lf 34638710399019)) (node (lf 1990891) (lf 100059450884142) (lf 1990891) (lf 1990891)) (node (lf 14020088513050138345532) (lf 9298276018015710412876) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125906229469349) (lf 131954483134576) (lf 130849266171960) (lf 125906229469349)) (node (lf 99135754527527676485877828) (lf 8855355973274968883224) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925227) (lf 8855256909476329340980) (lf 1925227) (lf 1925227)) (node (lf 3162383) (lf 6125057697579801018376) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 78069352562702) (lf 13356032135)) (node (lf 26941189349391) (lf 954857688666898448) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192721) (lf 105564391342120) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510992464) (lf 9298113876334496874550) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81605370723237347941498886) (lf 3506557) (lf 1044925280483246116) (lf 81605370723237347941498886)) (node (lf 64325524299813) (lf 7822338300747308433424) (lf 64325524299813) (lf 64325524299813)) (node (lf 614427) (lf 113262583971918) (lf 614427) (lf 614427)) (node (lf 7986798647) (lf 1135019269169315916) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691175955) (lf 139651064365182) (lf 1153049059365027882) (lf 3691175955)) (node (lf 69823216705591) (lf 7527082313574408159256) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638241477) (lf 131948912001070) (lf 15638241477) (lf 15638241477)) (node (lf 14093884496544902398014) (lf 9150666041026793046100) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100616656707719) (lf 112163273048140) (lf 936856480001851452) (lf 100616656707719)) (node (lf 8634004080183119200394) (lf 1134990677303361560) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 1080969475765698612) (lf 1941613) (lf 1941613)) (node (lf 3195173) (lf 74770549178376) (lf 3195173) (lf 3195173)))) (node (node (node (lf 84122371432581) (lf 3318163) (lf 9002749779680795328532) (lf 84122371432581)) (node (lf 91277957880799342247591950) (lf 1134986279256440848) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 64327135043605) (lf 954855486422417448) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837136) (lf 12885688378) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 44533509398543) (lf 918841536031588368) (lf 1071947978161651750) (lf 44533509398543)) (node (lf 65424767508531) (lf 1134986279256850448) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510321741) (lf 1117004869317623884) (lf 6510321741) (lf 6510321741)) (node (lf 113643491687329514818043960) (lf 139650862661728) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3959644179) (lf 954862082686615587) (lf 134148203708464) (lf 3959644179)) (node (lf 565315) (lf 9150404799263056248856) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 6443040814) (lf 16040927463) (lf 16040927463)) (node (lf 1148555360443678910) (lf 936823495659749384) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 57727649128487) (lf 1144030862041055267) (lf 140753461166140) (lf 57727649128487)) (node (lf 130306155323533) (lf 94569275064360) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 9298086853637220974644) (lf 132507057627309) (lf 132507057627309)) (node (lf 3359023) (lf 1044909887320457224) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90119) (lf 3309873) (lf 7674728314962298044424) (lf 90119)) (node (lf 26940786647049) (lf 138551552344160) (lf 8781695118660283990078) (lf 26940786647049)) (node (lf 8707854109071898132620) (lf 819747494782418984) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368016167116) (lf 9298113875234985246772) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 684626317392527492) (lf 3490145) (lf 81367887380500) (lf 684626317392527492)) (node (lf 62125695688745) (lf 810727102596153360) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704470204565) (lf 1080956277062631464) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 113254932742202) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398541) (lf 1116999919636250640) (lf 7674647266661679644710) (lf 44533509398541)) (node (lf 93694038668630720082395158) (lf 9372062961325334003728) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761941) (lf 1135020367338766414) (lf 761941) (lf 761941)) (node (lf 141303956300009) (lf 954875276826345544) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 499725) (lf 1116999922052169780) (lf 1071961172301299760) (lf 499725)) (node (lf 1613893) (lf 918817891968040984) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 954875276826345518) (lf 16040911015) (lf 16040911015)) (node (lf 141304358969537) (lf 5570527280) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1409359877) (lf 3440955) (lf 747674507984289804) (lf 1409359877)) (node (lf 1044928033423917192) (lf 864774701002719248) (lf 1153052362060709992) (lf 1044928033423917192)) (node (lf 113813078204559) (lf 7822230227550390878248) (lf 113813078204559) (lf 113813078204559)) (node (lf 110620845065368920025317422) (lf 1080963973643714614) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403045515) (lf 3342701) (lf 8560226080294565445652) (lf 10403045515)) (node (lf 92487031319405306755432466) (lf 9371765723749927010320) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038938879508502) (lf 131952938975278) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 112434676557187077582389300) (lf 1144027563506122810) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3422724115) (lf 1080971123154092056) (lf 1098969576328626214) (lf 3422724115)) (node (lf 31339772715033) (lf 819749700382408728) (lf 31339772715033) (lf 31339772715033)) (node (lf 942183) (lf 98959939239982) (lf 942183) (lf 942183)) (node (lf 17114833147) (lf 1144052852273938504) (lf 17114833147) (lf 17114833147))) (node (node (lf 352291) (lf 136352529055802) (lf 1071954575231516722) (lf 352291)) (node (lf 6912860231) (lf 1144019868669952024) (lf 6912860231) (lf 6912860231)) (node (lf 136904835915945) (lf 138546787385390) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293443) (lf 17181597756) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3490121) (lf 1153052355886694412) (lf 13221798021)) (node (lf 130303739125925) (lf 7822176171160722800656) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412305) (lf 918826688061063208) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974385) (lf 1135007169977581622) (lf 1974385) (lf 1974385))) (node (node (lf 774698310208405636) (lf 3424633) (lf 801730897383931940) (lf 774698310208405636)) (node (lf 64325524299827) (lf 1116998270368808976) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973286937) (lf 1144014372453990454) (lf 5973286937) (lf 5973286937)) (node (lf 139104664330421) (lf 116561118134344) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136283283) (lf 13087637550) (lf 1044928579018096682) (lf 117110136283283)) (node (lf 94905178124558541550665770) (lf 927825091356901400) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852597349) (lf 100062001020974) (lf 7852597349) (lf 7852597349)) (node (lf 141304224719085) (lf 9371900865823608832078) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1026915284316102788) (lf 139651064529022) (lf 1071971067906097208) (lf 1026915284316102788)) (node (lf 5302231115) (lf 8855364980474223640600) (lf 5302231115) (lf 5302231115)) (node (lf 7181262891) (lf 954862082686664756) (lf 7181262891) (lf 7181262891)) (node (lf 3277077) (lf 6272640657369000624136) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133315338245) (lf 3473749) (lf 936826793187835918) (lf 40133315338245)) (node (lf 34637904994319) (lf 1144008873016803344) (lf 34637904994319) (lf 34637904994319)) (node (lf 131955422773452) (lf 1080956277062434856) (lf 131955422773452) (lf 131955422773452)) (node (lf 141303419363565) (lf 1144014369366736950) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13892706443) (lf 3441023) (lf 1153055656032239652) (lf 13892706443)) (node (lf 99517816152213) (lf 8855364976076177129488) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056413) (lf 138551351410812) (lf 2056413) (lf 2056413)) (node (lf 17114783987) (lf 1117005970171428942) (lf 17114783987) (lf 17114783987))) (node (node (lf 3825410069) (lf 13086818350) (lf 114354578456624) (lf 3825410069)) (node (lf 140200686117047) (lf 9150395792063801491480) (lf 140200686117047) (lf 140200686117047)) (node (lf 16443547845) (lf 112163071557678) (lf 16443547845) (lf 16443547845)) (node (lf 141304358985919) (lf 9372081013107238862932) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 126456052383911) (lf 113262784675918) (lf 1044949469739221052) (lf 126456052383911)) (node (lf 44535388872717) (lf 9298275989428408090648) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429734148749317144652) (lf 98962489540660) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3162407) (lf 140746615554056) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 9002947931467330224136) (lf 1138821)) (node (lf 57727112224777) (lf 1117024662070427760) (lf 8707800059272789360708) (lf 57727112224777)) (node (lf 44535523139599) (lf 918826688060964904) (lf 44535523139599) (lf 44535523139599)) (node (lf 9298240007367613317292) (lf 1135006070466150452) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 756688309946753156) (lf 3228003) (lf 81367887446036) (lf 756688309946753156)) (node (lf 1369155862660497448) (lf 8855247882485865283600) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 9002984002601856041108) (lf 9150666016837537234984) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727597867123) (lf 136347495497786) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 82209907429028706310520840) (lf 107212584632344) (lf 855775192826708006) (lf 82209907429028706310520840)) (node (lf 93696104730988573316399126) (lf 756688304174596120) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832804045) (lf 1135023665873649748) (lf 14832804045) (lf 14832804045)) (node (lf 9445854497302812360920) (lf 116554675683400) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1261710) (lf 107215270101046) (lf 140751447654448) (lf 1261710)) (node (lf 97926681079912863791333380) (lf 1080947480969297944) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 113256140750894) (lf 1908841) (lf 1908841)) (node (lf 141304224686273) (lf 116010422599730) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4630618117) (lf 3326269) (lf 76969840869388) (lf 4630618117)) (node (lf 1400875) (lf 8855121781696298680336) (lf 1400875) (lf 1400875)) (node (lf 1071971074416656526) (lf 9297969753449839362088) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507192090831) (lf 105565330669622) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 13624500363) (lf 3285391) (lf 747687701318516772) (lf 13624500363)) (node (lf 100067639189650) (lf 954842291477364752) (lf 100067639189650) (lf 100067639189650)) (node (lf 1728711) (lf 98967589699636) (lf 1728711) (lf 1728711)) (node (lf 136905641320661) (lf 1135023662652096570) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013756563) (lf 107213927809064) (lf 9002866883166711824422) (lf 12013756563)) (node (lf 66524279119913) (lf 927836091439497240) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892581) (lf 927840484519739438) (lf 1892581) (lf 1892581)) (node (lf 17114816747) (lf 8855392030659290234956) (lf 17114816747) (lf 17114816747))) (node (node (lf 10773348921001831055364) (lf 112163273834572) (lf 1153035865762168882) (lf 10773348921001831055364)) (node (lf 1035941177349128326) (lf 1080947480969412632) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803241) (lf 1144050653250650158) (lf 136905372803241) (lf 136905372803241)) (node (lf 3514795) (lf 630578718649188360) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3342667) (lf 7010510423617259749390) (lf 2617368583)) (node (lf 129753983303844) (lf 9297915697060171284496) (lf 129753983303844) (lf 129753983303844)) (node (lf 44535388905489) (lf 1080956277062320168) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856913489) (lf 7822347328837284118582) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918828891447050372) (lf 3187075) (lf 90163980468260) (lf 918828891447050372)) (node (lf 33538930286629) (lf 927820693310603280) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711884953) (lf 11543511098) (lf 16711884953) (lf 16711884953)) (node (lf 9150688575524852891828) (lf 138551351017544) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 117110136283269) (lf 116561320181844) (lf 1044928579018129450) (lf 117110136283269)) (node (lf 4094124085) (lf 1116976278525034520) (lf 4094124085) (lf 4094124085)) (node (lf 7315693637) (lf 1144014369366392878) (lf 7315693637) (lf 7315693637)) (node (lf 1153060609606975724) (lf 9298276019115222040654) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 30239724216359) (lf 13087014984) (lf 140753863868472) (lf 30239724216359)) (node (lf 5302214667) (lf 954846690329395224) (lf 5302214667) (lf 5302214667)) (node (lf 15906726059) (lf 1135006070465839156) (lf 15906726059) (lf 15906726059)) (node (lf 3473693) (lf 7010510420318724866056) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 1098956382189092878) (lf 79791760605864921497911300)) (node (lf 25841409253391) (lf 105562780319760) (lf 25841409253391) (lf 25841409253391)) (node (lf 696403) (lf 7822338313941447966760) (lf 696403) (lf 696403)) (node (lf 141303419363537) (lf 9298276005921082507318) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1140973581) (lf 878285499884830736) (lf 8781415882289246978086) (lf 1140973581)) (node (lf 99517749035156) (lf 954842292282884112) (lf 99517749035156) (lf 99517749035156)) (node (lf 1728667) (lf 11543511112) (lf 1728667) (lf 1728667)) (node (lf 16577781943) (lf 1080980471687282772) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268868744) (lf 13087014958) (lf 17180327984) (lf 10268868744)) (node (lf 1581246) (lf 864791194214252568) (lf 1581246) (lf 1581246)) (node (lf 7449944167) (lf 131954281152558) (lf 7449944167) (lf 7449944167)) (node (lf 140204578889919) (lf 1135043453861691488) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1384489) (lf 1144027568137027662) (lf 140751447654460) (lf 1384489)) (node (lf 100344827885064449117683724) (lf 819749701456150568) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639725) (lf 7822338320538517733428) (lf 139104127639725) (lf 139104127639725)) (node (lf 3326247) (lf 936823494652919816) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 6051198665889813790732) (lf 1204359)) (node (lf 57728185999369) (lf 1144050657881211000) (lf 8707908152260916215888) (lf 57728185999369)) (node (lf 100949364644900102929465358) (lf 1116985074618056744) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574767) (lf 9372026952319524274228) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5033271307) (lf 3178857) (lf 855765297222090772) (lf 5033271307)) (node (lf 1369155862660448272) (lf 819734300911386640) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 974937) (lf 9372080988917983051816) (lf 974937) (lf 974937)) (node (lf 68727597867109) (lf 112156629106746) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 114908697043081) (lf 105563317100568) (lf 1098969576328593446) (lf 114908697043081)) (node (lf 104465887019174) (lf 7822176175558769311768) (lf 104465887019174) (lf 104465887019174)) (node (lf 794719) (lf 138550008840288) (lf 794719) (lf 794719)) (node (lf 1153058410315186392) (lf 1144030862041055304) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12751945870) (lf 107214598307894) (lf 140753461166128) (lf 12751945870)) (node (lf 1026937276964839618) (lf 105563317403672) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129453998121) (lf 1144027563506122798) (lf 62129453998121) (lf 62129453998121)) (node (lf 1157564759124345024) (lf 104459175182396) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 1044912086343712780) (lf 10000343173)) (node (lf 10994736881380318601250) (lf 774711504548462608) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 44535523156041) (lf 7822239234749645635624) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773485263) (lf 105565330866230) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9887797105876965343236) (lf 3457393) (lf 7674593222366639472676) (lf 9887797105876965343236)) (node (lf 133053122240658) (lf 1134986279256539152) (lf 133053122240658) (lf 133053122240658)) (node (lf 6510288981) (lf 1080962878159061044) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028069) (lf 138546787385402) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3556974613) (lf 107215269986344) (lf 8781695105466144456742) (lf 3556974613)) (node (lf 11511308765289750364200) (lf 1116987275789402136) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1925351) (lf 1116991671687872558) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675347548) (lf 1117004865827766348) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 95119098552453) (lf 13087801440) (lf 114354578489400) (lf 95119098552453)) (node (lf 44535120437257) (lf 7600977376260437671960) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425576) (lf 7600878312461798129716) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3293449) (lf 666607515399782408) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 140747018207246) (lf 13355786375)) (node (lf 129753983254668) (lf 105564660170768) (lf 129753983254668) (lf 129753983254668)) (node (lf 62128917192777) (lf 105564391145512) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 954863183003811894) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 43433863536651) (lf 3416479) (lf 140748494667812) (lf 43433863536651)) (node (lf 64325255864357) (lf 1116971880478736400) (lf 64325255864357) (lf 64325255864357)) (node (lf 680011) (lf 139649520484410) (lf 680011) (lf 680011)) (node (lf 8523817079) (lf 112163071721548) (lf 8523817079) (lf 8523817079))) (node (node (lf 954862087049461892) (lf 131954482970736) (lf 140748897353770) (lf 954862087049461892)) (node (lf 1423205656064114740) (lf 810731499703140376) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 6778560549) (lf 113254932627502) (lf 6778560549) (lf 6778560549)) (node (lf 1153060609204256988) (lf 1117009263874277460) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 88859811120685952419553314) (lf 139651063988296) (lf 1071961172301299772) (lf 88859811120685952419553314)) (node (lf 13758980235) (lf 9371900836136794882072) (lf 13758980235) (lf 13758980235)) (node (lf 16846250155) (lf 927847088434823220) (lf 16846250155) (lf 16846250155)) (node (lf 3211553) (lf 765686706665242632) (lf 3211553) (lf 3211553)))) (node (node (node (lf 84122371432583) (lf 3391835) (lf 6567779561946705330196) (lf 84122371432583)) (node (lf 34637770711055) (lf 79171280027664) (lf 34637770711055) (lf 34637770711055)) (node (lf 1990867) (lf 8855364989270316662824) (lf 1990867) (lf 1990867)) (node (lf 141303419314385) (lf 112163071557690) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 44531361898505) (lf 107212047859728) (lf 936839987327270950) (lf 44531361898505)) (node (lf 1499191) (lf 9371900831738748370960) (lf 1499191) (lf 1499191)) (node (lf 1126020867216195738) (lf 139649520484424) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 13872496543863466164312) (lf 131954281152608) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14496768136) (lf 107215270084660) (lf 127550328635440) (lf 14496768136)) (node (lf 17181450430) (lf 7822239225953552613400) (lf 17181450430) (lf 17181450430)) (node (lf 7986798631) (lf 112155286896686) (lf 7986798631) (lf 7986798631)) (node (lf 1153061709118619838) (lf 9372081032898448162936) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 57727112241189) (lf 1080980471888609364) (lf 1071986461069115452) (lf 57727112241189)) (node (lf 114912724033677) (lf 918828893258481704) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823917) (lf 7822347327737772490804) (lf 132507057823917) (lf 132507057823917)) (node (lf 3244331) (lf 855758700152324104) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597587) (lf 3277113) (lf 1153002877862707212) (lf 1597587)) (node (lf 128104447402121) (lf 684626311284719632) (lf 9003074071839315427408) (lf 128104447402121)) (node (lf 114912858300559) (lf 864790095776350248) (lf 114912858300559) (lf 114912858300559)) (node (lf 61029808201775) (lf 100060390441014) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 9597722763) (lf 3178861) (lf 140747420958740) (lf 9597722763)) (node (lf 63225878470707) (lf 819734303461523472) (lf 63225878470707) (lf 63225878470707)) (node (lf 974943) (lf 12886310958) (lf 974943) (lf 974943)) (node (lf 66528305913909) (lf 113256140750906) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114358941237388) (lf 918841536568459288) (lf 936839987327369254) (lf 114358941237388)) (node (lf 1107989974220161190) (lf 9297915701458217795608) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 843877) (lf 1135043457082949752) (lf 843877) (lf 843877)) (node (lf 8389615675) (lf 139646433230920) (lf 8389615675) (lf 8389615675))) (node (node (lf 6509764625) (lf 13086818362) (lf 140749434191922) (lf 6509764625)) (node (lf 8412670172895966150788) (lf 105563317600280) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751488355205487591464) (lf 1135023662652096558) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3187075) (lf 130849266360380) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3375433) (lf 1153025967607234572) (lf 11074117765)) (node (lf 128654404575370) (lf 756683906128085008) (lf 128654404575370) (lf 128654404575370)) (node (lf 53331750412361) (lf 9297978760649094119464) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080995317913796814) (lf 1144019870683217974) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 95117487743109) (lf 3342709) (lf 90163980402724) (lf 95117487743109)) (node (lf 31339638579221) (lf 927847086018904080) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288969) (lf 105565331488822) (lf 6510288969) (lf 6510288969)) (node (lf 136905641205941) (lf 1144050653250650170) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5704687637) (lf 1080971124227833896) (lf 936842186350526506) (lf 5704687637)) (node (lf 33539064487979) (lf 819738698689396760) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 105565330522158) (lf 1925315) (lf 1925315)) (node (lf 14020088509751603462204) (lf 954876377143345230) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 99517413499013) (lf 136352327729187) (lf 134148203708472) (lf 99517413499013)) (node (lf 99135164195684672269221896) (lf 9150503878454858579992) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976939) (lf 9150404814656219037748) (lf 7449976939) (lf 7449976939)) (node (lf 3244303) (lf 738665108900970504) (lf 3244303) (lf 3244303)))) (node (node (node (lf 891803995215036551) (lf 3490127) (lf 1044913185855307790) (lf 891803995215036551)) (node (lf 61026184060971) (lf 94567664451600) (lf 61026184060971) (lf 61026184060971)) (node (lf 132505178595533) (lf 1080969474960392232) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510795824) (lf 9371900852629469298742) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9731956875) (lf 3539325) (lf 1062939679261163556) (lf 9731956875)) (node (lf 64325524299797) (lf 8855355968876922372112) (lf 64325524299797) (lf 64325524299797)) (node (lf 1007643) (lf 116561118855252) (lf 1007643) (lf 1007643)) (node (lf 16712130803) (lf 1144026468424073292) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691175943) (lf 107214463729710) (lf 97860293378096) (lf 3691175943)) (node (lf 69823216705583) (lf 7600869289869380583448) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638241445) (lf 136347495383086) (lf 15638241445) (lf 15638241445)) (node (lf 14093884496544365527102) (lf 9298239993616737894484) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005875314855) (lf 1080976073842098252) (lf 1044942872669356092) (lf 127005875314855)) (node (lf 1679437) (lf 1143997876692320280) (lf 1679437) (lf 1679437)) (node (lf 68727060930667) (lf 1116998272784728116) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227941) (lf 74770817613832) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92918464454789) (lf 3375457) (lf 747678905762365460) (lf 92918464454789)) (node (lf 91277957943850287122169870) (lf 1143993478645399568) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726248130400632900) (lf 8855392010868080934952) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011597586640) (lf 131954281152570) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 26939175837705) (lf 927848735286345744) (lf 1098969576328527910) (lf 26939175837705)) (node (lf 34638441930791) (lf 1143993478645809168) (lf 34638441930791) (lf 34638441930791)) (node (lf 8389402717) (lf 1144026467081896012) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543862660726840) (lf 1117024661869101168) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1269907) (lf 954862082686738484) (lf 17180360752) (lf 1269907)) (node (lf 614467) (lf 9297978751853001097240) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 131948912115758) (lf 16577798375) (lf 16577798375)) (node (lf 141304359002361) (lf 78070896099342) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 31338833174537) (lf 1144030862041055299) (lf 140753863868476) (lf 31338833174537)) (node (lf 130305886822541) (lf 1080958479844114472) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 9371873829932193398836) (lf 139104127590605) (lf 139104127590605)) (node (lf 3457327) (lf 1062924286098374664) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155655) (lf 3326257) (lf 8560226073697495678984) (lf 155655)) (node (lf 57727649128485) (lf 139646433230883) (lf 8781713133058793504830) (lf 57727649128485)) (node (lf 8707854107422429315212) (lf 92362869424168) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167084) (lf 9371900851529957670964) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 756683911430455428) (lf 3514795) (lf 801722101290909716) (lf 756683911430455428)) (node (lf 62125695688721) (lf 7600869285471334072336) (lf 62125695688721) (lf 62125695688721)) (node (lf 9003002018649834406084) (lf 1116985074618466344) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846315699) (lf 116553870278714) (lf 16846315699) (lf 16846315699))) (node (node (lf 3288473609) (lf 1135014318145765392) (lf 8781451911086266007590) (lf 3288473609)) (node (lf 93696104730989123407855654) (lf 9372080975723843518480) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369933) (lf 1144027566593523790) (lf 8389369933) (lf 8389369933)) (node (lf 141303956283625) (lf 1080976068271767624) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4093812749) (lf 1135014320561684532) (lf 1044949469739221040) (lf 4093812749)) (node (lf 46734412161093) (lf 927825091356999704) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 112156629106734) (lf 16577781927) (lf 16577781927)) (node (lf 141304358904001) (lf 14160461872) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 7010510422517748121612) (lf 2483101701)) (node (lf 1044928033423917192) (lf 684626313029550096) (lf 1153052362329145452) (lf 1044928033423917192)) (node (lf 131405532684431) (lf 810740298346299432) (lf 131405532684431) (lf 131405532684431)) (node (lf 110621361578709332567638062) (lf 1116992771199549494) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11476787339) (lf 3162479) (lf 8707800032884510294036) (lf 11476787339)) (node (lf 100617462112403) (lf 105562780418064) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777875) (lf 136350985551918) (lf 1777875) (lf 1777875)) (node (lf 112434528969722038816768052) (lf 116554675683386) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 82814444134824463330082835) (lf 1116999920173121560) (lf 140748628918310) (lf 82814444134824463330082835)) (node (lf 66524279136297) (lf 94568201011224) (lf 66524279136297) (lf 66524279136297)) (node (lf 843843) (lf 105565196288046) (lf 843843) (lf 843843)) (node (lf 16980599027) (lf 7822347340931912024140) (lf 16980599027) (lf 16980599027))) (node (node (lf 417827) (lf 138551552344122) (lf 1098976173398392882) (lf 417827)) (node (lf 5302181895) (lf 918817891968155672) (lf 5302181895) (lf 5302181895)) (node (lf 136905372803301) (lf 139646433230894) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326211) (lf 17180647484) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3162443) (lf 738668408241160206) (lf 1105927)) (node (lf 130303739125901) (lf 756683908678221840) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434513) (lf 927833887450021928) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946281) (lf 7822338321638029361206) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918813498284261508) (lf 3449251) (lf 801730897652367396) (lf 918813498284261508)) (node (lf 29140480991253) (lf 1135012668878323728) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901657) (lf 12886310970) (lf 8120901657) (lf 8120901657)) (node (lf 9298276040563618513108) (lf 12885688392) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 99516071190661) (lf 13087637562) (lf 1071950177184972842) (lf 99516071190661)) (node (lf 94905178124558541550665754) (lf 954846689523777560) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258181) (lf 1080963973643681838) (lf 7047258181) (lf 7047258181)) (node (lf 141304224719069) (lf 1117005965339394126) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1026919682362613892) (lf 112163272884296) (lf 1071984262045827128) (lf 1026919682362613892)) (node (lf 7181279307) (lf 9150512885654113337368) (lf 7181279307) (lf 7181279307)) (node (lf 16040960235) (lf 98962489425972) (lf 16040960235) (lf 16040960235)) (node (lf 3424537) (lf 747672308155727880) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40134926016521) (lf 3490133) (lf 1044913185855340558) (lf 40134926016521)) (node (lf 61027123601455) (lf 810727101253926928) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912791199888) (lf 1116985074618269736) (lf 114912791199888) (lf 114912791199888)) (node (lf 132507192107217) (lf 9150666024534118629430) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13892706439) (lf 3473791) (lf 765703199339659302) (lf 13892706439)) (node (lf 134702322573477) (lf 9150512881256066826256) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810587) (lf 139650863038590) (lf 1810587) (lf 1810587)) (node (lf 16577880247) (lf 1135020368680943694) (lf 16577880247) (lf 16577880247))) (node (node (lf 3825410057) (lf 113262784528430) (lf 127550328602672) (lf 3825410057)) (node (lf 17114341567) (lf 9297969744653746339864) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 113262583201838) (lf 16443547813) (lf 16443547813)) (node (lf 141304358953199) (lf 1117024657037197408) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 126455112851590) (lf 1080977173353726030) (lf 1062963868517138492) (lf 126455112851590)) (node (lf 59928820162573) (lf 9372062965723380514840) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788191944845590604) (lf 1116991671688036404) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3211559) (lf 801715504221143048) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 1153035862943596552) (lf 1204357)) (node (lf 31339370061833) (lf 1135039060579942512) (lf 1153035866970128452) (lf 31339370061833)) (node (lf 61028331806735) (lf 927833887449923624) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 1144013269855109172) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 3309923) (lf 1071938082557067284) (lf 1138699)) (node (lf 11216124826914795094032) (lf 9150395787665754980368) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9003002017000365523092) (lf 9372026945722454507560) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306159701) (lf 138546787188794) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 79724190736521) (lf 878300893584719896) (lf 936839987327336486) (lf 79724190736521)) (node (lf 105015642841255) (lf 864783497632743448) (lf 105015642841255) (lf 105015642841255)) (node (lf 16980353237) (lf 1144030865128407124) (lf 16980353237) (lf 16980353237)) (node (lf 1153058410315284712) (lf 1080980466318344264) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1556634) (lf 107214598111286) (lf 1062977062656868400) (lf 1556634)) (node (lf 97926681115943859833552900) (lf 1116976278525132824) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129454243881) (lf 1080977167783411758) (lf 62129454243881) (lf 62129454243881)) (node (lf 141303956250817) (lf 936846585403932722) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2483200005) (lf 3211583) (lf 76969840934924) (lf 2483200005)) (node (lf 32438747488267) (lf 9150269686876188377104) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071971074416623758) (lf 9371756729744811786280) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140203907735783) (lf 918839889314283574) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7453250302387237781643) (lf 3342703) (lf 747687701855387684) (lf 7453250302387237781643)) (node (lf 133053122248883) (lf 79171280125968) (lf 133053122248883) (lf 133053122248883)) (node (lf 2023623) (lf 105565197271092) (lf 2023623) (lf 2023623)) (node (lf 136905641320629) (lf 1144030862041055290) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 945853788618653843) (lf 878300894658461736) (lf 1153025969352065062) (lf 945853788618653843)) (node (lf 66524279119897) (lf 954857689203769368) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925349) (lf 954862082686615598) (lf 1925349) (lf 1925349)) (node (lf 1144052860663513322) (lf 9150539935839179931724) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 88255274414891845003001860) (lf 113262785462350) (lf 1153049059901898802) (lf 88255274414891845003001860)) (node (lf 57729796874311) (lf 1116976278525247512) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117024664621465828) (lf 1144052852273938478) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178761) (lf 7674476113383164837896) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3375437) (lf 8781397854696597929998) (lf 4765048839)) (node (lf 1062944631225090188) (lf 9371702673355143708688) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 1116985074618155048) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 927841585239539766) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 918828891648401540) (lf 3219847) (lf 936838887815708708) (lf 918828891648401540)) (node (lf 33538930286613) (lf 954842291477479440) (lf 33538930286613) (lf 33538930286613)) (node (lf 136354006204568) (lf 131952938975290) (lf 136354006204568) (lf 136354006204568)) (node (lf 9298262528114529304756) (lf 139650862661704) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 810731505810817156) (lf 11543511075) (lf 1062942977796046890) (lf 810731505810817156)) (node (lf 68723570860085) (lf 1134990677302951960) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693605) (lf 12885377070) (lf 7315693605) (lf 7315693605)) (node (lf 1153060609606975708) (lf 9372062995410194464846) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 56628540153895) (lf 131954482479176) (lf 936853181466918972) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 8855392002071987912728) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846282987) (lf 1144013269854797876) (lf 16846282987) (lf 16846282987)) (node (lf 3490077) (lf 7674593206973476683784) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79791760605869319544422404) (lf 3490135) (lf 140747018305550) (lf 79791760605869319544422404)) (node (lf 61026049810471) (lf 79169669414928) (lf 61026049810471) (lf 61026049810471)) (node (lf 679955) (lf 918826689403387944) (lf 679955) (lf 679955)) (node (lf 141303419347177) (lf 9372062982216054931510) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 26939175854093) (lf 107212047761424) (lf 801731996492890150) (lf 26939175854093)) (node (lf 134152566751396) (lf 8855391997673941401616) (lf 134152566751396) (lf 134152566751396)) (node (lf 2056395) (lf 131952938975304) (lf 2056395) (lf 2056395)) (node (lf 9372063017957968363702) (lf 1117009268706312276) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 118757524668552) (lf 131954482479150) (lf 104457765879856) (lf 118757524668552)) (node (lf 17181450430) (lf 819738699897421848) (lf 17181450430) (lf 17181450430)) (node (lf 7047274567) (lf 136352327729198) (lf 7047274567) (lf 7047274567)) (node (lf 140204578824383) (lf 1144050653250650208) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 26940786663461) (lf 116554675683363) (lf 1062977062656868412) (lf 26940786663461)) (node (lf 100344827939109294114947084) (lf 94569274753064) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 918833286473154612) (lf 130307900154029) (lf 130307900154029)) (node (lf 3457321) (lf 1044909887320424456) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 6124985642184786214924) (lf 1597575)) (node (lf 89464347826477860678582280) (lf 1144052856904466556) (lf 8781695128555888640080) (lf 89464347826477860678582280)) (node (lf 100949364644900102929432590) (lf 1144006672784932904) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856700463) (lf 9372062981116543303732) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 2885804043) (lf 3228009) (lf 1044916484390223892) (lf 2885804043)) (node (lf 1466419) (lf 864791193677381648) (lf 1466419) (lf 1466419)) (node (lf 729111) (lf 98967589650478) (lf 729111) (lf 729111)) (node (lf 68727597867093) (lf 1135019264605519930) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 79724123619464) (lf 105563317362712) (lf 140748628885542) (lf 79724123619464)) (node (lf 135252682399922) (lf 756688306724732952) (lf 135252682399922) (lf 135252682399922)) (node (lf 778319) (lf 139649520484448) (lf 778319) (lf 778319)) (node (lf 1153058410180968664) (lf 131948912312392) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 204817) (lf 1080971125167358006) (lf 97860561862706) (lf 204817)) (node (lf 954875284410613892) (lf 918839887301017624) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500509225) (lf 116554675683374) (lf 66527500509225) (lf 66527500509225)) (node (lf 1157564758855909568) (lf 107757710114876) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 1062926485121630220) (lf 11074084997)) (node (lf 10994736874783047434250) (lf 756683905322778640) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750412365) (lf 819747497601056808) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452495) (lf 1080969475899916342) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 95117487743115) (lf 3482023) (lf 8560036937906308562980) (lf 95117487743115)) (node (lf 1482805) (lf 1143993478645497872) (lf 1482805) (lf 1482805)) (node (lf 5973385289) (lf 1116991675178090548) (lf 5973385289) (lf 5973385289)) (node (lf 139104933028053) (lf 139646433230906) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5704458261) (lf 107213658587176) (lf 1153049059096592422) (lf 5704458261)) (node (lf 11511308765289750364184) (lf 1135001674298916888) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1990887) (lf 1135006070465789998) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675347516) (lf 1135019264605683788) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125905692598437) (lf 131954281152547) (lf 127550328635448) (lf 125905692598437)) (node (lf 57729259970569) (lf 7822338305145354944536) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621465768) (lf 7822239241346715402292) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3326217) (lf 666607515668217864) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3408207) (lf 801718803024461838) (lf 11208351879)) (node (lf 26941189349415) (lf 94567664254992) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750363153) (lf 918839888374759464) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722499121) (lf 8855392018564662329398) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 43433863536647) (lf 3441021) (lf 855774093315112996) (lf 43433863536647)) (node (lf 64325255864341) (lf 1134986279256653840) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007699) (lf 12886310984) (lf 1007699) (lf 1007699)) (node (lf 8121147447) (lf 1080976073640771660) (lf 8121147447) (lf 8121147447))) (node (node (lf 954862087250813060) (lf 136352529481848) (lf 7674701312056231444522) (lf 954862087250813060)) (node (lf 1564735) (lf 864790094702608408) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 116553870164014) (lf 15906709733) (lf 15906709733)) (node (lf 2089087) (lf 1135023662652194900) (lf 2089087) (lf 2089087))) (node (node (lf 88859811084653856798556166) (lf 927853686511222860) (lf 1098982770468175932) (lf 88859811084653856798556166)) (node (lf 15772278987) (lf 1080947480969609240) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 954868686199095348) (lf 15772246187) (lf 15772246187)) (node (lf 3277089) (lf 7010528434717234380808) (lf 3277089) (lf 3277089)))) (node (node (node (lf 92918464454791) (lf 3440987) (lf 738671706507608084) (lf 92918464454791)) (node (lf 61026049777679) (lf 1080943082922688528) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728659) (lf 9150512894450206359592) (lf 1728659) (lf 1728659)) (node (lf 1153054011731837160) (lf 113262583201850) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3288473615) (lf 107215269789712) (lf 1044926379994775590) (lf 3288473615)) (node (lf 31339772796967) (lf 1080943082923098128) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 954875282731991116) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466164280) (lf 136352327729248) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 107214463893556) (lf 129749620326448) (lf 1269787)) (node (lf 2097345) (lf 819738701508034584) (lf 2097345) (lf 2097345)) (node (lf 6912794663) (lf 113254932742190) (lf 6912794663) (lf 6912794663)) (node (lf 1153061709118554302) (lf 936823494854443016) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 31339370061863) (lf 1117009268907638868) (lf 1099008059235991612) (lf 31339370061863)) (node (lf 130306960662733) (lf 927836092513239080) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104396091597) (lf 927840485727911988) (lf 139104396091597) (lf 139104396091597)) (node (lf 3309867) (lf 882780298319200264) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 873778601320824964) (lf 3326265) (lf 738667308729532428) (lf 873778601320824964)) (node (lf 128104447385737) (lf 6641512492847125954576) (lf 1153051260938453072) (lf 128104447385737)) (node (lf 131405666967751) (lf 810740296735686696) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438094895) (lf 927841584031416374) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10403029131) (lf 3195245) (lf 8781505944386189901844) (lf 10403029131)) (node (lf 92484965266054652776169490) (lf 8855256889685120040976) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 974919) (lf 11543314478) (lf 974919) (lf 974919)) (node (lf 68727329300565) (lf 1080977167783411770) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 114358941237384) (lf 927848735823216664) (lf 1044926379994873894) (lf 114358941237384)) (node (lf 31339772813353) (lf 9371702677753190219800) (lf 31339772813353) (lf 31339772813353)) (node (lf 876645) (lf 1144050656337707128) (lf 876645) (lf 876645)) (node (lf 8523833403) (lf 1117024657037197384) (lf 8523833403) (lf 8523833403))) (node (node (lf 158336117047312) (lf 113262784528442) (lf 855781789896507442) (lf 158336117047312)) (node (lf 1630279) (lf 1080969473886650392) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205353373736) (lf 1144030862041055278) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3219847) (lf 130856044576828) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3408201) (lf 8560226075896518934540) (lf 13221601413)) (node (lf 128654404575370) (lf 864783497095872528) (lf 128654404575370) (lf 128654404575370)) (node (lf 62127843434569) (lf 9371765736944066543656) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144046262788374734) (lf 954863182198407222) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 112709673787525) (lf 3252619) (lf 936838887815643172) (lf 112709673787525)) (node (lf 64325255864371) (lf 954868683783176208) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120967257) (lf 100067101638710) (lf 8120967257) (lf 8120967257)) (node (lf 136905641074869) (lf 1144052852273938490) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 83418980840614172431630340) (lf 1116999921246863400) (lf 801734196187250730) (lf 83418980840614172431630340)) (node (lf 33539064422427) (lf 83566776401944) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990851) (lf 100060390408238) (lf 1990851) (lf 1990851)) (node (lf 141304224768245) (lf 8855392031758801862734) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 125906229502117) (lf 136352327729219) (lf 17180360760) (lf 125906229502117)) (node (lf 99135754527527676485877768) (lf 9298077831044803428376) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315742795) (lf 9297978767246163886132) (lf 7315742795) (lf 7315742795)) (node (lf 3293455) (lf 738665109706276872) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3375445) (lf 1071934784022183950) (lf 1122313)) (node (lf 34637904994343) (lf 1080958478233501712) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858316945) (lf 1116998271979421736) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488242360368) (lf 1080963973644025910) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9731956871) (lf 3359103) (lf 1071946878650122276) (lf 9731956871)) (node (lf 64324987297813) (lf 9298077826646756917264) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 12886311008) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114800375) (lf 954876383585796174) (lf 17114800375) (lf 17114800375))) (node (node (lf 1253401) (lf 107214597963822) (lf 97860561813552) (lf 1253401)) (node (lf 69823216672815) (lf 7822230218754297856024) (lf 69823216672815) (lf 69823216672815)) (node (lf 16443613413) (lf 138546787074094) (lf 16443613413) (lf 16443613413)) (node (lf 14093884494345342271550) (lf 9372026969911710318676) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 127004935774343) (lf 1117004870861127756) (lf 1062957271447273532) (lf 127004935774343)) (node (lf 59928820162635) (lf 9150666008041444212760) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930661) (lf 1135012671294242868) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260709) (lf 855758700152225800) (lf 3260709) (lf 3260709)))) (node (node (node (lf 92919001325701) (lf 3408225) (lf 747678906030800916) (lf 92919001325701)) (node (lf 91277957943850287122137102) (lf 6715425569931664982032) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102762089264516544363790356) (lf 9150539916047970631720) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 136352327729210) (lf 1990771) (lf 1990771))) (node (node (lf 44531361882121) (lf 954870333050617872) (lf 140748628820006) (lf 44531361882121)) (node (lf 31339772698647) (lf 9150666003643397701648) (lf 31339772698647) (lf 31339772698647)) (node (lf 794717) (lf 954876382243618894) (lf 794717) (lf 794717)) (node (lf 13872496542763149099064) (lf 1135043458425127032) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1269899) (lf 98962489376803) (lf 936853181466918960) (lf 1269899)) (node (lf 1614019) (lf 9371765728147973521432) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 136347495497774) (lf 15638257863) (lf 15638257863)) (node (lf 141304359002353) (lf 116009617195046) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 57728185999399) (lf 1144030866671910996) (lf 1153029269497610302) (lf 57728185999399)) (node (lf 8707854109071898132676) (lf 1116987276863143976) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 954862083492184116) (lf 139104127590573) (lf 139104127590573)) (node (lf 3178801) (lf 1071931485487333384) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195187) (lf 8707800026287440527368) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 139646433230915) (lf 1153052359242137662) (lf 31338833158153)) (node (lf 8707854109071898083468) (lf 105564390932520) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855504637150434525356) (lf 1080962874132398132) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 756688309476966532) (lf 3539297) (lf 801722101559345172) (lf 756688309476966532)) (node (lf 62125695639569) (lf 7822230214356251344912) (lf 62125695639569) (lf 62125695639569)) (node (lf 8117540287063797563540) (lf 1134999473396383784) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9224480056519836713138) (lf 6443040826) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398537) (lf 1144021517400522768) (lf 1153019372282200102) (lf 44533509398537)) (node (lf 93696104730989123407855638) (lf 774711505085333528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761933) (lf 116559776055380) (lf 761933) (lf 761933)) (node (lf 141303956283609) (lf 954876376337989704) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10478164998019837231116) (lf 1144021519816441908) (lf 1062963868517138480) (lf 10478164998019837231116)) (node (lf 46734143692805) (lf 954846689523875864) (lf 46734143692805) (lf 46734143692805)) (node (lf 15503777959) (lf 1144026463994478638) (lf 15503777959) (lf 15503777959)) (node (lf 141304224751857) (lf 116012436029488) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 1153012773467504652) (lf 4630585349)) (node (lf 127554691580040) (lf 7822104113566684741648) (lf 127554691580040) (lf 127554691580040)) (node (lf 1071971074416656582) (lf 8855247895680004816936) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 110621361578709332299202606) (lf 1135007169977466934) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 13624270987) (lf 3211631) (lf 1153049057888632852) (lf 13624270987)) (node (lf 133602945179827) (lf 79169669513232) (lf 133602945179827) (lf 133602945179827)) (node (lf 1777863) (lf 138550008840238) (lf 1777863) (lf 1777863)) (node (lf 112434676543674628493180980) (lf 1080980466318344250) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10403094675) (lf 1135014318682636312) (lf 7674701309857208188966) (lf 10403094675)) (node (lf 66524279136281) (lf 105564660236312) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 98960878764078) (lf 942187) (lf 942187)) (node (lf 16980599019) (lf 8855365009061525962828) (lf 16980599019) (lf 16980599019))) (node (node (lf 10773132748219717271556) (lf 139651063988282) (lf 140749434224690) (lf 10773132748219717271556)) (node (lf 15503843527) (lf 954846689523990552) (lf 15503843527) (lf 15503843527)) (node (lf 132506789388457) (lf 1135039055815114798) (lf 132506789388457) (lf 132506789388457)) (node (lf 3350935) (lf 140751649882174) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3244363) (lf 747675607227482126) (lf 1006706695)) (node (lf 130303739076749) (lf 8855193839290336739344) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 954855485616898088) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 918834385984782390) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7527046280383705464964) (lf 3473785) (lf 9002812838871671652388) (lf 7527046280383705464964)) (node (lf 64324987412517) (lf 1144019868133081104) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711885013) (lf 11543314490) (lf 16711885013) (lf 16711885013)) (node (lf 9298276040563618513076) (lf 131954281152584) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 117108257235077) (lf 13087801516) (lf 855777391849996330) (lf 117108257235077)) (node (lf 94905178124558541550600218) (lf 83569326538776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258149) (lf 1116992771199516718) (lf 7047258149) (lf 7047258149)) (node (lf 139104664527069) (lf 1135020364117311566) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1026919682631049348) (lf 113262784528456) (lf 1099005860212703288) (lf 1026919682631049348)) (node (lf 5167996939) (lf 9298086838244058185752) (lf 5167996939) (lf 5167996939)) (node (lf 16846266603) (lf 1080962874132086836) (lf 16846266603) (lf 16846266603)) (node (lf 3375389) (lf 747672308692598792) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40134926082057) (lf 3539285) (lf 1062927584633257998) (lf 40134926082057)) (node (lf 61026184060943) (lf 819734300642885648) (lf 61026184060943) (lf 61026184060943)) (node (lf 131955422773392) (lf 1134999473396187176) (lf 131955422773392) (lf 131955422773392)) (node (lf 141303419363561) (lf 9298239977124063477814) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 927820697673220230) (lf 3506559) (lf 765703199876530214) (lf 927820697673220230)) (node (lf 134702322573461) (lf 9298086833846011674640) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728715) (lf 113261241024584) (lf 1728715) (lf 1728715)) (node (lf 17114783975) (lf 1144027567935701070) (lf 17114783975) (lf 17114783975))) (node (node (lf 84628054252196339615170568) (lf 6442827811) (lf 130849266139184) (lf 84628054252196339615170568)) (node (lf 17114325175) (lf 9371756720948718764056) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 116561118134318) (lf 15369543845) (lf 15369543845)) (node (lf 141304358953151) (lf 1135039055815114848) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1035927981128999046) (lf 1117005970372755534) (lf 1071971067906097212) (lf 1035927981128999046)) (node (lf 59928551661581) (lf 9372080980121890029592) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091627) (lf 1135006070465953844) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227943) (lf 7674647250169005228040) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1153052355618258952) (lf 1597573)) (node (lf 57728186064937) (lf 1144046259834699888) (lf 1153049061109858372) (lf 57728186064937)) (node (lf 100949364644900102929465414) (lf 92365419561000) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574823) (lf 9150666023434607001652) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1006739467) (lf 3342691) (lf 1098959680723943444) (lf 1006739467)) (node (lf 1369155862660497424) (lf 9297969740255699828752) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 729171) (lf 9298275998224501112872) (lf 729171) (lf 729171)) (node (lf 68727329415221) (lf 139646433034298) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 114908697059469) (lf 878301993096364056) (lf 1044926379994841126) (lf 114908697059469)) (node (lf 135802505322675) (lf 7527028270378879615000) (lf 135802505322675) (lf 135802505322675)) (node (lf 16980353229) (lf 131952938975328) (lf 16980353229) (lf 16980353229)) (node (lf 1153058410315284696) (lf 1117009263874179144) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12751945870) (lf 927848737836482614) (lf 1071984262045827120) (lf 12751945870)) (node (lf 125908377247941) (lf 1134990677303050264) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642313) (lf 1117005965339246638) (lf 66528037642313) (lf 66528037642313)) (node (lf 1157564759124410608) (lf 140751649783858) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 855760899175579660) (lf 4630814725)) (node (lf 58827831894059) (lf 9297843639466133225488) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071970524325265550) (lf 819747495050919976) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507192058063) (lf 927847088569040950) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1155085) (lf 3375473) (lf 747687702123823140) (lf 1155085)) (node (lf 1089971177462849682) (lf 1080943082922786832) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 135254427451590) (lf 98967589814324) (lf 135254427451590) (lf 135254427451590)) (node (lf 139104664576213) (lf 131948912312378) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1220629) (lf 878301994170105896) (lf 8560226090190170095654) (lf 1220629)) (node (lf 66524279021593) (lf 94568201322520) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990885) (lf 98962489376814) (lf 1990885) (lf 1990885)) (node (lf 2072701) (lf 9298113888429124780108) (lf 2072701) (lf 2072701))) (node (node (lf 10773348927598900822020) (lf 116561320345684) (lf 1153055656971763762) (lf 10773348927598900822020)) (node (lf 57729259986953) (lf 1134990677303164952) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063144) (lf 819754092120686644) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211529) (lf 639585917903945736) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 765690006005432334) (lf 9597689991)) (node (lf 129753983303820) (lf 94567664042000) (lf 129753983303820) (lf 129753983303820)) (node (lf 53331750395921) (lf 1134999473396072488) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856716849) (lf 8855364996966898057270) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1171471) (lf 3375485) (lf 1044925280483213348) (lf 1171471)) (node (lf 64325524332597) (lf 79171280240656) (lf 64325524332597) (lf 64325524332597)) (node (lf 761931) (lf 136350985551930) (lf 761931) (lf 761931)) (node (lf 9298276040562678857908) (lf 927853686309896268) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 954846693886673028) (lf 11543511107) (lf 1071950177185005610) (lf 954846693886673028)) (node (lf 8389107771) (lf 1143997876691910680) (lf 8389107771) (lf 8389107771)) (node (lf 7852564549) (lf 4832313390) (lf 7852564549) (lf 7852564549)) (node (lf 1153060609606910172) (lf 9372081009808703979598) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 56628540137479) (lf 136352529055816) (lf 1044939574134423612) (lf 56628540137479)) (node (lf 13893214411) (lf 9150539907251877609496) (lf 13893214411) (lf 13893214411)) (node (lf 16040943819) (lf 105565196451892) (lf 16040943819) (lf 16040943819)) (node (lf 3522845) (lf 8560036922513145774088) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760605869320014209030) (lf 3539287) (lf 1153035863346249742) (lf 79791760605869320014209030)) (node (lf 34637770743823) (lf 927820693310390288) (lf 34637770743823) (lf 34637770743823)) (node (lf 1745107) (lf 9150503887250951602216) (lf 1745107) (lf 1745107)) (node (lf 132507057856721) (lf 9372080996614564446262) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 44531361898509) (lf 878300893047848976) (lf 91263223595046) (lf 44531361898509)) (node (lf 134152566751380) (lf 9150539902853831098384) (lf 134152566751380) (lf 134152566751380)) (node (lf 1663131) (lf 136350985551944) (lf 1663131) (lf 1663131)) (node (lf 2039929) (lf 1135023667215827028) (lf 2039929) (lf 2039929))) (node (node (lf 14496768148) (lf 136352529055790) (lf 107756703416368) (lf 14496768148)) (node (lf 17181450430) (lf 7527091320773662916632) (lf 17181450430) (lf 17181450430)) (node (lf 7047274535) (lf 138551351017518) (lf 7047274535) (lf 7047274535)) (node (lf 140204310388927) (lf 1144052852273938528) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 31338833174565) (lf 116554675683395) (lf 1071984262045827132) (lf 31338833174565)) (node (lf 100344827939109294114897932) (lf 105564660367400) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091621) (lf 9298077846437966217268) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162411) (lf 1098953083654176776) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204363) (lf 3178809) (lf 666609713886167052) (lf 1204363)) (node (lf 92919941079177) (lf 6198790635077291409424) (lf 9003056057440805912656) (lf 92919941079177)) (node (lf 100949364644899552838074382) (lf 6715425583125804515368) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 61030076637231) (lf 9372080995515052818484) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 2885902347) (lf 3309929) (lf 1062930883168141332) (lf 2885902347)) (node (lf 32439284441139) (lf 819734301850910736) (lf 32439284441139) (lf 32439284441139)) (node (lf 680007) (lf 100067101294638) (lf 680007) (lf 680007)) (node (lf 68727597867061) (lf 1144026463994478650) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 936828446616682632) (lf 107215269855256) (lf 855775192826740774) (lf 936828446616682632)) (node (lf 135252212596902) (lf 8855193843688383250456) (lf 135252212596902) (lf 135252212596902)) (node (lf 1040479) (lf 1117024660526923888) (lf 1040479) (lf 1040479)) (node (lf 2056315) (lf 136347495694408) (lf 2056315) (lf 2056315))) (node (node (lf 794649) (lf 1144021519950659638) (lf 936846584397103154) (lf 794649)) (node (lf 1026932878448541828) (lf 927847086555775000) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807751488355205487820840) (lf 1080980466318344238) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 1157563659344281792) (lf 129749620514876) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 140746884087820) (lf 13221568645)) (node (lf 11544125578) (lf 6641584550441164013584) (lf 11544125578) (lf 11544125578)) (node (lf 62127843434573) (lf 8855256902879259574312) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762366017742) (lf 1116998272918945846) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 112709673787531) (lf 3506545) (lf 1153012775078117412) (lf 112709673787531)) (node (lf 33538930286643) (lf 105562780532752) (lf 33538930286643) (lf 33538930286643)) (node (lf 8120901717) (lf 1135006073687605300) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028021) (lf 1117024657037197370) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46732801155093) (lf 954870334661230632) (lf 1153052357631524902) (lf 46732801155093)) (node (lf 11511308765289616048152) (lf 1144008873553674264) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1892547) (lf 1144013269854748718) (lf 1892547) (lf 1892547)) (node (lf 14020088513050675216444) (lf 1144026463994642508) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 99517145063557) (lf 131954281152579) (lf 129749620326456) (lf 99517145063557)) (node (lf 57729796874249) (lf 918817893310365720) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117024664621449384) (lf 819754094670823476) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3195149) (lf 7674512142180183867400) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3440975) (lf 8781451897892126474254) (lf 13355835527)) (node (lf 34637904994347) (lf 927836090902626320) (lf 34637904994347) (lf 34637904994347)) (node (lf 62127843385361) (lf 954868685393788968) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129454063665) (lf 9150539923744552026166) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9961448974183116652550) (lf 3473789) (lf 936838887815741476) (lf 9961448974183116652550)) (node (lf 33538661720085) (lf 1143993478645612560) (lf 33538661720085) (lf 33538661720085)) (node (lf 1007691) (lf 112163072344140) (lf 1007691) (lf 1007691)) (node (lf 8523800631) (lf 1117004870659801164) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691192343) (lf 138551552737404) (lf 8781695107665167712298) (lf 3691192343)) (node (lf 34638576148527) (lf 810731500642664472) (lf 34638576148527) (lf 34638576148527)) (node (lf 16443580645) (lf 6442926126) (lf 16443580645) (lf 16443580645)) (node (lf 14093884496544902529118) (lf 1144030862041153620) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88859811120682653817520134) (lf 954875284275494988) (lf 140750239547452) (lf 88859811120682653817520134)) (node (lf 13893197963) (lf 1116976278525444120) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023324234301610) (lf 105565196648500) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178789) (lf 7674611221371986198536) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92919001325703) (lf 3490139) (lf 738671706776043540) (lf 92919001325703)) (node (lf 91277957943850287122169894) (lf 1116971880478523408) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1744981) (lf 9298086847040151207976) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587536) (lf 116561118134330) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5435957263) (lf 107212047974416) (lf 1062940778772693030) (lf 5435957263)) (node (lf 31339772796951) (lf 1116971880478933008) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510321749) (lf 112161729544268) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466033208) (lf 138551351017568) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 483355) (lf 927848737702264884) (lf 130849266171952) (lf 483355)) (node (lf 1597507) (lf 8855256894083166552088) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118569510) (lf 116553870278702) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 1153061708850118846) (lf 950373879711924232) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 26940786663433) (lf 1135023667417153620) (lf 140753326932028) (lf 26940786663433)) (node (lf 121510062301325) (lf 954857690277511208) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104396091565) (lf 9150512901047276126260) (lf 139104396091565) (lf 139104396091565)) (node (lf 3326251) (lf 936823494652952584) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1089541) (lf 3359035) (lf 747674507178983436) (lf 1089541)) (node (lf 92919873962120) (lf 6715299469142098378768) (lf 1153052360450097232) (lf 92919873962120)) (node (lf 114912858267791) (lf 7527082322370501181480) (lf 114912858267791) (lf 114912858267791)) (node (lf 110621361578709332567834702) (lf 954863182198292534) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 11476770955) (lf 3244397) (lf 1153025968144105492) (lf 11476770955)) (node (lf 92487031319406406334308386) (lf 9150404794865009737744) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 581655) (lf 113261241024558) (lf 581655) (lf 581655)) (node (lf 68727329300533) (lf 1117005965339246650) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 114358941221000) (lf 954870333587488792) (lf 1062940778772791334) (lf 114358941221000)) (node (lf 31339772813337) (lf 94568200912920) (lf 31339772813337) (lf 31339772813337)) (node (lf 942181) (lf 1144052855360962684) (lf 942181) (lf 942181)) (node (lf 8255332411) (lf 1135043453861691464) (lf 8255332411) (lf 8255332411))) (node (node (lf 303139) (lf 116561319460922) (lf 936846584397135922) (lf 303139)) (node (lf 5302198343) (lf 1116998270905679896) (lf 5302198343) (lf 5302198343)) (node (lf 136905372803303) (lf 131948912312366) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227907) (lf 130849266458684) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 8781587004781436207116) (lf 11074183301)) (node (lf 15704875146) (lf 756683907067609104) (lf 15704875146) (lf 15704875146)) (node (lf 44535523123217) (lf 105564391030824) (lf 44535523123217) (lf 44535523123217)) (node (lf 1144046262788341966) (lf 100062001168438) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 112711552868493) (lf 3375481) (lf 1044925280483147812) (lf 112711552868493)) (node (lf 33538661834789) (lf 105562780729360) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510288921) (lf 1080963977670688822) (lf 6510288921) (lf 6510288921)) (node (lf 139104664461525) (lf 112163071557704) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99516071190675) (lf 1135014319756378152) (lf 8781451913285289263146) (lf 99516071190675)) (node (lf 67624059232299) (lf 105563317190680) (lf 67624059232299) (lf 67624059232299)) (node (lf 1089999768121016514) (lf 927841584031383598) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 141304224768237) (lf 9150539936938691559502) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 810742502202318980) (lf 136352529645688) (lf 1071961172301299768) (lf 810742502202318980)) (node (lf 99135754527527676485861384) (lf 9371864807339775852568) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742763) (lf 9371765743541136310324) (lf 7315742763) (lf 7315742763)) (node (lf 3522833) (lf 8560027915313891016712) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133315338247) (lf 3391829) (lf 855761998687207438) (lf 40133315338247)) (node (lf 26941189316623) (lf 1116987275252531216) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595473) (lf 954855485617012776) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312604388730732592) (lf 1116992771199860790) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 113809185431687) (lf 3383707) (lf 1098968476816998436) (lf 113809185431687)) (node (lf 93089501971846011145191444) (lf 9371864802941729341456) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810643) (lf 131954281644144) (lf 1810643) (lf 1810643)) (node (lf 16712130791) (lf 113262583349326) (lf 16712130791) (lf 16712130791))) (node (node (lf 31337759301641) (lf 13086703662) (lf 1071954575231434800) (lf 31337759301641)) (node (lf 11732696719070832541742) (lf 810731502253277208) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 15906676933) (lf 139646432919598) (lf 15906676933) (lf 15906676933)) (node (lf 115457101795695841518534718) (lf 9298276022413756923988) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127005875298439) (lf 1144026468625399884) (lf 1071964470836232252) (lf 127005875298439)) (node (lf 59928551710789) (lf 9298239960631389061144) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 1144019870549000244) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309861) (lf 936823494652854280) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92919001391241) (lf 3440993) (lf 801722100888240148) (lf 92919001391241)) (node (lf 91277957943849737030778894) (lf 810727101656629264) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974726248130400632852) (lf 9298113868637915480104) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 138551351017530) (lf 16577896691) (lf 16577896691))) (node (node (lf 3288473613) (lf 107212048171024) (lf 801731996895559718) (lf 3288473613)) (node (lf 65424767508519) (lf 9372026932528314974224) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820749) (lf 113261241172046) (lf 6241820749) (lf 6241820749)) (node (lf 141303956300021) (lf 1144050657679884408) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 172045) (lf 107214464090164) (lf 1044939574134423600) (lf 172045)) (node (lf 1630403) (lf 105563317288984) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 139646433034286) (lf 15638257831) (lf 15638257831)) (node (lf 141304359002305) (lf 140748629106726) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 57727112241161) (lf 131954482479200) (lf 8781587032269226901566) (lf 57727112241161)) (node (lf 8117504253868195217548) (lf 1135001675372658728) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 8855392017465150701620) (lf 130307497500845) (lf 130307497500845)) (node (lf 3211569) (lf 140746615652360) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p37133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a2c0468fe71fee0cec691408d8246293c0d8808d002e34c42db8fcd1fae068c0f592751fee0aac15882f30a6a074c3f187e50f361e743fe87f1255a08d42e09008a4eb048c52781b1011a005c69885b71fae068c29082350fde1e6c40b82ab24ea0bcc09181eb251648b419852ad802e34c47eb812303d64a2c7ef8d250516190c69182ab05620ce429c900106c618e2936c5390c71496639890069a530b8c9368fe6949f34c42db8d291f623f7c07a811d149d1e663cc80069a5334c47eb928b192a026c7d68ff724b234a2698cd311fbe4ab404f80a51f5a04647d880ed149e099c80492b38ba208e2956cd31046d4a363c4836ca4cf03b41444d3182464a2c7ef824103623eb46988011014a3ec4933811901da3f345328a8104c64ab495990009a633f7c1208fad0486401c09181b125164a347e68219200a194c6988fb1023203b4545863f0ced34c67ef8243200e048c9468fcd04324014329928b0362015431f90090cee34c46ec8265200208fc29992b386c207a2946cfeb1fee090c09181b1036a0724113863f251949ee2bc866724f50a7e0d082f5053d4a360d08fdf200e048c0f5928b201248ac2b88261051634c469287fd0b5619e43cd878b0fc634d40e9873105ea402c9468fe6a55f1f8c46592ab8ffa0a22950c5610c09499e93382411f5a4a2c7ef8fb1023203b412f8a64a4cf4a2c7ef92671929182e3978605201a190c331866d20124014378860aa537174c2795003a5220a421cdc47708f2400c1be83fb0735048e0918fea8ea713b4201474b8e96138c3a9528580b212ba93dc7690c7134a67f382e324f507062bc85b08247048c7d681831fed048e7fb812320164a2c01d8d290482091c7eb92ab200e068c39881c1038a4a6c7db82e31fce0cec118928506a54a6e0c08ff68bc3178493ec28b184f4ad444e41c1a00e4a2c7ef855b037a4014329820f184e306c0e08c2a9a533f7c7fb81232016070c2ad8561200a401c329820f0e622fec5f78bff03831e2c33d41239fee4acc2b281230382090c95082411fbe4abc052863f047e402429992b91f9a06842b88d2905ca3fac7f381f524fa4a6a694cfad200e4a2c951900308020f9c69452b980aa0792957cfad25163f7c7d8811901da4abc53252b78f6e4ad646687fea567048c7ef92b31f9a4ab40f2801100aa18fc7d8826720114ace7ef826104be40247d892b1814a18fa956cfdf0a66160c11f9009014a099c7d8527d85e60bd47e682a383c2078c0088533047d07062b281c103860ba401d927c8247159409181c103860ba401d8fb7053b3fdc0c28fac82474aac7eb81a30aca4a2c7ef92ad200e4a842df8ff7049e4ac401d8231038a1fbc3f982e905ca1e6c3d08fb71fd63f9c3fe889b1012048c147829d05460a2c07482f305ea147c1078fcd0bc640141ed857f018a00440f352b19fae159419d824f1fce00ec17281c4a55b091c7d68ff7255a4abe174927aa5573f5c7ef85b704b24aac02a8fb0a55b091c7d68ff70aca071401f927aa5573f5c7ef85b704b607942c19008a553004c0a952a786763fda451c7a711454a6e94d828aa54b232c3f152a38086159c0e252a1a00e3f7c32186532456401480685790e0a16ba94fc89b0bc54a76331900ca53720040e987e78f421f9a447c5290f4e223a945d28b1fce4a6c7f547d591561f5294dc2b71fed4a6601f8565038d10961bf8057084a16041d552978b7e08ca416c6430c721da480645c98b8e1724279435f8ffe20b4145835f0c86194c3268755200e40242e28638a52b3f5c94a8fdea5174a2c7db82b524e94a562db8257061a400293ac129007e49d2949c28b25231f8c46587fca51f1ff4146528d8d021b1a945d28b1fd508c611882331f5a16fc1239006a5170b347fb4231812208c2944c8cd0fe14a1e19c8ff6853b048c14e5285a4f220a2941c37d0086159c1cb52818ed21e5293fc37d0086159c1cc423d8b9608f293ecfad24f706147db527991961fba93bc8cd100d49d60a9814d24e713240b94005800a0a82203c0110475100620384e1080120d645e8834a4e3010c2b381c2a4df00ec061526d85ea3faa935c89f0fb722f43ed52698d020ac2445c7a1111614a2933c25f04c23ec480480a50ba208ea305c56b0b2d1826304852d0c1549960d1804b04d60752931c325065e2daa7eeca8d15de1a845804fd5809215bc0ea4fd397fa164c6774fc39fba3f0c7e9825d1fa93f767ee8fcb04ae3f127eec26904aa3f72930c227043e156c2d6525f8d02155c362525d814a496e2e5823ea4b30cec64c4841916a21022dbcfcd1fbe09547eb45b58b6e14ac2da52578ba218ea92ac2b30a7208fa929d23b032649460be801c8b9f0df42418563073517362e785cd09e5493e43e859d91a6217a2cdc59d0a36166a056c17d01594936469887ca4970f0c1f4524987ae10ba923c4af0ed613ca42dc8e7081e1eae3d5885aa48b05240b85243879e0ff2920cfc51fb207f47f0463f8ba208fa31ec63f0a6618f291fc4cb02e548f60bb834b068948ee0bd81928bf7155c2d645e98bd217ec29f45eb8bd617f429f5239852e0c1a91bc4c5064e1bda91ac64b0c8e47b2919c17b029948c65cf8e37063e376a917c5130a2a3d12916cfb702c63faa915d009200e19247ef40a1813a02842795229833e06aa913c0390189) (ReplayFast.packedGroup 6 0x232c3d645858b0e1614257479b8ba218e23b3c6e90ee506e62c381b8825714e409582b08e2b14cc386c05103c9028601c80a101851a9e95a87d8811b15fc04646a38b0618e2066c0a909e50326064800b0199182e2658170880f160c2e8840703d10c3e2bd8683061e1d9c38186ec8bc3158c36345cf8b8a09422dbc5c104e2025411a457383322c52293c1971489149609482e724d113d604a826b04690d7e43c883686a74a943eb429f8a6614e40f48013056508ce008801703d214d415942318aae16c20dcc05903cd048e02085ce800b3f7c09181eb1a623f5c0d18005043240140dc82331fee0a7c800833904621fbc3f8879b0f3a1ff414582890c9a194c80490070b06091c7d680ed1f6201540f482f306bd0a7e7ef8123000a3fdc11981b9036208648028d311fae07ac14f8fad048e401c2df86530a82178414587310ffa402c3cd87ef24ea3f9c18683338d020ab214fcfdf0246001411981b90432401469881eb015e093c14f87ef0f361ff4145864d2012160c2e2882c853f08cc09181b90362001493a8fe7061a0a7615582ad002614d40f442339a623f5c14e92951fce4a9c6988fd71fbe095c8008123053a06e40d8928b06c237020dcc1b91a623f5c7ef829f045e08ca14fcff71a623f5c0dc85bf200e15842e090090b72149c28e8123000a08648028feb25160a7c8008339253a1814806872f0e860d4c805882b0de21a8c17dc7a711750a7e0028d311fae06e42e090090b0616fc80385b9105a4a7465141b98246001410c900509ea15ac8048ff7053e0bec0dc82e506664002291c70d09521c5227acff70246001410c90051fd607ac7ef829f05f60b9480585430de206e4800830d053a0ccc804864d0516165c400839b917a2252199c005061a0a740918feb0432401480586f10b06326c65281e900260acc29c8683105a1c343c68ca2853b00146988fd7053a3f7a0dccd311fae3f7c12b928703710bee7ef8d311fae3f9c19d81b90467095c17d90008373048c14f81b91fbe001410c90051a623f5c0d181eb251608cc3f7879b0ffa20a414583530c861934329872f2012401c2e2860485f700146988fd71fbe096c12c90091f62160c02a81e906c2331214fcd311fae4a2c14f8fe7067632aa14fcfdf1a623f5c945829f2002095c64a429f800a34c47eb928b1fbe3254186829d84b609648048fb1039f160c046c05503d1001669885b71f9a3f5c0d1812303d64a2c7f58005011a3f9c17a81d30fca1e743f888071fee0cec14f8527046502360028feb1a6216dc7e68fd70346048c0f5808d20020bec0e987e50f3a1fc40e792870461073e09181eb1a623f5c0d18fcd0b6e00147f5808d20020bec0e987e50f3a1fc43f1879b112620a4113855b2516073c17292871fee402c119929706a614742dc860b200d073e9458d310b6e3252046c1cf000a023469885b71f9a3f5c09181eb25163f7c7fb8c95036e0b8c1728fb7053a401c2df83330f36202214ec123044e156c14e85790b8a19840e7860509ea181c287839b0e9913d63b68638873749ec113429da0123f7c69885b70246073c0f58fd71f9a00142e083330f361ff414480e92516023464a81b705c63edc061829c8667068c3f187ef03aa000c11a41cf800a34c42db8fcd1fae068c09181eb039e40242e0833303aa000c11a87ef0f361ff469881230b6e07ac7ef828b051248ac12380ff1f590cce6988fd7201217040d1812303d63f7c3f187e50f361e743fe87f1046a02447d6824724560a2a0e7c33305e6048c0d881ce867f23343db43338246089c09181b1055a14e493d900c800b048c1138feb1a6216dc7e685210ae24024002833305e60bd417d8fe720020e6c3f7879b0ffa0cfa1cdc123036234c47eb81a3251608d404882ad1f5a14e4340824720163fdc803927b0e621d2c69a433f9fd63f3419982fb20020bd47f382f3024600140d88571201215a469885b703d64a2c7ef828b0c8634941b28639067b14e41564333824600140d88fcd1a6216dc7eb81a303d60ccc00181d10fca1e747fb87f104620ce40e790008667048c2b485211fd634c42db8fd7034607ac9458fdf046a1fbc3cd87fd102e0a2c19986430dde49820e7cd310b6e4a2c69083611a4900160918d310b6e4a2c00281b7192900160e785211a6216dc7eb81a3000a08cc943900119360d8464b40059fd6073c09182270ab6071c7e68d310b6e3f5c0d181eb25161fbc3f8879b0f3a205c3f2833103a2000c0028fe705c648b20e7c123044e156c0e38fcd0ae240242b985690a4a148c290851b1fd634c42db8fd703464a2c7bb82f5039e0bec6948fe71f6e0b947fb900b07360cfc19e925900360484154812b0a7e17142e6900709ea1cc43d482350fde1fcc3cd87a111721e7c3538139000d1ea68009009201a1da46988fd71ef23dd404c84dd10e61ea465488e10eb9496669885b71fd6048c1138fcd0ae2402417a8fe705f6400417982b30a7249ec1ba8c9a90131ff414480e9030a030c7d6439b9a623f5c0d1928b030a08cc7d687ef0f3620a444988b906a6496409181eb251617141cd860b0d4d001669885b71f9a3f5c0d1812303d64a2c2908523046a1fc43f9879d0f423fac3f2880905ea00140e852759a623f5c0d192a70461293e3f987e724c902367f58123149e06c469885b71fae)) (q (ReplayFast.packedGroup 6 0x1743a485d90bea335c08f934b815e0fb29a4c3c31ef2335a9a3c8290e461dc437486e71976326c0f181cb22194d1631880e10ee212b4964534399c220a4272850f0a1a062c66b8cdb019e038466c8cd5078610d425e85130b2a0e141cf83b908224cde98d883aa63f331498f8ce10da61d5466e879509fa12f499b93070e3a145c99c875911ba237c43d851919aa4d062188947088e10ec66b8cd90bea03841e7818b0852100c0bd817d07524cfe05e801c88fb11ac23e531f99c21b4c6628cdd09fa4c7c66f871d0a2e4ce43ac88dd11be21ec9668cd4a63f33843698cc509fa12f499b930719c212f4369871d0a2e4ce43ac88dd11be21ec28c843119aa4c7c21d84f119b24cf6070818aa677165466a533986b6326a99bc71d09ca143c66b84fd0a2e06640c6818b14a60d54070875919b2237421a88df10f61462676c5910b2a33b299ac39f07794cce32f88c32663231445852c3898e4b0a997c7130afa12ba996c77b26571b743875329870a0ee2993c50f0a1a335c1c28cdaa64b114c66a532185da4c8417747a3800e21e43d144898d861222991c46b025e11fa990c03f03854c7e66a843b088e336466b85f5079e0ff43a485630cf619e431785b2a63b221443247bf90621efa98dc8df10a54c6635b874ca62f145c3699316a5fb0d7497e53178c2619743ae93159f5a22ba989c6dd0ef63fac945c70b25161fba961c46f25854c4624a849306114c3e23584b702761a6c281847e916722d4459530d8a1e17d43a44bf389e61d245f985f507b14c2e36f859f0e154c262878748a60f066452953058b221bea981c77b0dba1dca961c6b525854c063c38678891311bc2868488a48343d41099240a5ff1e1c7bc52fd83960c2297dc8e50ff722d43fd52f9832e2c9a97bc46f09114bd637b92e7a5ce2342979cb070ded4bae0a492ea8297052c0a1801ca5e3163c1de52ef8a1a1d42976c3cf09e54bae23784c905e249c424552e984ba4122973c8d311814b963e6888511b14b8e38d869725c30d3439b52c7a58e1bca5fac6e917e94b7e264816e97eb1dfc5fa52dd88d61a5423f4bf9879e11a25f7c4e503192c1e2ce88c0946701e4039801c92571e2c1ba482997de2fe44148fdf02f60d840c8892b032e06645838a3301ba325c03c816b02e60514254831506320ac429a81e4a5b705cc0b7803324e922563698894a5b30c1c96bc34524b3204491cc8d310413dde235838508f5203e46f880e98033eb445f4bff873e21a646f886909452ff637186e70a7d2fee4728859916a21625fbc5f508c2100a5fac7230ee52fc6361850d0e992fb636a832124712fae25b8be98a1211ac34a8737030211fa414cbeb17d22fe45f78bed02ee12c425484a710522ff428984fd032e06645838a3309922fdc5f8846b17ea3004953877f0f0a2ffc5fd834f0e361a547bb92cc97eb144c4148bfd0daa1c741ac875911ba238446f88d310f621cc28c84dd086210ec1e0925917e92fa65f78bf917d62fa460083651256065c0cc8b07146606340c8879f02f6037400e807902e52fa65fc851710522ff436a892b032e06645838a3317da1c741ac875911c2234c41092d317d24b560b781731faf00cc09f8fd6a5a70a5c91e448982921222968c4c1259f163c37d52cd8976114c28c52cb8e4a1d32964c45f08594b1e24e83bca58b1b8438752b58b4a14fc5f9c5e70e4e1d22414cbf3105149d61b08c97009e06425f9d2b518022fbc5f9878917fe1c645fc84fd0f1a2fec265851712560664519816f02e600cc0398bf10976114c28c887b11be237464b8beb0dae1d641ac8bec992f0d847ef879f02f600725f9d2b51802325c265870f0dc22fac5f683590e3a1b44256851717f213f40cc8a3317e212ec3ac88dd11be21ec28c8431088e10ec5f9927517e94b0e2868488a58304fc00e52bf8a5a16c295ec4f10e99204e46288128f8b23143e252bb8dbe1b6c29f52b58dba2fbc3c192a6a55b18c421352a786ca1dcc94ec4f103194a5639587290a7d4a2e23987290d0d4a1e1389176a4eb0f3c92cc0e108514936237850b091148b62378488a45711741e783fea01b0f04202448588de1212805c8851105022e09482aa81130224004808a8fdf16943f75009816240da803c6ad0d7614fa7f5c7810dba1aa435987231fd5325e5f78c97180240163c1900186ca0dba7f5c7711fcf18a4316853e9fbf0d840c64c9790522fbc64b8bf7099624ac0b7817317f2051c0a0819914663f5e0398fcd803a3ede0be80db0315325e5f68c9717d20d2c38e86890a0604ec7db8885104a23647e68bff0f120dbc1aa8361247a0a5c5f54fcd8a061cda64bcbed0e3a1a2435b86bd17fe2fdc1a78501192e3edc44288d90e6d3ede235886508fe12cc5fc48159062205242fc82d10bd3ec643d8fad91be23727bcc50f0bea1d3a7bbc7f10e6d3dd646988d09a63235445d847e90c3218439b88c511a934a642f88d31079325e097813510122c1a45dc8c510c1225628b87190f4e1d6441bc8d1105b234c470482b86ca1dca414cb07032e2fe2404c4cb02dd201e2bc87708fe3493446847ef8dba167c29f872b0c521dc22e6c46f0d72173429f47e38d521acc29f47c991a61f223dbc883110a23223d4c6e906291e9e38c87368f43131c387479f82fa06320d5c02f03551e7603585878fc6) (q (ReplayFast.packedGroup 6 0x22160ff8fd490f3068c94b4831899249120e8c1a103a10a860d282a083ab06840ea41d38342074a11ac1a304690e2e1bc838a871b0de41c641a9833e06a20d7c19f035d104628a841088ff11ac23f447b88d611ea28cc5130a311d6628b87588eb7145c3ad47578a2e1d5a3afc5170ebd105e28a8416882b145420a440f8a2a103a209c515082506b60cf81ac834f067c0d348279062209a436c88510d9211644288448f9b22143e64843910a210a3d8c8bd0f6120ce46688328fb323343ec4877919a22722bbc8b50aed214645a88508fdb22d43f64849918a2122092c8c5024921ae46288c290172314405484b91a6212a427c8d3109d20be46f886a903f237c40f47f991be1fe23d2c82f0f4921d641788ac90e720bc44c4839905e20e2423c879108d1ef643c87bc8f6721e43d9481b9156206a3e1c8ab0f8514a64658528879b232c1e6479991961e62438c8cb11491ee646587b88aef22442bb4529911214a2437c88d0a51137643a84dc90db21dc26e486b90e21372425c87309b9128e43784a2909321ac251484590da128a1e6c8450799211e42483cc8f83211c1e647a590960f32092c7c10249001e3d28006a6ef15bc0ebc1a103ad4b3628992cc8ebb145c3ae52378daa48da9aac4cb26a916de0d185b6a6eb160c92b439386fa0e4a1ccc37d07311a1e2398686825b11d4096448d88de1232243c46f090d122e237848a87b30e041ec439586fa0e521cbc37d072d0eae1bf83aaa6071c8c9814bf586c62fd2429c44b10a54c2e2c58522a56b1c3c291930b0db64ad29b9c72b0e5218b43f790070a454dc61e78402a6df300437b536d86ce2fba9b5c05d02cd4cc60ab8308900f1b9c40346bf8d7e1abc7f345e78bce2ff2593c2d505ba432a432ccdd10ca20b42638947032e06645938a531f6e4bae0b78173028228ca698c5d9080133963508ce4905b219441684cb263d20b64168cda907f1974998883e99cb11ac28483511a61234698e88d8905b33740cb8cdd19aa12d44168ce30a122c9c6728cdf25d621f446988d1269d4da62ad85b0a69f14244a3819914a633141a7871b0e6e1a8496a8cac99cb2c9c66e8cd510ca20b46718c9b896a11ac28489470332294c64d8cc5069e1c6c67286dd0f021ab49b48cad1a631cdc09d8d30a673072c8924ce5998a144c4a38ce5269e4ce466c843b0c3a14647d8875a8d5b1b7438787130d5a1fba9b4c6890e1d4cee58386f890cb219498f532581b6237606e801c90cb2374670882d19c620a443284a70962132466e8cdb19aa165499287970b6a33141a791f0a64b338c34a846b198a144c2848177069e1c6c39b88d1119e234c46f887d10e2146426e843108760f049568cd890cb219466e52eb8a264c92432c829105a338c670886519b61424662834f25d64cec195816f029232b299dc4bd198a1c6c39b88d111a6230499d86fca5d71a2434b92eb19594d9625e9364a6bb0c9436a86f690cb1a5423584bd0a1233141a7871b0e6e2364442886491bb4c7c46e8cdc90cb21949ae847ea6cf1b4c38c850906a21a5c9b2d2f50e6d2fa646086f291bb20b46708ce319ca331425e86d30e32145c28493390eb2237446f885d119e4b8c5f48cad19b64d8e0a492dea6c310ec99a535f88a619729aec12f02dd4d6e39387250a7d4be627284f10ea14afe462883e9f0f17bc7c347cf90621f3a7c3c5e70a7d3df63be87231ef132ee37d88bf10b7237c28b88dd0eb120b666e882d25f1213635b870e905b33744168723109a1dec42d86dd0ee24d1c26588291976326c0e58cdf0506335422985931f0e3df42578581083a06e431d92bf21e93df62758f891efa02340c54f879f0e43cc0dc84ae905b339466e8cc510b6337c426882d10514d6638e851706b21b5c3ac482d89fa1c7499c935919a920864168820a6b3145c25d84530b264b3443d887f11be231446e883f0eb212741de935780ba48fa42dc84d128e4d5c42d8cdca6af1e1c26586dd1fd61c3a42dc84d0332216c52953558dc21c4a9a6c71d06b24b4a9a0c6b70a45216e4a3934f19b21e1c9a68513099633549a0839f10b61b8491f871310121c3c03980790b3e1adc35a83ab02a611d4257485b998a339499c871d19761b5c9aa846119ae0f0c64d861d10b61d7a9aaccbb198a339499c882919360da40e58191224e03740f05353823a062c039807926a305ec928534f81c2062c0bd817d146648fa9a6c4cb09be13940c5818d01ba03841b486e10e2612bc2cf83aa909b213498fd2f919b9403630a8c9a9107196420785d92019213666e931f19ca1c8c67084fd109a1df44148cdf19aa164425e8513259a114c4418885119222dc9a48cbb06ce1ba43bc860d0cba0a0c64d5349864a4d0e36a86fa909b338425e84fd0a264c7c672872310524d1c65d83250daa21342c886fb1186231443f9325a64a1462426d31f19ca13f466f884d260d214e2ca8065070a0efa426c723268a33649a18ce1268e32ec36a8829064a12f4289894719aa16549a0839f109a118466b83c32692237c4298411081e033c306818b0ee205ec0be84a9146605ca9a4c8bf0df21a243a6448989921222426c723268a3364670934719761b544148325269221329a3c3670ecd2136391934519b233541cf8ce1105216549a3860d081e214c46f88bf1076213437c83bd0d12) (ReplayFast.packedGroup 6 0x51de2fb874e915b11241e1839f115951a6a3490a6a8eb3d0c30a8d9ca8e712a4953531fa63e1beaa38c25324ba0922a37c4e528db0d940c64bff8a2a2ffaa35ce130b1e37a299dc4b7267611faa34c18123e1209e38d85df0e71128e41384a28adb15b43d143d987b213caa33c4fb285d519643688d8901b1cac3bc42e1901a0b82a31c6d50da639baa17c697285d518634b86951bf9517e2c79316a8af12f4a2b545d8dae2de2a2dc81311c64d62a2cc75d1f633ec428c5457896e13145e5457d8afa15ec257545589ee11faa29c4b3097212d45d45451979e12fc7a94b07960e11faa0dc5572835513e27b845910b5513636b885b90b61462a25c561048e071aa24c6d30daa2a8aa23c4f725e52fb60ab8beca88b0e1423e544391a21e9aa20c69b151d50fe34b936f8e324dbc3ac543d8da61b5472d543ba0161462a1cc6f7286f1edc28c54358da61b545be54338da61b5473148e9848a08f240ac81511d1203698e880ca86330049ac542fa5ea4b8a92cc157052e0d6436b934d24b20c1aa16d2890ffd50ae360874aa853228c2f152438bea490a42dc85b10f5055628785f507f905460aa800d02a1509e9ea8414a84b1a5437b53738dba1dcc9b98776a84715fc0f454218c261d72a0fc2850c261972a0ec0a500391f0644587c0a83715543a5541988a633caa0bc5db0f4550562108466a8271c6467252a18b964a82a08c71d06b61d62a07c86b246d503604f823aa817116c2155409870213caa03d31b26f550162d48522a8071a8497054018e261cac39485790aae14fa9ffc35b27754ff63c1932aa5c31c6c970486f90de0d7c1c553fb840645aa9fcc8390fc14fde31a86330a7d4fd691684850e92051c9f9c55f072d4fc60be80e303154fbe1d584aea71f04ec84d534f960e1bca98fc84511914c1e36b884911c5338e2ab85fb0a6a1b1a670c345104e236a66ec09b0185336e19086f690cb3edc44843ed89ae0fb2416ccdd263e20b4264886519b605ca2f3c5ef0bcd337e1e1882e99b701fc9834cd9807a0e5266bc4ef0805335601e8cad8ac60e6264dc39f1199294e26589478b561c4a416ccdf19aa337466d84f709664c7c9a7812f1936338c9f78ce1252e335c2fa850f128e11fc2ce887d0a32115421d8a5319b2490c02083990ab2159c416807f0451251e66d812f252e335c98f869b195a04fc0a2894710594a5e27b84b3088e0e149c74947a63e251c94b843108aa10ec5298cd900fe047c08e80b701be007294bc50f0bea13dc259931f0a3221ec43e931b0b3a11f41c1924319b20e7c983807f08c2047494b83fca7df04bc66a8cdb09ee12cc9f786890d6611fc2ce887d0a3210ec2238cd919ae17d4287924300820e629f7c787105a33162d58522993704bc66d84f70966326c670869508fe22ec46a8fd51989326e64d8cd4a7db0e642af840299374c7c2658c9b19b54ad63c392b4a7cf16549a4534f99ba4c7c0b5930727da4c7a993d3c50ea1490e22d9242a53f14a494f52c780ca1654963500d8f021b743894cdf99be294c0cc8cdc99bf337466d8cd519be4f9c67084f7259a2204459887d0b3a163c9a7845309664c7c4a393ef025e4bf423e847f195a4c9c344882d027e051403f8fb702e6007425380dd00b6062c0c881d909de13c41b4874d0ea21da42ec842f0cb2403466c53efa63e05ac9f6c07f10c94fae40385b0a7d301fc0b553e799ba4c1c98f84cb27be20b29f2c77b0e464e5e36e8770a69f337466a8cdf08a6336c27b84b3263e338c966887f269e33849b2939727c704bc9f0c05d02d54d3e66e8cd519be336c27b92cd10fa3dd49a753df80fe05ca9a7d31f0996338c9a78cdaa7bb1054078865ca7b7129c0b653d98dae4e1a9ebc5a90a7d4e5e95f886b272d4f5642c8880a7a710d446653d187061a2424253cf86ce0632979d2f308fd4f3601e8396a797145c0ab86d7108a239c3ab53c9881e2fec3ab53c78dd20d9c18a53c589da10129e1c03701054f0637483670ef14ede36993b6a77f004c0a653bda6b613ca991c68926454eee309875aa7731c442c583bca76f18443ab53b5806e00c420053b38072030a9d8c6e5054e1a1a9d7c4d70ead4eb629f83d50c56109a9d5c8e11eea3f529d4c4c5065a4d9a9d3c719274b1b4c3ab53a38066020a9d0c01702994e7e29a86c4877f0efc694cd2908f54e7638e939b8da61d629a1c32726854e661cf8410a72f1a542c792c6a72b493c23d539397f6103a431c85110c54bf627b869b25f94e4620a8bfb0eb54e3e23e859d271b21f428c538b881e19643d5c7ab116d4e2636993878e321d629c2c18b270713bc217538186d206429bfc58b0e214df61e78426a6f70e7c20a46cf8c2a1052364c6cf0a5e1b22353d2290d4e0a4a9bcc3c308214d9627b869525fb1464927847ea5d7160c0f452978782033c20847a38f4621ba922c559072d3f56284871b069e1cda593c1d90631237e2c783be91a71c8c3b846bf8d7e1dc2466c3c3081d232e1718219062d231638883830b160ee2461c041072d22f61e78428916b184c1ae875c915b184420748ab8dc21c42452c033006e121a44ec053095d22661c784849107145444145cd8d561732448c4c925d51ab626586ac911b13ec9b24853896a214a444c6d725f91fbe3c087ee85b70b6c59341ab8aa606aa27ac1a109e9)))) (q (q (ReplayFast.packedGroup 6 0x2204459865e8dc71b9c37192951fce1dd2afec43b073e103a97ac6d325ea1e9aafdc2f105d61a0436255f982e63edc51955f78786551aafac47106fe132c36e84aeabe71e24af8c6b70e9557be3c68374abdb01fc2d848618d422182af5d43b11b157a625985010d2a2186430847eabcf23847ba8732a3831b743c184a0a25f47048c281f5225d57961be853d0a621324243848502921b1aaf1c72d09e5578611f8248a427484c8c286492429577e31c842eabbb13c43a755db8c2a18444b8550baa1627faaecc4f710b5575e0ca88feabab11840aa55d38f9e061aae8d5270495573e238837f2b9b1ba425749d588b605524e2c9c5086a111c4e349c593aa10ec4e2415586fa0e040aa55cb88be0e041bf92acab9317dc3a555c7898e121aae2c4cb2b8711c41bf86e1095d57060cb8916ab7f06c411455bd8d6e132c99655bba3720bd4890540193560e144d74fbf8f024e5a2e3d5430c06171c3b84fb989661462241cfb91f7d0d0e241839886830d0c26d8340a7af168c9eb473b8eee50043b947358e6a134439d5365897a4d92adcc0a5046d56de2629431268556d655f8ed308963b12ad9ceff0c3a3b8aaa7c1651619298653081991a2523a604f88e8910b012caa741a183422212a84c03b2a1156c629681c2ab5f027c11b55ad8ab600ec0e155ab8afe078a49fc93f146556a62d587929f7713047dd55a58ab65692ad3c33f0165569610e80350385567e10d959eab471f7c3d98068ab4301ac28fc7b30fbd0a8628f82a0ab3f15fc02881e6ab3b16fc11a4d918c223642acdc58303c5566602a81e0ab2f16ec2f1559580660212ac9c05103c15646028958f8afe0792ac6c35506d5562e1ed8462ab131934145558789763b0aac2c1e5002a14faac1c0492add5606057822b049955fe2c181e4aafb1f643ff828caaf701240eb55798c9a15ac2cc5577809609d4ab75575832e355aab9c0e9051155c60b28068aadf15c40ea5555812a5552ab6c5ed0a7d55ae1d88ab6aad321cc3f55567812a0964aa9d553051155962c192b8805300a40d355638b220a0c19291648943132c3894305859a0b4486f4303860a12841814cbf997e0c9468b5561804a48a2aafd26b0bc555760489554aab717142c186652ab3108431d5557805248a2aaac5c104b60a34aa9d42d046955460259550a56f0a3495b80b2aaa315bcaa7c25f051a4a440ea554d8a3614842f1483980d620e43da554b8122095411a5085aa96421416b90c2aa970b0415f9074909b1e2442655498c3a1d6aaa3c39f08761042aa2c6150882104a78ec4bd09763c72793c031021a534a784cf091e0a10ec7934b35832e2cd2780c44d0882114c7804f09886a111c78455438b8a180aaa0c4c70a1a1ad424245f18c5e0e9c213438f8a160f3c22d85f1071e0ff29dec50f277954fe2ac8037073154f625d812788761462051c12701460072a9dc4bb2a7313ec28c553788be19da9ffc71d27fd54d669f93591aa554ce1b08190aa631b542ca86f8aa5f1104308952d0eae124c24e851927aa103aa96c8e511ce2164805840f09221462a95c4c900f2051c0b655298976114c42d5527847208fc04f82528b5316a438855258e2205c4a91c037248954862e585610486181aa8fc5910b1e3182a8ec2410076032aa8dc31f1cbd546619281cb221d53d60cb8a009f7f53d486790b503f63efaa7ad4f503de081c7e754f59fda07c4887538d916622027e2c55f0ac61d2a7ddc44727193ee67dd820503f208447dc4fbb9f76082c0f98fc49f7753d47dd540d8ba25032a8bca750332367a7e9ccbd032e2c8a676c82919da3f4c68b551585e2544e09482b2aa23002c00b814eaa1f0024009814eaa1b07cc0fc90baaa1728042c789caaa1315840e1550793fe272c21e89e2aa0b2a2c0cc8e06aa0728dc0cc8c248b5f506c2d75501996a0a5c66754ff859241eaa7ec19914cd53ee0cc8a38a8fb53eca3e8b74a9f706640cb8a1ea9f3066454e5437a86e1beaa7bc07d00ee0072a7ac1ff215553ce00b8152a9e3065c59d54ef9942065c58f54ed94e606545a354eb833229d2a74c77f06e5539e2428152a9cb038431d54e38072054aa2ec755286a5172a70cb8d0d2e2e3aa6fc4f90a3153761b286bea9b713e42268518a9b313e42238518a9af0394071801ca9ab00f4a69c09b0189534604f80c4a99f1194a66c67b084219d2a65c357069e475aa64c03f0086121aa63c5370a7618ea2f3c74f0bce1d32a62c4d3081d530e26b840ea97f1214a5f922ca98348b42428129297f01040a654bd817e093aa5dc009018952e62c281e8a96f064c92984ef296b0ea421454b387ae0072a58c42b295f13bc0c954ad8a6616b2800c78520014e4e30e839f07864e4c3af46bfa92e52b22f3c7230bce1afaa56d325032152ae5fe8776a95301ec03a801ca89700eca2554a78e361cdaa52c09b01cd528e29782aca71b0e1427b924b109e4e32a50c4ed07f9527e08e8115293b0fcc66c549b8752037c21454998da6511aa4bc17b031952561618306a9274fe41c55491803a523e0bd812c8def1bdc973873aa91b143c300874ea917066451642e1a61e04ec1a5829705c152262cc806b112f1ecc44b5487a69a20849ac548582f613caa41c0310189520621a947f8786104aa3ec195032e2a6aa3dc19716e551e60ca819715d5) (ReplayFast.packedGroup 6 0x4d22b90c13508fd5c0e0579702ae3f180405f9668a68b1c8c9a246e38dc61dca1d2c3a50f455c76229844d1d7d5c6e21d8ee09ac3111c6b0571980ba0ef2b8bc54d03510d0e0208342ae2b1b549685713844e087c2d381c6ae2312a40b9570f8ace0e62948c28d25220742b86c8750fd54d7e2c7935eae170514b5e4cbb8da632eab84c50f017e18044285707807e06fa453c877114d5c169d885e90ea15c0e08a811f019e10c42085701a71a1972b7fc1f72b054bbe36192eea61b1df4391930cadfb17e412956fb86564d9ab7cc39f08660eeab7bc0af030d5846b08801cadeb373c60d93e71b615bce34b8cda8f5718543d556f18072053ab77c0bf10595bb626283270daa4c7ab75c60d193522f622e88bcadd30e843d156e7ac260922b72c58f0b2a316a74ec19716fd3a2629986049d073a0c229843b1d393a0e74184411d113c1e783845308763cf2783cf0d08823c1ab71c07f023d5b862238ec290bf4e2442f92dcadbf402ca9e46cf873e1b3a09bc501026d5b7646c900b2599509625b9424adb701e40b553e789824f9ab6cc461023d5aa601281ac9d2b3a34b548e9495bb2bc456a838515b94fb69f683feadaf01f4ad8c14502d508ee01d809f048256c411d56d580e6584c08d56d388c21002b68c531003934c6230811a91b721b44124851879e117420147cb815e34c21f6c7cb0f9e214446d83ecad9f02bc08d4c9b8866326a96ec50125b95b3621e865cad9712ac2795439897a50e23d5c65d0f5610522f0c4870bc248b2b64cbc319362eaa37ec58f098221ac37e849d25a14de621a9378ad670cacb5956c78b22163c62956c59c560c9462956c39c6a0c9462d56c195020c8454a56bf9b3e18c46c556bbad76518470540c78482031a9a2c77d26895af6519816aad770ad4a30869b1ea95ae636086b10a7d5ade26084ff070a11ec37883b8ad6b201c2d65621ac421bca994c44926514d2e12582490bb24d2ab56d2832d5a0e5ab59c5910de95ac695f83b8ad5f1a5c34a8d2c9487290c34a8a4aad5b157c12556ab865a0c9c6d8569da6b65a729e8c58f1b9d1bf643592bf0dfa4f441dc56a9870a3aaab53c497109504de09b8860ad4b1c6438d8e80ad4715542d643ef83620fbaafdc2f10aba57eab50c6950e6d037e06f801cad3f1c8c3be947681bf076403a80df0752016ab4ec74f0e9a1abc2f5482f87864c6c417969b892e2332b4cc11f08420452b4bc52d0be608fc12650858076590a16bd1bb05ae4342162d08521964654162908aa5c3338497056958a6214f4363569383d20e9c2c1842ead23160c113568f8b0a079ab31c52b2cc51bb629b853d0dda5852af1c53d0a760e04af1568d8a6214dc2d6568b843e023411455df8a6e0dfc29d83812bbd5a261928db6a5e712dc9795687885e19ac214568586320c4c37282b0872b0c946244393872a0e4c94180370ab208a2b41c84909b95a067e283928b5f201c2d7567f807e07120d2c22b0691068e0d181a5069159f60d882f0aa2b5454176567b850643bab3cc129056159be2c7966eacef19fc363852b0dd959d62c281e2815702ac11f43ef80ea076410f43eb87d6133c1f756739f5a4e6a160c2c1233559c68b082c122b517ee114821f0afe17eab37c285262d59b614385910cbd59ae60092d0acd306c412952dd896e4b72b33d66716ce0c9c6df5667865a0c845be56658ac20712b31c5330c0559862548314ac7312a4b1c8316acbf14b429c86c68103013c040476786c61d9ab2ec6d50da630f2b2dc52d0a721b12a1dc6d52875596638d871918a1595e0b19096acab1ba43bb56278d02589ab29c55d0abe1232b28c52f0a72180ab27c4b709823c2ab26c3c3086a1874a96875cac9710d4a6f56498ac2071a063c09f018d591e3c28372ac8b176412756438aca0712a1fc6d3287d503ea0788d4ac83117c215563f864e1b544358813246e0c1cb1ec689052a0bbab1dc3a9085d58e60ec801cac6f13bc2145635897a13e434d9394ac67058caf456318d2a1a5c6da562f86b6216ab16c1bb04a558ae0d88220ac531b4ca08543b8da639a2694c4472875336e36a8cda87bf3dd42ce8505096e1a5423d83df1a514e562238385272a1462b13c5650d8d5896234842a87bf0f7c39956239f5a5042568c44715a158862ec86890ea12296452816cac3f4b9c37a53338b1e164451f521b8c2a51fa905d3330df5429690d90a508f2482a1f6c73909a20fb2b0ec2b10635586e2d085a7252938ee36a86d31c755866b0c86970d2a3752b0ccddd0d363bbab0bc1b1043d58561bf8471095d584e05a80bb00395846264814102d9583e29685330b655836254816eac1745bc8bc84792105582602780310109581e4709239068934a623584ff109501c669483b880df01bc00080708deb1bd424986fcac0b0bc417586810565580e369871d0c224f22a98c4ef0315511627f9444aa3b0c94a98549983f2554297ec4bd2931209e2828826a59f12ec9674f09897a4bf2356c7810d593c067808f08916b1b5c45a545184065582182c2d506094d0ea2b945088db13149a1412588da0492423c37b108d0f361bd83cc8f4b0dec3d24fb989ee3ee21a1c563068506ae04f951c833f067c0d556018d0614e429a863b0d0a1de294cc2e9253157fe30894c30eb552ce216842b075252ca3bad2cd08a6)) (q (ReplayFast.packedGroup 6 0x54ac1558c7d0d921a848d4573b927a5ce461c8c4d2f82238491c934c98cb304c626893d2e7230e41ab871b09f64b542588c6508765c2c1b2944d19215c2e7db94972e155ce67db973898df3214b9d8c5d1f6e24f46378c392e733f7ca9983612e7205ecb85d70b0d7d53a61b294e8af834d6462657bf81c2117c9a94c6f98263134637848918fa24ac6458c6508a60dd43bf8fb919225ef643d8fad27fd31be4148c2905e624f427e8c13189a3edc63297bd055a0aac2978539001a05ec0e2823f29ba062c1248c9101c2092c05f871d0bee31babdec29706960d5c27e919d06ca324438e86d72a5224ac64557b7809e5292bd1c1732bf25d8e088829eae7729240cc8c84ae730d840c6817b2f725a1425492b9062a14d415856af81ba062ab18cb9b0332288aae9ca810332375aa97c1f1040643f2a1bcfff076a4782953c56327991b1e2ab87010d8d44ae1ea842e9c23004c00b80e69b6b002c6da4df3aba6219a6f7c6112f3936d6052977e98df322c6378c7519220f0ca974db38daa0c947f54c2b84961d44393823e930b141c2848f34930712f4a1b497b845208844bcc05103d10e961d284a9200a0d940c684e5292e53a4bdc960d001e57940a9493faf7206323dbc4bd0b1e4b343db86f2874b5e8c80289832f5a0d940c684f10ef2073c30692a70f0a1e7ca4b94e9074a382c4c28dbd1c2213f425e897910fe220443588b32e4630acb9d97b9094e379c6f7858f0cba0a1465b8a8f127e5ce435f4979a59a379a1d2d00506ca53a4bd186c913065eb40c684f10ef2073ca4b82ab074a36dc6fe94611a5e1b547ea835711aa44ac8d4886b05ea50921d2d7a306ca063427887790c1a4a9c3c2900513065eb40ba879f292e53a406781992f6e0384a638a330d7e007c1d28db52c6236cc6dc8fd5088223648058fb8874b12f4284834f0e365ef434586930d2a5abc4bd89791be65d8c1ab851910f6207c98d8347068a1054117822d05320e8c1d257bd897a14241a7871b1faa2364805816b0a3204bcaf48f06af6f14245438a8b0d2a3f5446c900b259a2a0abd1c365031a13c43bc84eb09921094257498393060d940c697a30f0a5ea695397a789525ee2bd1cd332f4e380470480cf1c1e5e8c54680e11bee110430a8fb910f64c6c20a839f1bc9260eafa8982ae771e7ca4b818d2e76003cbdb97a8ae7713c4bdc84a90ef2073cb9d801d02a6013c0b5573b80fa5cec0b557bb89965ee60b9816f009e00cc05157b781ba256c00e56d1ada20712bdac0352f67156c0e257b188ea11bc0a957af87fe1014aad86710ef21e3abd6c36106d55eae29e800f0562054cb068314af53066447757a793065e8c4328a8caf4b13f4a9457a383323822452c4c9028e2292bd0c7230efa4d1ab3fc2e92cfd4bde2a0856f076e19442cc48338a8a06841c588330fc94696a38803f2cca0714127852d21bf029411f50c789924bda15fc2bf218e46941659198857f0afc86f82b923750afe15b82bf21a15e7e14b831d21fd5dc68db82f523413e3ebb88f8eaf3b4c6c7d6841286df0d841b7579b839609f2bb5c6df0db614fc3f1976aaf3318c43918fbeaf2f132c3875795811e02cabc9c04b04be0752867c051042e021a85cd0b9219e07e485657918b0a4fbabc7c6d706115e362e98238af17145427c8cdea55b1ba43bc4413882a104c24e93ae9bdf114c223843b1c2237bc9568df8ae831d745fd8416ac9f0ed41c55621861a073a847c0e92ea23b1422b8ef2a0eb422c84782d920e9519e36e878114a53fae25e946690df163cb1046919fd64c322a7c54f0d2221ba44cc6b9098e226290dc43724355476260951ca8ab12cca2a560989665d02a22c4bd2c9d502625a94448bab0434b04429f82f6062a055c5d5015508ce1868233053e08fa5f9d40917e54f7622293dca58f130496353f58a1a4fd249fc07f127d4e4e2199392a88f12dca2353738f024dca1dfc4b5077d5e2626397888d031a0436657898f121ad4962578787f21d42bc2d53f006e0e642b18710af070c7c71c5781a59a2e4abbfc24f2cca0922430c4fb09662182bbec55d0d995dee1c0837d08095de638c8738aeef110452e57758b5608a2bb9c6890f4d5dc623a8473055d57fe3ae849d2bfd5dbe3c0932a91130c8c444572b879e58eab8dd72b2e363b1ab95c4532e555db69eb8228a49b131c926576b8b4a148abb4c78d06d95d9e2a187a2ad575aac5aa832116d5237e1c288deaecb13ec97157639be611046ff57618bf2100c1e880ab049d50262389408aebf18c4a054ea388763a8aaabc7db2aad5d7655b975b88863b02ba8d751156e116476357598b1e1962babc40508020f3c233575588aa10ec55d57538a6214f4365575188aa114c560574f89f61e9aba6c45d2e970f3c21557498c021d42ba3c69b19b55d16a4d801cae871fc439c5631ac62396434d8dbcae8313dc23d573f88ea11cc15956cb879e5b2c217573d879e116c201540b879e502a243c391090d5cee01f821eae7306cc10f573780ca0ef2956c3cf08b64ab2b9ac3a725912fde2878bf6ae671854441571b88a65c6ab98c58f0ee95cbeb8f882ca69f4d3c23f572d8d3612dc66d88c10b3a4c3ab95c4411d814c5e1419316ae530e9c25757278b2a0cac37d564d89f25932583c4bd09ee1a6c58396b2ae4b1c7465d57238b22) (q (ReplayFast.packedGroup 6 0x297aa80cccf0e3632d4a80834d25af4b5c181580f83c6566c37388d2b01b56640c8444b89fe112ac05c1971a2960263ed819eb00f065c59b5805832e2cca2f3c50d0e46179ac01c6ab1fcd1d262e48748a48b0fcc92258018ab24f32932c56f0b3255a493241d7809215bc0ff81d6afff01fc91f57fdadae0072938d27109154fe69fc819ea8ef1e2ca3b57fb862a580415857f9832a2d7abced3cf09e24f02b90c6e109964d54118870eae070e7c1e1970324955b2e03f8114a9f30e7c21f8414a72318749c8543b8e3a1d6a9d8d79d1f714ebe38e944ca627132c989528b8dba4a2a9b7c6d71cd1134625e843b26de551c98d885910f6239428c84d127354dbe25e86d309ae133c42d52e58da639a2916c8132621470e34a86d326dd44c639293b09cd354f430e887b26363eb472ed3af2bf930de09a847c96ef30dc5bb81971cb9399e28197209ccb1af49264e4f80220312720c14b245938d628684f29c47143cb654bf997f210ba6dcc4cb25a930de4ca8e5c953b4b940c349959b7239a44ca84fd186e066454e818b0322388c0bd83550e3a351473284bd2876216c218935282e301f40b84d45899657e261bd4f909fa36e471a8c371cca12f4a1d851910f63eb46dc8e691c4650446a24c379c6a36e4734899509960384bd181731a8a393c31e807f2b2618748988c37231207d48e14e359c8210ec0708e4e9b7338d41b294e9200a06340c88e231cce397473284e50a1236e446c900b03322a740708e4f2a7a3902bfbc4cb00fe28cc389870f08ea155c2be85b09cab3edcbb18a329b7314247ea92e30d121a546dc90c71ca95f5e27c84352fad5fd61ad861d0e3a1d7a993c50f0c024c9aa6ac3f329a959fe210863c8acb1594b3f57f3946a0664607564f8a8a593a11ac5710b8209b411a57f1a54a49e4932852109e948460ea95690b2d403e8079223076a4842bf7c5550c055fb68fc915304da4492979c69b25e556a63d095a90e211a0637084cb26aa1c3c2ab86808d0b1a1427957eb85025e6abf4c13f10115f9e124882cafcb57d44e157e38d360cb4979409d813a0312bf0c56f0b7e293a3d5c0d10f55460e3508f2ca303029c073517fa2fe460c3229180a883164c5694e898a563a227eecfdd288202e2befd6191dfa3bb43508ddaad531544b5454418d2a5102bc6d78d25661dc291ad7df246a478c32291e4afbf479c8f7865123e515ee263850d0af55ea6070953291a31a547ea88d125b9581e8de90e103de4492a15c17d031541d61b082b28b5f081c0fd90ae85b71c8c2d742d7a0ea0b6c16b42d985b2430a161c2c3057d4eee9dd82bd05a643129ddd0cb058e4652225c44b070a0efa2f7c5ef28554d06012957b06a648a2579c2610c452bae98d8fad119a12743ab4abd8dc20c52555c78926812a66404923f0066054a538c837104d2966115824e81732bac55e836b01722bcc1b28abc944f0d940c697a9032102e65388aab27762a641ac8197144e02e452c53bbaf5a2af2578c7f129bd2bbebdd819095db165421d8982959b1c741ac8a87852e581c9ac40b9957a2a1c577900515e62aac0bb80b915e20d3c284871b159a1e3457693bb11c21f2491c8f75068e1ce4404822b0bb22b82566c37515792a1e555817701722bc41a785090e362b34579938911c21f2491c8f752fb20d1c9718fd50e720a541158a872fbb1a242ec97c585de2b86097818715b302bc1274acd957a23f61b2836a81732aacbee8aef14b22af4a748af30e3a2bac25e86d309fa216cbef8ad90a1e23f405c8ae091fb10ec56640b9957a53a4579871d15d612f436984fd10b65f7c56c8601086223f41e7840307fa030405c97e106962a1cbe2813f296b007407294b4afc302bc55e94e915e61c749cd88e10f922bac25e86d309fa216cbef8ad9086205dc47e8187025e5f1605c80c1079e05bc0b584a726fa10a41cc804f06ea1e2cbe257df957a2bac226892b15d95f7655e97db8f120dd27d3cfa72cea44b2becc71b069e05dc1a253bb8e324eeabebc61d078654b4aa457d58bee1e1caf857d3a68e5f4627893ce882f212c42c8497082d5f3e0d893d7044124fe49f819080b301640f247ef8fde1ca47df536b825e4daa7f5c6d51fd5338638d8ce10e6d4b8638d8297069a4b82bced79d10f515ee3a685230e1e15ec9ad57cd8aaa148abe5c0b901820072b92c35b2e495f2621a94df2f1621ea18dd2ad0dd2559418d57c7851620043f39576af8b14ac2968639003a1da4a4b4a4f949e13d2be1c6dd0eed594eb29848d07f64f32be0c7690c795cee2bf92b8ae7315641cc438b87c20ecc1c5501d8bf210020d7d26b035d29be07c840d14dd030e061809d0315405e762843f1dbd4056008800b0109404e809901d02fe060481181ed2055404e80a9013030641da80ad0150306420c0f6907ca02b405c0f69014a03b05fc0c0901cae171924acb4c8f8c8e565a16ec55105ba00b40d64c7d8a8e06b263ac7eb0fee08d60ea8003046931be9568c6589e2064a609c5590b6524f649e8c84963301041ff493d927a065c58c493d990a24f40cc8a48927b32146378c8f09f624f462e8c4d18261c6cb9c8c3906ae31f463292d52e1631d425384b106ca0384648818b0dae13bc42d91a9886210a263ecc13189a24f4b9c8c3906ae323c61482972e7632441b294dd292e) (ReplayFast.packedGroup 6 0x184c13b822b0676604cacd9176902300d404346cd964a334c0ab88891026238c45a93d9198633320dcc365060206e4c058b3683730d5441481cb06020bcc36b935911c6239c409900b26220c0c18481571f6e08dc36681b92b32566c0c584ef085e2cbc59584fd0a3210ec59446cd8396439c19d910886031b34af78300874b080487e4301909a250c4148953192a072c64c86d50d9a0bcc1d289451956331cbdf93e70982332445f88c90a2a0e7c4078811060250fc669878506ca51cc7d3430185e60d54c128301301a334c42287851efd2046179830306aa6094a4b980d19a60aac3c29106874b25240e58357074a0a5c40843a5995e1304b928cb906ca0e940c848118606204464fd2392fb13266667835702ee54024a4c59519d6331c7f58cae92871b344268fb7046e20a417989430396327c64c8ca30daa16546758949198e0d3c448871b111a1a546744ca39f6e25546678cef02ee4b5444897bf0e3612c46848d011a2211ac21d97c919f21184886959926a5327e7db832512aa333c6778509069e05dc96a88912f7e1c6c1ab84b11a1248bc6808d1108d60e7ca9e887b103e0d1417c82f710d1326664c914322ca416c12d91c4993356ac873911521de199c12d9110928732844a18ca5193a13ecbdf86d5064a16544c1843b193d1b36426872f1f6e08dc41486cd0b6a33b464c8ca31942329464e84fb08a61b541928982993320a41798c99301a5664acd83650f1e4564911827120e132660e582f3221e32fc14190f4992b0c9418e8cb492a7328464c8ca51b663252366c84d0e5e3edc26589530a5614d429b86df25aa351444884750d9a2aae2be871092a70bcc26581732b264014426882912a656942d8853125aa2aaa4a9c2f3099605ccac98079109a20a44a981bf19512aaebd190b31556506468a4953a00a132c65992d50a76254c4a189490c72184c0e58593226532ce4ac92d49953401440484cb05e6022c5558d1512b2334ca0c8cb92f466062555c6d7304a1c64654895112a62aac4a44ca98dae4e1c4708f751f6e2244bd1960d2166038467d84fb1e0e3a0c6549403196532a638c84fb2a52339a555c4fb2a5121367db882905e6255ca748ca91986609468b8789099620240b980792b26213467d964d011606fc555915b0b6244d42c98cc719e632ba89ad1ad23920bd489a515b8a625e8cb0690b301c2114c673c44119cd2aae29b86df2fed21362658789109a2aac36f915a9a2f20a417994c3091233b4ba28d0f1946333468b8cbf1e3a5c92ba2d8250dae5d1438e935911c621acbc38d112f4a33babc3d44526915d166658c99199e331c2299316a987609467d94c3097a0c94b2685912e4632ec45f871d1f5a22d464c564d996633cc666560daf464d4aa61cccf19e632d2a11c21f284608a294cc78900fe4fa4b658fb70316047401c80cb07f213942788751253217ea80cc07f27d25b5c09f801d0a6e34760f492609a33060c0c090189a27143c9764d059256255a661ccc312ad33ee6658cb119e705dc38e834b150d32a64ab8ca91a32330e495882c99533454c0389571a2a32a4661864309fa33ec4148d05259a33ca67dcfb70c86256403f923f02d6224468e8d13025e33cca0c8d0d0f6e3c2494b8689197233ec0a2813f0a1e0074b5780dd09e24d4cbc396ca9a0b21fc4358cd319862564679941927ce34742658db910125e8c65c808b303132a627e8ca9105a190ca9997a9019e34146799419284f1854a9e839f284d511e19092d0a74b110430893b0a40f16ac33d513186ba593268fc8e510b2326a68dc58f1975344e36b86d51a39342e1cf843d0c22530c9d24d038266140cbf14cf183de4592668c6b1226133061ad9206928f1b844a34b358da61c749c94a61883a18f24abcd13166a255c5304cb78292122a653c69b0daa0c84a23495799e220b46538d1f06ca06440708d031a2613f44ab94dd2a56342c067818d09e2401468d843b073e54f443d887d2636167420a930f0c1a32dc3bc81452c19329e4168cd11f6e344c4ab84fd194e5ea40708cc103164d6427284ef09e205ec47088e311ce60a491c886b201633c468d934d09764f9c65b851910525b5c2189744994f344c27e8cd1194e0d6c38e8d032a92239c805953d19e160c60a48e64abff3eb498d8611088a57fab01c6112c064e92a32d465104d60be4678826ad4f0da40c65603ac065a9c470582d8dae1d72b2ac3672ca9416e8a1916504aa096488781cf20b55e46942979080e312d41c28433073e01c28add41b0b61430e86181ed22b560ae0cc80b8b0533514a42c4752909112e032858b0895208636b871d269a20843af5827862e072413e52438a1e490a919c375105943362928316a17b1c340b9459f8dbe167c38950b3a166458c88681ed219942ce91990bd03ea42ca919c1ef040243ca3a4c15711110106286846f2a821ad496185230f420df42ac80410dbe1b6c919853f26b61d22c12c35d06b23262c11c5350dd60ac418a58218136489aa0cd4191a314ad628684c70d6a4ad2170c69b06420b82935d26b033d1cee1b294730e764caac0fd1950116422ab27c0272c9d175e31485d6b03b443c10290eeb03716bc7e45819852e0c748cb47ef8dba1fbc2505817a1e241441359138b02b566cb3a84e9272d604e87290eda1e20cec87658118332))))) (q (q (q (ReplayFast.packedGroup 6 0x30569c4869527553026251836106ca30541ba83550f16223c9b1871d18124e6c470859d1eea066453c8beb017130561aa884c9813066453b484d911e53f40cc884c980b128c4a4c94929d9300e350945496670524404495b833229a24a4c1971287066450d488f833229ea426ccf314c91a4e0bb8509030e04bc0ca8809168d1a2e2d58674894721344a484a32bde3682251c365109a36946ab871d09460d846a1815712ce25a44a18355098a0c9c9cd8cbb287e23844718d2f24723dd443587c5102648dcbc786930d1615bc284834f02ee1ce41a385bf111e1fac0d08167025e58fa4a4c84d1b3e21346ab83611a860d946d2894326b223847ba923906aa1c74284834f02ee209c39c8347194236144a2c5d9045652f24a1c84d06ca36944268d57109a250cbed8da29287128c42683611a8636846d186d726b20c9c471886b06ea1e2c6cf92d11af1128e42684a3168d21364a1884d09460d941aa8197167a2d3c6798b389287250c2518945109a128c1b2835509f6065c59e8b4f0e364f6447087c924723dd40bb834f2fb23f541a38739052a1a2411585d905de04bc0c380af049e2c7a4a2c1971699250ebed84a31256250c2518365128a213425183550daa13f40cb8b3d16921c74a948b40928b065c5a74943832e2d2a426c4a306c253c2251c36106ca0d544a48889128a128c69c8d4b1a8e1c7436984b72bb2350a251c945094622244a48fb706c20d941aa894309ee12cc4ad8b330dae4ebc4af8d5b10b63ee438c887f1aba21ac9f3892b109a301480c80dd26a52cce1aa8365094622244a28943129213dc259895b1f6e25c46d58fb910fe21ac9f38c1527d25b5c097813f26ca4a5c00e8dad1b0e03741ba971f12564a624adcd7f275e353a4a1c3651b4a355c6bc871d0dae145c251894902ee140c4b589451b4211ac7db935911c2238c2ce884b10d60f049f38c0f27d25b5c097813f1286502400e8d8508ba526a4a2c4a3111225241b0836506aa36e44ae895f12e2258c36b871d096a140c42d896a8947252423b836106ca0d544ad97ff099620244448173011601e4ac98b3319465e8cb0680e10946350c6908c030696251485944a3894634bc69b850309664eba251c46b052e60648818f8d232e30246068c1505fe0bf425a839f09464d32651c01b02a52cce0b9959300f234e44af8d23180a5e8c18e90b322c64434bd981f9225d256e4a4836106ca256c69c8d5f1ab6348c34d832102764bf46ab495b92920d841b2835512b6352c6a38d210e3a4c3cb39885c92b725241b2835512b636ac36b871d1b4213dc2598b3292b7256c697894912b6140c1b28d370e3a1b5425b83551667222442d495b85c225264a48fb706c20d941aa8889166612ec4ad8d411b3a355436b871d193b13f442d495b9f6e0d841b28355099205bc0a4895b1121326618e90c292b725744af897119e6256a599c963112235da4a4cfb712d622446ca494392d636e46d092d506ca369425a8fb706aa04bc0b48145027e217c00e8da32d5e037427284f126a6045449584631b3e0fe42c787510d124d3a444ccab111232946bc8d8b0866361405f8ca091133edc655894906ca328c218836106aa4d4c06e8caf1666047c03f8943193a10ec69f8d5319e634ac6dc8c99111132be4a48891021a05ac0b9812f0072132c00e8889027e32bc21d8d3d1aee329c6934caf9a7e36246538d2a995710c4070818b09de05ec21484a706fe57e2652c431194a03844b59352994b10c47db836106ca0d546518d4312d635e46c58891087a047c6ca8d9f00fe12d460783750f161e346d18da1064a470a599c4311f6e046c0708b3312d63edc218811b01c22ccc08f807f06c20d941aa8ca50962132c6d08ca31a86355c6bc871d181e32a6192859519753296218811b023e01fc0b792d523492cce218811f00f225245998d751122114c2238d8d1b0217e46528400966710c408f8079166610ec2208d7b11223296b8796970731328e6bf8d930876369264ccd3f2a6a35d464acc0127cd2cce2188435087611046b9901d1af52caea5181c4928b0d84acc89452366446c0fa9170928b0dd41b095991f6e25244a2910922c207e40fb91b51fd25694bda810d1b7216d4b07866d12a708fc127494992c610ec4b2494586c256647db894521e207f40fd91731fb65ed4519810d027e40ac0bf9082928b0d84acc8fb703ea08341078fc9223a01e4519810d2f6604fc811817f20f9250e604843b181922266be843b1b1d21364268fb708620d841aa885b0a321c6438e887b12be35746a78fad1caa2244495875d02d635546ac8611025e4a5ca9a845d1aa1213625884bb02e6258c72a46cd8d9a422c0b28fb48d9b058c0b08fe88603469c17a91bc837306e418094ee83730c0441482f3039606e4c06884d22161b341ab819719951b36414830103720bccc0681cb0d9a20a418081b905e6603442681cb11120d7459b87852cf62cc2444c1b9060220a4179980d109a072c885484d83960c8c1928b330d9a1e343c48783165e2cc44ab8b3709f61c6436b835d108b54a459446cda25a0d5c59241b990520c041aa83650d9a06e41918325166621141ba8365166e4d64470923906aa1e24bec8956908b20a4180835506ca1b340dc8323166e4d6447287fb064a2ccc0e582f3052a0dd43c68b310506) (ReplayFast.packedGroup 6 0x6644d9481d8032005427ac0e703210bee17d95c513250bee0d182fa89b31e0cbe142fbab8a066447841a389960c4c4b281a3092213d417d97ff103a1364ae18b7689b30d5429b84d9131a10ec4c684bb099657d44cb871d2c2a1b4442d481daed2132c29e801b0a6e14c45bb86e110120c5415882e70b621c4217dc31312ca0dac189896506fa0bec40e97ff109a13dc80289fc909b003c29881c5109a40144c3484d85e614dc00a81e7003614f41598297200a250464c979e903b0bec4268313092213d41aa86d70e3a12ec40e484d86fa2724a4384f712e90bee27a84b306aa0bcc18989650922068c29d8537002a0bec3aa871d0dae48fc03f81e710b610ec44489cd126a18740e586410f1a44da40ec43b10b50bee2658173062625940d184f505f621342c5881c909b4704af78a0e903b10ec02e87a3257e21fc7dc44f5862625940d195ef13fd13663c684cb0dc2202485e90cd2589124627e85090a0621320d1c1a309fa12420d1c1a312b62822248c1a312b221ec1898965259a0bea1bbc34f104d0bee80289d283472564467887b06262594265894509fa4b340d195c31319068e9ac88e510b211047dc86110a324b34a968495092213641e4841502ba1bbc1bb81a306fa2724aa089d08347521c9ac88e124720d6438e81a311c6204c47286d71faa0d3cbec8739068e0a6c2ee86a511720bec93c8529103a13d4bc785770b1a0cda4a2c71d02ee57144c9935906b2238491c97db140614241a788270e720d1c4a8894513b125662658fad12b2256c50493592b86264a4adc313200a25924acc31312ca256c27e895892b73eb4ac6888e92b30c4c4b284cb06fa25a480289d32a7a21f47ba89770f12285448e834f0e7225642ec80bf08025dec272895a92ef190c265853712ee4f7cb90497793a6190c29e801b0a6e14c400a82b3132e5ffc0f389410b62164c89a496986262594bed900512cf11044ef8a15123a05dc1a7978b104e123c578496593520df44b289c12a82259c7d684cb2b86262c9ac97e492cf26cc21d89af10f63ee24b2c9b3135212ec21d84fb0e36132cae1898b2fca0d64a26495b803200540b9818b0222039a48ec71d0e36285247dc157260e4d62447c71d0c221d6a426c37d140655044f847f786ce4c0a3e0c4c72b8513de35e869a862726b427b89e90fee279cbd6898f0daa0c4c4bb899d111e24749b189e1096e1a547ea88d911aa402c98e886b13c63ee4b0486f30762271a27bc9e30f82278427b94e913d6267438e97ad131e24ac42689e48f830c4c4bb84890f811a6e2648cb68627267429e801b056a0ac434d89e113c614f4298895b131e14ec29b8361032e066448e88fb09924f7cac2831292b70ad43fb89e706420a5c4ad89e92d2a1a5c8cc495ba9d2521c4f5469b933a1fdc15a84772ea6279c34d800f0036054c09d834b2131252610e97b4911f065c4f14875896633923fbc99d0fee2784281800f0a76006c29b97db13d21c6c1ba878d0f0627944f5863713c621344c795c506c224740a78965026a184c1ad909c909b1b5c1ac9529138d1fde1be84c70fee1af424589e302921f023fbc4c70fee570c4c747f7933a25dca43900513d51f060cb891c8f4b137c2be47a389764d82349c4e52bb9189e77386151ae1189631285210c4d1a36277818c8c33143424245c390ea1fda2bdc6e10dd21e52251c2d32d510f1e32a810305250f162df954a80bf0fcc0624007877a001c251836106ca0d5402f8d431aae36945398da10dae1c6c0bb8509069e4e1c47087c924723dd434983470e7202bc11596451941017e2518365111e128c54394eb000e0d541b084a312b61c6c27d819914ce1b5c02f43bd800e1cbc543836506931bbc0adc78f06e9001e003815b0692128c1b0836506aa252424483bd1a86355c6528da4877b21344ad4349950e128c1b0836506aa35746d18dad14f2369ca31871d097a116464e415b800e128c1b0836506aa056c6ae8da31b5236b453c8d4903362d34404814919e634d20adc4a306c20d941aa815b1ab6368453b8d471b56066c5a584891945056e3c486b52a820df47e2857a800f2a1c251951709460d940038a7b03323692003c4a306c20d54003815b077a357453c8d490692366a1dec4a306c20f141de97db1a8d0f1622c845314d90ef61de93592fb6356a1dec8e720163ee4bed8d9886931c7436b84b3289d056e0038da32fb63682031c295044e4dac177400780c6128c0038a690332355a031c4bd096e3652003c4a3000e60ac6ca400786aa1c7436984a3000e29cc27b805faa5229b2003c05f0a06001a02fc45908ae35e2003c46b06aa4e74473900b11c64afc43588e12472239438e86d30a2e0d8428c8d4312d2259cba397231a5e303c6bc81770b1e4b4442586f30d121a64346805f0692170c04c83a110920ef40ac815b05fa018c00387a30f4a18642bb43a1873e0e843e0434982ee0d2414a82ed0362328202fc8e3257e23842ce940911be5adc1e383c5026204e402f96e899574f7499a4ca399e634ca584cb091469302604d94bb294930161cf838507865be499b8410961306545844a87950e355c251895a950f3014af7836106ca0d546048d431b4a368438e8177194636546558da3069e2a1c9b18d2e99570d546a18ca31b2a1224652ccf31a5d328e60a892b1b45)) (q (ReplayFast.packedGroup 6 0x14dc49081a329d218dc504871d0da618449db88e3257e21ac26283130a2a5a34a85950713963ea499a86fb073e057c42441a38626058c00a81a31242003c501871b069e25144f8850b2bae280c1be83810a7614c41de83fd07fe02fc30243bd8a1227fc218950b13960ef4208c0bf12a10ef61cf837d070210142ec8739119e235c98d88b311060dc630a896a834705dc29d89ff0a6227641e184370a0e068c50494e91406180c1a785df1f2e25da0d1c5150e3a580a00ac163062600540d18921032a23fc27a89d9077a53a4504871d0da610441b843bd94060d3c38d8507078605dc28a837d09ba4004504938911c248e47ba884b068e1ce424b8f931f063e541de825907c24e4227ac37d12e913761aa84112c8e2822208c35b12d50dc64e5939312d5068e00a81630626068c1b895d509fa065c48d94e9086a24a4369843912150dc60bb84bd032e249c38d834f06e2246c1e184352c965f2443d849726363eb420880cf2a66243c7d093590f0a24a21b8c37d12d224220d1c0150332065c47541558da610e200ac1632f5a058c00790010dda132400a86d50da6265a00ac313001e068c0b1837109fa400400a898d13a6258c4e483570872305421889c502aa274200ac0150a6e07a421d84f5087227f426e93e9025e4d944958a1489bb14dc29885b309b913d625e897112ba1c741ac885a89bb10e44cb894103960c942ca910e887312f438e962e86e3058c0d1800f062625ac1b8836117de0dccb23878b1412280caf2835b182a27c21b8c96b2002264c1ab86d513960df450486ed0e3a4e4c26489d913e257544b48c1512ad068e0b1853d00360dc447f84dd141210e415989930346207221cd7ad02c50dc60cc843902c6003c18988f909fa137448386d309ea1e2c47b8e69150e0dc227ac965120a02e4ac68c1489bb006400a84f488730c4c0b183db08ca277c26e89e100320054073843903220ef4068906e89eb0d9427a49e186fa23fc47b8435070a483226ec78b0f0a247423b83db0a2213fc25b846b0786145423895e302ea21b426e97c911b222ec5f58a0293bf277c0b1800f13c213240b1800f29d21bb41b0881c93c3277c4e3d5e509921394a3789c693bf60ac4f849c79fbe1bb24d6c9fd0d2a28524cec9f30d2a28324c7d4db27aa326a4c3c1572dd925de38d8515078651924bac95112d3118405f901c92cb142caf2495988e20dfc26495cc923310cc1e1839f19362464208484d864a20c634a942525ce3f520b1c9b3001e0c4c0b1884d09fa20c2426c43b135120c64df87a393861b4c38e84bd10b60d6c4b04163801e26fc25e816312660c4c3d189b9088213f428c887f10d65c8c4c587c78a7614dc31d979c8f4726a449989bf087616543e389c109f654ec43e887f1eea4afc97187a312e6019c48b93631faa1a544d747c78a6214dc2d98933137e165400a97a11316079ca8c896082c7003c4df8313109a23d40b18917136620c43e3491984ea099c13890e4906326a421d84bd12b221ec4188fad138624644b0495989fa1462418c9a912b201fc29b801510f621f498d8f75106227044b081e912c920c627d883092cb0e7caea877d13564f4cafb827504ce43f2418d2e31faa25cc34a8831135d2566238837f2b9a5e849f484c9138204bc46889ae8f8f1f1c189800f109a23d40b18917136626e4220896512b227023e3c313001e213447a8163122e1f1c29d89b900fe0df429b89c30c6e1844b46900f135125964df84bd00fe13ec28c887d1eea4b8c4b9882d03625a3411449598626003c42688f502c6245c3e3807f02e612a4a6388d28f8f26cc4dc8441137e1f1c25e807f0f2e05cc26489af13523ee41cf887d10fe167495f83b928024c3cb978972928b04d446849198e3a1b4c30e875691130d9c63748218e6e3dd45f447c78b1e26a23e0c4450982163c1cf8caa88170d9c632934685f71804af9427f89664e520d1c0e9062614ec00c8537002a001c068861d0c82039c0f48944801f068c007827f1252065c504427fa00a068c13f400f8346003c13fd5c11365058e0cb89b2801f256c3aa81a3062614ec29b861d0c82003c4908163019e09fc3e0891f123210ec9d8427f8c3a0d6c29e801b0a6e0054159890f03d21b5cbfa88e50ff609fc17d91050676448217dc25522be0bd48b3427f8a76006411f827f05f644fa0b1c53b003208fc29e801b0a6e0054a9982b3121e07a44a28163227e43ac17dc2f52289058e135825921f1003e3aa85370a76190418981a30c3a0d6c17d800f00360d843e091bf029e058c84e42fb85f61b5cbfa88e12472005429b81e90c3a0d6cbed819714060d3cadd97d885f7065c4c941a3862614541be853b0a7a006c00c8537002a132c0d182fb05e60acc4448491200a585436887c711fe241c0bb871d06b225643af882111c223bc27b80b908d612cc42581e901ce19044a2840b10b5256e003836a92b3401448383130c3a001c40e47c79112401400d853d05f60bcc15981a3062614ec00c8537002a1f1c40e8a8703d2039c32080d1128a18740cc8a08928b415c82e82f520991f1e4448809025e401424882fb062606644ff8a090e3a0d640bb93592bfe23843e388cf24725f6c501834f068e1ce40c38951126b08ac2ec8ad885b30afc49a82d9277524d615f82cf277522260d188f5109b) (q (ReplayFast.packedGroup 6 0x1d0c17849df81da22124eec4eb0315273e13089ce939307e44e449db8b0607944ecc0110c7d275611086371051274e210866b2f81274610b870c939f07d417a81d38ae2074a4e6c20f2b11272e4e3826103ee4aba4e4c56f2f2507ce2a381f30ade16624e3c2612dfd20ce1da88328663059419849c5808e03c403549adaa9a165a4d3c3f908d1123e12f848e934b142c20145cf8ae255dcb868622884714ac2968638860b115422c8f0485b312d47bb42d78e6a1ce434a85051e510b3e255842309e50b0e16b82cf060a41dc1699098857f0b0c9dd82be85870b0c16c451f8c721e6c2e742cf85ae0c1416582cf20f101b601281a70a3e01b24d1c571268126763ca87930e0a1d424cdc129029d265e5cd898d832a2afa4c4c4fb2e85258627d84bd1f624e9a476c8ed12c125ae097929691db23b400780e1000e0642476c96b033223b24c2c9b912c20a1447a49818136043c210805501cd25de1338a6e9067009c4194975813636d246fc44911bd23fe01788fe80e313fc03845d78e56175a4b8c4b9186d25be374978c8d23254c348438b8a960e2a27cc3211fd509fe27c827e9243154c490496d84864a82251c2070945259e08794d492cb12e473346c7806a433a33fc67f0d8d258e27e898492bf577c007495d848e542244cc50b11312556ae5800e92a7275400749458a1e5c1246fc4b711bd24ee25b934e905f1454417493989924fd2494c4c12e4d11c623895e2924b02fcb7e49238a02500a490c02f0719246e5fd94f8922319749c68fb8921f4a140f4490baa561afa484c03119b923fe2a99493033d23e6265879691d7001c1b448438a9a48a240ec259012a56723e0c1950f8113d627a8af5032a2f5227ac4f5033228aa27ac19b09e91f1e5ef81971ecd1f060cb8af88eaf1d5c544819714391d5e0cc97f8890f142c24346fb8df61d5c920820f041a3f3a3abc6fb1f8e43bc108910e8df71bec3ab81f703f23fb23abc6fb1fb207fc8b246fb83ea07f40fd8fe08ddb1c1431bc6ed0c6e42e40fa81fd217d1bb6376981d0402082487a46eda15a42ac10790b48c6f07b40f98cf08c0b1a5c8c145738dae54a229ec199143114c62a695608a4f28c4a438a1e89eb065c57a44dd89ba06542b944dd8a4e285a247c1ed01ea0a2440087db0fce48a428d9792877b02fc2fc846112d219dca9f8118802b22440a9400f801e00544d0431390ae238c6854015801e123c00a83131335005600a800f0da21b5436996151312269ca3987850f8d0c4e00783bd12be0054189843b097a1bbc27e85191cd221ec43e89a7263616747ba836529d206340c889a509ca033caf29547133e135c5f543bd801e0ef2248c6d502ae21a2247c00f1331005600a800f1341104621a84f90926127428c93d51199058e27c83c32a5a2bac3ab887b0926146200ac16300290dc636b837082c7003c0b183bd832e24421b8c6111cb9058e26595c3001e12444c48313001e266c0b195f5134d058e36b8e6912bd057e2c993348033142cae340159346003e007801502be282c5008163003253a4509831312de13f49ff88e7201654f44e7415f82c624ac00cc00f002a058c1898019141628040cb8925138e28440bb871b06fa27d423584b32f9227740cc890312d2255200cc00f002a28441a7850902ee0c4c00c815f12ca28044ee882712ee236424781a3a016536a0afc00f002a53d44924019801e00541898a0114220d3c0bb850913ea11ac4bb89dd0e3614ec00c84b30882146443e8f750e7225542ec8199120602fc4a940158626058c0af84bd09fa068c220851910f63eb41b88015077a065ca748928877b00540af84fd062612f40d184410a3221f47ba83bd08223f5434a8197123d0ef6189815f0346005427e84bd0882146443e8f75077a10441a78827032e246a1dec441077a10460cb8926877b142c27e84bd0a3221f47ba871b069e065c0cc8739121223ac2ec80bf2ef50056189815f034613f425e84410a3221ec7d6837110fa3dd40078015077a28544b38fd512ca26b21dec8fd02c50056189816302be068c27e84bd0882146443d8fad06e253a44e9815f062613f400a84bd0346110428c858f073e003cb46887b1f5a0dc444088b3263614ec29b86370a76006411f95db12e2197420a825922ad0dc638e93b68347057c27e831302c600540d1837111ce402ca9e89cc86e353a450786d32fea25b20d1c0150626057c0078a0d077a276c0d18a0f06e228344b289f3182a0d6c4b643bd8e3605dc25e837d2c965f2443e846b1eea27ccbb28fd5032e2604344869b1245068e00a815f03460dc60cb892283470054506834f0e36057c00787c712ca2ddc4f9899d0daa57a44468199025e0c9448093e91275057e00a831313fe0dc40d18a03069e142438d815f02ee00544ff800f062614541de89f112ca276421b882f305d0ef60d18a0302be00540078313096e1a544688fd5025e2364421950b2a0e272c9f093348347057c00a89ff02c60c4c1be94e91412068c38e8611276e27c447188e509921224286886b257e2164459848512fe1a24b59893927be23fc3e089ca8347140c23581770a7600544ff800f062614541be85370c6e282438e8611276e2384472884b10b222cc1e189d90a1e5a34a859507139648541cf84670822220a0afc53b002a27fc0b1800f0626) (ReplayFast.packedGroup 6 0x5e74ab281909897013c3cf80e6988b038c9244c338aca25242914c238a6a49b2610c50f2e91305e0bb8ce09807525c0c8968530464ae2538c6dd0b9a1dca521c50b098e1212520c6010a1e5d5a4a0d03d02fe428a49bc0d1272124c62a4929e925f4d641a78a70925b290c47e9659125a24bc64889411b720664526492fa6c613ec49e8809180604bc1bf8381001e24c4497893706b24d6436b84b31482216c07091a89807300c404812f26c636e4520935929f529060bb834f09f6238447387c90b3a3dd480581870e72066405785d9017212cc23e8fb907060f8c21884011481300e6dc8d08925b290c47e9659125a31344988c19101221d462381411a8a3422496cc031842305c4969487125d308661c94871851305e91f88091842305c43a8c3302823514a7d4c21825e05dc1a784fb290e4d6447088e70f92402c0c39503015e395408d8c1d01c254f46104c03987a32444a08c2d101204bc577835525a6208c0cc88bb149a3edc4488c0319012bbe577818c948723f425e8a43188a308c61e84f91859308e47e84bd1486308c4978c172826066461988651471308e47e84bd1486311427c8359125a540c60a8fb71122308a622cc2f18323144620c32126cd290eb2e84fb2cb24d8c5218c51188e1a54684893119de310473487b7188a5efc6254a43a6c65974521892f187a30cc60a88d106aa066409794970f3e5af451c4a43a6c612f427d872f18d21a5449b8c8118be06641ac885b08a610ec5218c7b2f7e31c2634c34f097a13ec7ea8821119e23647d6900b263a4d6428c8c8118d20ec4b044d09833228ea245c397091526962fc8969017e1184492824f24fe02ac4d24d0180123402677c00711da355ca4b8d4f2aea2cf46a28cef1ab534060db942299f713bc27280bd08ba03841ff8037022d33e6070819099e7038408d4cf18d2a09fa677cd4d032e2cf4476819914d2001c48586bf0322355403c80e102d6354c097814508763c246914ce98c7e092a673d4f702d5334e3be95c8999f001c0c64ccda62a1962664d3e311bd331ebc883169987163c22b865c997f0ae415e90e294df29bc612499b82a2266c1764cb9ac62065c4cb4cb7809e10840888cae996b0b94b214cb38c8a565a657c0a501cd32ae5868c31064e31722c3c0690b0e560a652c547041648a2651c19700d11aa63548686993b143c2014c998a164bb2637c4c7095d31962859370986f1d3c28780c497f703c412c881d285a0a3225cd34328ae12cc25c8bd697d346cc8f482bd233d04de25c81368b9b23f42e64af18d2e1a02575c1b91fa52a1e394872b1fce52aa505c02f0d4d1c5e18e82970e2d27fe00493be8e2f0d5c0e592d68d03587c7ea45e1889a2bc441345cd8b9a1d8c94e45cd950e17844ff8a0b0d02173471985cd1316132c36e87290e561c5c27484e310ea38c4575932f0a7d1a065438a0b0d020d3c39482f3052e1fbe15691a68b9b57142e687ef0eda1ea2543c5e113fe132c5058681069e1ca439584f109d2574c9e7818d2d5e3edcbff82ad1b621db411f8c1b2d1e34940e590e92242096cc0949ff93fe13c454393cf16d52a1e4ff84f1150d2a762ef8ef2950f065c9e78e329457076c18c49ff8d022a1c39482f3055a282c1a78a2b0ec627fc14b834f233a0d5c0cb8b3e94571ca417982ad14161a041a78a2b150d27fe54e8b9a8bc317844ff8a8796aa065c6eb49ff950e178439484f1055a0bcc4ff4a878bc2282c340834f09e227fc14b8a9d232a0c845cf4a6d827604cc5cc49ffa79e2dac0cb8e328ed7002c9d045e194da138c39187290bc2051c0a09679099257945f48a0b0d020d3c39584f109da13a427193cf031a062c3b1876d0ed6491c54390df00ae27fc0cc8bfb1f9a2b0a5fdc4f92fda34ea4ffce331ad20a5c8d189ff220129b63918a6c97d31c8c5f48a6dafbe1b245058681069e13c4536818c97d325cc394872309e2138c2f08141028e574c5c3d6af1f992bae2638b868d031a0457590051b812bae3408aeb200a39e25c3cbeb0d721c2a575ca0b06a21a040cc819715d640143404aeb89e213a45528b7f279e5abcbff818d0996386461f968f0ec644940e58d4c8d03282c28484f10e2e2fa473e8dc10d2e0d4439b88d510d639e425e96f3279e38622e6c6dd0e521c8c15686810b9a1fba54ec31f13cd282e278946d09e2282c54e87231cfe0d2c5c38aeb0e521cac38b84e92caa0ab471c829723464a741aa876b247a35bc4ff88232202204c543830309960c8477e4beb8ab2155c2424b87970e2a743918be91cfe0d2c3918e7f0e5213c49e782ad1c725e0c4f34be989e251b25c3c72309e251b45d047a1833228ba2e6c4f109c6131c3d087130af21732575c76d25392a762788a9d03192b660068084953b1c8c1b28ddc950f16144874a7b809615bc12f921094ef0aec84d4a6f986a0a5c6244a6d8ec647ea515c297234d28760e5910882db28cc0b64a17883a0eaa2f0c4c90bc128562848177153a3f52509c197170d28460e79124941f09c41a3426b84d609c48904a0da1e209d48bb4a0b8ec606324ffc27504da415486f913c8fdf1ca439584e909964d543f793d70afa5c824facfdb13d707fc8b949e9af220c624f3c297232927960a8938e835f15340d785e291b71c6c0bb88db068d074e13081d293c7099c14649e1abf6)))) (q (q (ReplayFast.packedGroup 6 0x3d0c789953d08760e7c43d887d103e4c6c7ba97d9068e105439c8737053608bc30d8930837313f40dc89911cae3504bdf86d31c9639a471e41b9925611840bb84fd06b2521c9ac88e10f9248e47ba892d025e23741a78739068e061c2ec822b015e5b8cb6981b918ff49fc12648dd9f6e27dc7019353028a04fc46e492da6b2238c43588e11eea48e4a438359125613f49f48c7f069e5f6439b892d052a1a241778e0127ce378263fcf5f1e224f9c63f41bfb056132c0df923f00f2570c6c841bfafb657bc26584fd101248fcbff95931c8a3c9411b8033037e054c00d829f2f4603840868f071e5b42cc6d34e45a47e01cc40480332ffe3edc6f58177017e3cb4bf48f291e5e0d3c722835926b2238491c8a599eea1ce41a385d914b13cbe4fb8db89e5b054c795d1a5053d3ca64fe801c9e4b06e47224f0588c217e44b4953f0cf53c0e9ff94110da63d62742cf5b27fe3d8a6f5c71d0e363d8a5e0c4fd179a2f4c9ff835b11c2239c1b09239201637ac25c8519033211040c880b901c22f026f5cabd052a5f649468bd096272c4c0cb97ad1731370e3c6836e965b0d3c7774b13988e18146f58d83162623f40cb84fd168a2dcc5e98bcd06ae517438e9529174d2c4ea3d819716261e0c5a28b2d1d0a2f441b294ca965b1e0c6e14b1389fa2d740cb8b4517a62f341ab93ff11c248e47ba8b2d05f62f441a797d9294e0a5434482ed05de06c4a878b1303c2072c773c28321e13a16287872326312d765ae8e849da30384baf4deb8c0a37acc154e85832e2f4a6f5cbb5032e2cb26e1cdc316bb065c5b9948716b9370e0cb89d717a51c9e3c38d4b0e4e4bfa685c5cd1f7d311e5098605188e39da64bc79f2ff9311e6aa84fd192e3a9c7418ea9097a3b4428c887b10fe220498d8fad10d622cc6238e1f1d0a163c6858ead2f3a37ac7734d0b8b1e342ca0f8e992f5202e2623c4bd133e22d4b918ead188e53a41b2946d1d5606442788e852de65ee42c78dc309525b5c3bc94dd1dcf183405c82850cb93b462298e849d07267c27e8aef200a0d847568e1f116a239c80592cd1d09325e4cf8e671d060d847ef94970f3e0644bdc84a90632015464b8ed101ce28cc05e96d89da35ea4c154e839d5235544cf8e1f1d063ab4748c785144d3a0e36a899f09fa066405c97bf1d0a39a474c4e67b056267c5778361247e20243c684cb25aa5ffc6198c472b260e961d286369cbb0304b164e45932236e271ac0bf0bfe09326f9c42f001d37ae1b3979d0322183406780e11d323a14741937a9b6b18749d34dad8dba1de205bc0b7267d36ae1f982529b07065c5cc4bb592d249fc49249d786ca29c23b9c19717a118167688dad176a3ca44eb84fd1b5636d47228fdf06c20644bdc84a92cc20c6414a8055192e37cc7978605028a5b6cc1546058ee63a440bb8f311bd60d2c3028ce106b6360a6f9cf29305636d472287731e6236ac79686d31e5213f474897a91256360c78084389b6b1dcc7988dab1e5a1b4c79484bd09fa36b45da8e910e3a275c1ac819910b602e42188f0308764d4c0708f249b5736b45da8e910ee63cc479489d709962bbc1b08e45290e37ac96a982a99eb036ca544c6b86c24a323b9ced11e5236ac74894e91e5e0d3c7948db51e5a1dcc72284f91bd61b5438d84fb06ca275ca368a2709e206443c297b91e5612a43bc8f032562163c22992cd130621f41928f7518d61ce4b6b8cf50bb2093ca6e809c8ee736d47968f2929d23cbc27d83651d221ba46f98deb0b9a4b8c3b988d90f0a402c79592cd1e0537ce37483651e52275c18a82a51fbe05f40cb8c5f03222ed45938ce72dae028a6dad0051da136ce3c0937314e136b60cb8f289b57065c5da4da9adbe239a6c8c3610d7d0c46188979089a74f2426993ca82bf130c033815e859f0b3c7a786151b590b3e3098d9080af015c25584f3059e4602490d3f91241369e12488289b2718bcb9a4d8f9b820d3c6ee4d8d8fc61d2a60fc0e11ade117c60f8d8b823a00c408d4d879ade52a408e4d85a9fe43fa6c0c25504b2411a6bfc6311afb038422f95310855307e070801d2a62526a60ec6d513050b4e6128c1d088e307a163c2c72336432416991ae94ef35f415b8a769afb469c1669088858f32fc86982c7239535eeacc9593022935e600780e11add35de024856f291135d68a78267209d35be1c08d6e9ae35fc43fe43a59aea35c4acf83a522d607b488a43a583de0e926bad0d3218208340fa8fc12b3e42da6b9cd7121a643041068fc09ae335c47f882011fc535c610393fa900703643de88028c47146c28e8622884f0dfc1c08427001d13fe1a58cca85b313fc16c46af8a1a1c94357874c9adf0dfc6a7800e966b36547a98f571d4a3ca479d8b351e15357e6b78d5f210135beb388d5f9abe0b3415d915c9abf420c15b907e9abb13b42f8935a9ab3097c8744d5388de38d26a8c5350dd658726a7c45f0851352e265859f0fc65dacbcb4d47802600240a94d3f8276140c6f9930e9a7b114c4c14d3baf52003c35f43eb88920e141f54d3781c25902061c0311212030a11bc2372b7234d6054818a891b14342464d339a66348c1ac8d209a670d6c1ae8dae9a5715f42d94d278b0a15f431b4d17801653ca684c035037d324626592c498f714ac9cf4c718daa1eda634c12f2c79317e3748319189b) (q (ReplayFast.packedGroup 6 0x238c472886b10b222cc37188ad1ca63cec1ba86d701c21e240c58f5309ca13c4a22886f2eb10b5e17d81bf012218143b9875505ae27dc6cd8e591d0a521c4738e0320164b5425894db1ea90bee0488605037e0beca748f570a0e5f6c7b084bd29b621ec43f931b10d6183c72d943d2e463434640807f1e264b3c3db83210d123814b0b81b12b7e15fca8a852f0b59183ea9997a91e26033cafb8f4285f70244302850705f640147b1834f0c1d0bee0df87730122181417d882706ca3d8c3958f60904f11342838191019e038449884bd29b621ec43e931b1eea0ddc4fc42fb837e3d5c7aa8f5313e253741a782fb0f5701e4ad8477386c25ea469d9497001e5b6c577814506e62cb43c7472b869e12f42f0460f9eae3c4cb6e88268aef11342248f0a89b3002472744b989b212e479e86131b111366a3a8f5c897318743088d96882f2384472884b10b25a6a1b7c51707861874aa488e1082e239216bc34f125e209c41b8b12837f0dbc50984b9037e0dbcbed82d70aee13645ae45778f06275a16bcbd1123e024430282d717a613645b9892f2bde2f3226ccdc317822d1216bc6dd0f060d94415860f09b21cac16b84b10aed12e60cb836f837e5f6c75281bf06de12e2307c36526e512e67298f55097257bc7a844b993e20244302892f1eae1e0c307436f837e3d54752836f1b863d421b7c34f179602443028827119e4c6c0ca86e3017106fe1b78a1309720dbc0df892b0ee512e61b784b9012218143d58bcd29b621ec7d688fd17a64ffc5a247ab832e0dba39dc2a529510dbe0df8ea51eaa0dbc4958f5086df53a47ab97ad1b3106fe0df8a1306ea06fc04886050a0a12e438d836f0f0a5eb40cb8bcf16e62f4ca1a835910b6111c5d3436f89720b5e1a785e1032e2f320dfc09113e22f2c7528f5302ee1c6c1a7836f037e1e147ab93a91bfa5eb4729935906b2341c47088e324723dd44098195068e0b5c05c822b0bb2092c0dd81b10d7e31e43a48006837f0dbc1a78f53179627c404886050a0a1cbc25c8f510f1e177c41388cf11aa4c6c435819501721b8ca6e8e53064e11b4b9181bf0b1631e40db807b04510dbe1a78f5317960dbc729832723791bdea2d87488dc75ea4a998d951e76033c90d46a5800e2bba307c6dd0e75176e22d92431f8a35722c6d7f50c3a034448d45778dba4ff43898579200d024604883db03723a920dfd4570daa5aec37b4091837e02441ed81b91ea23d5c0bb871d06ea1e2c3c68f551ea60d3c28486d312b60d6ca0888e11a0e1f2491c8f750bf25f641a38fd5052a08ac34497c52d7506fe04883db03723d440df878513e2289a0dfc3db03722f2c0488f510f0a341c0df94788a532a1c37142fb9ca637f4a438f57052e3d54284817713e21b54b5d832119c250bc1aa946d032212c4bdc409181220f6c0dc8d06839b0a143d5409187b606e4bd6809111fa394c7a986431eae4d64a4388e311ca37f443588b302b6073405c971f1e164f9c63c41cd9eae0dac78580070b1e115ca0f409187b606e4bd68e53012240147ab40918dde05dc4f789ed07b6145c38e93590dae521c1ac88e111ca37f43e492391eea0bec7aa834f0a125f647ea8739068e0a5414d86890bba176c17682ef0d4a06c409788b918f2061c29480910c1e07342c68577092e0e8c1e6884a9c8b0a141ad8f0b08ae517a6cccbcb1ea6394cadb858f1e15311e22b966e85ab46f484d8a7705aa49a48fd4b2d8dd20d8cbfd4b139cb64ffc6a04a598bb256020dccc470c0a2c4c0dc8a591b322cb26ffc3671bfe0644070800e9c7b3e8c2574cfbab8a36e263fc6010e464f0428780bf1f6e4f3c31f84ef18fd2cb65968cfb10592cb64d78b2d305637fe1b386bf279e01e4278923f0f2e4d1a596ceef165a3bac27e8ef10f26395c6b3861327fe25844708eed1eea1b84bb9979699f733ec39193c106ce18042878199279e1e7c05c84ef0c7e02fc63fcc7f080933ee7758ef119f621ec7d693ff1acd33ee27e92cd1d851c9e4a9872694b306e452c882c93e727cc6ff4a599b32311c0dc8b1314b218124f9c9f31b723d6252cceeb305638c467d817709fa02fc71e8b2d1dde1c6c6b383571c8a3bb425e8e570a3221ec43e881f14b1395e2298ec29c8b26bc6dc97ff1baa1c5c62b4e3d8c025c2476e84411c7a3bb425e86d50a3221fc435972318ae5c7c6ea94471d8538f6391877b2b7a5ffcc0793091ace375462b8333052e072c8834cfb89fa33ec778871d0dae54a47614d99837220b430285f9033202e42308969017e36626cec00b047d366663f811f023654fc958867699f70d6477841b991fa06e24fdc12f19cd27e67ad8d9b1e821b3c78849319e0e3d646cc8f3f284e3c3a0dfc0bf1e0a5b620dcc605188e2c4c0df81b9305613f47db97ad13f23d7472d8f61097a50f4498851910fe21acb918c8100fe4fa478992cf06423814680813f1e520374b6580bf1a1924c67ae8431088224c47a149f989fa1cdc25e88dd11ce402c28c84311e0e24c67db83cf01c2526c4af818b125b05ec67d801c91bb4d647818d408e6f1c7427e8e571eb20d6436b95291e1d186eb8c816a837360ac3028b1308c206e41b08fdf1a762fbc27796db017a2c620dccc47125637ac30284611626190c0df817709fa06e44fe89fb13f23d8c72d8d9d26a65efc1a78357019e) (ReplayFast.packedGroup 6 0x242608689089bc30b94b1349718a0625c21c5c0270715121e26484869b3700f49224d998c5a18a4318800f0a7d365e9f286290c5a5e6400787e29b2b10ccb81454f80365eaa1d0c3790a9d0dee1bd83a09b131e049454d8384be5f1a248c4c50921263e25d898e9abb42540bf90328dcb1bac25686e52759145624c85149aab521c5814d41af3a34ee21281909a6b5e4486647738c3a1dca696d48f02d9347e37597289a0f0f0c683416d9f6e05b2686c39112d1228645085e28bcf1df42f34a59868e296439c46ab86fe0e046f945a58f021b742d286bd0d563f9c6854a8b96ee2a2c57f9487155d122e59984cb055a0ccc045852f249a122a60bc509182d1c2e5ea8c9f1ed11ae636e87811a165dbcc0185a5898e1ae42d2870a9a0f10cc9cc4487828e121a67ec6152d9933be8038cc499bf521c5af49f993f23aca663c4c70d7a39024b0c61d12c113de26386bd029213dcc189524993f2ddc70392591d5d320637084c72b5131e630e8d1f2a9131a6ae28890825b05040964c578852003a626d2692981301626386b5265917b62f695e097a712d42198c0497a33eb49c345158a2a337a5e7c29f183d2a6654c82ec88971a242254bcda7e2535c596801c9797398c64481cb1b492f065448a9b290e2ab24fec4cb2bf227f40bd933c974f016418b4b73817e4c9a5aecafb141257e25a2c07302e52cd6287922a965b277444e4b13a856007254cd32305d50166257858500b12a1e9bf865e944f05cc03c8a1386d21afa506ce9728123a3a4fec4cb0dc233ec4048a9908ea04a466349f9a90e382a118c70f04621c4a4fbc7bd01ad27cea21847e83b7076c11049f192ca2f6a4f7c3670eee064462680e1001e0c322ffc5ff2ad905c60a2817093db1a244b249d78906369a39dc3150e7608a23bbc6e906ce0c62395c6e906ce1ddc3958778933f41449439138932b283482849918062405406249878c7e4ac469a496181a25faa4a5c01327dd24c61259085049d1ab6afa86ac923f1e041b396551b6618c400748dd8a6a237248dc77b12361accbff84cb0dba4fac389491b8dba5e5a46ec5390c7522f6070974c917300240d9807b284522b607088bc90df164c32e415f887a057a415c6152bf91b8e2f985a70cf510de37180911dd5105e1e184370a0e184c28b817727fe1c7420b48278c2a1dce06894f88dc702443718eec8e9b072c9889722861b4f7c25393e900fe3edcb6b813f0d7e58e400e830d0e6f037402d472b8e461e5a371c0910dc63bc477481b9097a536c43d8fad1ace4ffc73b46e38dc615dc0488ee91ace60ac0dc84bd29b621fc435887b263613f43918091135e1cac71886d52e4620b462b807f0e6e3b7407081910316045427284ef02f63b0cb0987b707521a2421787690e991cde0dc80910c2a263c761472b86ce4f040c8860d019e0384a408edc8c0b10dc1bb86150c091b8e0488eef1dd206e425e94db10fa3dd41bb8e768c1f145436a83270b1e10f4968839f117e261c98d94c48c0b20bc46745778122360c25cc0911dd107361cf81cc88a31e5cbe944398dca0c521f6c591262d0d2601992a9010906fe2d581b112f5068ea68824a81230d240df81a31d4a399c1a480910c0a06fc0d18ea5133e3aa4bd68e1f0daa0fb47568d552262066474c97bf01710fb64cf8e9086930d2449581a28693068caf783492f5a06fc0d19001012218140cc80b907da37ac283845109720d6c21c44b99a82521c69643ed833202e46f585070f5615dc1b583550c1e5f5c25c935911c21f2491c8f7507da1b8c4fb872a8dc705dc1a797d9068e0a5411586e28e575efc7a046e382ee3f54bee87388c1f37ac0bb85071ec627f47b08f13069e5efc25e84472a763d0c43d97c9105e207c7c1825b068d15de00388ed0d7d10e6beb84b90dae521c7008de1088e10e225cc9912f7e392a228cf631cb63d8427c8e0487db37ac68697d719fa252cbdf4349834657bc0488605037e141c0d190012f5a0d2405c80b102ee3d547ab8e53069e0d64a4393591bfa23843e492391eea061cbec8c691fa90d264f88f571ca65efc1ac8b3485f7571457742d7993e23820d1c1a31d4e0b5ca748f5d1ea2024430285072fb6365c7ac86d30872111c78642d783463d44c1581a31ea20b5c7ae8ea7037e1dcc4ca9487069227ca16bc1a31d4e3d6c38d834f02ee06fc0488605200a0d947ac8191097a066405c877301c2365c4ca8f3d06ae3e4cbe441a38122181428381a305f60b5cc158ea485af3a94a748ead0122181422697db19de3aa430984bd0da6536ca2c887b06aa4c6c16b819085f7024430281a3037e3aac752844d05f63ab46aa86131d06258475442fb9d4a40141b28ea9032212f4a6d887b263660ac16bc0cf01c233bc90d8e988347068c05c82d72fb60bec0cc8f531c8a365217dd4e903323d5a16bc0910c0a068c05c81bf05ae02440df86050172114405882fb101204bc1f681991ea90fb60bb8507069e177c1f6818685f71d5430280b908a21e3c0cc8f55069e11a48f542d78332114405881770a0e3d5c7aa89f1200a51b41a785df06ee3d4c0bd817d07da235c0c388b3025e339cb368c7883470b5c17d80910c0a15dc22697db0972237439b88e7097a068a25cc71d0eaa18141b097a9097218f4231816323fe0d6c6c445779b2a184c9ff85771e16))) (q (ReplayFast.packedGroup 6 0x1e3c4be93a91eca2bdc4948eb106c25ea431e8da10c2633024bec5151eda3da419686971d6a1a042c78f1a8a2b145438c93a91a222bdc4be8f331e2e24a475897a91b4212847a2497d9402392c2fc8461276a49d449445158a1234547b68afb098a0cb44d08f3712fa3d2475a81770e36393ca178515119d25f6bd4897c9343282472585f908c24ed493a897da86650bc75a49478122054409a909a914b1b4c68146999542521c559451f8e321c6c75d42c7814620b416386991da6375c77b8ef90e3204dc77484c708de26cc7628195157e3c1c71986e11f6e12bc6b48e7906b631e476f80e11a3e0ea40c584e502f6584c60f801d0f263bcca6486130a3e47e234ccef90d323bcc3c98dd71dee1c6409b8ee9098e11bc4d98195157e02fc7858e330dc212bc6b4861323f218f45308581184617fc632444b887a112a393c39d073e22b476f4699832a269455f44d3819e27ca225c4c30dae112a250c35b18f1112e308839f09a50b1e0518ef71bae3be49d48ef48147028c16397db058e028c34c8dd713663be44528e330dc225f477489fd0a0604ec55f8e7908963bcc6b4871d02ee4ffc142835b0c26238447287c924721fec0c3923d01d60a54c13444b9dd21b8426587870e4e251c2508c911da631642258ec492fb1b844d984cb25861ad495a81410e2239e47798d692bf2162c9ff8abf211e2394459941e914b3be47838dd68d5f0a0cbcd469997362d7c3c489e52f12337a163c0a3159a2294bd686af012224a416394330a2e024425b850308d626846978dc512fa34cc6db941102ee1c7447088e324721674425886b045e0d1c1a2822d053624ac7038c01184a378c2c78c4725a21bcc54482f70d324fa4424812f06f750241bd49a1a61e28ac42e8e212c46350a357d7ad0d5e24a67b68eb11c12521c72f46af925613243578e071c1a34bc6e28d331b6e4ffc0bb871d11c2238c91c886b068a29bc5e08c471bc51d36192874c8d5f50cc49586af12523a1ca438e3e925324a438e948716ee350c9ff835b11c2238c91c886b134248f2494cd571c423abc190966b11691abea198eb51cc60c8414b86af0f163da449488bf25a23c6a494cda51cc60d5c407881f06060d0412a91608d5f1abc3f748a5959a028c6eb8ef91dea1b4c73c88a51dd24c3c42e8fad282235a2452cdd71df239e477a86d31ad2504447188e510d6216428688a51d8a132436989b3125231649ef817325be2afc03b81410ee600749f88ede959b2e6cbd68cde93f7521c54a49f38c3a5d024d0c4c125a2163c15e86f28147028c41689570a1234545978ccb02ee2b341b082fb1fbe300ca4b8bef03221e7c4f98d1092470cac6fe454f8e363392163ceb51c1a398c1708f6c83b314243d340a3858e268449183611fbe2fbca4b879f18060644b4281d906e60bec3c789370a9e339cbdc80a329c605a4b30803f025608a411f866d04990bee1b082fa93e71bbc49b80910a9e27ec4f9493789925794bdc49239dee35a46eb89b31df239e4284871902ee0d6c4918f051dd23bd423784c70dc212bc1ce923f101200cc44e81412bf22f3400e8abf1dbe05f4068836f126e062c7698431088a529428597611de526865cd8bdb17122f645af8b4706b6248c1b08f0501222f5c2638abd052a5f6460b92390d12238496293ff0f1a2f52491d4131246124c5e888ce858f3c3c66f8b5d134239846db89931a863884284835b02ee3c1472f8809247e04bc01997b1058e2ddc9ff88e111ca1f2491c8f7510b2061cbec87a712460af404881411a8a38fc5e0877301d63934a6b9058858f022c265835b0e321e34163859f0d121e9c467881f1f5a0d1c9c3875b0da2096c136890f21f926865ae89f90dae142438c89a11a5e34cc6e2941102ee23843e492391eea0d1c39c822b0bb23a6c7048ae110113a6e2848dc50dae34bca0888e11eea1e9c38c8d3302ee48e41a3822b0e721f2474d4a6fa7be378c9f38a6e9d3751842648dc50bb205dc2848ae102dd268628494871342355c1ae93d911c223947ba885911661e9c34486970d423ac40488809247e022c0a081471a8a2f041638eaf1d0e1dcc22b8e9b283e4fc42c9801d00ee3122163c78d198a30cc1634b5d9ede3ad47068e631b4a14240bb829706ae5f6460b88250d2e1a843e68f6d0122132c404812f011605040c38b5d01fe457266fcbdb16ea337c5c44f0f9bae3c367198f0b9df23c1ea438e789e0b1a5c44a4f0386ba22524f2c9e501212256284889494570c846fe46eb8dd628aa775c13521253ab60f690e09c3f06c470f4a11a3f228448364eab8b6619da600c6d328423004b914ea983920882753c9f91cc135be00780e11ade257a566ccbd19622b346654ea5827e0a94a4749e78556279a74cd273086d3a5e0ea970d0c413a16a9596109d071e5c8bd4e67a7e6094a3b7c37f0702003cb0a80e1085e1dbc0c84e5bb01a445a72cc6730451380e0058e029caf3c649f38c869ca7072c181422f8e4208bc1a34e4f8a124b8a725c0bf2db11cee7db873a9c8b162ca0f4e41870625c270fc99b2cf93816b6a811c93e712dc34a89f29c070f4c9f64e01888a163c0e64dfd8a0604ec9794163886a058a02fc03d00bd2bce2b88af2884f109ca594cb38a8232ca62fc36718bd37ce25b91c29bd707fc97b4ca5804a3292354c6db0d51) (q (ReplayFast.packedGroup 6 0x31d247fc65501f2097c442828d184e5532451c1ed0a9a323c130889b113e4a943ed956f0002210a04bc98d10510136870802f23ee45ec2a68fa11f4a21e489281ed108623fc49087d70fc212d4952927911465c2c8fc89ff22a60954ace804d0006025c8de49ff813e18fa43cc051043627e22f2d2b120d9152eb8589c71966152c2a4912523e247848fd857f0432010c60996430d7a32b21c6c1a12ad237aa04bc5bf0a961f5c3ef87e1254a49e41af88a303a2567443c838d0bca0bfc17e80970132140438d968293ef0fcc8f0854b07b65c2c44d889f254a49e441a89c72c9e44948f8857f043256b41209153103a4ae483641238246426a4bfc66912f91fd6074810f20da011c40e809504b227dc3fa489784aa4492436cfff23c250dc2e1c0270a8a271444b9578818f07ac0188113018e454c49485bf022627e423484650baa01443218669081241b489291f9103a170c57945cf8062044c063915322f647dc2348465081225fc83685cf103a47c433a87f30c5e1f9c4e8886c8b9f190c10e95a513f219a4120805123f25fb42e749f98062044c042496587c223fa182c965089e0c124a3d1bd06ea05945ce4839a506251c8f0802710720e2a4f9c2550ade16644398c7493d3043ca67846893cb00ec234864317f6031c8a949e3938e5c3457949d981e2278a4d0c1110109263610091bc92ff00d402794cd043a02124bec579043a4da24b2c965089a2b424b2cadb08a62b2249ad1eb23ee19ec1f089348abf157c9e64947876e0ecc8f88935b0024782494d1f1041e46f2452c0af23ee094c1f3c3e71149230e43691f0914b4a0c8f045cfa24a16ec2e745759c6635a40e58c58809b15d402681d490db272489248678842495a405ced31dd20e1476247cf8a8a55e2040c03101011dae4ec92ea8e4f50dc8f846d98ba6437a366d12504be45ea34fceb51cc60d5c6d2468f84aa096412d8a10819b172c05580cd047d136e26d8ef68b531a54b0f45058a0a5de228ac0ab2535134e269895689b72a7476944d39a1e177c67b449b8ba61cb224cc50325ba219c45d87cf11aa061c26d96a0872705dc284935906b223843e492391eea29640c342d7a6b20d6416b43459cee39f434a8e7e865300e401996d8862b07dc85b4313a1b60ae48d043118252538a167cdd1070a373a163c2850502320a134ccc92811059e1349138826702fc69840a39ffe03ec81b406182765022020c0a300c2059c0998e0d2f5a36dc16782c702ba46f402083271c110b3e6db81570f1238241938dc502ee1c741ac935923622384471800722c248e4409834704aa5e3a099c0a300c2059cbd6815d02661e2402089e482670c448de8311059e1e2c64f813302ba422c3b589ff032a2f041b59161000e184c8dc863d0c7e4bac0708d8122810c46196951a859f3db41968e6302663ad414b981e858f05744a341679bae20b403080a302ce3be4099815d058e054477488a51dea0b3c1948c5906263b7cb848ed307263b1473c8385062242843c38ef286273be47748d691cf205dc38e835b2a92238491c859d068a0af44b242cf9df20b1c77488a51dea05740a8813321221e1c73c8ef3059e5c247698ec50623502442e8fad27fe35a2167cef31df23b7c308863d21190b1e0ae846f0a1a0b1c194832d063e316477a8e33098e4b0caa086b50dc2530418b85a9059e0c52163c50d08de057478682c7098e4b0caa086b50dc253043888317062a2fac167c3112e12230a163cef91dea0b1c7698e791d8a1c740bb85070da613140998d6906b65044b92939311c2163c76f87c91de603840c3845f2d9d0b1e2868601017e5c2476f8e791d8a1b4c2628727058e0f042778d6903160d6c26942c797ee32742028ef308620e0c189858f2d61059e4c680a2826f04dc30986111ac904de770861d1ad5018605182c700c204dc1b08e0b1c1a1c646588dc502ee059c1678abd052a34bc1ad8c17068a1a2491c88e127fe381c16fc78d19890b3e6e2817706c2382c70687190a1225fc16795332f520dcc35f80cf1a5e37d43c7807b06b6392c1b78dec826f382c6588e0d1b6e0dac38c850912fe05741aa800727b2371447088e302ee48e47ba88132fb20d1c39c8749052a08ac2ec8c25049e04dc3ab80b5025e1b34a4794a8859f05743ab406181460b1c16780611ede3a9c3708361062a0a540998eb302ee1c7416f8da306b60d1491c88e127fe3d9c3c6909f0a4a331216fcea702cf0d846014061859e028c03082c6826f05dc28487c924723dd40c38347126a1ce2030c0612f5a04cc0ae836b2bde0d5400381372116458464f876b13fe184c8dc92eb0c7e442412a9140826f1c6418f8e2116ee4ffc47092391eea48f415e81d880c304cc0ae819515f63ad438d8137012211bc2638da50a2a3da40308e6301270d843708bef292e313418a40618e3605dc5038a050a1204cc0ab831f052e0d5c67092d325b21a3c34f8823104a207c24d849309321b6440587c5024a1f3443688cf1e360b7c0b3818701261ce40128061282d14563c6851506c21b84bd489e88a2b3ad4731831f052e4244045919a859f028c16381950a2a255c57c8f6b1ede229404889290f1e3d9c75989f91cc20d84bd4863d1b460b3c660492994063acc4fc871d1cc25ea46c88da31e8e0d6c78c8c791a1a3cd228ac1950a2a) (ReplayFast.packedGroup 6 0xf1e8fb917b060219548f5864923f201340e885ab03d6124410e8fff14120e2c836810f28290e2e8bd91f722a616fc1c54301a2f601340e885ab224a07ac7798301206e20b4129821d1ffe012407d8021052620043d88ca2860316ac8bd912523ee264444d906d107245ec8a982551ad5074689291f7009a07ac8bd81d1206e20b4129824f043a3ffc07d830123f215e44cb8801078e0a4c14491eb0c86097c433906c932f45ec89281d1206e01340f5882d04a608747ff802101f6012452c91bc83a345ec8fb804d03a2190c324865523f247ac2bc8491043a4982248cd9b23c215e48bd912521c200bc416824b10ce123c83641d1a2f644948fb899120da226c10e8fff237a01242488efb107245ec0f5915304aa20b414581b1100237643f3832103a1124610e8fff23ee45ec4c8906d03d6124441cc2412b711246024917b23ee454c12a8301051647e440087ff0cd21f9c43b91eb03aa041c2488838913747dc892917b132241b40f590e1105a092c4cb8fff1e4e0f6c95891f91136228c6cd91ea932f153401283010d4e47e408391eb06bf19a41af499183d6097c4c890e1043a3ffc5fd80f122a60a4440087e7138e28248fc499184be153414588010ffe1f6c3f388772ac2067cbc98fff23c255341ed952292cf09d42dd8c6492cb400c4e34935afe24aaa449c09f048249ba41ac4f3015218fa419c197144520160248c648bcb45bc1d989648ab3089c026449187b65532079c0f322e10f16391948c875f2b040cc8ef286bf15e443341c18332265a0d0c0252b4614c2026d125034201348f8917b03f247dc3298e4a809b44940d0917b23ee28040e08fff009a392c32a864923d625fc8fc404d83823ffc8fb917b03422804414825306be47ac0898d9b132247841ed804c86bf1954641865518c6175422388ff20d907060d0917b140247dc0e0830106bd0e2e078956686bf34348fc41c1a3ee45ec500882921c2092c29887d70fbe1f64952835f0ffe271c8fc8579038215648f0838b23d6219c83680f104be0a22180c64917a106868bd91f70c860ebc377830123e219ec33a856f0a8207e453d859720da224c43992a524f220140d08491196e173c8a983c5206d06868bd81f90ade3ffc4b3957b03420bcc3479153141240dc07d8292860345ec8fb8a0110520c047ff8d830cd247ac4199037049e0f9447f85e4906747ac8bd91f70baa41b447f83db12690c06500864317a247e433491eb020e0a4c40087ff0fb61f9c41a88770a620e2c87091e1250649fc95183db0d7a4934aa682e3060255ea1d7c64322f631e48f8867b0cea15bc0fc83af0922173c81b8829049e32dc4ef906c8b9f28142e74491a2f607e4414824b196e41b41f9c25f252627221d7d17b18f247c40fc91f70a8215bc33d86431ffe259c1d780e908c24a0c8f094371c990ebe3218c7923e219ec2b7917b03f2259c7ff8049086247dc2a08fa11f4a0fcc81b80fb004229245228d77052613f425e83af100214643f387b110f64ddc248806887e719ec321803b22f647c40fc91f70a8215bc1f9906d19ba27a412083db13fd0fce0fc89e504be0f6c1f9883323c1259e7ff91f70a8245ec8708025194a20a435387e104a603c4439906d0b32259ca1b4c79a2f647dc74b8e9b1ffe360c2bc8669182647ac8f083e111fe41b463c88290baa094a6c1d17b1052190c33c91f91b0641b44d085d5006a094a74dc64317a247e433491eb020e0a4c40087db0a6231e48704e97940245ea64fcc9f302d393e01a96429c9b009c6bb4e4b86ea316a6fec1f903ea46d26fac19915811c06380808893eb27d40fc81f71ff137ae0cc8ac49b3b569c3d74d8183f646da6bac4c724fd1d4e27187529acb138c9e24d598af2495a66bc4e519ad34c66b4819914d5347e233972b08d134362ad81c09a070bd48914ce7a236452413691e68b5f16bcc0d91088b5f339c0f885af2195339e7de81ef1fd1338602a8cae99bf46d40f790d8999333248ed83b71fe933261d883b31ff10aee10590c5057641da105c2b905a2421a104c20921b23ef410990ca8413082c10382091ff1082e8da820b1fd133160f181e10a5600240e14cc18db24e5a637c46f18dd32ce17a90f081e703cc828496fac8636744984005991e0012203c96f080d327e64f904f04aa412264fc2591ab1323e08380fb206131e62bc855b0b6529865308ff701f23eba4e2c3b5138931d62e885830c8131962b88e96989b00ec0218404984f448c88c847920f900167d581030009307e07880fb20210226042808909962272601c7e715e52fbe0fc8fc897d708440fb911c846b49e411a4bd1938e09849494bc197823fe410691b4978308441078fe896bb35d412d825920d129be1039160913f04248f2489b94de226c44f92a50fb6067c421911900022bce130956e95c349ac5374adb8fb21ffc07a828c95a315ac2b8911c959303d45234abd8812187a54ec54d2abe14c2537c54d2e15170e1da85c294c3041c078906294b31ec4ab84a2b820a1a9a508c21b2e75281e0769498940b47dc8f883db140a15048bd865307b6281c89281f90ade24848a98a0984825032503c2170b061c32502d1f723e245ec8fc8a05224a09840fc865324fa32ca502c113006a280e02882170109268602789a0940307d48de49ffa2a624862df82552852)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48e7ff917b224a07dc1ba811920da097c6034119a2f63ffc0828119047247ac8bd91f10cae0dd44528ffe823304640f5804d047a08648de925d21c245ec1ba8fff22a65f9c09187dd0fb2206c3ff828904b61a3c12b91f905e6475cb1091a705720cc2091c025009a067c0d384a323c20b448fd83fb024508f611c91eb023207ac8bd83751ffe44944a391f9105a08f49589152847b012402682550512075440087fd0a3614843ed927928a2552c8708247206d08e608c81eb22f60dd402682392ab647e411e91f10c9a2b0408790372aba091692e9152847b0464026925d0472086408c804d06ea5f9c08789a6847304640f5917b1ffe01348928049047247c4111856f048a0294121823c848b454c12a81d484733ffc8928049009a04640f5917b047247e42b8826103a908e62e285792ab104668bd83751ffe04648f8823923d6195c4524239823247c48bd8fff20da03c402381eb009a08e48fc864d04ce21b414883f110021ff43ed87b912fe454c04a80d6847308e408c8fff20da013412285b11116101a122c583009a17148bd80f1008e07ac8a9825912ca102431d4239823247c48bd8fff20da03c402381eb224a097c2b781d4823341b40f5917b06ea3ffc08c91f904ce08e410c824523d6193c6b54245809a14742e5855508320fe4122860688334384012917b01e2011c81b808f24ce200c3ff8409067e562c0594239a2f641b48fc82671ffe03c402391250ae2075208cd17b1ffe41b4078804703d60dd40268239224a086420c91eb0a3a23a408c9751157d1476870917b01e2454c12c9567051214744494419a37a43842bc804d0b8a15548bd8fa3125216c49ba88e9080e102420c90371006098c8eb82330aba469c1fa82b92a8616b43a3883505da25ca494d0e122f6454cbf382591b360a248f09809100108e602685c522f63ffc83680f1008e07ac12f8929130208e2494c92922f52606026824504860754144903721c2146caab880092ff0134a908ca521c1200e047880324cd25968bd9153012a03643dc92aa83ab4abc0ea4947820e098432789649253097c49a9152921314dc0f4454b9992152a351c5c50d45222e12182288c4b1ff44388624851f0a3c22384351d8120d695d87e309211fd66b18d611ad11db608697b68cfb2e6c1938e328abb1db441a454ba3c63fdc1da91d889234d6c34385ea8703095412e914681df152c24880ee86ff0dfc1c08c568a97152c80840efa0a203bc8b8454ba05603e48184491820603b483140fd892203f48b88c8f1fed03f607e81031fb512468158c8f1f550f9e18f8068857b43c44fa8beb1f9100160028fdb205603f48b8428f9d8a10cc76f4265852e29a2063c55d2f99025e0ca8bda809b01348fb8097018e45ec14781eb0432085c8f88fff0ca60994504903701f60a4c3ff833f256241b4959802122f603ec248426586ea031c026828f043247c48fc856b23ee16ec04b86750a8245ec32991bd042e3ffc0f589b9136e26d41f3906d014a35ac13291d70466469cadc81b5036209046ec9037057a03ec8fd8ac10526200444589470cfa5ffc44886ca87cf47e48bd82671ad50ebe29990de851f031c04b804d06ea276c8bd91f723f219241478c5b0fea24a2147d1f722f647e432486752e7641b44168267048240dc076828f10021ffc3f38877075e3ffc2a583db07cd031e1ba8097105a094c04f863f21c247dc8bd882d04a6031c0f5854d23f219244848ef31ad6099c83681990d4e2b04012810d1ffd24268fb917b23f2192406381eb21c21534026867504363ffc1c5c0251455031e04b804d06ea43844ed882d04a647dc8bd854d23f219240638c5b0cea19e4b9d8d9b10f241b48f08fff01e2282a063c98d22f5025e8fb804d018e190c04b917b0ca647c41b1c2190fe9025e063864323ee0134870917b049619543298649105a47ac8f891f9012e07ac10d836d1ffe0e2c836808d06c659fa063c375018d224e40087db28a11fd62ad81d0818f454c02680c703d6224c10c821723e23ffc416838b049e41b43fa89810cf647ac452c3b71d8d1fd68bd91f90cea096c6b540c7a2a647dc026889322f620b412787f52aca41b412c881d24f21ff4145828f01e203e47ff91eb12fe281406347f5912620b41279153237a45ec02687f518b6083c10691f12b223ffa3fad1f9007645ec8fb804d0cea19e443c8fff041a27dc5fd87f529a641b244dc1991585224e125882c90730904ad745cfab3216ceacd85588b63160c3cd455996ba267a109cbc122e645841098fda81e729840798fda875f08642bf855b0b66567c4a486c710120ba4648430186b63be20e8c57f0b6101361ba912523ee01340f581d123e215bc2a0917b0ca60c0481b8a07105a41b4129824f03620ebc1e38dd9237a03fc1498ac1100201fc1cd8b9d065a165a1d7ca0720da3ffc5e892b123f10c060e891f123ee45ec3299125009a07ac18083af0b9e19ec8f58ef30ab20904449890901d255448364559a3ee45ec32985410ade454c2df8921088e27ca1d7c30103a247c48fb917b0ca6449402681eb105a092c1f9906d021a0ebc1e3c67b196e19d2180c55903a344948fb804d03d607442d585a322f60c04324865523f247ac1e39037105a094c127821d10ce3ffc8368c1f0042097c14487ff067e1246bca83db1149) (ReplayFast.packedGroup 6 0xbc2014c8fd005114f6575853c8bb72ac49ac8a9e826f190c09b43f383f20fca1bfc4b526510b2e2ed8f7882f30dfca5b412582f2049215cc3270571070607481c084170b2c10545c38f0233022afc2110b850206086808087f70fec2af414d8e4a1aa200ac01502990b5615a82d49297525c64b48db869e236a2edc9530bb5250e23a894a83ff07fc6bb48458f0e352a40cc6df265d1f1e1a78c16879b0d744b041cd88ae07320f8c1f11345053e0dd82f100720922014c19706ea0f34014814f09e91abe1928e52829f2e2c5f0878917ba2cc4bd68b77169213f40aa935911c621ac0a78b1727ce2eaa0a7d7ad2e3e06c45dc814f0a5f10d45e143cd86ea065c014895b0d5e5eb41e689e90f122f9425e895b09fa1f1c28c887b10fe21ac5c8931b101e2df43c48be506ae1d3458e971f03622efc0a78bc90c2a326c5d8414f94021e24070829f2c0a053c36195150a5e14d42d6897a8f8f11042268bc92e122efa1e6c78909fa51741e687c7291612f430988192b1a516240cc45914411f1e3c4945d09fa1c741ad9529033228921e6c78909fa0f343c4945d0e3a0d6c9ff952911ce402c3e384bd02aa536c220881918022114b8f8ba4908b2c3cb848b1090332dbcb848b708f8f0d6c3c4945d0e3a54a45d646af966e00a4bd686ae8f4f0d7460046af8f1251744ad84fd079a1c741ad8844879b51743098b8d16d212f41ae945908a62e02152c6890bb24be2014c0290f8e065c01484fd0d5d00a61e68197054a00a427e97ad12b60dac1418355132e1e9c5c88b1d0e360d3c0d88819177e178425d8bb0903302fc1298bb10bb25d0c96647a789fa069c47088e70f9248e47ba900b259a2e042a8c71902ee0d3c2a897d8805300a43d387c6902f04bc09a82f10d7a02423d3c02909fa065c357cbe116621c64bd6836b16ee0d549ec8b8b11c205dc1a782d70f9248e47ba85518f4e5de41a382950d12176411597c4805300a41e6d7ad09fa0dac1aa819716f62f9c5c786d70e3a54a45d74029832e00a4152d7ad05490cd697d86ae854b29244a1871b09fa06644f48a1f06ba1b5ca948a24842711642298aa680530dd43c797ad032e00a20d3c6130b6100a64cb895b0dde13f4289836b06aa0a94014834f17221c6436b9529170100a64ad82b522c20cd45c8821303d606c419b90bb10321f6401481a9034e15440168a1484272c740e590f12b2656ac1094335a2c222d430988e122ee3dd4611863d0f4e0384344829f2a2a41d40d8915d2b3632ca152c2b516d22df40bb871b069e4ffc3098f8322c223848bb833524723dd4425863d102e315c11782a5081208b41e6499796462cdc4cb8b2498f3065c3d0492d879e1174a4d92ed02fa24b262bc35b0b51307e2da956297d710c4b8d80e1079e045c03c93ec97a7114c7384bc18e3a2f025e8c9b91b712f0622992cd2a5221fc368849d257e4ee25d3c9a91b712d762c78d3c96530f3c22e8851293602da58fc35b0e3a1d7cbfa860d1afa3d1a589d4d715cd025e04b8afa952717e405f846119ad29eebf48b1294d3117c67942df8d120b7a530d3631d3929660cc8a93156229a434a8f02906f20dc6da4a498332065c51042f985f239a2515c9991b710cc627d89170662128c0bb88e124723dd42d4977904561764509824d837602ec1264133aa7a111c5cb8b9501c204ca502c1970a79280603d8d00824760140918695163e27fe1ad889483df3f447e081ef1fe127de6b78db893eb030c9d9816a93e70d641ad94fc93bf003c073805513bd27a60cb819914612796a9e8bb085330d641ad8b3a824b0a6409249dfaf4e0c624dbc19717cd26d67db8d6f1465267ebde92cc82471c64b198122932f1c6c27d86d706b254a40cb8b2892ff06c44bf4991a6c602424bfc07f12fd0cbe19793048d771aeca02498d8966561a4c0d10b2162081c7e5497f817e5a2c08a4965adc206e202cc46f098e01624a3cd7b21e524a62298b929223110430a89108fdb2e4c22084fb09764b341cf85e110fe2e5495f87ec918b1af426388aa8fdb131c4628a42842b0c949f3859500ca231c3f682148c0b05dc38d85090c0923ee0bf9296914b099c9bc4893aa7a2e4a445c6d50e3613ec25e80b90d2a5a8441088d920164c747dc956b2c1121b60cc8aa490670704419483fa81e3f5241ac46b0a02212a227c455089e3afa401cb81088e2e0a038c59500e11ee6097814911a202423a3cdd927a2376a207c83b107a4c6c2ce840e8b971a54280942525ce529a207c5cb081d1636369858c8c4f3b6c76b939d1ce5181e7778ecb1dca2f4c76c45cb899e11fa2d8c75b0eba1c6438e86d71c4d16a638e83468abb13049784521919e1cd228ec51711f5146eb5592308a0b057493183231c6d128e5bf935916d512862c9883f02bd10662d48238880f1c74250436f8a5a52b209bc1370c4d0cc65bf835916d50ae636a9330854b177c2824291888a37ba144c17706b60dba122c2a5174d08f69318caa84731404b5041d1ab6635b2091c5010d2a12dc97a4119876e5684652404d823245ec1ba8fff02460134892956523f207448f882110c9a316a0e8c12302320134b9d9124809b048c08c917b06ea3ffc02681f7180e09541224123823245ec1ba8fff20da048c0e891f10422316c32691f913b6454c12c8c0683a30464026855503a2)) (q (ReplayFast.packedGroup 6 0x1b544c1858f024515b66e396291c1d09361268b76826704cc59d43e98d2e0d444ff43c3832e00a4bd6836b000e0f0c1f4824c892f2d4c1a78b6487d300a4bd6836b06aa001c1e184fd08222f9c5c88b670e364b4c1f48824882300a4bd6836b000e0f0c27e88b511ce0fa680592cd02450f0e27e8b6916ee2df49ff88e720164b345b6438997ce0d445b3424d96c22f84a438b8a82672ce45a794871679048e5ab8bb116da521c5c040df9cfa0d3c77e40d39dde0d3c73b402980523a740cb80291066093401489170266048c0698b9d0bce3df43be8577172a5724344827f1725034e099824d0e4600a406f8b9f097a034c5b5812309fa5e0443e887f109e21acb918b0d2e3e2e54226838917321b0c2868bf125de11bc09181b10052245c27e80cd04924d2c05d80b52ca60f041e186bf02962e5c3b480dd2c750e260148123049a034c5b580df173e12f427e978110fe21acb918b0d2e3e2e5443e887b089a048c0d8884f103e00a427e8b3f06ae0e241258253045602bc20884d707d20e145c9447b82620492208c59d02ee0d1c3d08b928713167442780290bb22e4ca04817f07d50936014883301be00a45d0834f0e36034c5b5813302ee048c27e824d173e12f46bf8b97167e26945ca964b086a5f2443d882f092e3e0c98d88a4849b00a45d0834f0e362e7c25e812309fa2e74bc085e110fa21fc5ca8f7510d602fc39c97230bb259a458640d380523a740cb8029106600a427e824d02665e845ce978110f64c6c48b83670dd21c8c9a3877919a2048c3f686890d821d0c3a293f7172e034c3618b9881a700a406f8b9f097a13f4bc0887f10d621f42ce887b26362cfc48a89130ef218340bb812308d611fc23d813902620e0c3468b950712486c20897c927a6034c06a86f30e3e1c842b6468d817e1a3420247ed86ce1ba439187790c1a30845ca8191019e0384a408b9682671fb406f8197024600a427e8b9f17462cfc0aa86d32822239c419900b02662e4a228ca6b02aa2b1a126c19701be00a45d088db08a224a401480df173e12f45bf8917172a0664511824d2c9635fc5cb424d82460d3c38d84fd10fa3dd439c85d906ce3edcbce86bf0c7e0932494c1230052269441948db80522cfc06f8ba116fe05dc1a7871b173e048c27e85130f222e8c7d081550da6504441988e111ce3dd4425900b0e720f74bc08b95134a2e7206fc19701bd128e9418e6681bf236c06f81232faa00a427e8b9d2f025f545ce86b710f622047d688b309462e8c391877b27ca3084af8860d172a1764226930b0cb1236e06f80291d3a048cbea87f70fdb065c01484fd173a2e8c5008b3e81bf065c06f43318c2a39d206fc0291742037c3f6802916fe2dac59f8357069e048c27e8513106626945ca83310f0235fc7d0917b172e1a3c1e188da866300a4419834f02460cc45d147ed80522e7406f8b6b16fe2e841a78b3f06ae265c419802901be2e845bf834f0fda2e542f084bb17251fb60148b7f16d62cfc1ab871b02ee0d3c27e87ed04560d1c428c9b710491fb609180bf0dba1c6c1a7802909fa24a45cc86bd0a162e4c966887d1eea1ce42ec88510fda2e5a494c0291252048c05f871b069e13f47dc887d1eea591439c49978f260da48eb40df80522e8450c802916fe1c6c1a7802916fe245c4cb8ba3167e0d6c09188331f6e26945ca97d7172e35f422f80e11b2618fc08e8c9f1b16062c386817b01bd2866370802916fe245c09188331f6e2cfc50c836718be5e74a4b8b270d7e06dc31f96e6943300a45ce84fd174628069ff88e7136f402cbc0499786ce4dca493cd6f11e91e860c094088b670a54357453d89ca4af21b6c5b3193d048e4168029805224ac0149001024626dc0cb802902460db429e836b2bde001c0d884fd171e1e845f1892502aa2ef42238bae887329e4580962915650a9e153843886db00a4495899700520db409181bd032e2f9c49383650f0a14a20dec52d037a17ce2f995d0932f00a44958997024631e24cbc197132e00a44958123171e2c6c49597ad16f61c741aa95ef17c612f41928cbb0b2a2eba4cbc36d2f5a00a44958123032e60343aa8d6f171e2dec5a68b1b05321afc0e591170176060c812453d82463414014436d832e0db41b0853c86db00a4091836d0f16255a401c1b705e1176e2ed8b0287272de41ab8b4a824700a480081970052280427e97ad02462e4459e8b690e321b5c1ae95ef171a12f4524885b164a06c449288028247066427e836b06aa265c0918a31145a2a9c50c4123805228041ba899709fa5eb41b5800706aa048c0d88925072612f45538bbf144254543448fd511b234a45d84a218a6a14e44bd866d2ba10e4e38d834f17ca2de416b82eb87260a5409782ea824735bcc028b37069e05dc27e8155273a048c44a8fd308622384048868905ae1f2414a82ef025e050c0c380af023e33d408d4a01805240040cb81992f5a13f44cb8a01146228845168a1f06b22a9c29e4a0186d60d54bd68a01097a2bac5c88b0b16d21c641928cbb0b2a2e02575d7ad06d60d540038a0109fa0d3c5758aa7163a2df419281cb161f44242e7c2a30b9d2a9e38d939b142b268c4704a0189fa2f945c68b7926b2238457589a38f9248e47ba8550932f57bc01449618a7e254e94a92ad0ba2171412547258c1a4d7a354c689025e) (q (ReplayFast.packedGroup 6 0x126c05584f28a4f00ccbbf851b9a123cb2238d3ed080202ac1cc927f2e7238d44ea4439aefa599492e85c907221b7c55543918a7e155416f4389afb613f40149363012227dc2598809247e00cc09784cb0712257c0c8818b14f60d54272817509d613bc0be8053113a1b4436f86db072210a4217843108d2183431c84230a3251642e2839910fa2c1455a84050f920d3cb7b439180525eb4404812f26c602444fb86a5247e00cc233839127da27d42ff83fd19aa49fca8a4391896613f4182851910f621f47d6859d08fa2b749c38ae915fe2ad43028ade871300a4bd6880926c6024425984fd13ee5fa491f80330996033c027843906d60d541c484df0a2252e4238801d29ae029404d83910726146c29985352f9e3a2228dc02909960eac25786d10db617fc531849789fa1c7442d977714ad11c6483890111e223cc48e857311ed0e260c4804f019e12cc238801d29ae0294053809b08ce0e2470183050a3221f42ce8a99036218241c84439805248fc02789f72b2a20221f4c01d29ae029404d863d2fda060c821902904da409a1c9cab5155e4e945544391849e295c53193a514b90e2683a84730d090b7e08686371b4d0a262a794131569048e21c8b048053048c41981970051093691d82b0812711bc64c40298246292416f802901260d9414494e9049a048c0cc8a2f145a13e450f42df8246292401480930b9a1d9c3c28123049a53a41b2828909fa066427a8a2f145a4b8c46c900b259a2892049c12314920934091839303320b7c09183910a1a28c40498a2d144a3f7c27886d3024613f41c484f528ee28121c4c71d071254a21c9c1990a4d0e460498199049a0d2c0918a2f146228b434b889507130d6c50d409385be131c1268123005206644f494870126287a16fc09102462924259824d0246153c0cc89e9145e521c50f8c6b145a1b4c987885d1f5a504450d424d824600a43ab41338c5e18ac6c64123832e0b7c126813316d60e245cf86d50052146c09184fd16fe13e45d08393268a0e445ce439385be09340998b6b07122e7cb968b9916fe13e45d0850d052e11bc014851b024617341c98b9d0efa466c1558333002e05ec5f9439385be04cc5b58389173e1b54014851b09fa0e465ae8b928713065c0918133049a0b7c014891716d62cfc1c48c0507222e845ce8b7f09fa1c6c1ab885125a50e4626386b88713093416f812300522e642598151173229b45bf834b0a9e2e843bd909a8267065c1c4812306ce0b7c5bf8133072233e45cb439185be13f409197a1173a5e0443d931b005217349e083670882064430680cf082a0e7c5c9413385be2e7c09180290b9a4f049a3824d09fa1e5c5d0863125c62e5c09988d88713065c16f8b7f02461ba416f824d0fee2e8438d8875173231bc01485cd27820d9c69d424d85be00a412642df824640040cb838905be00a40918365051253a427e839107262f745ef84f917150e4e014812306ca53a414482df09fa0e4c5c694e118e22e021c9c2df0052048c1b2828929d213f41f492cd10f621fc40f886b07262f8c190971487270b7c14b802902460d9414484f907265f621f4cbad09f22eba1c8cb7716f62de45b48b6d2dba4b8a1c4c2df0052048c1b2828929d2173427e93470dd24f3c9b6979d2a665ea4275838907220fa4067860d09fa109425784b10a3221ec43e931b1eea51fcb648b8506ee2f1a1f4cb8317762ef425e95eb25c50e461c8844d0a5d0e465dc844117650e26bd4800f1b2254cc06e84ef09d6525c05b8425095e13341c884052f5e17146a894e485bf00a409182df20022d8216fc02905be2d4409194e916ca0d941448b63097a2434a6e8009292e173427e849716a617845ac80b70712024423783910a1624b45ad84410a3221ec440931b11662d5c59c858f073e5cca1c4c6d50d2a1edc5ab42df8052048c1b2828916c612f427e979d2a665ea430680cf16b6110428c887b280e2d5a144c78314e109360cb8b5482c70d2c73f4123832e048a099d00b1125048e0918ba3049a2dfc38e8299172e2cfc30e8163172a26944164123832e0a24014824d05320fa449584fd0266048c5f38b9116fa0e2438d817706ae13e438b92e117ca0b7c58e4411897a310214cc0e11f6e2f3a091c133125613f42bb812316d21b5c2084123826615dc30e84fd053216c4473900b2a7a048a2bbcb71290e2e121f4c289049a24ac27e97a91b860fa45f38b9117ca2f2497187f113c90fa66e197a912560fa42bb868d171e53845c68351106e5d3a346cdc3125613f438e835b2a9223844738f75201654f45d692e3175d15de49597a91b860fa427e8b4d16962cf497188d9201654f45a043e996862f1c5c283e917890a260148b6709fa093459c8289164215dc5ad80e114d202d45e7457796ce2d4436b84fd082339a4091428992562d9438c95332f523f7c5a980cf16b60a245ac8a93164109360cb824c8787143c45684ab25d909c66e093ff1a4909361268b9d17462cfc27e8a0116fd09360cb97ad00520934bd683c3005213f42088b7d04e21e245f296670daa2d74091427180520f0cbd684110aee2e445b3834b16fa0a5c099827118461fba138c0e106960a5c1ab802909fa47e409192cd10f6207c1a0827104b6414a2bbcb9116ce0d2c5be813309fa18f45e48615088247e43c48be52cce) (ReplayFast.packedGroup 6 0x8de0148d6f1f6e02740ad80572f5a13f40b493df00fe4fa425884c9025e02440d280070386508c93f803f002a34740bd852b0a6614d40c581c7047e1b2c06780e116e618f478084630a32047c43d887d015e512c98d8fad0f92167411b8a0d02ee09040c383630696484ca358e148483339c1a58de91bf624646f84237a74a4ffc45a8e1c838700240098014834b064435f803f2d1505a60b48057005216d40ad8fb7013a5eb427e81a500e601e4ac981c30936043416f925d04a5070e9518e4f16565b445b9829f291e3c9c8d241a586d6001c2da817302d60fa4264812f017e0244a718013053e078407086fb1e020b4c3428ca7127905a602b85b5013a5eb40b495931a1227520b4c057005216d411b809d2f5a05cc0b584c92e0e05a40a9801303c227520b4c009007207844eb409d82b6015cbd6802909fa4d8c04884b302d202741fe81c3155e2bfc5bb81770e3a0d649ac86d710b6238491c859d048206c41828a990c020a540d2824a8483015c0b484fd00525eb40ad9363012202741fe81c315fe2abc5bb935911c6204c470859d09660d6457e8a472b2629d40e583250d5e442414a833b03062a6487382412041070e02e84b326c6125cb6b81b106d60d5400381c310f621fc7d692bf0bb611c4a248ad708a6163c46f87b7266a2b7c3448ae90a1e18049f88c2a83871464966843108820c14565850f0c024fc41e781c31855125eac9836b06aa001c24b8a4d15462c0c14181cb064a43ba24bc4b3084d11c62ed94492841109e2da82a908a62a5c51f8c0115a50ff60b48a5d00ae05a41c9d7ad06d60d5453184fd14a2297c52a871d289254a20eec085001a00d4b0240a18306410a04ec09d02d2015c0ad97ad054606c452e81692f5a015c0ad82a30362298c0148393044e05a40b5813f028a5eb402b815b054606c411b82e305d20dac0038173094a5c4430983fd12be062c27284f102fa4be40508687003a1a8c0ee8d1f0ab217a41828183207d0ff6bd6805512120ff21c9c0292f5a015c0ad9363012205a40b5813f028a0a8c0d8836b06aa05cc25384b32d1a08641c880cf29ae0e4c2138aff16ee1b5c24b442782d2298c1fec029028a04fc0b493630122033ca6b93a514ad0a8ea11968b045217ec10f81dd03165a8c97c409d813a00a40b582e926c649fc02b85b5012205a4259815b2f5a13f41b58355000e0a8c1548431060a143c610860129410aa628c887b1f5a176ca2483fd28420aa452643fd955e4e7457f42a9aac60fb455142a3998a1bec41441e39f5a176a0e1ccad07f9027601480570b6a05ac0a2816902b65eb427e836b06aa070c04e84831476291c51c8a4d08e228fa04ed5990546062c124824b0c0202720e1c02906d6015c2da816b028a04fc0b49363012212ccbd689d506aa566c0f095991a3e298c2138a5114be512424b416986ea00a43d58d6f1f6e4d8c04884b302b6015cbd684fd03c601cc03f81e10b6a182493f92d51466395435f84a7095205a414f948f06aa001c06780e1021a0a5465a82a90c7a16240e185eb264e093c780822b12821464852887b0ff2203c341864518e6323463184d119151916322865304f51a1661c8c2f02aa30f2341c68316ee072c181820f128d1a0e141862f8c8a46220e1c5b5038615842008f0119da2502304c07f0b6a01cc0f08d6f26c63f5c4f09605053e043416f82532b71078e3d58d6f1f6e4d8c04884b302d604bc09f81e307120074b5780dd03ba5b2c08e84310a3221f42ce94550d124be4b5183f9019756fc06541e382d604fc3d58d6f1f6e078c1748389003a35ecb57895d25f1078e0b5813f0f5635bc1c484b32b32078c08e853508620acc28c924f153117fe2aa83a48b931724547834f14fd17261a8852e8aef34cc54845738a5a57422aad59913ba59d2239c565254600fca73443982f6523c0c582ad01c214d4341894285a730b460c8c2905a605521f4d1a502290eae0c081832035056e02b815a8723062c02d925087134b542538fb702d61cdc9604289998a078c29a8c7b2a29030e23986db0111015ebed8029101248fc0198389056a5ec4bd6808b09960e44293852f06a20a2404881410d4a015c0c5817d003a01dc028889d056a327c1ba823f0dfe14b40e282be80af00a4bd683890722149c26586a5101214bc144809102820d4491f8033056a5ec4045804f2f760074a6b80c32972029404d863d08ce10e41f48249049e08741d585330a6a1b7cb3185890e5a142c02b43ab88ce0eac63786db0dfe17fc1828be88873535c31e94b907d210e4295857d038e088221cc3ab18de1c0c4bd9649246a2972061c4cb101248fc01982b52f62013cb4781410a4e022c21c80c2851312cc144452f8d322c12293c90711e2521c479443992ea0072061c2b5046e030c68482bf1b4e1c0431b439180520ad491f849b0052132cbd6839087135f6c1c480292f5a13f421c8a7d1522541453f871d0dae0d64a948a82887348fc21c849b831605ec4da44718e3a15ca21cc4cb07232d14404923f00665ec4a5c8d6f1f6e224491f810d022203846b797ff101200cc26581532f7611c421c8511072210041cc927f2e7214b431b90df1b4d0e46265977d2cca49741c886df0f4a1c421c8c3910a5a57b416f4471899614d436d89428873043408880332f6210e42388f010a4e)))) (q (q (ReplayFast.packedGroup 6 0x59dc272848508e6349c609863682b75eb4093c091033217240938ab314b22ad2093c199024e071c11b8a91151a30545474127833227cc2bb82371545032e0e184cb10121e3461985fe814f00a47db8d6f112200a4bd6809d024601e402b95ef02fe564c14c8d6f09fa024436486bf000e032c05382132e5a30646e58dcd064a37ca053c0a7027636ba065c4b309fa032c0f1972d024e056c6f3953d1bf1049e36a834f0d2a049c68185ca83c713f449e81cb03c6056c16f41e3896613f42a7834f024e38546fb8de505f24422065c0cb03c609046de9463124509062a78c151b7d078e6dd854f1cd505fe6b783550d7d048e04e819900ae5eb401484fd0a264d8c1b5837501220d54003878d0f1611ac259817f00fe078c0bb81c7051251241208123160a2b54470871d02aa39a42ce884b0862255c57383c1036217c44bd8a211532497ca8a4241896611ac27e85130e360d3c34a8c15047222343e3882115ae233c46c82f710d2402c1d6851882ff015c01483750f1a4d8c3c5836b06aa02440cc97ad09fa05fc0f181c70512512425984fd0482048c5258c9515a90a265818b010bb623844d18a5e83c706640f18ab3156a060452c42418e360d3c34a8c15104229342ca8ad683c32c0c569936f15c9071e5508a9f182a2a8a0bfc02906d65eb404e959300ae0dd43c693630f16001c1aa809109fa35bc3d597bf136a04fca47829f019e04340e381e1042605fc75e8e8d09a23a820bfc69502fe217c9b28ea31d1d05fe0c0817f112a40b41928c5084273a2c75d936f1d3d078670e8e251c36134471441c7852a13f40e3812702b60b7c0f081cb064a41ec0c0910883c331dc63384d11925049e25984fd2fb20b5c3e388250d2a402c7a681271e41071e14a80cb202649fc65a81c71cd639bc72184d11ca1071ebec834f0f8e48e4b058c270d2a238413085b11cd9032e49e8c3b182a30f204ec199013a032c02b892b005205ac0b984c92f5a351ca11803f02a6525c1aa8091025e48fc0e38fdd03c6515442e88bb1f5a23547ea8122838f00a40b5817309925eb46a39423007e054c0bd818b019e525c1aa8ccf0036345c048812f0962129491f80572f7e07840e381e92e262ed410982d30721084e1828f1f252e3ce20e3c52b0a6614d40e3872d176a14441ec41e1814e07840bb82132db236f473580af0551032e04e802902e61324048816b025e48fc0cc80572f5a04fc1b5837506aa1e2c06581e3048206f40d8817594421b14a8a40cbadae3edc6b7801d01ba0474b65867308c2032a04ec19902ea02741ba41e1814e084c7358dbd1c8658d4724409d800e0d540148173099205ac04e8d472f5a0784048812f096248fc02b878b05120dcc19483911d725cb46e543918722217cb968dcc8723372428f8ce486e71b240e18fdd0b92072c8914329805213f46b797bf05a6056c28c8431023a033c16f8305ae5a37e470b84d11bcd0b7e78f953d1e950b4e27e854f11a2379470a936f1bed0a2614480a7015e05dc1098e6b1b7a0aa61a58d3e8427153c4688dba82eb00a40b984c902d6066404e8d472f5a0784048812f096248fc02b818d292e0dcc0ba94e302a61e2c10982a905a6070c0f1857715622ad4b7d8ab285a71e2c2898329023e10c43398fb90df621f449e8c4f188659641ef42a986e61e2c144803f06ae0aa40e181cb13010aa63c584fd0652047c21886731f721bec0ad82d32cb23392144c4fd0512047c0e18a7d153e2a8cb7d8aa0851310c433986fb0d09084e3c582130512348cb968d5a85130664144823714c90a263c585130652047c21886731f721bec43e815b127a59641ef8c0a84273524690854f1a7102760148173099202440b5812f094e48fc02b97ad09fa051409f836b06ea0d54003878b013a05a40f1821305121ee4a248905160a2b547348b1307210a26581890315a61b5c1c894d71cd22b92120d8110f72255a109ca9f0f722a820b4c16b028a35bc1c4409d805248fc0b984c900ae0dd43c5836b000e0d540b5813f012204bc25884a72f5a13f4acd95990b9e0a24355818b09de5a1c04e816903c638141de84311f7221ec43e8fad0b3a11f450693d91d29078e5588ab510be2aca0b4c4fd069e056c28c8431023a2b9c21d8ad482b721ec43f8fad10d64d647b98c9327ce3c8a04ec0a7069e027455084311c09029e7128e2710be38a204ec4fd069e39ac0aa8e6e80af0664bd6802909fa015c0ad809d002a2a2c0b481a506d6001c120821300ee01f4154816f025e078c0488141003a05f49f8818b195e52940538d5306ea0e4c39f824e83c713f425981e2855313f425884c9012204ec0f14213af5a00a427e817302d612c4264812f0122078e0f18453042608dc54b41e38a323c240f1887a84832a4453f8a8d1506114c0aa41a58a4e23ba0b4c1a52f5a027400a805703862a2c27e836b2b26001c14185b5048205a487a84bb03962a5a120d333288108deb968d54838728dc51d8a39290e29320d2c0292f5a027400a8057151613f40b984b106d605a62da8355000e0aa4213845315ad005604e815b00ae5eb401484fd1f6e35bc11b8b7702d24f7c03f93e91e3a132409781a50386024400394231a3a49fc01f852b0a6a00540e386cb02f62dcc0c580e11e02146443d8fad04823dc4b968e12848315b49ac8ca71d6d) (ReplayFast.packedGroup 6 0xa400d81e30dde0aa40978289086e13240a082f706ce573c48542f7899235bcafc428980ae13f414492cd1b9e2c1c62942a980521bbc15482e5a5be10da169c4f112590aa602b81e10dde16d427e82891f724b341098dcf0276429a144c6ef00ae21ec43e88811f5a1674459930f1836373c1388d251bbe0a0c120c7250e5508de37781530f2e013403f85b503c247c20f3cac5152a0d3c44541e380361bbc01481e3029210dc097805703ce5d4427e84bd0a3221f42ce94550d1208dc16f929702fe1c8c1448c2103322ae211bc1e3025e006c3778029029210dc02b81e711a237aa0f3c02903ce006c377807f048208dc14481b105450a2602b882c848327bc6b7830c846f006c377802903ce078c0978149086e234402b89c11d960c3494b882d12fe3b620f3c0291f6e006c0f1812f0dde052421b88d1027e051402b84fd0b6a07840f3823704820aa45bb89b92d861b5400e933b13065abc34482890a790aa601484fd00ae006c0f1812f0dde052421b81e111a216d40f38237027e051441682a90d12515449d859d0daa21f49668e2a855307841208723097a3084b8e851910fe21ac1188fb725aa28cc00e84a707120374b57959b09de10bc2318e0484831bbc3ca96a71c7614f4344893a846f00a47db813f028a006c377805713de33446b78795105a26d400e81692d5e077c2f5869283cf1e5c76591f1252e20b40c18ed9017e41020f1c05703c637d400d805703c6079c11b8689033213f455b8c71152908de154823683cf006c377824103ce08dc27e84bd00ae078cba88519110222cc1b3872b19a24f1c375860d05521b0417282d326be0b7e0cc8ab685a70d9c4c2896110590aa602b967d1059090611b84fd003612f402b81e32ea2146443e8f7503ce1bbc3cb97d31bea015c27e882d2cfa1a247ea8ecb18e238e211bc4fd003612f402b81e32ea2146444088b310fe4afc43581e70dde00a42da81e10482122439184371bea0aa411b86890de61bd436a96c5152a4b1c6184237846e11a485191e3242e11e40c2920919b240f2154c3670dd21cac3d483192aca064c272817d0c1a1c8c32c882d0bb21d441728ce8848316d43cb946883c7079c00d86ef00ae00a44f793e903c61e5c2448241051310c4b8d80e10322062c3b484ef0855090600d86ef086e015c3cb872303c216d401484bd09fa146443f886b257e090434482370512060468c90a30226043c23193db0322062c3b49382851342546ae847919b2476a120c6f30dea127430d96c4846f3084416423193164d24499421388625c6cb8e80e1079e10ac9408cf883cf006c377805700521e540bf81e38dde4fa42da946903c35b1cb728ec683473edc7528d6f2d79006e02b801b0346226a0e1c0571135068e00d81c30345071e2218ee08387015cba881c7038600a4afa86dd09960664ae98a95052e202404581e10ef64f947c791ab095e107423341e1825e13f402b8ac1156e4b3443d881f06965d440148ac51f16467c38d88612fb212bc23380b906aa0ea420f814724a5071e01486dd09ee56f4afa81c7025e051409f84fd00ae5d444c6851910fa3dd43e48029099605dc0cc817315822b14bc28bcd069e1c6c2f0873908ce061c3e58ab8838f202401441c3805257d426581a586ce24fa0d1c01b02ff015c27e81991a622b04563899f156d056e0cc95d313f62b1a0a9c34b1b1d049e0d1825282472b1c9ac8a94814f06644934089899605cc40480332fd2571437088ab179a007c03b88cb14f6529465797e6803f00ccaca8089009e277200dc057014e006c39181271df635b400f8e370246376c1a5835700ae26fc0148fb702ee13f44488ec9131a3bb4966813b10f621f494b881f26361f242ce8ed725a6061c23e84d7015e0e0c4158b351dc5048e0938057014e00a42448eed1df635b44df84fd25aa3b24253812318ba4fa409792972e5e3b5a091c2830b26048c488860d1dc603849c2401f8052015c6b689bf137613f41b389ef2782064435f890b1bb6183406780e1003e3bb477184b30276110428c887b10fa4c6c2ce9545082a51fca2a847d07920e7c1d183a0824f029c00d8723123600a208bcfb70b0210940c5817b146605b4a718d47142e045a091d2cd08a6164cb8040cbaffe1b742658713100e08c200dc05700363bfc77d84fd1ada4ffc473900b259a3b2200dc0a70052015c27e80cb01be132c0b9816f00f2289c00d837d2a82054a06fcfb718d257144fe40cb89962ccc67d86b717a236e44d781731316270c4d484b300ba0d645e040a78052015c06580a70052015c3c98dff0f2e5ffc47c85550ede36e402b802902e605bcafc97a302f6062c070810d2e364694adc851a8197037c1a7834b099637744e092d4814f013403f80a71df63b2449e85b50b2647c2053c4cb00e601fc7d1816f237a2064118972103ce1b6c8929513234e0bd44c58c311b7230cc1d2405791fa015a04ec0350322535c625405780ae24ac014809d014e01f4bd68199024601fc03b80572bde049c01497ad0b92069427e84c902de24fc0a08355000e00740be93f10316033c06581e102b614bc27c84111569056e5418a9109a22a12065ca7d15422a7c7828aa2814f015c4958123013a066402b97ad0052029c0e180cb02b613240b780332b260214264816f028211bc027889d0316)) (q (ReplayFast.packedGroup 6 0x2e42a786e1158a1e1c404923f14a6007a007c029001e13240a4816f0051003e03c801b00ae003c04480d503322adc05c8ab9022e09fc3448cd31059045e55b80b9157233c456240d5833213f402b8089001e01e455b8ab9088e1142044c00f00f2066402b802915862adc05c8ab912d62022007c0790036003c06a80891efa066402b81e681130354007805700f200a427e8089022e0da40c8949701ca535c4a5814503ba05aa08bc05701aa13f44c68079014e146443d8fad0332048a06ac079003600a408b83672f3a18c406a411780523a940078057003613f40448131028a045c1e793f108b652d2098c4fd00ae006c007808900523a94377816f02d6129c08b83cf08b610a4a6b8035006e4ed492195fa822f015c03c80a700f2015c27e819908a103563cf818d13be0642053d7552eb9022649389a908aa1e8a007c079003600a400786ad0385003e1ed81b900ae01e4007889b014e00a4265805706d224fa007c0790036015c0148ea5001e0f3c9f8845b01120514a5a80d3ab8a26fa044c02900f2015c404889a801f003c0698809247e1b840448145003e14941748077062e29ec670876d2fcd034e5618ec91dfe3b8c6b681d108aa03449d84079803600a414c800f10ca078c00d80790532035425e805709fa034c08b81311c62259476181b91dba37546b38297064214641a5835710f6203c40f931b06060d041368c9a826300a414c84bd00ae13f40d281312c9621ec43e82a92636213c2ce807f261e373c1678d94826338b4b968dd0822f173437797a106ce5e749a381532c321b248ea89870cd645e48f4915104ae1fd2069c07901aa015c08b801b0532035402b84fd01a63afc7678edb1ac610ec0aa40d3897a13f4147851910fa16749878dcf1ba634942038dde80f3035425e80291f6e006c0bb805709fa078c0d189551afe01e40978145027e1afc00e835501ba5abc09c813112ca06e476e8d6701a63bbc28c871b10f65f24417881f141e3dea098c8d1026104e6272969f105901e600d8029034635fc0f1813901aa12f402b84fd27d205a414794df10f6207c0bf8d7f12aa3edc02e80791466395435f817b291e0d540c58295019e0434bec86070efa0eac8f541699c5a31541928ebf1c5a31540b48ece834704e40148fb70036015cb53817b1af228cc0bf8145142505fe0b5802882d31b54576413981aa00a44f781a3025e015c08b88d1028a35bc75286ef1f6e006cafc86bf003a28cc253835501ba5abc0b484e509de13c40ef8d4f03c604c46688f870ea21a24a2a885d0b3a3eb443e8627051e3ee2098ced9252e3b2a08bc4fd12ca359c0aa8ef081ab00a400d80d50532003c43240d58036015c4c6817f01aa04c408b8ec91dda38dc09d854f290e4a5c77e8eff1efa3b5a08bc34b0052006c14c800f00ae263427e84cb022e084c09c89651c623b0c0dc8edd0a32521c43d8ef126365bac68541398052132c00d8299001e015c2a78139011608c494b8e2b1d96521c9898ecc846338b476c948726263b6a109c12f027310e40b641178052132c14c800f00ae118440481390dba342c3c081171c7904e6b53836909ca13bc0bd86bf29c62c62098c0290036035414c817f00ae13f46ed89731b62373c26597ff1ba6306ca9e887b1f5a4d646ef86dd1a161e04c0a8d25022e072c7c084ae81ab015c01480d503c604c47648eed252e3b5a098cba702624a5c4d78db8826326ac6dc40d582fe015c4c68029003605dc27e812f101226ec4de8ec91dda38dc23581390262078c76b844729be09fc1c2887b10fa21fc98d8fad109e4afc9ac8eff1afe35b4771839f19365f24683924b077215ac30b871f011e0354bb341e380ae078c00d417f80ae006c01480df1d923bb40bf8ddb02764a5c76b81e3976a20b20bfc0570052037c76489bf1f6e006c4f78ea5034604bc0a29297003a3b5cb578a931059006e02b817f1bea05fc02b80291f6e078c6ec834b1372006c0bb82371122015c76386ef005210dcb1a8d3f02763b540578f090a1e2faa0f0c797009906966e9972d1c5d05fe0f1801b097a1bbc02b802909fa0784ba8851910fe05fc0d2858f046210dc26482410116084c28686fd03325b02109c1530f2e084c8d3804d19c62524ae98cbf23790906014801b0dde0b94118c01b03c213f425e80572ea2146443e859d03c64c3cae941a580ae0b7a0bfc4fd003612f402b81e12ea2146443e859d03c61bbc0148231261e10dc264819902fe23d40d242319502373c44088b310f63eb43778d2504e20a141208dde8427054c3cb91f083c3078c00d86ef00520a240f0807f1d3200a400d81e30512078403f8057046e12f437784fd08ee084c28c887b10fa220498d8fad0b3a22cc98789731b621d1c6e793591bbe1c8c9f481731a4a04bc252847d07060b3c287892d1ba60e7c30a96ef1105084e02b802908625c6cb8e845301c20f3c21588ad1352129c08b41e180523edc25e86ef00ae13f42da81e105ee10dc23784c902de2d14045968f0426146443f886b04622242109c21308a644d471542f780ae078437785b509fa0aa47dc92cd04265b148e442a990fa21fc2ce886b261e5bd2144c02900ae006c0f182370dde13f414493df27d2129c264812f086e0aa4b8e8f091b9e4a5c6e842a9915a5c6c7848d2502aa377c63f882c8513) (q (ReplayFast.packedGroup 6 0x1554003800f186a31246438a4519120d3c16b82c719664582014c09d05f605a404e80571cc22be4af78f67050e00a48028f6f0dae5fa42658da30396184c1ae8809247e1554759814501861c74159875f11ca1fec876827682d3003c04e95ef0a1200a480281691a862ddc7318e2106b628549ff4169813a003c01490052fd257bc0b484cb101248fc2aa803301860acc1b588eb03960dd4878818d0306159480f90fb048e077a014c1e309964ff43c1981503ba00a4b03418d8dda0bb204ed7ad013a24f40078c49190e0d3c284836b06aa0d9417b8c88813b003c0c68e611cbe38841a7809d06aa0d947318041182a264204ec9931c42525c49f84b109920244468854f025e36dc0b5809d2c090636007818d1ed63ac417cc1770e360d3c2848da106ae072c38b8e091cb60d94169cf6d142a4d620c6c325001e063417c82d3000e0a040e5821522c20d3c78c42d395f20b4c1b2834f01224d8c02042f986aa003c75983651d6a078c6f98990831b0c9436a800f060a06340c8830d012220c40e18da303960be2186c4e5126d0c165568d570502072c10a8e8685f3603488542f7954e0102172c509154d0b7e195968885a72a6c57c86d510990b3e2538172855f2f6c5ea8bd7188e2ea2154c52d036a17ca14cc28104290a3e1a580408513003c0f1427f80820d2c70441539d623ad45c48e2102a6355a138c80f117e5c8a136c509285d0906020834b1c1908de020834b151108c61a781951711084e0ca8bd883df2ab41a78af883cf0d7434f41e383ba01020efc73121ed07760e88eb30696382a0e8c351069e37120e1ceb31b460d5c73041b9832a2f5a0c2d043030a42a20d2c42908560e9c3cd416982d229cc1438d9e834707bc0d1952f0629068e7f1952f218105fe1f88daa82d30a041418af482b71f045ec41558e920d7440a93d882a71d241ae881311c64e2209dc351008104e6612972d186904c645a88e310d6204ca4a923682470abc15f411785e20bbc171927081ab14b4299895281a75944a8a40b982b211ea059c01315b100a62b28e4f02d5007e2c883252391006e01580b2801f02e400f800f00ae3a0400d8e750c6235f4436401b81aa003c02b801f1d0217346e0801b1cfa00a406980b909fa066425e8999154a39c4485953d06ce21fc70c886b2de6336c73f86890efa4c3449c40d5801e015c53080d3833202e40698057001e007c00d8e7d1d023df473b8aa51ce635fc73a8e7111f63eea069c00f00ae21b4007805700360d1473f8e77003e3a0473e80b9005213f46bf8e7501a63704364813b2e5a0d449b28e19093247ec21884352f3a4f3c0578e730cc6335a069c9ef1ce2386421d86d528724d94192812f27d230fa065c145100502e6053800f00ae39ec436800f00ae26640148fb7112213f400d800f00ae39f425e8bd30a322204459887f10d621f42ce80291a9a266473b930f1b8227bc7388e1927ce163c36a8c3f0de64f7c9f496d70d120d14253812f027e4a5c5c38e7325f222b42ec8e750c2a5d62053c057003e003c740401b8332006a03cc09307524d4202cc4cb02e248fcbf48bcc8037007c00780570052006c23784cb13322a947408fb72a56242c6348a2b2ffe1b742aa848b095e38646028dc1187e35346968e7f06a2072c0a09125003a1e043b483a91cf60cc4890401b80b200a400f800f00ae2a94740877b0e46006c06540598052003c02b84cb133239fc55289fd14565ffc2aa8e191b8230fc6a68351063a287200fc199001e015c3aa8029154a007c7db89991121007e00f8059001e015c01484fd13322a9473e8e771b8204ec7848bd31cf65efc03c4089866a22d202cc0290996007c02c800f00ae13f44cc8aa51cee370406f813b2d4e386427284eb09e205ec0b694e3011224b473892971ce502262778e751ce24a5ca9e8e7310f62fdc98d8fad06e239ea00fc01f00b2003c02b802909fa26645528e771f6e39c403c80e10316139427584ef09e205ec4968a331ce609fc94b8689025e14f49ed96870f2901660cc8059001e015c014899910ca2a9202cc05700b2003c4938e810112003c02b8345154a39dc73880e104fe062c73984e509d60b4a044c4fd00ae003c03ccd4d1cfa39c49728e7480b3066400780571d02015c02c8029001e01e44938aa51cee037c1b4890a80f3015c00784b31cfe504c6e040598332007e0148057001e28ac552401b8996365c995400f8332022400f800f00f2006c02b88f515022a5402c948709f22b1c2f38ac4811306640148089099211bc05383671a825732053c07900ae022401488f514d6003c540834b156e1324237801f003605dc27e8ac708a21c74369835b0862111c0539411105a2ae41e793f1071e2384243850b0bf2100c37287c9247202bc257923d030e0ea414a812f2921022600f800f00f2006c02b819900b312f40bb8a81156e02e41a58d3f2c6a153c09d80af15722b14784850f0bea5cf4053401f801e01e400d80570052022400f819915022b0c54a834b290e2b1ca3387810dba29ac02c93391479007e0cc802900ae034c044807900362b0c95a86e1099211bc404923f127e05040a3801f06ce2f3469a8c808113003c03c801b00ae02240ad8199131a2a045618ab70172153c09d8ac5252e1a4455c40898332015c4c6800f00f2006c0148a811586) (ReplayFast.packedGroup 6 0x2dca09cc2151c4101662da81392a3e01644919165050634ba08dd4e90029034e93f82c080eb12fca9c401580520dd41b58355000e0d841b2878f023605fc03a815b051200547b38bd91ede39840d388e111c616744098749190e06c415696690d7a034a0adc07500520dd41b583650f1e046c0bf8355000e0d8416a828904261c64157815b11c2258c4d18eaf1d2638842ef8155056e3124344818284273cdc75a8f69058e05dc38d834f0c0a233c7a4881f01c20d1c08a822b04921b1c64f41838362034cb34407580520dd41b583650f1e046c0bf8d6f06aa001c1b08289042600547b38bd91ede39847598f3512c6105c0d38f4711c2238c070859d10260a7c78c87492c26130c64380750752060cadf870318dd084e014836b06ca0d841aa83750f1e046c0bf80b50512001c16a82b30e320abc470815b12c6268c7578e931c42177c0aa82b718921a240d881e72a2a0bb492a96510495056e0ad8213171224bc5db42b385aa00a41b5836506c20d541ba878f023605fc14480af000e06e479b8eb51ed20b1c4b181770e360d3c30288cf11b23d2440f87cd01c20d1c0c3822b102e06c41b6418383620dd41b58361012211ac28e839d029e2a6437f87072e7e12ba0bfc02906d60d946b7923f05b63514793829e823700a41ba836b06ca1e3c1aa800706c202fc16d82b30512046c0d8800f1ece2f647b78e610306321a08dc0bf023639940bf42b380520dd41b583650f1e02fc16d8355000e0d8416a828905be399408d81b11af6142415942df80520dac1b2836106ea1e3c05f82db05aa0a241aa8007012205fc28081b11af60ace15982df055e238447189a3102638843a48c4885bf3ad47b48c8917960d3c77342db80520dac1b28d6f101235146dc97ff1e550b56014836b06ca00560748014859b0a0c43742c79e6e3ad41bb8f6885672e245ed8a15056505fe16080172a22581208dc0bf28e20b0408d951102fe1af452142c18bda094a15bc5092bce0aba159cbd527fe2d1a122c47504890abe38c93d90eb62ddc3098d42855b02444f6814e8553168c11342a586664b2c156420b858a082c16682b720e509de286969c848f09fc758424189d215f49ad41d185aa29dc0e8423784823ad210ac28f1b6d084e0078b7480af015c73141b980ae2f6a0adc05717a900a601497db02b505a6262832e803f07ac3bf82db003d056e1098029125605a47b281690426056c0dc8169005253a4109815b12563db46d08eb10c260a1413f93ff2f5a122447280911166085464281b11e2e07bc22b8533046e196a10ad4e91eda397c36b8da127fe239445987fb11c6204c470859d06b60a1430980890396033c13b818b0456033c0e581eb050a0db419d830b092a140c0c080f708fe0a9432d416982d200a410997ad29d224ac7b486d31b3e3abca0888e310d62ddca438e07042a0dd41238c82842b4f9c78a4169805224ac0ad821302d20dac1aa800729d206541574169af5a00a4109815b042a0dac1aa8007188e38fc014892b02b6084ca74821502d20dac0038355188e0dd46308e87290e091c6f141698b220aa447688eb1a86355c49f8169064a1c742588cba85530274710835b188e38fa10ad4e912563ad47318da5048208541ba8c89048f06c40f785330a6a57443a19514842b0a140e582151e3508de2ec95d0842706640add7ad0426015c57b8aad14e60d6c9ce88e3102621ac0ad8029046e1b4c4958af515361d3452281b1048e28a4adb82878572162c754424783622bd457b9363159e51140f7858f0a6a1bcc34495148427056c02b8afa82b753a401440978d2e025a06ac53b01a9025e196834d2375016616f8e09063a397a014c097050e00a40078af905f6084a014c00f0052025c0ad402980520a1c02c8246850f5eb41548375048e00a40ba82868553025c007815a850f23f43c742318a2a08fa0a7c1b105e2079ca88899b2de2053c92d966881170afc04582c283df25ec2d696a30ae50746160909082e701dc0b94097af5a00a404b900503a206c400795ef06ea0dac1aa800700b213d4143897b0a6614d4ae895150bb21a2435e809103de1cd446788d91f5a4c740d389f083df08c40f742878b461c24382870305e20bb4b9f890f043e22749d1405986ea57bc0d8923f09965fa459996d700ee0a1c4bd82210a5614cc29b86df0b0a5744301801d00b2137cbe584671c050a1ebf484cb0e0658545e68a7b294a51c20e8c36b001e07441b28040812f5eb40078029048e06c447e80971cbe147c7b68eb105ae0d3c1754097850e091c00788fd00520dd41b5878f06aa05d41728096850f23f4007824700522ab4007819506ea2e240ba878e848f23f4144417583624d8c1ba82a902e9079e178812905d9077e22a953a83bb07741d4925283bb52bc217418d92de57420c1c749102a069a0a2cb4717aa02745ba4029af5a00a2061cb8905ca2f5a04ec325039622d41ae87a7245a238a014c02909ba00a4a3e800f013a00a40a280c282d31a7c0f383591aad05160a294ec81872f6c5ec8b8906b2521c2849359142a2d7a044c35d0c26022204ed005005251f401488fd001e0dac04e8f6d17ae3dac0aa8006813b0dac1aa81e3000e027406181458f8206540aa8afa81872f6c1728bd8813b054c7594029813a0bec014809d099657bc1b583750f06))))) (q (q (q (ReplayFast.packedGroup 6 0x5641680152fb6255c0a78509001e025c52d801f0132010468a801b002a051465e935905ae238414a8f75294e1a241768195165e2ccc93f4097802a20b404b800f1996005400f8099008220b4af78d0f00360df46dc8b2f01725eb465e40b9801e007c68a87190a120264020801b07060df400a9359125e238467b859d1eea25c4bbc81310bb2142c732814319d62ca42258cfe8133003c00a882d19960d3c04bd7db12ad006e00d801f905a401400a401b801e006c0648015105a1e24919401b802a20b400d800f1a2a25440988503003e36e4577923f05f620243528ccb14b60d54bed8cbd025e05dc9ac895711c223941a782d70f923dd43fd818703b20a5407f80eb0d120bb48b095a505ea148c13e878d0c26343a00fc82d2f5a20b400d800f002a2cbc68a894d026232f4bed895719960264675401b802a20b4263954112ae003c68a80c90d7a121452184e519ee3f7c65e95ef1a1e24bc6654015801e006c41680b9002a32f46588bf5003d0056007801b019202e4007801b1962255c007801b105a0d9465e8d110d2e332c7ea88d9263a4c3c0988015292e2cbc04b9269278d02e60078d110172255c416801b001e0bcc0648cb106a20c841b2949713ce332a064c957027632c205cc00f003620b465894e9003f13fc020401b8036003c688401b817205140078cbd00362cbc41694e91a2a0c9c262892b003e343c1ae8ccb0e3a346c67540b9828a003c65e801b165e0c9c36a882d12ae007c1b5835506ca3454665941102ee0d3c47088e322c248e44098c5704aa0ae200fc95b1059006e0a2801b001e32f200dc82d02ba053c0bb800f003e4d8c098846b0a0612dc08b895729d2345467585170e3a4d641ac8ca111c2238c3e492390b3a212c05c814918ae08b40648a5b033a4fa43e9812f067e061c23e94090035032641680e9188e054c6878cf701921e2c8044153988e16346878cff0f160b2a0a4c82d001e328467594e91a2a12dc281818108fa50241c1838719ee0524623858d1a1e490c67f4149adae25344a7895102ba296c0ce92d51f6e4fa43e884a7027e22b400e8cff008a0f2c3cc4117829e20b40079363026212dc28189510daa1c6c1a78695047220844678fad26b23454675858f1d22343a00fc829064a20b400f8131099212240a48957022e14241a78689294e46f434088cf0b223eb468793590f0a345200fc829064a1b5441684b71062255c0a98d0f003e5c8ca188d1482a71b5441483251062255c416815329d234520a9c82d0daa20a4192883112ae1e2c2f784b726b20d64471886b10264d74344853d264216cc667414f801e332a04cc135069e1c6c0bb84b508d6142428b935905ae0d64470829b247216747ba88350b523f5439c85bd01321a741bd851c828b5eb441641398d121cc45434131812220b202bc05700e1046e82c90650de241aa069cdd7069639e2061c0c3230a4634323918e8187030c328864b2321030e317918680e3484c32786552441015e3268657243100a632b83f2802b13244ac92da800f0054af797ad001e001c01480151256070c7598f6b1cc21b546d180d320023dbc58f88e310d6204c02b8bd92b6e0ae43a4858b039258ac6434057802a24ac00780071cc23dac06981751cad001ebd680152bde142400780d3002a40041b58355000e3ac41698e5e800f034c1b58355002a4004038815d001e001c38c82e5273638840a988e3189221ac4098130800f003c00a90012866034c1b5800706aa015c75a8157064e1c6c0bb834f107e4b64344829505da06c45e58b0e80e3003c069801520020dac1aa8071018606e2038c02901a60dac1aa8015125640046b7800f02ea4d8c08d80912f7e01c409c8eb11cbe0be4642413985ca37cc1ca8e2080e33db478d8c891e6e3d2434a8070826306c4143846c823724944b4936324fd034e0078015125640040f14059a22645a40f681f703f243447f78949238d005600a97db2f5a003c06981311cbe2f5c758811b1eda4d64471881306d60dd447580590e923212098c0d3001e046c1ba805902623da47578bd516ee367c37b8c8280b3016400a81b102721b0ca8a853503dd04e602c81b1002a053c3a195d10a6607ba098c00f023650cc0698131028a0dac0038355027104c65ed869f098a04c209cd42111c621ac0b48c49186a547cadb413180ae2f2c64482710571034e02c8015001e00a41ba836b0efe034c7b28e5f1eda3c5c475817f0c2624f42da82830396164c0ad40d3802a01642448029288a0dac1aa83750efe003c0bf80d31ed23abc5bb8c831e2a1c7465440d38052005402c83750efe0dac0bf8fb711d61224a22800f28660d54048951f0262508447088e30b3a21ac95f86f30d1204e405f80d3264d04c600a83750efe003c098805682ff06c403f82a2828b051458a415ba31e566c87a4139827231b41348c60827302741f68e3f0892391a098cc1f19110166bd68015001e016475894e904fd016602c800f02362b340208237027250cc26283270e1604c46e2871d06b2346c6f14131864e055c1b5800706aa04c202cc015001e0dd43bf815b00b2091a0adc01500520dd43bf8d6f10c90166007801500520dd43bf9433027208dc1b5835501225114b968e071bc637142c7939d11c2238c02c859d10d64afc03f86f304d20a8c3448ded24fe) (ReplayFast.packedGroup 6 0x59e0b3916c807300c401c816a848f14cc29c824687d7502443183ea880305d42d587870ce90e8e3bd83a287ff22bc45b931b201620ac26792cc87fb1bc48e743f3853e0aea03dc07b04a1094e2968252814f1c8c05340bd898e02f21f8d52702b5076e2d181da87bf009c1ef4159887a1b3a092c15902490f0e04b9380867f10f4250430d867e0c32163c3850785091e16382470e9d0fb602a811c87a70fb4320423d847a0f4c65540c181820dda1e9c505173d04ee15a813a87a338441e843778366061a121c37704863aaa1bbc56106ed0f4604d805500390f26024879d138d0c762bc831c878710cc90643958dc205fa1b5c321065f003c719431b801e2afa18cc00f1de9040e1f28103052620043ff839b10ee26b217bc00f1ad10bae3ed8842855b155c69542a98552193c32a922485534874324921e84d3198c9e08790848317349a341c788923b120b6c15f038e2b020afc15f1dbe111455f415f88b2110455d4141828200720a9c00f028902f617b82ac814f5e8419740a1812e301a038c6611ab100660078013003201c43b4833b014e0642038c01307460066050836b003235a4038896d0b8a18ec05b858322f6225c8a9407180320dac0388987016e0134086801e80e30dac00c80a100e24dd405f801e814f036c31f80bd003d00661b580130ec21da40a980a111ba057c01f8043036600340dd82b10f2e053400c831b014d057e3b4825082a7004c09ac7690321029e7198d6907b239e47748b9b06ae0d3c77540a18026117407083cf2936029c09a87610ed2064c27280a0826b0384205969300e102de73c834f1ded01c66b483d900e239e2053c3cf08ba526c009850f0e460f0c050c17d016d01c61a786cd20d9004e1b58013012e0a1c03880a7014204d422e8e79069e01348f5897d23e2195c8bd413581420dac31e40a1812e004c1b58287014e3be409a91f9017e028209ac60d0c2222f476f4071812e0f6404b8041002601c419d874a80e3004c05f838f09da143c3a086c324fe1012009c0970026003401f836b0f2a05343c9804300e200ec59a8287014e060c0618b9b1df23b1476f9453026a0e7c30881b318b2057c207868907290536265816c80270dac3c9801306d6143c3ca833b017e053420284011aca139c1e883d30ea2590c38382370b0a0aa4bb182ba829b143c35b875125f2054c6b280d3821e062a061c0a71dd101c6aa087948027004c00b817d0631004e1b5927f0f2a1e4c03880c31aea1ad4285833b017e004c3a992ef2545030e35a8d750a16159c1f8801325464bbc1e482410e21004e00981b12ffe52fa038d27f06d61e4c3ca86b5249a35d4285846f0ace0bac00e81c502f604a40a6825304d1015e06180570ca601c2020c0a701a60102129c53307a2094a1f7c6770cf216ac3c843778ab619da1b5c37706d6142c93f43ed8b425a421b5c461017e0daa09fc13f27d10fa61748de1291d02dea42801d016e010c1ff43df8a8a0ed40ff43d9801e3bda0fdc1fb21e10f2636d86df048e07bc3a84287814e0cc20c6c8990d7a131c23788c5048215f41434015831a00521e2c8b9002909de13b801485830b0400a43bda8e2005206ac0d500290c5e18b8014875b397400a4127824e00521d5c4a3002906f60de8014874f59a400a43a58aa20052186c30d00290e8e1e280148743387c00a41bf837e00521cacb7300290e4e498801487231b8c00a438fa91a00521c4d70900290e1e4d2801486fb290400a437bacfa00521bbc96900290dd69a5801486e74c9c00a429b853600521b8c92500290daebb0801486cb0fbc00a4361ad3e00521acd6ad00290d36b0b801484e309c400a434bab9200520f7c1ef002906ce0d98014837706ec00a40c181820052121c243002906c60d88014868b17e400a433f8bfa00520dac1b5002909261248014816b02d400a40bb8176005219dc601002902fe05f8014866b41b43b4905e8667003c198c0971de50cbe9e08367292e064407088dd05621ea216bd42b003909a613482d70e210cae8db86f123d902f605e82508653003c5224235a54a08d218ec5d103b1045e08b93248483045c1204277822e09da0eec11703b901e608b80788633045c5c34317822e5f2a18ac11729ad04ce08b8132861b045c2484305822e33ba17dc1170e750be608b8e8482db045c0b642f7822e1692175c117198d02de08b80b685cb045c4a542df822e211216dc1171b650b5e08b92ba85ab045c29442d3822e5efa163c1171f0d0aee08b94a8856f045c2f342b3822e5ae2157c1171ca90ab608b8d888547045c6dc429b822e5f3a144c1172ed90a1e08b894484ff045cb0d4271822e584a134c11727ad094e08b93bc84a3045c35f424f822e4dca125c1171121091e08b935a846f045c3f1414b822e052a10ac11717f9084e08b92948417045c92941ef822e17aa0ecc1170a7d007608b801c83974e2440a82b8838705948db41b98ed2108a0d3c31d065638da0c3c2530029022e15a808a800f134c00384da83075c6c7628edf087a3bca0c0d751211e2afa0bfc4cb0e2105d62fb801482d3082c15d415b849600520a9c4e32941053e08b941c8293003c6eb4145812e375a0a1c4a727bd04c6264893f022f025c00789b281931da421740b98976536204cd7d50029025e0038014803f093c00a401b84a2)) (q (ReplayFast.packedGroup 6 0x20e4933903480a3025c62d402b800600ac88f843306c647b4219802b223e160c4e891750866000c015911f00a245347fd8029023a01c431e813523ed01c6108802920ce011c04a825901d2102422e80d925061eec8ee87b1004e2712028c58326ea28244e89698805745d401490670056014486d8187017e123c012802f1ff6548c8ee40518052419c8ba825f01d201447fd811503ee20e449a914c80a300ac001897c805747b48ba802920ce272495287fd03f2097cab94029800603a48ba802b0222043c7fd801f23ee00a4433835f13a610849ba856923da474488f8211009209740ea4029805604447fd810f206a00840c39175000603a48f9802902e60d8c88f81c303ee012413085868057479404b800301c2060a014c333000700ac03880030052563cabf8676805700ac8ee80511ff600a408f91ed076a45d4108809718a501c601591dd00a23fec001805520ce01c408f91f723da19ac1e29174805701447fd80d723da45d4108802b070e03a40d58011008a07cc8f292830232436a0f9d1b7005601447fd8029293a025c125954e835700f4941815b013e0074953840e81af000c014958f023e01c602883ed000501ae10691b680570e1c0154051800601ac01480510226061c157881080d701ac00180510052563c33b406b80060144014957e8047083c8db4003870e190c074911f00463fec00191dd2a4647b48ba806b021a06aa035c387223e008c7fd800323ba548c035867723da45d40fc856f0c8603a400f88852562419a035c11300574a0c0c34003a23e000c8f680231ff600a41c3917503f200ac833810d022240d48f283e3012e3152015c1f90a8a15bc0118ffb0c8603a4025825f13921fa43f587bd10e616641d891e50226035c81a4003a23e008c7fd864301d2000c86d9175030e07b4086906704be55f40cf4003823e447c0118ffb0c8603a48ba8003206a043441c9067193e45348db81f51ae20a2a001d1e50c860f8c01591f70cce47cc001804383ea46da001c261256e0a340018c031001008e6c08029070e190c0748023008601ac8ee928300e247b41db91e522ea061c08781aba932419a038c387250660040c3406b8c8603a41ef83b323da047c8f240238092009c01280230042477486d9097206a4a8c17181ab236e46848a6917505ea09549484043809200a432180e900d61ed4439829323da0f7c0f981ff00e2477486d8543008647d465a9770852703a48fb866723e60f248ba402980520aea08fc67323ed00a6014801f206a45d4321809705263fec10b821d223e47b45039067023e0f1a149c1b102a606d41bb917503d60e1c32180e9052620041cd87b1236e0e5c8f683a123ed0e5e1cb806f065a166a014c387057606ac8a6917503d6190c0748293036220040a987b10052087410c98011ff6447c8db91dd04aa012401383e7252100a68ba864301d207ac14988010f620e6c15d81b102a606d401d838723da00a47fd83970b3601bc19691b6872f0ed41cb91dc8053044c086821700510aee8ba81eb0c8603a486d815b030e027c1d591ed0a8e1a9c0128ffb0576043414f43c58abe47ca1d5c18721b645d40f583870c8603a42d393cd23ba154c505411fa2ea190c07481eb052620041cd8377070e0eac8ee811f0ce619ac08891ed23e63fec1da87ce823f40d48f2811f07c6087475f83b123d90e86333821923e6272c88f43918ce21994337811323c245ec83691f123f2157c7ff43518d3614420b1c1631b1d00a601491e4864305fc65c42bf857e0c8218ec09706310c16018809b084504ae04b831a815302a409543018cf619e41c8831c85df069c6d88c1b064a376a0b1c35102c50466012811882db107c00f405985de054c0d38d5f00b205b40fb8d8485f71df43a542db801e3b4a164c67308cd00a68ba91ed20ce00a488f4173a2ea47b432691f2828305042648172802f45fc00b86530c92480a00bc01724010ac611f863f10190a6e3ad943b2d4a39fa0b6cfe51fde0b247d9415f82da057c19842898ed2566c894412b825608fa0ebcce10445073e4c393c0838f02ec12841b9812e11620dbc019255a004a07dc0fb1b3a01ba063c44d038d01e66b483011cf101c6024879d03ad005e3269204801706dc0d897ff0dba109c219800b00e2005c60286b70fee0f141d040718f0218b41824017884e550cbf79663018e06e417d897a801706c421984272ffe02fc12482c10022002c00b81cf0eee088414d960500e21ca4a8880791159073e9758367041506de0db92b1039e06c410f810d049106de1b393c704a20b6ca4b807b03220384b0082b1036e109c14440d7811e035a22cc00f1735051e00785748283051c0a0445788ce344c2344453812e1e5a1bbc0bb06ed1146052809b0035113e344837a80db0ed40364445873a4c7a220cccd0eb910f683383e120c1048e207812302a510e60a9965f011510d621a831a842b084c2eb82150ee10c861768152834f069c62e8321186110de22795b4886b405c22a975a858b003c62c416982d20b120fdcfdb03f64582219c3f1084f17442e2815a884b003c5144423809e007220fc5d10ce910762328678882b025c65c409181222e62208c2611009103e16181e702520afc0a94405876e07fa161c2f10586054a201d497062a06421fed1d507fa46c202dc4a700b5) (q (ReplayFast.packedGroup 6 0x56c01480030102011c219804b00a3566436c93c08097190c87890af1f9215341c54047830e00a4040809702b6000c021854d0866170c02391771fb607c4179823d22c1011e0238ffd04c22c22023c54d0c860e2a021c7550c86438485d8fbd0092008c86e876921aa097405040238b76008a01bc5bb082100be2dd85710bc6229c31040018c42000417588a8805b03e42068625051900ae0258966805310cc0c3815b013e00a4015802d111208fc299897a805b1db40eb402b830e00a40f5800300560b246cd846522f643848fc91e107b62b82015c15b030e027c014823f0b7214e413f93c10056190c01683db024607ac00182b5006e00cc86e402da44e0b0a015c02b030e00a4321802d04fe00bc3be8f7d083900be0ad809f012e000c017803d006e10d48f3403dacbe08fa01bc0030b76025c0ad809f03d60ad401b803307b63024a4180f3063500de85d90d712ee41143b68ce1069900ce2a6955f2e2d00be1648d9b08ca43848fc877123c20f6c2dd867f005e0ad40d7402d830e056c04f823f0a66174c9e0897a80571e043454029830e00a4015815b013e18c411f80ab0ba644ac21584ad1cb21dc2015c15b013e5d7ca41402982b6437c2dc85330db218c40c384090c8603949e081e9006600f40188223005a025c31881eb000600a40158107063500ce318815b0b860c54093847502f6094c049965b081d00b6016867322f647e47ff89e3224900b67fb91e72236278c8b8402b8bca42ea014cffd1f923ef47ed8ff507c2228a011c26118c9000e04b804722ea00a401191f3005647dc3358003282900ae44f9174805303d48334023805a479401190350202025c0234023805a47940158023107245d48a6864f0052419c07c95548053008c8ba8839229a096c01691e50c9e00ac30680331ff600a48f6867700a2085c8db805f223d00a6011821d005100ce01191751072453412d802d23ca041c021402d805a025c7fd9175020a011a016c097004645d4015802d229a096c019911f006e08748f691b700bf08d43fe89cc806f00dc0118035134100de0168023006a000c01b8a03223d00de833914d0b8200ac2b88a4e805b00cc016911e8067008c01a8003140500b60118839206a45d4130800301fe29aa015d17503d600ac7fd91b7041e07d48f69591223d00ae03591748053008c0018035009e0212011d0db005200b401580231ff6013c0c381eb13f100ae0c3815b22ea00b401480031f32025c015911f00660c147fd8105063500cea4b82330066523c1fb9820805700ac01b8ffa8057061c8ba802d21b6271c1a9802a806f00a48ba8187006e4744228815b005a000c7cc803307ee520a01bc355006e3feca4b8304806f04144e54033814a0624118402da1b646dc016820122e900b6014805f1ff646dc06c804f21b6000c0199097005a00dc03882dd035a47d42a991dd2a7e4f0c240816e80e347943ee87d52cae003c0ce810922e900de0ad90db0066425c016802900be3fec8db80d9009e4794306800323da48d42a3856b18fa054c3ee87e105e21f0c43985990762477401b856307324f0c0a7847702ba048409e4033a36e01c48f680d70fae056c02f8ffb006600a406c804f1422053c88f81210252468417a917503a61f9408892770541035e03891ed00be3fec01491b701b24a94508911f02a600cc8db802901ae0b9c8d089cf22e9035e02781e701ad01c6014805f1ff646dc06c91e521b6162c2a3856b0c9604443f088730b2e1664195807123e904460d490da81b3013c86d831305a2425c019812901af053c182801a80e30ec41a191dc80bf45d404b91e5020e011e001831a8087025c0018a6a8053436c833917504ce00a47fd820300864794206864f13b220043fe87db10e2188cab04043a0ce45d40148ffb01e2436c1018025008e061c021815d00d21ebc3ec802a8087419c8ba80291ff603c400181c3084900ae652819f23da366c8ee4029805600a4321818702b6027c833917504ce436c001811f23da081402f807123b900ae0c3815b22ea419c306800323ca03e4206802b2e96025c55d402b813e000ca414029830e056c04f917520ce1834001802923ca03e4206864f15c65d2ca414029a2ea1834014802b043605cc04b804280e32b6c0cf4043a0ce000c07a8ac0805700a40f5818702b6027c8ba906721b6000c88f804b005500a60c3815b013e45d483390db000600a488f804b03da00ae57987e50fb2067c02f91dc8053061c8ba906721b61834001887923da05cc1028ac88047081c8db40038046000c014821f0052035c0114029804607ac0149067005647cc001911f2aee1f9494480710b6e4532001c097008600a48339175005647cc13380031ad5010e014906700863fec023802303d645d401591f304ce03a4327817323ca086486d815b030e46dc012809f1b36025c8ee81650aa62cfc03493e90f5e05043ec81ad056a0c4418940438046085c06b40238052419c8ba802b23e6099c001804323da05cc0118c10808745d406c911f008604447fd802920ce45d401591f304ce000c608864f23ca044c0c38071003d0446014906722ea00ac8f9826703ee028206cc02920ce45d401591f304ce000c2bf870d06c63fec86d82030141035e0ad8187013e00a41f940718052419c8ba802b23e6099cabb92a50ffa) (ReplayFast.packedGroup 6 0x4d42ac406b812e0ccc39387930f2a550406183eb070a476c7fa859302c20b14bff8458806b025c17b4031806200d40c3405f812e0f6201bc097006d016604b8f852cea051c8784055812e0702028d1e11ffe0ecc8f5401580a21e0436e8d0b0c52403438785ab0cc20052028c04f02a61e0426384cb012e05440b18a6d2135013e0ba8d9705f5012e04b82c48093025c16d4047812e5c7201fc097030500f60cb809080770c642c78037801e3b12019c00f1dbd00ae9d18224804b0f3c16583a901ca5a1a011c33b02b5001604b86d900224f040008033004608ec01282c5009e0c6c0a380050579009686f853301561b6400893c1000200cc01185c30eaa190c0018caf2c1e090c33a845b0efa4a0c01281bb029e268423a817b07d213cc37d802b06a208f2012d0df0a5a1b649e085c3014a1d543218153038a00f401281a7006a00fc02c802a80671b6402a93c1005f0ebc0f440238002008c10e831b107200160028673014645ea015d1b922c2442401b8fe880471b6400880010cea19dc3be8227006a00ac027845b08360c5404193c108ea05ec27980230362009619e90de804704b42884021801e0cbc6b483571cf10046314802521be190c00086310022008c3c286670cd61da40128a0900661e043be80ef0042418c01791cc804300045048021007607ac00183e514d6011c9748334808f23fc131911680430004504803b0042473c017906480774044017902e8043000c2a080010c5a27440f5864307ca06c4081815314d6008482c811b2d8237843d44021811e098c7f991b100420edc19680fa806745cc01980ef063500ce0018541205645c4670802b21e23f6c00280210809009601187690cd6199c3c280110c6200043218003003e00ec012917322e2150402383d1005600cc878838d1fb5011e89c916d22e207ac828826f14d603cc10b90f124ca10fc22a96be804b009401187690cd6199c3c2801103d618b400086430006011c4e880f30092012c19a825714d5012e2df95668093413c0179146808f011c8a5904f21d2452407c9498808f327c00f803b03d6000c2df8047223601245fd9048809307ac025809501f2554a023c04723c6419407c97f1251d011e00185bf0a8215bc4908a4f07b6418c1ac843c804b18c400f80230cce000401d83d1002200ac1134023802218c431680010c86000c8bd81b50362084c0a9802322a600948368e1100564d1c7ff868f055604145338265234d00960f5881d17f61fcc7ff87e7042e08744614023812e2824958903720da03b418d4011812e18c401180112aca00ac012804704222fba023c04703ee4494333911c808f3ffc3338ff8804b45ec8788fdb0cce27aa008c0230c5a000401286670cd61da4023905122e245b400890f104e603dc53540118c5a011c8b6905113a255fc079801114d609bc31f9138808f011c024831a809741244e88fae809307e407980f513a24122023d06523c6473c07c802f84c629aa012c0230c5a00048bd906d008e00948f8866923d603e45354025842207e47ff89d12249008e012917b005e41b4011804784be096489289db22a500be8bd86312aca00ac8928fff005e0d9c9589153020a1a3c51a402fa3ae0974bf940258c6218b400080030cce19ac3b480252aca00ac017823b2fe63f0c19480330702012a019c16721e100be0158005065100ae027876d195e007a012ca3d01de03cc11d89d1193e3034607844320c6446c8f197e12291000621980030eaa00a4019802b004a190c017854d008e41a48288faf0b76080c000956120921f5c4388049146a1884079856b0ce64192024c8890b9d011e0148033005600943c2802f008e3ff48bb820301e228f2023c003005200cc01580250eaa00bc2a686430b76011c33b82090092558454e87d70fb20f6c43887ff13b245cc2b58abd08c901267ed82670045011e3c2802f0ce603cc0238fdb1fee099c4bb8a35085a16bc1d4958e808f28f41018a6e805f42ec8228fbd21ba03c41338a35041216bc44495aa804b43840158fff004a00cc83680030a9a190c8bd820301e21a9a015c029005e011c0158033224a42bc82490f1040a44743338673009244844bb911a808f00ac0198029086600bc82490f10046099c890802f8e2a0fc2015c03300521d543218003005e10cc0238001005645dc12f802381ea28d2000d06920a216ec2b8802304c20002023d04500564372017c04700a2199c02380510ce6072401987550c86000c024805f217626548bb91710a9a00bc1ed83e12a4645ba02fc1ed208a43744bb90d680a33ab48bd4049830e00c4019975f024d011ea868cde8087061c3b685ae806700cc01481870baa16bcb9d8208806710cc0ad802908a2170c11f80332c1e19da019c45102b608fc2dc86d92782000c014818700a2175402185c3008e05743218049294a002401984390efa30da019c2b500660f6c60440498b7214b40c387550c86000c204845b2c1e4f3433a877d08720ad4b8b87d710e201242b8861e80933ff48f791df009201b2028c04702ba11440c3815b0052000c02f85d500a2017c89085bb215e43c489287550c863f242988a9d0fae1f7c43887b3020a0684522806f008a111c073911b081219cc568861e80bf18c4ab2876d294a449487890af1f92011433581a10097041c88d4047830e)))) (q (q (ReplayFast.packedGroup 6 0x38465c8097006e005c02f80ad0e36009c070831b003617641998181050a01a4036804f0072011402d846922e101b64c481de80d3025c034805e8037025c199802701c20c6c1428181015a005c02f871b006e006c0018069816e13ec0ef973110fa220418c8f7511661b74399819b0272132c22c401b812e0ccc01380e106360a1400b805f015a177c024801b001e02dc027805b008a32e202dc09702ee14240a485cd278236b4197802103124b8404986a11dd1013e04b8e82808b132c0b880848037025c01380e106660c6c1428181019e005c02f80370c1a4ac401c80b702c6077c0d888871102006c3df88b3015e066c9af810b08b24d5c18c4039812e009c210833301c201b418d4027812e033c056801700be1c6c1998037007e00cc30a815910aa4c6c91c8f7510f654ec05b850902ee18147ea873900921a242ec80270636119c70081cd23d6479c18c858b0eca0c82013c09701b602fc160801f003208ac36c93c100420d1a00bc097006e013c05a877b06660c6401c8035011e005c41d88412636231c01380cf008a05640708032804f062c04b80b50ef60c6401c832f0daa013c01b84c10666163c00b8841118e1bcc344846d08b2023c968836b0292032c95f88b1006a13bc0bd817d25f200742ec807703220b3c0648333007e00cc30a8658802f025c01a8037016a1dec18c84c1009e0ccc2c78027063606047008033002e016c055806902f605f431f842b085e589468f839d062e0ee41c1837c80d31c8c0c787691c46589202dc05b002e062a02dc097002e013c1998035016a1dec18c8037004e0c6c7008033050a06040478039065e1b54260858f09de05ec0be805b0bb21d0c905832706d611640a480cb003a0ea4214833b08d1016e27784e5006e13042c792f90d121bcc46388b30cba183421596251a3e008c626801c802f025c391804f016a1dec1998319006e163c01c8021011e009c01a831b050a38040198181008a231c459865d0c1a197c2ec805b21be0dbc7c48057002e062422b405b81c6056c00f81b3018a0c54287847502f64bb2022c097066600d401b831b1c0200cc19786d50982163c23692d10de611641b586890292032c18a81b103cd009e04b808f006a02d43bd831900720cbc36a80370982013c199858f015a016c01f8033073e4cd41dc805d004e0de41c18045019e056442b886b25a20dacb4581b10291011604b803706660c6430a839f0b1e062c2728045117e231c98d88b31936035c0244045812e00dc1998319065e18543078459053e062c7db839f01d207ac36a84c10b1e4b44379836b0d124fa40a480cb25f204bc00e85d9008a5d649c5806911620ffc1e587ad024a26c43cc405b812e023c05a877b063200e41978037009e0ccc2c780e100b611b406c845880b7025c0278333015a0e2402480c701c2023c01c8021016a1dec18c832f0daa1c8c45f88c11192203c427900b01ce1164193815717da0ae4183814903920a5402d839d0a0e06c404a8c45085e44ac11f83c106e902563b286330c6a10cc159830c80b7025c07080370982163c02480c701720ee42ae880b07060174237850d25de1b0c066848d0c32025402d814a81cf038404780b501b3062c0c884ef0ed2050c217408f812e00d401c80ad004202d43bd8319065e1b5401b84c1009e0ccc2c7804b028e16d4053832505064d24144831b117e231c464880f108222cc80582b90d5e0c2467e8459052e127c0198149117a122402480b906fe3ba201cc097009e02d43bd872b0c1a0c6401b83330e4600d401c8459011e00cc700831b01b2012c141833e81b30d9c0e78251017606cc124408f812e00e41b3805519f20c6a01cc097006a013c05a877b0e560d9c01b83190666163c056808f063606041428e01006600e42da91850842064201cc0970c1a023c18d8285198622bc3fc8e0100660d9c3bb81c90c1a064420180cf084201f401c827d04f20ce407e40d7817e220a05ac097009e1c8c0568037268e02d4602850d17e2035c0a482a5012e0cbc1998319052e163c8d640b5812e013c0738319016a03641d1804881b3025c0c083db2d0211a406c920c81cf013c37780d70e4600dc199858f071e025cb40920f01b3003c40540d78e46506cb5a40b5812e1c8c18c9397009e18341d180b50c6618d411b853d267902d604b8033066600dcb40804908c6263c1638ee8809f025c05a804f063102d60078097006e1304bd080ad1efa1df47198ed3056e1b54774880b0a0e0b846eb85ef02ea0d841a584e10d121ac416c8d990b3a234c46086e72a3a085462c83010cea10c42c583bf0df20174b88867c8067025c01940ad812e003c73c40a7812e012c0a38298814b019c89295931ffd028e8b6876922f5028604b8249003e06d400c8602812b038405a83d70159024630a91e6811f27bc0534085afd20c52041c1b106ca076c0f3827103de061a038c1b1045101be22f878702ea04cc980406b812e0782008c097268e4f043cb8269002101463568014809b025c01b83fb00d601441998035009a0c6c4d3806d83020a148b840518cda19bc028404d817e025c0358035009a01b419988e90092031c8a4811d22e2038412b825b239a5f048f3406d91d2043c2ac85c524f6071a035c3fb006e02bc2ec87270a9619c41fc89a70092043c035803511d2) (q (ReplayFast.packedGroup 6 0x43414f8b2d04e100fe14f811304e2014c0c59637007d008e14f82d680331ba41b3805900324f3c278817d268e0ac40118452811f025c21b403b812e00ea045c097018d01e604b8078810b025c14d407b812e0cba03bc09706d501d604b80c280e3025c1f74041812e010200cc097003101be04b815e80db025c05b406b812e0602034c097026d019e04b867c80b7025c4054059812e1caa028c0971339013e04b857a809b025c62c4045812e3b4a021c0971dbd00f604b8b9a805f025c73c402d812e1e42014c0970f25009e04b87948043025c1b4401f812e3be200bc0971c65005624182230095003600b84150f0e05d43a580990d26061c00f800d1c9e08741e3818a801b05d43c3809900de005400685ab080205b41e9400d82ea061c3c380990e961ad400b81510d66054c0e2800d24d2074200bc0270052005c3c381750e96026472780208053005c265878702ea1d2c35a80990b3e012c0b585651a8e07940d14027802e1e1c0ba874b0d6602640c38565038a00340a640218f0e05d43a586b5013202cc1a4878702ea1d2c04c815324d205a200bc1750f0e16ac0b682de8017162c2d59737009500166d495488007025c0078ef88003025c002804b0006006c00b803700be0cbc00084fb00160c742ca8325183a115421d8447063600cc76880488017025c00080370036005c02f805108b2000c197800500960c8c0cd831b1afe00cc21d839f00ce051c01084bb00ea21ec43f880f257e0c0c1dd8295017a00f41c283870091000604b80050096000c00d8017006e02dc000831d00a21e0422c81470149000604b8017016e000c19780050096006c01b84c10b2a1b549a48325117e000422c8f9102ae2ffc65c8d7f0065000604b80ad002e02dc02f85090e3600dc2608003065e00140258595269223047ba87390bb20c9420c8ee90daa2084344800b0036431c264869b09ca142c94180011afe1554021818a8017025c001801700be0014025801b015a00dc0a4801505de0c742ca8af0800b025c001801b002e02b401b80050292005418e84c106d6017c19786d504d9001604b8017004e00bc005802d0006006c01a8029000a01140d883bd068a5a2c04d9482808b06c40ad4005a4ba0012014c35520da0cd4014402f812e002c016800300360bdc06780450ed200a63b185590316139427581b1019a00a2005c02d0006006c00580cf005e00d402287810ed20132022d17b0d1e099c12f915323f21dac892402fa7be01fc25484c9022a04740c5949f09e20e440d88229086619cc3b8400b8036002c03f96d7027e3edc08b8d8720da19cc038400b805a000c00d8035008a0374005831d007246f48b087692372096c1309141005e4422005c781001645ec34785c322a50116001801b20da011482c404d863a00e48b08267237101163c08039063900b604b80030036093c18e802d007200848d84039812e016a016c0170036000c016824f026200e463d81b112f500e604b801b000600b4127831d00420ff2016c0970b4e07ac321875505aa19cc333866d0362000403d80212d1647348e9916d20be099c01640038036000c01c8c5e8007025c02680170036247c02283670b9a09049e0801104d219ac33380030866478c0db928323b60f84024404d812e00dc00b801b123e0c7402283670b16165402580390b9a09049e0801104d219ac03d84330a9606dc941403986ce1bac0d881bd054e03540ec4027801e02da00ec6312f39006e01a8059066600dc00d804b0b260a0c01c401b812e016400d801700be0ccc00e8149004e17642ef8049009a0a14324831b00d202fcbff818708b2006444491b9063e0cba026c01d004e1764199801700be177c02480c100b2006c056804f0dba01341b38b270415013604b8149065e008414b80a322ba0a744ca4027812e0164001801b0666009c18d8181050a41448b889a701d640aa013c09700b202b400181490036005c02f8027065e008414b804d045625b41a0808b103e1a24290404d8ab20db464f85c50142160c4bc804c804f025c2e68367278e064c12680a92ca202fc0db8248803b025c02c801b015a005c02f871b066600dc013831b03020a14027806b0a121ce446788d7263622cc413865b0066183400e8889094e12ac1d494b9132901ae0d885d90dde10cc04b801700be0ccc2ef80490362177401382b503d6016400d80ad006e2224197802100d600741e7972b073a5a4c0368077010a06a43ee881b066e416413a9108810b411413a90ae80ef025c0ae8cb880db3e7c7cd91b920d24374add912104d606a417f82fd06821f74411881b1092130c19b406b812e0604199803308ce0242013c059002e017c199806b004e000a035c0970036005c02c806900162224010833300d601b445e803f006618548e98f9d23ce1d8c1fa80cd0ab101b6b31965103625454382897a80d7002c36e83330d7647e42e38615117a00ca034c0970f2e0c64035840b237a01fc02dc32f064e116202cc017008b017c1a780ac804f17642ef83a7017e012200ecbf90859006e04b801700be0ccc01b802701c20394071831b03020a1400d804b0b26011405b816309f6077c0cd877510fe11642ec85df0e6221ac95f8049258e0eb418c97e90039011601b804b0666164c01cc017009e45ec8b9870918be016200dc097004e) (ReplayFast.packedGroup 6 0xc03c93ff00162382008c0010081002602f8509000a003c0218007003a000c09d8153005e01e4004800b8f9248e47ba83a48013003c02f80050086001c00e813b02a60024036807900061c6441e88e10eb20214249849d0c1a0044009800b00924df425383cf0be2502c009812b0dc2007400a8017068a01c200bc0e500960794122828100a207ecbf683150cda00c200ad37d094e502c92e83ad00e2091418a401381c234dc055855880170f6c01b812b011e002c05888c52062016c66c91d8802300dc007843108be116c095800b118a016c0ca83bb007a0174032860b072a012c17497748013017c002800f0086001c00e80030e320c74009845f001223840084009803a017c007813b02a6000c38c800926c61052009c005001e010c003801d005a0c7402f80030e32145c32185090026238491c8f75005e01e403681771faa5de42d4822f23d63e844258549045a0f7442388a080271c6400e801180f24e6a004cf75001e12e402f831d00da08e2002c009000a000c30e800f0256034401780792876239442c94f9006d00260048007123e5e84007800500da5f440084009800e1024002806f0026015c31e812b050e0a148c9804f004e0024068819900aa007c02082910d6e05fc4578e44802700240038723268e003c1988009000a04ac3bd831d1c0200da004c409001e0ccc30a8014800b003c00283330c2a1024009800900be00bc000863d003e009c8fc8417008a0cec1c780bf0e9635941a18184801300bc3978013000a0ccc30a8409000e0d3c302800900320112009c00506661854204802f0026005603680010011004e00387f7003e037c0dc80050666105c1ad888f00820114470818d0d6e02fc2ce84b91c820dca004c63d005247e2002c0010006004c27e80372a7a21ec7d6931b08760e7c204861d082657f446684d7009200142308008802700540098044802b007c01b8407005d0026131826f04e6462489d8c7521e5001e007807b000e002400b8001003e0d7400a88e311ca21ac3fd801b00960f340958021063a003415181e280434f9c01b401b8002005c03d801b02565ffc03f83c31f6e0c7406e82f909725cb40a9813f2dae045a00dc00900f6000400f835d002a239442c8773006d005630e982c800f001c1994009806e006c019875500421d54007800900be04ec0a9807b06ba01ec9ec88e11eea48e43e48509001e0e940174009802e001c3aa828705a604ac03d800d02ea0c7405380090182100a004c0070eaa0a1c0ba801705a604ac03d835d001e012404780b10046002433985a1283640ec3a58277254e016c8fe4009807201ec00480e5001e00bc172948702a500260c981dd09de002403e81b32d26005201cc1750cd610843498192804745f481c84d9004647fc975912704aa261c8aa40238c1a0984a588677011a00fa00bc017003700040014017801e001c28b8755050e005c03d81b90066055c36b835d00aa04ac070801b00be00340ba831d00ce131401188e30eba1d6430684d52a6e4b242c584448047001c3aa828702ea117c07088130e92012c1bb802102f1006e00b803300aa04ac07080070eaa0a1c6c9807b06ba1b5c0dc8157001e04ec9ec815502a6238c025886b0f8a204c0df831d00ce072c262923708da0c1c0e486890b16018a00bc00f002e001c3aa828706ba187436b875d11ca216401b8c9b0ee60124095801380260dc2003c00100f6008c18e86d5001e190c0018027116a184c47188e510d622cc00d8037008e00ec26097590de6176400386890e95006e03d8003116a238c4358023063a0274025835d0daa003c3218037007613049688c470de600e403b812b0d12051400d80cb03ce045c1e14023801e01ec0008003004601340348088804701ec0008003116a238c40988e10b3a0d74309805900c2011c02480370006003c020802300ea502435482d880471b5c59986bd007a0bb40ab8295061606540e4812b0442087c2c580230bb21102030c049006e003c94180732a8206c403a806102a501ce02f813b0362051202cc00100b206c4020405980f6000400188b506ba23943fd88b300b204ac321806b0c260a1432d85d902b608ac13d8069819e0f0a02cc0370006003c321801b2ffe00f402c805f0e32112c05f8033049203841e7845d0349016619d80bf030d015e03482868037006c0094047806e011c224804480a7012c097844e80a30244049808122e500fe09580f5020a03fca4b904b1f960c14812400d801a1e1c0ba8693007e014402980d3240d014e00687870d6e42140258d730866044c9804051801a05d401f86b70f0e0144287805307264214025809f290635ca029c0510a1e05d43c385ab080219ec099846480a31e1c01f86b3048e0b7c20a403f8f0e0d2a011c187017e044c7938023066610cc02b803f03161394278800100a20aa48c5403f8046061c05f8f27007d008e0ad8987030e02fc793815b013e0fcc0298023030e044c33c8073012e021c39e92ef099a016204bc0bf1e4e021c04ad2f90315021e000802c80a701cc01181870226056c05d85ab010e014c4c386790e0a1c0c1618c6f133501ce0c3811302b6261c33b4023830e02fc79380bb00e6008a040cdfd2239016604081910316016418784eb0e060ab415f4093841e07f48784091a36a45840fc910880b3))) (q (ReplayFast.packedGroup 3 0x1402180cf01ca09f40e486130256001c01b806b188e0b34a0f831d0096162c35b839506f606c4015400b80060024002800f0086001c1c48045005e004c6688011006e0054199861327fe022c47288b300160b3418e804b0d6e020a00ac0e11b2634dc0de83d503b100460038009001e001402180e1005e004c6688011050e364c31581bd03b1004e007828f02a500460078007000a010c03c802f00061834a1d88e5116600241c480450c860104005831d006e022c166804b0362109c0ed863880170384321800f0712011437780270016176401b808b2eb1002e349818a80130024199805f0a12003c01780110002) (q (ReplayFast.packedGroup 2 0x2384471859d257e10547528489097211ac281884b078200dc009804528120b644298052802705d422d8025062e3272008c041001604ac19982850006184c004800f005e01e49ff88e51166004401b806b188e196c18e85d90d6e0252008c0030666003c004802f27fe239445987fb00f2002c09582850c26) (ReplayFast.packedGroup 1 0xd40008009000a003c02180070006145c005812b0022003418e86d3008200bc0bb871d2822)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37133 : (runProg 6 (evenMask 217) (s37133,get4 s37133 0) p37133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6591 := (m.poolC false [29, 54] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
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
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h32 h64 h75 h78 h79 h81 h87 h88 h92 h93 h94 h100 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37133 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,Z6857,(R u1 Z3 1)⟩,⟨Z1000,(R Z4700 u112 112),Z7808,Z1000⟩,⟨Z1992,(R Z5326 u22 22),Z1992,Z1992⟩,⟨Z2780,Z5640,Z2780,Z2780⟩⟩,⟨⟨Z188,Z3761,(R (R Z7228 u88 88) u92 92),Z188⟩,⟨Z1207,(R Z4828 u32 32),Z1207,Z1207⟩,⟨Z2195,Z5407,Z2195,Z2195⟩,⟨(R u113 Z2928 113),(R (R Z5716 u32 32) u93 93),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z368 16),Z4036,(R Z7513 u94 94),(R u16 Z368 16)⟩,⟨Z1372,Z4901,Z1372,Z1372⟩,⟨(R u45 Z2335 45),(R Z5491 u22 22),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3080,(R Z5789 u100 100),Z3080,Z3080⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z4456,(R Z7663 u88 88),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5003 u93 93) u100 100),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2613 113),(R Z5559 u87 87),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3295,(R Z6398 u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R Z6949 u92 92),(R u1 Z36 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4740 u93 93),Z7843,(R (R Z1037 u88 88) u92 92)⟩,⟨Z2032,Z5345,Z2032,Z2032⟩,⟨Z2809,(R (R Z5658 u93 93) u112 112),Z2809,Z2809⟩⟩,⟨⟨(R u65 Z227 65),Z3816,(R Z7277 u64 64),(R u65 Z227 65)⟩,⟨Z1278,Z4847,Z1278,Z1278⟩,⟨(R u43 Z2224 43),(R (R (R Z5426 u22 22) u87 87) u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2965,(R Z5736 u93 93),Z2965,Z2965⟩⟩,⟨⟨Z406,(R Z4104 u112 112),(R Z7536 u94 94),Z406⟩,⟨Z1417,(R Z4953 u22 22),Z1417,Z1417⟩,⟨(R u49 Z2495 49),(R Z5509 u87 87),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u45 Z3125 45),(R Z5815 u100 100),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4536 u93 93) u112 112),(R Z7701 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1792 43),(R Z5019 u32 32),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2661,(R (R Z5578 u87 87) u112 112),Z2661,Z2661⟩,⟨Z3322,(R (R Z6597 u64 64) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R Z7030 u64 64),(R u65 Z70 65)⟩,⟨Z1127,Z4791,Z1127,Z1127⟩,⟨Z2057,(R (R Z5364 u93 93) u100 100),Z2057,Z2057⟩,⟨(R Z2839 u87 87),(R Z5676 u100 100),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z292,Z3859,(R (R Z7433 u64 64) u88 88),Z292⟩,⟨Z1313,(R Z4864 u32 32),Z1313,Z1313⟩,⟨(R u43 Z2250 43),(R Z5452 u22 22),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2990,(R (R Z5754 u32 32) u100 100),Z2990,Z2990⟩⟩,⟨⟨Z489,Z4312,(R (R Z7588 u92 92) u94 94),Z489⟩,⟨Z1487,(R (R Z4970 u87 87) u100 100),Z1487,Z1487⟩,⟨(R u49 Z2523 49),(R Z5526 u87 87),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3189,Z5841,Z3189,Z3189⟩⟩,⟨⟨(R Z931 u81 81),(R Z4584 u32 32),(R Z7754 u92 92),(R Z931 u81 81)⟩,⟨Z1890,Z5036,Z1890,Z1890⟩,⟨(R u49 Z2694 49),(R (R Z5598 u32 32) u93 93),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3405,(R Z6792 u64 64),Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z150,Z3710,(R Z7138 u94 94),Z150⟩,⟨Z1155,(R Z4811 u22 22),Z1155,Z1155⟩,⟨Z2091,(R (R Z5385 u100 100) u112 112),Z2091,Z2091⟩,⟨Z2867,(R Z5700 u112 112),Z2867,Z2867⟩⟩,⟨⟨(R u79 Z335 79),Z3882,(R (R Z7460 u64 64) u94 94),(R u79 Z335 79)⟩,⟨Z1330,Z4883,Z1330,Z1330⟩,⟨(R u109 Z2315 109),(R (R Z5470 u22 22) u32 32),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3035 107),(R Z5770 u32 32),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4384 u32 32) u87 87),(R (R (R Z7643 u88 88) u92 92) u94 94),(R u16 Z576 16)⟩,⟨(R u79 Z1604 79),Z4987,(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u113 Z2555 113),(R (R (R Z5542 u32 32) u87 87) u100 100),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3239,Z5861,Z3239,Z3239⟩⟩,⟨⟨(R (R Z983 u81 81) u87 87),Z4652,(R (R Z7781 u64 64) u94 94),(R (R Z983 u81 81) u87 87)⟩,⟨Z1955,Z5053,Z1955,Z1955⟩,⟨(R Z2756 u22 22),(R Z5619 u100 100),(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3496,(R Z6824 u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3557,Z6871,(R u65 Z19 65)⟩,⟨Z1004,(R Z4708 u112 112),Z7818,Z1004⟩,⟨Z1996,(R (R Z5331 u87 87) u100 100),Z1996,Z1996⟩,⟨Z2784,(R Z5644 u112 112),Z2784,Z2784⟩⟩,⟨⟨(R Z192 u100 100),Z3765,(R Z7247 u64 64),(R Z192 u100 100)⟩,⟨(R (R Z1222 u22 22) u32 32),(R Z4833 u112 112),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨Z2204,(R Z5411 u112 112),Z2204,Z2204⟩,⟨Z2946,(R (R Z5721 u93 93) u100 100),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z373 16),(R Z4064 u22 22),(R (R Z7522 u92 92) u94 94),(R u16 Z373 16)⟩,⟨Z1385,(R Z4938 u87 87),Z1385,Z1385⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5496 u22 22),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3095,(R Z5798 u100 100),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z764 79),(R Z4472 u93 93),(R Z7675 u88 88),(R u79 Z764 79)⟩,⟨Z1748,(R (R Z5007 u93 93) u112 112),Z1748,Z1748⟩,⟨Z2626,(R Z5566 u87 87),Z2626,Z2626⟩,⟨Z3303,(R Z6474 u88 88),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3598,(R Z6970 u64 64),(R u1 Z41 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4746 u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z2044 u111 111),Z5349,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2815,(R Z5662 u93 93),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z237 65),Z3821,(R Z7291 u64 64),(R u65 Z237 65)⟩,⟨Z1290,(R Z4852 u93 93),Z1290,Z1290⟩,⟨(R u107 Z2229 107),(R (R Z5430 u22 22) u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2973,(R Z5740 u93 93),Z2973,Z2973⟩⟩,⟨⟨(R u65 Z440 65),Z4120,Z7541,(R u65 Z440 65)⟩,⟨Z1427,(R (R Z4957 u22 22) u100 100),Z1427,Z1427⟩,⟨(R u49 Z2505 49),(R Z5513 u87 87),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3143 109),(R Z5823 u112 112),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z905 u22 22),(R (R Z4556 u32 32) u100 100),Z7710,(R Z905 u22 22)⟩,⟨(R u107 Z1828 107),(R (R Z5024 u100 100) u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2669,(R Z5584 u87 87),Z2669,Z2669⟩,⟨Z3331,Z6677,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3668,(R Z7086 u94 94),(R u1 Z91 1)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4796,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2061,(R (R Z5368 u93 93) u112 112),Z2061,Z2061⟩,⟨Z2844,Z5685,Z2844,Z2844⟩⟩,⟨⟨(R Z297 u78 78),Z3863,(R Z7443 u64 64),(R Z297 u78 78)⟩,⟨Z1317,(R Z4868 u100 100),Z1317,Z1317⟩,⟨(R u107 Z2272 107),(R (R Z5457 u22 22) u93 93),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2995,(R (R Z5758 u32 32) u100 100),Z2995,Z2995⟩⟩,⟨⟨Z501,(R (R Z4336 u22 22) u100 100),(R Z7599 u94 94),Z501⟩,⟨Z1492,(R Z4975 u87 87),Z1492,Z1492⟩,⟨(R u49 Z2527 49),(R Z5530 u87 87),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3205,(R Z5846 u112 112),Z3205,Z3205⟩⟩,⟨⟨Z936,(R Z4600 u100 100),(R (R Z7762 u64 64) u92 92),Z936⟩,⟨(R u45 Z1904 45),Z5041,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2713 113),(R Z5605 u93 93),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3452,(R Z6797 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z162,Z3716,(R Z7142 u94 94),Z162⟩,⟨Z1159,(R (R Z4815 u87 87) u93 93),Z1159,Z1159⟩,⟨(R (R Z2101 u100 100) u112 112),(R Z5389 u100 100),(R (R Z2101 u100 100) u112 112),(R (R Z2101 u100 100) u112 112)⟩,⟨Z2872,Z5704,Z2872,Z2872⟩⟩,⟨⟨Z353,Z3886,(R Z7492 u94 94),Z353⟩,⟨Z1353,Z4888,Z1353,Z1353⟩,⟨(R u109 Z2323 109),(R (R Z5475 u22 22) u100 100),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3044 107),(R (R Z5774 u32 32) u112 112),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z606,(R (R Z4403 u87 87) u112 112),(R (R Z7650 u88 88) u92 92),Z606⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z4991 u93 93),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨Z2575,(R (R (R Z5546 u32 32) u87 87) u112 112),Z2575,Z2575⟩,⟨Z3246,(R Z5865 u112 112),Z3246,Z3246⟩⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z4668,(R Z7785 u94 94),(R (R Z988 u81 81) u87 87)⟩,⟨Z1965,(R Z5314 u22 22),Z1965,Z1965⟩,⟨Z2768,(R Z5624 u100 100),Z2768,Z2768⟩,⟨Z3505,(R (R Z6839 u92 92) u94 94),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R Z6892 u94 94),(R u65 Z24 65)⟩,⟨Z1008,Z4724,(R Z7831 u64 64),Z1008⟩,⟨Z2018,(R Z5336 u87 87),Z2018,Z2018⟩,⟨Z2795,Z5648,Z2795,Z2795⟩⟩,⟨⟨(R u1 Z200 1),Z3789,(R (R Z7256 u64 64) u92 92),(R u1 Z200 1)⟩,⟨(R Z1226 u32 32),Z4837,(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨(R u43 Z2212 43),Z5416,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2956,(R Z5726 u93 93),Z2956,Z2956⟩⟩,⟨⟨Z386,(R Z4080 u93 93),(R Z7528 u92 92),Z386⟩,⟨Z1404,Z4945,Z1404,Z1404⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z5500 u22 22) u112 112),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3102 u92 92),(R Z5805 u100 100),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111),Z4492,(R Z7682 u88 88),(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111)⟩,⟨Z1775,(R Z5011 u93 93),Z1775,Z1775⟩,⟨Z2646,(R Z5570 u87 87),Z2646,Z2646⟩,⟨(R Z3313 u112 112),(R (R Z6533 u92 92) u94 94),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R Z7003 u94 94),(R u65 Z62 65)⟩,⟨(R Z1063 u22 22),Z4750,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z2049,(R Z5353 u32 32),Z2049,Z2049⟩,⟨Z2821,(R Z5666 u32 32),Z2821,Z2821⟩⟩,⟨⟨(R u14 Z262 14),Z3828,Z7403,(R u14 Z262 14)⟩,⟨(R (R Z1305 u81 81) u93 93),(R Z4856 u93 93),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2242,(R (R Z5438 u22 22) u112 112),Z2242,Z2242⟩,⟨Z2979,(R (R Z5744 u93 93) u112 112),Z2979,Z2979⟩⟩,⟨⟨(R u14 Z466 14),(R Z4272 u93 93),Z7554,(R u14 Z466 14)⟩,⟨(R Z1434 u32 32),(R Z4962 u22 22),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u113 Z2509 113),(R Z5517 u87 87),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3176,Z5827,Z3176,Z3176⟩⟩,⟨⟨Z920,(R (R Z4569 u32 32) u112 112),(R (R Z7733 u92 92) u94 94),Z920⟩,⟨Z1849,(R Z5028 u100 100),Z1849,Z1849⟩,⟨(R Z2677 u100 100),(R Z5588 u32 32),(R Z2677 u100 100),(R Z2677 u100 100)⟩,⟨Z3353,Z6742,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R (R Z7109 u88 88) u94 94),(R u65 Z117 65)⟩,⟨(R Z1146 u94 94),(R (R Z4802 u22 22) u93 93),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2065,(R Z5372 u93 93),Z2065,Z2065⟩,⟨Z2852,Z5691,Z2852,Z2852⟩⟩,⟨⟨Z310,Z3874,(R Z7451 u92 92),Z310⟩,⟨Z1321,(R Z4872 u100 100),Z1321,Z1321⟩,⟨(R u45 Z2300 45),(R (R Z5462 u22 22) u93 93),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2999,(R Z5762 u32 32),Z2999,Z2999⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4352 u22 22) u112 112),(R Z7603 u94 94),(R Z508 u78 78)⟩,⟨(R u14 Z1538 14),Z4979,(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u49 Z2531 49),(R (R Z5534 u87 87) u93 93),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3209 u94 94),(R Z5853 u112 112),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z957,(R Z4616 u100 100),(R Z7772 u94 94),Z957⟩,⟨(R u109 Z1924 109),Z5045,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2720 113),(R Z5609 u32 32),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3469,(R Z6805 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z167,Z3733,(R Z7166 u64 64),Z167⟩,⟨Z1164,(R Z4820 u87 87),Z1164,Z1164⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5397,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2880,(R (R (R Z5708 u32 32) u93 93) u100 100),Z2880,Z2880⟩⟩,⟨⟨Z359,Z4004,(R (R Z7503 u88 88) u94 94),Z359⟩,⟨(R (R Z1359 u92 92) u94 94),Z4892,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2327 109),(R (R Z5479 u22 22) u100 100),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3067,(R Z5778 u32 32),Z3067,Z3067⟩⟩,⟨⟨(R (R Z615 u75 75) u92 92),(R Z4420 u87 87),(R (R Z7654 u88 88) u94 94),(R (R Z615 u75 75) u92 92)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),Z4995,(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩,⟨(R u49 Z2588 49),(R (R Z5550 u32 32) u87 87),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3258 u111 111),Z5870,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z992,(R Z4676 u112 112),(R (R Z7790 u64 64) u94 94),Z992⟩,⟨Z1981,(R (R Z5318 u22 22) u100 100),Z1981,Z1981⟩,⟨Z2772,Z5631,Z2772,Z2772⟩,⟨Z3519,(R (R Z6847 u64 64) u92 92),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3582,Z6912,(R u65 Z30 65)⟩,⟨Z1019,(R Z4736 u22 22),Z7837,Z1019⟩,⟨Z2025,(R Z5341 u93 93),Z2025,Z2025⟩,⟨Z2804,(R (R Z5653 u32 32) u93 93),Z2804,Z2804⟩⟩,⟨⟨(R u1 Z213 1),Z3800,(R Z7263 u94 94),(R u1 Z213 1)⟩,⟨Z1266,Z4843,Z1266,Z1266⟩,⟨(R u43 Z2217 43),(R (R (R Z5420 u22 22) u87 87) u93 93),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2960,(R Z5732 u93 93),Z2960,Z2960⟩⟩,⟨⟨(R Z402 u88 88),(R Z4088 u100 100),(R Z7532 u94 94),(R Z402 u88 88)⟩,⟨(R (R Z1411 u75 75) u92 92),Z4949,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R Z2456 u64 64),(R Z5505 u22 22),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 Z3108 45),(R (R Z5809 u100 100) u112 112),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R (R Z4516 u32 32) u93 93),(R Z7695 u92 92),(R u16 (R u14 Z792 14) 16)⟩,⟨(R Z1781 u100 100),(R Z5015 u32 32),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨Z2651,(R Z5574 u87 87),Z2651,Z2651⟩,⟨Z3317,(R Z6586 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,Z7010,(R u65 Z66 65)⟩,⟨(R (R (R Z1090 u81 81) u87 87) u93 93),Z4787,(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,⟨Z2053,Z5360,Z2053,Z2053⟩,⟨(R Z2835 u87 87),(R Z5670 u32 32),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z283,Z3842,(R (R Z7424 u88 88) u92 92),Z283⟩,⟨Z1309,(R Z4860 u32 32),Z1309,Z1309⟩,⟨(R u43 Z2246 43),(R Z5442 u22 22),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2986,(R Z5750 u93 93),Z2986,Z2986⟩⟩,⟨⟨(R u14 Z477 14),(R Z4296 u112 112),(R (R Z7569 u88 88) u94 94),(R u14 Z477 14)⟩,⟨Z1468,(R Z4966 u87 87),Z1468,Z1468⟩,⟨(R u113 Z2515 113),(R (R Z5521 u87 87) u93 93),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3182 u64 64),Z5835,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z924,(R Z4576 u32 32),(R (R Z7738 u92 92) u94 94),Z924⟩,⟨Z1858,Z5032,Z1858,Z1858⟩,⟨Z2681,Z5594,Z2681,Z2681⟩,⟨Z3382,Z6779,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R (R Z7128 u92 92) u94 94),(R u65 Z130 65)⟩,⟨Z1151,(R Z4807 u22 22),Z1151,Z1151⟩,⟨Z2069,(R (R Z5377 u32 32) u112 112),Z2069,Z2069⟩,⟨(R Z2861 u64 64),Z5696,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z323,Z3878,(R Z7456 u94 94),Z323⟩,⟨Z1325,Z4877,Z1325,Z1325⟩,⟨(R u45 Z2310 45),(R (R Z5466 u22 22) u32 32),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3019 43),(R Z5766 u32 32),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4368 u22 22),(R Z7626 u64 64),(R u43 Z528 43)⟩,⟨Z1585,Z4983,Z1585,Z1585⟩,⟨(R u113 Z2551 113),(R (R Z5538 u87 87) u93 93),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3234 u64 64),Z5857,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z970,(R Z4632 u112 112),(R Z7776 u94 94),Z970⟩,⟨Z1939,(R Z5049 u112 112),Z1939,Z1939⟩,⟨Z2734,(R Z5613 u32 32),Z2734,Z2734⟩,⟨Z3489,(R (R Z6819 u88 88) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z178,Z3756,Z7200,Z178⟩,⟨Z1171,(R Z4824 u87 87),Z1171,Z1171⟩,⟨Z2175,(R Z5403 u112 112),Z2175,Z2175⟩,⟨(R Z2890 u88 88),(R (R (R Z5712 u32 32) u93 93) u112 112),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z363,Z4020,(R Z7509 u88 88),Z363⟩,⟨Z1364,(R Z4896 u112 112),Z1364,Z1364⟩,⟨(R u45 Z2331 45),(R Z5485 u22 22),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3076,(R (R Z5782 u32 32) u112 112),Z3076,Z3076⟩⟩,⟨⟨(R u45 Z637 45),Z4445,(R (R Z7658 u88 88) u94 94),(R u45 Z637 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z4999,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2602 113),(R (R (R Z5554 u87 87) u100 100) u112 112),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3263 u111 111),Z6007,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z996,Z4689,(R (R Z7795 u64 64) u94 94),Z996⟩,⟨Z1985,(R (R Z5322 u22 22) u112 112),Z1985,Z1985⟩,⟨Z2776,Z5636,Z2776,Z2776⟩,⟨Z3536,(R Z6851 u94 94),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3550,Z6863,(R u1 Z8 1)⟩,⟨Z1001,(R Z4704 u112 112),Z7809,Z1001⟩,⟨Z1993,(R Z5328 u87 87),Z1993,Z1993⟩,⟨Z2781,Z5641,Z2781,Z2781⟩⟩,⟨⟨(R Z189 u100 100),Z3762,(R (R Z7229 u88 88) u94 94),(R Z189 u100 100)⟩,⟨Z1208,(R Z4829 u100 100),Z1208,Z1208⟩,⟨Z2201,(R Z5408 u112 112),Z2201,Z2201⟩,⟨(R u113 Z2934 113),(R (R Z5718 u93 93) u100 100),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z369,Z4040,Z7516,Z369⟩,⟨Z1381,Z4902,Z1381,Z1381⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5492 u22 22),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3083,(R Z5790 u100 100),Z3083,Z3083⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4460,(R Z7664 u88 88),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1731,(R Z5004 u93 93),Z1731,Z1731⟩,⟨(R u113 Z2614 113),(R Z5560 u87 87),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3297,(R (R Z6457 u88 88) u94 94),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,(R Z6950 u94 94),(R u1 Z37 1)⟩,⟨(R Z1038 u88 88),(R Z4741 u32 32),(R Z7847 u64 64),(R Z1038 u88 88)⟩,⟨Z2035,Z5346,Z2035,Z2035⟩,⟨Z2810,(R Z5659 u93 93),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z231 65),Z3817,Z7278,(R u65 Z231 65)⟩,⟨Z1279,Z4848,Z1279,Z1279⟩,⟨(R u43 Z2225 43),(R (R Z5427 u22 22) u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2968,(R Z5737 u93 93),Z2968,Z2968⟩⟩,⟨⟨(R u1 Z414 1),Z4108,(R Z7537 u94 94),(R u1 Z414 1)⟩,⟨Z1421,(R Z4954 u22 22),Z1421,Z1421⟩,⟨(R u49 Z2496 49),(R (R Z5510 u87 87) u93 93),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 Z3134 109),(R Z5816 u100 100),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4544 u93 93),(R Z7702 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1801 43),(R Z5020 u32 32),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2663,(R (R Z5579 u87 87) u112 112),Z2663,Z2663⟩,⟨Z3325,(R (R Z6598 u64 64) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3658,(R Z7035 u64 64),(R u65 Z71 65)⟩,⟨Z1128,Z4793,Z1128,Z1128⟩,⟨Z2058,(R Z5365 u93 93),Z2058,Z2058⟩,⟨Z2840,(R Z5678 u100 100),Z2840,Z2840⟩⟩,⟨⟨(R Z294 u78 78),Z3860,(R Z7434 u92 92),(R Z294 u78 78)⟩,⟨Z1314,(R Z4865 u32 32),Z1314,Z1314⟩,⟨(R u43 Z2251 43),(R Z5453 u22 22),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2991,(R (R Z5755 u32 32) u100 100),Z2991,Z2991⟩⟩,⟨⟨Z495,(R (R Z4316 u22 22) u87 87),(R Z7592 u92 92),Z495⟩,⟨Z1488,(R Z4972 u87 87),Z1488,Z1488⟩,⟨(R u49 Z2524 49),(R (R Z5527 u87 87) u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3195,Z5842,Z3195,Z3195⟩⟩,⟨⟨(R Z932 u81 81),(R Z4588 u32 32),(R Z7756 u92 92),(R Z932 u81 81)⟩,⟨(R u45 Z1892 45),Z5038,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2700 49),(R Z5602 u93 93),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3417,Z6793,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z154,Z3712,(R Z7139 u94 94),Z154⟩,⟨Z1156,(R Z4812 u22 22),Z1156,Z1156⟩,⟨(R (R Z2096 u100 100) u112 112),(R Z5386 u100 100),(R (R Z2096 u100 100) u112 112),(R (R Z2096 u100 100) u112 112)⟩,⟨Z2868,(R Z5701 u112 112),Z2868,Z2868⟩⟩,⟨⟨(R u79 Z341 79),Z3883,(R Z7488 u64 64),(R u79 Z341 79)⟩,⟨Z1341,Z4885,Z1341,Z1341⟩,⟨(R u109 Z2316 109),(R (R Z5471 u22 22) u32 32),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3037 107),(R Z5771 u32 32),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4388 u87 87) u100 100),(R (R Z7646 u88 88) u92 92),(R u16 Z577 16)⟩,⟨Z1605,Z4988,Z1605,Z1605⟩,⟨(R u113 Z2556 113),(R (R Z5543 u32 32) u87 87),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3241,Z5862,Z3241,Z3241⟩⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R Z4656 u112 112),(R Z7782 u94 94),(R (R Z984 u81 81) u87 87)⟩,⟨Z1956,Z5054,Z1956,Z1956⟩,⟨(R Z2757 u22 22),(R (R Z5620 u100 100) u112 112),(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3498,(R (R Z6828 u64 64) u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,Z6872,(R u65 Z20 65)⟩,⟨Z1005,Z4712,Z7819,Z1005⟩,⟨Z2000,(R Z5332 u87 87),Z2000,Z2000⟩,⟨Z2786,(R Z5645 u112 112),Z2786,Z2786⟩⟩,⟨⟨(R Z193 u100 100),Z3769,(R (R Z7248 u92 92) u94 94),(R Z193 u100 100)⟩,⟨(R (R Z1223 u22 22) u32 32),Z4834,(R (R Z1223 u22 22) u32 32),(R (R Z1223 u22 22) u32 32)⟩,⟨Z2205,Z5412,Z2205,Z2205⟩,⟨Z2947,(R (R Z5722 u93 93) u100 100),Z2947,Z2947⟩⟩,⟨⟨Z376,(R Z4068 u87 87),(R Z7523 u92 92),Z376⟩,⟨Z1386,(R Z4941 u93 93),Z1386,Z1386⟩,⟨(R u109 Z2360 109),(R Z5497 u22 22),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3099,(R (R Z5802 u100 100) u112 112),Z3099,Z3099⟩⟩,⟨⟨(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111),(R Z4476 u32 32),(R (R Z7677 u64 64) u88 88),(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111)⟩,⟨Z1754,(R Z5008 u93 93),Z1754,Z1754⟩,⟨Z2628,(R (R Z5567 u87 87) u112 112),Z2628,Z2628⟩,⟨Z3305,(R Z6498 u94 94),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3604,(R (R Z6973 u88 88) u94 94),(R u1 Z42 1)⟩,⟨Z1042,Z4747,Z1042,Z1042⟩,⟨(R Z2046 u111 111),Z5350,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2816,(R (R Z5663 u32 32) u100 100),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R Z7399 u88 88),(R u65 Z239 65)⟩,⟨(R (R Z1301 u81 81) u93 93),(R Z4853 u93 93),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R u107 Z2232 107),(R (R Z5432 u22 22) u93 93),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2975,(R Z5741 u93 93),Z2975,Z2975⟩⟩,⟨⟨(R u65 Z449 65),(R Z4256 u22 22),Z7544,(R u65 Z449 65)⟩,⟨Z1428,(R Z4959 u22 22),Z1428,Z1428⟩,⟨(R u113 Z2506 113),(R Z5514 u87 87),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3145 109),Z5824,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z906 u22 22),(R Z4560 u32 32),(R Z7722 u64 64),(R Z906 u22 22)⟩,⟨(R Z1833 u100 100),(R Z5025 u100 100),(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨Z2672,(R Z5585 u87 87),Z2672,Z2672⟩,⟨Z3337,(R Z6722 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3670,Z7087,(R u1 Z100 1)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4797,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2062,(R Z5369 u93 93),Z2062,Z2062⟩,⟨Z2846,Z5687,Z2846,Z2846⟩⟩,⟨⟨(R Z298 u78 78),Z3866,(R (R Z7444 u92 92) u94 94),(R Z298 u78 78)⟩,⟨Z1318,(R Z4869 u100 100),Z1318,Z1318⟩,⟨(R u107 Z2278 107),(R (R (R Z5459 u22 22) u93 93) u112 112),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2996,(R (R Z5759 u32 32) u100 100),Z2996,Z2996⟩⟩,⟨⟨Z505,(R Z4348 u22 22),(R Z7600 u94 94),Z505⟩,⟨(R u14 Z1525 14),(R Z4976 u87 87),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u49 Z2528 49),(R Z5531 u87 87),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3206 u94 94),Z5850,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z941,(R (R Z4604 u100 100) u112 112),(R (R Z7768 u64 64) u92 92),Z941⟩,⟨(R u45 Z1905 45),(R Z5042 u112 112),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2714 113),(R Z5606 u93 93),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3455,Z6798,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z164,Z3719,(R Z7143 u94 94),Z164⟩,⟨Z1160,(R (R Z4816 u32 32) u87 87),Z1160,Z1160⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5391,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2874,Z5705,Z2874,Z2874⟩⟩,⟨⟨(R u16 Z355 16),Z3976,Z7498,(R u16 Z355 16)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z4889 u112 112),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 Z2324 109),(R (R (R Z5476 u22 22) u100 100) u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3045 107),(R Z5775 u32 32),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R (R Z612 u75 75) u80 80) u92 92),(R (R Z4404 u87 87) u112 112),(R (R (R Z7651 u64 64) u88 88) u92 92),(R (R (R Z612 u75 75) u80 80) u92 92)⟩,⟨(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R Z4992 u32 32),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2576 49),(R (R Z5547 u32 32) u87 87),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3250,(R Z5866 u112 112),Z3250,Z3250⟩⟩,⟨⟨Z989,Z4672,(R (R Z7786 u64 64) u94 94),Z989⟩,⟨Z1966,(R Z5315 u22 22),Z1966,Z1966⟩,⟨Z2769,Z5626,Z2769,Z2769⟩,⟨Z3506,(R Z6842 u92 92),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,Z6902,(R u65 Z25 65)⟩,⟨Z1009,Z4728,Z7833,Z1009⟩,⟨Z2020,(R Z5337 u87 87),Z2020,Z2020⟩,⟨Z2796,Z5649,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z201 1),Z3793,(R Z7257 u94 94),(R u1 Z201 1)⟩,⟨(R (R Z1227 u22 22) u32 32),(R Z4838 u93 93),(R (R Z1227 u22 22) u32 32),(R (R Z1227 u22 22) u32 32)⟩,⟨(R u43 Z2213 43),Z5417,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2957,(R (R Z5727 u93 93) u112 112),Z2957,Z2957⟩⟩,⟨⟨Z392,(R Z4081 u32 32),(R Z7529 u92 92),Z392⟩,⟨(R (R Z1407 u75 75) u92 92),Z4946,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5501 u22 22) u112 112),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3103 u92 92),(R Z5806 u100 100),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R (R u79 (R Z776 u75 75) 79) u111 111),(R Z4496 u112 112),(R (R Z7686 u64 64) u88 88),(R (R u79 (R Z776 u75 75) 79) u111 111)⟩,⟨(R Z1778 u100 100),(R (R Z5012 u32 32) u100 100),(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨Z2647,(R Z5571 u87 87),Z2647,Z2647⟩,⟨(R Z3314 u112 112),(R Z6569 u94 94),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R Z7004 u94 94),(R u65 Z63 65)⟩,⟨(R Z1064 u22 22),(R Z4784 u22 22),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z2050,Z5357,Z2050,Z2050⟩,⟨Z2827,(R (R Z5667 u32 32) u112 112),Z2827,Z2827⟩⟩,⟨⟨(R Z270 u22 22),Z3829,Z7405,(R Z270 u22 22)⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z4857 u93 93),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u43 Z2243 43),(R Z5439 u22 22),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2983,(R (R Z5745 u93 93) u112 112),Z2983,Z2983⟩⟩,⟨⟨(R u14 Z471 14),(R Z4276 u32 32),Z7558,(R u14 Z471 14)⟩,⟨(R Z1435 u32 32),(R Z4963 u22 22),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u113 Z2511 113),(R Z5518 u87 87),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3179 u64 64),(R Z5829 u112 112),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z921,(R (R Z4572 u32 32) u112 112),(R (R Z7735 u92 92) u94 94),Z921⟩,⟨Z1850,Z5029,Z1850,Z1850⟩,⟨(R Z2678 u100 100),Z5591,(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3357,(R Z6754 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R (R Z7117 u64 64) u88 88),(R u65 Z118 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z4803 u22 22) u32 32),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2066,(R (R Z5373 u32 32) u100 100),Z2066,Z2066⟩,⟨Z2853,(R Z5693 u112 112),Z2853,Z2853⟩⟩,⟨⟨Z316,Z3875,(R (R Z7452 u64 64) u92 92),Z316⟩,⟨Z1322,(R Z4873 u100 100),Z1322,Z1322⟩,⟨(R u45 Z2306 45),(R (R Z5463 u22 22) u93 93),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3005 43),(R (R Z5763 u32 32) u112 112),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4356 u22 22),(R (R Z7604 u64 64) u94 94),(R Z510 u78 78)⟩,⟨(R (R Z1541 u22 22) u32 32),(R Z4980 u93 93),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨(R u49 Z2532 49),(R (R Z5535 u87 87) u93 93),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3210 u94 94),(R Z5854 u112 112),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z958,(R Z4620 u100 100),(R Z7773 u94 94),Z958⟩,⟨(R u109 Z1925 109),Z5046,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2725 113),(R Z5610 u32 32),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3470,(R Z6806 u88 88),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z172,Z3735,Z7191,Z172⟩,⟨Z1165,(R (R Z4821 u87 87) u112 112),Z1165,Z1165⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5399,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2883,(R (R Z5709 u32 32) u93 93),Z2883,Z2883⟩⟩,⟨⟨Z360,(R Z4008 u93 93),(R Z7506 u88 88),Z360⟩,⟨Z1360,Z4893,Z1360,Z1360⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z5480 u22 22) u100 100),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R Z3073 u64 64),(R (R Z5779 u32 32) u112 112),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u92 92),(R Z4432 u32 32),(R (R Z7655 u88 88) u94 94),(R (R (R Z616 u75 75) u80 80) u92 92)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),Z4996,(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2590 49),(R (R Z5551 u87 87) u100 100),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R Z3260 u111 111),Z5872,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z993,Z4680,(R Z7791 u94 94),Z993⟩,⟨Z1982,(R Z5319 u22 22),Z1982,Z1982⟩,⟨Z2773,Z5632,Z2773,Z2773⟩,⟨Z3521,(R Z6848 u94 94),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3585,(R Z6916 u64 64),(R u65 Z32 65)⟩,⟨Z1025,(R Z4737 u87 87),Z7838,Z1025⟩,⟨Z2026,(R Z5342 u32 32),Z2026,Z2026⟩,⟨Z2806,(R (R Z5654 u93 93) u100 100),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z221 65),Z3810,(R (R Z7264 u64 64) u94 94),(R u65 Z221 65)⟩,⟨Z1267,(R Z4844 u112 112),Z1267,Z1267⟩,⟨(R u43 Z2220 43),(R (R (R Z5421 u22 22) u32 32) u87 87),(R u43 Z2220 43),(R u43 Z2220 43)⟩,⟨Z2962,(R (R Z5733 u93 93) u112 112),Z2962,Z2962⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4092,(R Z7533 u94 94),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1412 u75 75),Z4950,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u49 Z2490 49),(R Z5506 u22 22),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 Z3115 45),(R (R Z5810 u100 100) u112 112),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4520 u93 93) u100 100),(R (R Z7696 u64 64) u92 92),(R u16 Z795 16)⟩,⟨Z1782,(R (R Z5016 u32 32) u112 112),Z1782,Z1782⟩,⟨Z2653,(R Z5575 u87 87),Z2653,Z2653⟩,⟨Z3318,(R Z6589 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3652,(R Z7015 u64 64),(R u65 Z67 65)⟩,⟨(R (R Z1091 u81 81) u87 87),(R Z4788 u93 93),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z2054,Z5361,Z2054,Z2054⟩,⟨(R Z2836 u87 87),(R Z5671 u32 32),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z285,Z3849,(R (R Z7425 u88 88) u94 94),Z285⟩,⟨Z1310,(R Z4861 u32 32),Z1310,Z1310⟩,⟨(R u43 Z2247 43),(R (R Z5444 u22 22) u32 32),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2987,(R Z5751 u93 93),Z2987,Z2987⟩⟩,⟨⟨(R u14 Z478 14),Z4300,(R Z7572 u88 88),(R u14 Z478 14)⟩,⟨Z1471,(R Z4967 u87 87),Z1471,Z1471⟩,⟨(R u113 Z2516 113),(R (R Z5522 u32 32) u87 87),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3184 u64 64),(R Z5838 u112 112),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z926,(R Z4577 u32 32),(R (R Z7739 u92 92) u94 94),Z926⟩,⟨Z1859,Z5033,Z1859,Z1859⟩,⟨(R u49 Z2682 49),Z5595,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3385,(R Z6781 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3686,(R Z7132 u92 92),(R Z139 u75 75)⟩,⟨Z1152,(R (R Z4808 u22 22) u112 112),Z1152,Z1152⟩,⟨Z2078,(R Z5378 u32 32),Z2078,Z2078⟩,⟨(R Z2864 u64 64),Z5697,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u79 Z328 79),Z3879,(R Z7457 u94 94),(R u79 Z328 79)⟩,⟨Z1326,Z4879,Z1326,Z1326⟩,⟨(R u45 Z2311 45),(R (R Z5467 u22 22) u32 32),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3028 107),(R Z5767 u32 32),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4372 u87 87),(R (R Z7633 u88 88) u92 92),(R u43 Z532 43)⟩,⟨Z1587,Z4984,Z1587,Z1587⟩,⟨(R u113 Z2552 113),(R (R Z5539 u87 87) u93 93),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3235 u64 64),Z5858,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z971,Z4636,(R Z7777 u94 94),Z971⟩,⟨Z1943,(R Z5050 u112 112),Z1943,Z1943⟩,⟨Z2736,(R Z5614 u32 32),Z2736,Z2736⟩,⟨Z3491,(R (R Z6820 u88 88) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z179,Z3758,(R Z7205 u92 92),Z179⟩,⟨Z1172,(R Z4825 u87 87),Z1172,Z1172⟩,⟨Z2176,Z5404,Z2176,Z2176⟩,⟨(R Z2892 u88 88),(R (R Z5713 u32 32) u93 93),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z365,Z4024,(R Z7510 u88 88),Z365⟩,⟨Z1365,(R Z4897 u112 112),Z1365,Z1365⟩,⟨(R u45 Z2332 45),(R Z5487 u22 22),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3077 u64 64),(R Z5783 u32 32),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u109 (R u79 Z657 79) 109),Z4447,(R (R (R Z7659 u64 64) u88 88) u94 94),(R u109 (R u79 Z657 79) 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5000,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z5555 u87 87) u100 100),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3291,(R Z6133 u94 94),Z3291,Z3291⟩⟩,⟨⟨Z997,Z4691,(R (R Z7796 u64 64) u94 94),Z997⟩,⟨Z1988,(R Z5323 u22 22),Z1988,Z1988⟩,⟨Z2777,Z5637,Z2777,Z2777⟩,⟨Z3540,(R Z6852 u94 94),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3551,Z6869,(R u1 Z9 1)⟩,⟨Z1002,(R Z4705 u112 112),Z7812,Z1002⟩,⟨Z1994,(R (R Z5329 u87 87) u93 93),Z1994,Z1994⟩,⟨Z2782,Z5642,Z2782,Z2782⟩⟩,⟨⟨(R Z190 u100 100),Z3763,(R Z7238 u92 92),(R Z190 u100 100)⟩,⟨Z1211,Z4831,Z1211,Z1211⟩,⟨Z2202,(R Z5409 u112 112),Z2202,Z2202⟩,⟨(R u113 Z2937 113),(R (R Z5719 u93 93) u100 100),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z370 16),Z4044,Z7519,(R u16 Z370 16)⟩,⟨Z1382,Z4903,Z1382,Z1382⟩,⟨(R u45 Z2337 45),(R Z5493 u22 22),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3089,(R Z5792 u100 100),Z3089,Z3089⟩⟩,⟨⟨(R u14 Z688 14),Z4464,(R Z7673 u88 88),(R u14 Z688 14)⟩,⟨Z1742,(R Z5005 u93 93),Z1742,Z1742⟩,⟨(R u113 Z2616 113),(R (R Z5561 u87 87) u112 112),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3299,(R (R Z6458 u88 88) u94 94),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,Z6951,(R u1 Z38 1)⟩,⟨(R Z1039 u92 92),(R Z4742 u100 100),(R Z7850 u64 64),(R Z1039 u92 92)⟩,⟨Z2041,(R Z5347 u112 112),Z2041,Z2041⟩,⟨Z2811,(R Z5660 u93 93),Z2811,Z2811⟩⟩,⟨⟨(R u65 Z232 65),Z3818,Z7279,(R u65 Z232 65)⟩,⟨Z1283,(R (R Z4849 u32 32) u93 93),Z1283,Z1283⟩,⟨(R u107 Z2226 107),(R (R Z5428 u22 22) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2970,(R (R Z5738 u93 93) u112 112),Z2970,Z2970⟩⟩,⟨⟨Z429,Z4112,(R (R Z7538 u64 64) u94 94),Z429⟩,⟨Z1422,(R (R Z4955 u22 22) u93 93),Z1422,Z1422⟩,⟨(R u49 Z2497 49),(R (R Z5511 u32 32) u87 87),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u109 Z3137 109),Z5817,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4548 u93 93),(R Z7703 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1802 43),(R Z5021 u100 100),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2665,(R (R Z5580 u87 87) u112 112),Z2665,Z2665⟩,⟨Z3327,(R (R Z6599 u64 64) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3661,(R Z7073 u94 94),Z88⟩,⟨Z1131,(R Z4794 u112 112),Z1131,Z1131⟩,⟨Z2059,(R Z5366 u93 93),Z2059,Z2059⟩,⟨Z2841,Z5681,Z2841,Z2841⟩⟩,⟨⟨(R Z295 u78 78),Z3861,(R Z7435 u94 94),(R Z295 u78 78)⟩,⟨Z1315,(R Z4866 u32 32),Z1315,Z1315⟩,⟨(R u43 Z2252 43),(R (R (R Z5454 u22 22) u32 32) u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2993,(R (R (R Z5756 u32 32) u100 100) u112 112),Z2993,Z2993⟩⟩,⟨⟨Z499,(R (R Z4328 u22 22) u93 93),(R Z7594 u92 92),Z499⟩,⟨Z1489,(R Z4973 u87 87),Z1489,Z1489⟩,⟨(R u49 Z2525 49),(R Z5528 u87 87),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3196,(R Z5844 u112 112),Z3196,Z3196⟩⟩,⟨⟨(R Z933 u81 81),(R Z4592 u100 100),(R Z7760 u92 92),(R Z933 u81 81)⟩,⟨(R u45 Z1898 45),Z5039,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2708 113),(R (R Z5603 u93 93) u112 112),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3434,(R Z6794 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z160,Z3713,(R Z7140 u94 94),Z160⟩,⟨Z1157,(R Z4813 u87 87),Z1157,Z1157⟩,⟨(R (R Z2097 u100 100) u112 112),(R Z5387 u100 100),(R (R Z2097 u100 100) u112 112),(R (R Z2097 u100 100) u112 112)⟩,⟨Z2869,Z5702,Z2869,Z2869⟩⟩,⟨⟨(R u79 Z344 79),Z3884,(R Z7489 u88 88),(R u79 Z344 79)⟩,⟨Z1342,Z4886,Z1342,Z1342⟩,⟨(R u109 Z2317 109),(R (R Z5472 u22 22) u32 32),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3041 107),(R Z5772 u32 32),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4396 u87 87),(R (R Z7647 u88 88) u92 92),(R u16 Z582 16)⟩,⟨(R u79 Z1608 79),Z4989,(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨(R u113 Z2557 113),(R (R Z5544 u32 32) u87 87),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3242,(R Z5863 u112 112),Z3242,Z3242⟩⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z4660,(R Z7783 u94 94),(R (R Z985 u81 81) u87 87)⟩,⟨Z1959,Z5055,Z1959,Z1959⟩,⟨(R Z2759 u22 22),(R Z5622 u100 100),(R Z2759 u22 22),(R Z2759 u22 22)⟩,⟨Z3500,(R Z6829 u92 92),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R Z6873 u64 64),(R u65 Z21 65)⟩,⟨Z1006,Z4716,(R Z7822 u64 64),Z1006⟩,⟨Z2006,(R Z5333 u87 87),Z2006,Z2006⟩,⟨Z2787,(R Z5646 u112 112),Z2787,Z2787⟩⟩,⟨⟨Z194,Z3773,(R Z7254 u92 92),Z194⟩,⟨(R Z1224 u22 22),Z4835,(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨Z2206,Z5414,Z2206,Z2206⟩,⟨Z2949,(R (R Z5723 u93 93) u100 100),Z2949,Z2949⟩⟩,⟨⟨Z380,Z4072,(R Z7525 u92 92),Z380⟩,⟨Z1397,(R Z4942 u32 32),Z1397,Z1397⟩,⟨(R u109 Z2361 109),(R Z5498 u22 22),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3100 u92 92),(R Z5803 u100 100),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111),(R Z4480 u100 100),(R Z7678 u88 88),(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111)⟩,⟨Z1756,(R Z5009 u93 93),Z1756,Z1756⟩,⟨Z2635,(R Z5568 u87 87),Z2635,Z2635⟩,⟨Z3308,Z6511,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3608,(R (R Z6992 u92 92) u94 94),(R u1 Z43 1)⟩,⟨Z1056,Z4748,Z1056,Z1056⟩,⟨(R Z2047 u111 111),Z5351,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2818,(R Z5664 u32 32),Z2818,Z2818⟩⟩,⟨⟨Z244,Z3825,(R Z7401 u92 92),Z244⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z4854 u93 93) u112 112),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u107 Z2238 107),(R (R Z5433 u22 22) u32 32),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2976,(R Z5742 u93 93),Z2976,Z2976⟩⟩,⟨⟨(R Z455 u75 75),Z4264,(R Z7545 u64 64),(R Z455 u75 75)⟩,⟨Z1429,(R Z4960 u22 22),Z1429,Z1429⟩,⟨(R u113 Z2507 113),(R Z5515 u87 87),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3153 u93 93),Z5825,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z907,(R Z4564 u32 32),(R Z7726 u64 64),Z907⟩,⟨Z1843,(R Z5026 u100 100),Z1843,Z1843⟩,⟨(R Z2675 u100 100),(R Z5586 u87 87),(R Z2675 u100 100),(R Z2675 u100 100)⟩,⟨Z3351,Z6725,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3671,Z7092,(R u1 Z104 1)⟩,⟨(R Z1144 u88 88),Z4798,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2063,(R Z5370 u93 93),Z2063,Z2063⟩,⟨Z2847,(R Z5688 u112 112),Z2847,Z2847⟩⟩,⟨⟨(R Z299 u78 78),Z3868,(R Z7447 u92 92),(R Z299 u78 78)⟩,⟨Z1319,(R Z4870 u100 100),Z1319,Z1319⟩,⟨(R (R Z2294 u100 100) u112 112),(R (R Z5460 u22 22) u93 93),(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨Z2997,(R (R Z5760 u32 32) u100 100),Z2997,Z2997⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4349 u22 22) u112 112),(R Z7601 u94 94),(R Z506 u78 78)⟩,⟨Z1526,(R Z4977 u87 87),Z1526,Z1526⟩,⟨(R u49 Z2529 49),(R (R (R Z5532 u32 32) u87 87) u93 93),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3207 u94 94),Z5851,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z945,(R Z4608 u100 100),(R Z7770 u94 94),Z945⟩,⟨Z1913,Z5043,Z1913,Z1913⟩,⟨(R u113 Z2718 113),(R Z5607 u93 93),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3456,Z6800,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z165,Z3722,(R (R Z7144 u64 64) u94 94),Z165⟩,⟨Z1161,(R (R Z4817 u87 87) u100 100),Z1161,Z1161⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5392 u112 112),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2877,Z5706,Z2877,Z2877⟩⟩,⟨⟨Z356,(R Z3996 u87 87),(R Z7501 u88 88),Z356⟩,⟨(R (R Z1355 u92 92) u94 94),Z4890,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2325 109),(R (R Z5477 u22 22) u100 100),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3047,(R Z5776 u32 32),Z3047,Z3047⟩⟩,⟨⟨(R (R Z613 u75 75) u80 80),(R Z4408 u87 87),(R (R Z7652 u88 88) u94 94),(R (R Z613 u75 75) u80 80)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R Z4993 u100 100),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2578 49),(R (R Z5548 u32 32) u87 87),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3252,(R Z5867 u112 112),Z3252,Z3252⟩⟩,⟨⟨Z990,(R Z4673 u112 112),(R Z7787 u94 94),Z990⟩,⟨Z1967,(R (R Z5316 u22 22) u93 93),Z1967,Z1967⟩,⟨Z2770,(R Z5627 u112 112),Z2770,Z2770⟩,⟨Z3512,(R Z6843 u92 92),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,Z6903,(R u65 Z27 65)⟩,⟨Z1014,Z4732,Z7834,Z1014⟩,⟨Z2021,(R Z5339 u87 87),Z2021,Z2021⟩,⟨Z2797,Z5651,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z206 1),Z3795,(R Z7260 u94 94),(R u1 Z206 1)⟩,⟨Z1254,(R Z4839 u32 32),Z1254,Z1254⟩,⟨(R u43 Z2214 43),(R (R Z5418 u22 22) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2958,(R Z5730 u93 93),Z2958,Z2958⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4083 u32 32),(R (R Z7530 u64 64) u92 92),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z4947 u112 112),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5502 u22 22) u112 112),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3104 u92 92),(R (R Z5807 u100 100) u112 112),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4500,(R (R Z7688 u92 92) u94 94),(R u16 (R u14 Z788 14) 16)⟩,⟨(R Z1779 u100 100),(R Z5013 u32 32),(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨Z2648,(R (R Z5572 u87 87) u112 112),Z2648,Z2648⟩,⟨(R Z3315 u112 112),(R Z6573 u94 94),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R Z7005 u94 94),(R u65 Z64 65)⟩,⟨(R Z1065 u22 22),(R Z4785 u87 87),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2051,(R Z5358 u112 112),Z2051,Z2051⟩,⟨Z2830,(R Z5668 u32 32),Z2830,Z2830⟩⟩,⟨⟨Z276,Z3830,Z7406,Z276⟩,⟨Z1307,(R Z4858 u93 93),Z1307,Z1307⟩,⟨(R u43 Z2244 43),(R Z5440 u22 22),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2984,(R (R Z5746 u93 93) u112 112),Z2984,Z2984⟩⟩,⟨⟨(R u14 Z472 14),(R Z4280 u100 100),(R Z7560 u64 64),(R u14 Z472 14)⟩,⟨(R Z1436 u32 32),(R Z4964 u22 22),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u113 Z2512 113),(R Z5519 u87 87),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3180 u64 64),(R Z5830 u112 112),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z922,(R Z4573 u32 32),(R (R Z7736 u92 92) u94 94),Z922⟩,⟨Z1853,Z5030,Z1853,Z1853⟩,⟨(R Z2679 u100 100),Z5592,(R Z2679 u100 100),(R Z2679 u100 100)⟩,⟨Z3359,(R Z6755 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3682,(R Z7119 u94 94),(R u65 Z126 65)⟩,⟨Z1149,(R (R Z4804 u22 22) u100 100),Z1149,Z1149⟩,⟨Z2067,(R Z5374 u32 32),Z2067,Z2067⟩,⟨Z2856,Z5694,Z2856,Z2856⟩⟩,⟨⟨Z319,Z3876,(R Z7453 u94 94),Z319⟩,⟨Z1323,(R Z4874 u100 100),Z1323,Z1323⟩,⟨(R u45 Z2307 45),(R (R (R Z5464 u22 22) u32 32) u100 100),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3009 43),(R Z5764 u32 32),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4360 u22 22),Z7606,(R Z511 u78 78)⟩,⟨Z1572,(R Z4981 u32 32),Z1572,Z1572⟩,⟨(R u113 Z2549 113),(R (R Z5536 u87 87) u93 93),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3211,(R Z5855 u112 112),Z3211,Z3211⟩⟩,⟨⟨Z959,Z4624,(R Z7774 u94 94),Z959⟩,⟨(R u109 Z1930 109),(R Z5047 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),(R Z5611 u32 32),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3472,Z6810,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z173,Z3737,(R Z7192 u92 92),Z173⟩,⟨Z1167,(R Z4822 u87 87),Z1167,Z1167⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5400,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2888 u88 88),(R (R Z5710 u32 32) u93 93),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4012 u32 32),(R Z7507 u88 88),(R u16 Z361 16)⟩,⟨Z1362,(R Z4894 u112 112),Z1362,Z1362⟩,⟨Z2329,(R Z5482 u22 22),Z2329,Z2329⟩,⟨(R Z3074 u64 64),(R (R Z5780 u32 32) u112 112),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z618,(R Z4436 u100 100),(R (R Z7656 u88 88) u94 94),Z618⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R Z4997 u112 112),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2591 49),(R (R Z5552 u87 87) u100 100),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R Z3261 u111 111),Z6005,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z994,Z4684,(R Z7792 u94 94),Z994⟩,⟨Z1983,(R Z5320 u22 22),Z1983,Z1983⟩,⟨Z2774,(R Z5633 u112 112),Z2774,Z2774⟩,⟨Z3524,(R Z6849 u94 94),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3587,(R Z6937 u94 94),(R (R u65 Z34 65) u81 81)⟩,⟨Z1031,Z4738,(R Z7839 u64 64),Z1031⟩,⟨Z2028,(R Z5343 u100 100),Z2028,Z2028⟩,⟨Z2807,(R Z5656 u93 93),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z225 65),Z3811,Z7269,(R u65 Z225 65)⟩,⟨Z1275,Z4845,Z1275,Z1275⟩,⟨(R u43 Z2222 43),(R (R (R Z5422 u22 22) u87 87) u100 100),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2963,(R Z5734 u93 93),Z2963,Z2963⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4096,(R Z7534 u94 94),(R (R Z404 u80 80) u88 88)⟩,⟨Z1415,Z4951,Z1415,Z1415⟩,⟨(R u49 Z2491 49),(R Z5507 u22 22),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u45 Z3121 45),(R Z5811 u100 100),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R u16 (R Z802 u15 15) 16) u32 32),(R Z4528 u93 93),(R Z7697 u94 94),(R (R u16 (R Z802 u15 15) 16) u32 32)⟩,⟨Z1784,(R Z5017 u32 32),Z1784,Z1784⟩,⟨Z2654,(R Z5576 u87 87),Z2654,Z2654⟩,⟨Z3320,(R Z6590 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3653,Z7022,(R u65 Z68 65)⟩,⟨(R (R Z1093 u81 81) u93 93),(R Z4789 u32 32),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z2055,Z5362,Z2055,Z2055⟩,⟨(R Z2837 u87 87),(R Z5674 u100 100),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z286,Z3854,(R Z7428 u88 88),Z286⟩,⟨Z1311,(R Z4862 u32 32),Z1311,Z1311⟩,⟨(R u43 Z2248 43),(R (R Z5449 u22 22) u112 112),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2988,(R Z5752 u93 93),Z2988,Z2988⟩⟩,⟨⟨Z483,Z4304,(R Z7579 u94 94),Z483⟩,⟨Z1474,(R (R Z4968 u87 87) u93 93),Z1474,Z1474⟩,⟨(R u113 Z2518 113),(R (R Z5523 u87 87) u100 100),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3185,Z5839,Z3185,Z3185⟩⟩,⟨⟨Z927,(R Z4579 u32 32),(R (R (R Z7740 u64 64) u92 92) u94 94),Z927⟩,⟨Z1862,Z5034,Z1862,Z1862⟩,⟨(R u49 Z2687 49),Z5596,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3388,(R Z6784 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3707,(R Z7134 u92 92),Z141⟩,⟨Z1153,(R Z4809 u22 22),Z1153,Z1153⟩,⟨Z2079,(R Z5379 u32 32),Z2079,Z2079⟩,⟨(R Z2865 u64 64),(R Z5698 u112 112),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u79 Z331 79),Z3880,(R Z7458 u94 94),(R u79 Z331 79)⟩,⟨Z1327,Z4881,Z1327,Z1327⟩,⟨(R u45 Z2312 45),(R (R (R Z5468 u22 22) u32 32) u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3031 107),(R Z5768 u32 32),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z565,(R Z4376 u87 87),(R (R Z7634 u88 88) u94 94),Z565⟩,⟨Z1590,Z4985,Z1590,Z1590⟩,⟨(R u113 Z2553 113),(R (R Z5540 u87 87) u93 93),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3236 u64 64),Z5859,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z972,Z4640,(R Z7778 u94 94),Z972⟩,⟨Z1946,Z5051,Z1946,Z1946⟩,⟨Z2745,(R Z5615 u32 32),Z2745,Z2745⟩,⟨Z3493,(R Z6821 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z181,Z3759,(R Z7206 u94 94),Z181⟩,⟨Z1173,Z4826,Z1173,Z1173⟩,⟨Z2177,Z5405,Z2177,Z2177⟩,⟨Z2893,(R (R Z5714 u32 32) u93 93),Z2893,Z2893⟩⟩,⟨⟨Z366,Z4028,(R (R Z7511 u64 64) u88 88),Z366⟩,⟨Z1368,Z4898,Z1368,Z1368⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5488 u22 22),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3078 u64 64),(R Z5786 u32 32),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R Z4449 u112 112),(R Z7661 u88 88),(R u109 (R u79 Z659 79) 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5001,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2604 113),(R (R Z5556 u87 87) u100 100),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3292,(R Z6354 u88 88),Z3292,Z3292⟩⟩,⟨⟨Z998,Z4692,(R Z7802 u64 64),Z998⟩,⟨Z1990,(R Z5324 u22 22),Z1990,Z1990⟩,⟨Z2778,(R Z5638 u112 112),Z2778,Z2778⟩,⟨Z3545,(R Z6853 u94 94),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3555,Z6870,(R u1 Z18 1)⟩,⟨Z1003,(R Z4707 u112 112),(R Z7816 u64 64),Z1003⟩,⟨Z1995,(R (R Z5330 u32 32) u87 87),Z1995,Z1995⟩,⟨Z2783,(R Z5643 u112 112),Z2783,Z2783⟩⟩,⟨⟨(R Z191 u100 100),Z3764,(R Z7239 u94 94),(R Z191 u100 100)⟩,⟨Z1220,Z4832,Z1220,Z1220⟩,⟨Z2203,(R Z5410 u112 112),Z2203,Z2203⟩,⟨Z2942,(R (R (R Z5720 u93 93) u100 100) u112 112),Z2942,Z2942⟩⟩,⟨⟨Z372,Z4048,(R Z7521 u64 64),Z372⟩,⟨Z1383,(R Z4937 u22 22),Z1383,Z1383⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5494 u22 22) u112 112),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3090,(R Z5796 u100 100),Z3090,Z3090⟩⟩,⟨⟨(R u14 Z696 14),Z4468,(R Z7674 u88 88),(R u14 Z696 14)⟩,⟨Z1746,(R Z5006 u93 93),Z1746,Z1746⟩,⟨(R u113 Z2617 113),(R Z5565 u87 87),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3301,(R Z6470 u88 88),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R Z6958 u64 64),(R u1 Z39 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4745,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z2043 u111 111),Z5348,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2812,(R Z5661 u93 93),Z2812,Z2812⟩⟩,⟨⟨(R u65 Z233 65),Z3820,(R Z7286 u64 64),(R u65 Z233 65)⟩,⟨Z1284,(R (R Z4850 u93 93) u100 100),Z1284,Z1284⟩,⟨(R u107 Z2228 107),(R (R Z5429 u22 22) u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2971,(R Z5739 u93 93),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z437 65),Z4116,Z7540,(R u65 Z437 65)⟩,⟨Z1423,(R (R Z4956 u22 22) u32 32),Z1423,Z1423⟩,⟨(R u49 Z2499 49),(R (R Z5512 u87 87) u100 100),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 Z3139 109),Z5819,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z904 u22 22),(R Z4552 u93 93),(R (R Z7704 u64 64) u94 94),(R Z904 u22 22)⟩,⟨(R u107 Z1827 107),(R Z5023 u100 100),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2667,(R Z5582 u87 87),Z2667,Z2667⟩,⟨Z3328,(R Z6626 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3665,(R Z7085 u92 92),(R u1 Z89 1)⟩,⟨Z1140,Z4795,Z1140,Z1140⟩,⟨Z2060,(R Z5367 u93 93),Z2060,Z2060⟩,⟨Z2843,(R Z5682 u112 112),Z2843,Z2843⟩⟩,⟨⟨Z296,Z3862,Z7442,Z296⟩,⟨Z1316,(R Z4867 u32 32),Z1316,Z1316⟩,⟨(R u107 Z2271 107),(R (R (R Z5455 u22 22) u93 93) u100 100),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2994,(R (R Z5757 u32 32) u100 100),Z2994,Z2994⟩⟩,⟨⟨Z500,(R (R Z4332 u22 22) u32 32),(R Z7597 u94 94),Z500⟩,⟨Z1490,(R (R Z4974 u87 87) u112 112),Z1490,Z1490⟩,⟨(R u49 Z2526 49),(R Z5529 u87 87),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3201,(R Z5845 u112 112),Z3201,Z3201⟩⟩,⟨⟨(R Z934 u81 81),(R Z4596 u100 100),(R Z7761 u92 92),(R Z934 u81 81)⟩,⟨(R u45 Z1899 45),Z5040,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2712 113),(R Z5604 u93 93),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3451,(R Z6796 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z161,Z3715,(R Z7141 u94 94),Z161⟩,⟨Z1158,(R Z4814 u87 87),Z1158,Z1158⟩,⟨(R (R Z2100 u100 100) u112 112),(R Z5388 u100 100),(R (R Z2100 u100 100) u112 112),(R (R Z2100 u100 100) u112 112)⟩,⟨Z2871,Z5703,Z2871,Z2871⟩⟩,⟨⟨(R Z349 u87 87),Z3885,(R Z7491 u92 92),(R Z349 u87 87)⟩,⟨Z1343,Z4887,Z1343,Z1343⟩,⟨(R u109 Z2322 109),(R (R Z5474 u22 22) u100 100),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3042 107),(R Z5773 u32 32),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z589,(R (R Z4401 u87 87) u112 112),(R (R Z7649 u88 88) u92 92),Z589⟩,⟨(R u79 Z1617 79),Z4990,(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u113 Z2558 113),(R (R Z5545 u32 32) u87 87),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3244,(R Z5864 u112 112),Z3244,Z3244⟩⟩,⟨⟨(R Z986 u81 81),Z4664,(R Z7784 u94 94),(R Z986 u81 81)⟩,⟨Z1962,Z5056,Z1962,Z1962⟩,⟨Z2762,(R Z5623 u100 100),Z2762,Z2762⟩,⟨Z3501,Z6833,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R Z6882 u64 64),(R u65 Z23 65)⟩,⟨Z1007,Z4720,(R Z7826 u64 64),Z1007⟩,⟨Z2017,(R (R Z5335 u87 87) u112 112),Z2017,Z2017⟩,⟨Z2792,Z5647,Z2792,Z2792⟩⟩,⟨⟨(R u1 Z195 1),Z3774,(R Z7255 u92 92),(R u1 Z195 1)⟩,⟨(R (R Z1225 u22 22) u32 32),Z4836,(R (R Z1225 u22 22) u32 32),(R (R Z1225 u22 22) u32 32)⟩,⟨(R u43 Z2210 43),Z5415,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2953,(R (R Z5724 u93 93) u100 100),Z2953,Z2953⟩⟩,⟨⟨Z383,Z4076,(R Z7526 u92 92),Z383⟩,⟨Z1399,Z4944,Z1399,Z1399⟩,⟨(R u109 Z2363 109),(R (R Z5499 u22 22) u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3101 u92 92),(R Z5804 u100 100),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R (R (R u79 Z774 79) u80 80) u111 111),Z4488,(R Z7679 u88 88),(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨Z1774,(R Z5010 u93 93),Z1774,Z1774⟩,⟨Z2645,(R Z5569 u87 87),Z2645,Z2645⟩,⟨(R Z3311 u112 112),(R Z6530 u64 64),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R Z7001 u94 94),(R u1 Z45 1)⟩,⟨Z1057,Z4749,Z1057,Z1057⟩,⟨(R Z2048 u111 111),(R Z5352 u93 93),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2819,(R Z5665 u32 32),Z2819,Z2819⟩⟩,⟨⟨Z247,Z3826,(R Z7402 u94 94),Z247⟩,⟨(R Z1304 u81 81),(R Z4855 u93 93),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u111 111),(R (R Z5434 u22 22) u100 100),(R (R u107 (R Z2241 u75 75) 107) u111 111),(R (R u107 (R Z2241 u75 75) 107) u111 111)⟩,⟨Z2978,(R (R Z5743 u93 93) u112 112),Z2978,Z2978⟩⟩,⟨⟨Z459,Z4268,Z7552,Z459⟩,⟨Z1433,(R (R Z4961 u22 22) u112 112),Z1433,Z1433⟩,⟨(R u113 Z2508 113),(R (R Z5516 u87 87) u112 112),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3158,Z5826,Z3158,Z3158⟩⟩,⟨⟨(R Z908 u22 22),(R Z4568 u32 32),(R Z7732 u64 64),(R Z908 u22 22)⟩,⟨Z1847,(R Z5027 u100 100),Z1847,Z1847⟩,⟨Z2676,(R Z5587 u93 93),Z2676,Z2676⟩,⟨Z3352,(R Z6739 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R Z7098 u94 94),(R u65 Z115 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z4799 u22 22) u87 87),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2064,(R Z5371 u93 93),Z2064,Z2064⟩,⟨Z2850,Z5689,Z2850,Z2850⟩⟩,⟨⟨Z300,Z3873,(R Z7448 u92 92),Z300⟩,⟨Z1320,(R (R Z4871 u100 100) u112 112),Z1320,Z1320⟩,⟨(R u45 Z2299 45),(R (R Z5461 u22 22) u93 93),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2998,(R Z5761 u32 32),Z2998,Z2998⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4351 u22 22) u112 112),(R Z7602 u94 94),(R Z507 u78 78)⟩,⟨(R u14 Z1529 14),(R Z4978 u87 87),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u49 Z2530 49),(R (R (R Z5533 u87 87) u93 93) u100 100),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3208 u94 94),Z5852,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z956,(R Z4612 u100 100),(R Z7771 u94 94),Z956⟩,⟨(R u109 Z1918 109),Z5044,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2719 113),(R (R Z5608 u32 32) u100 100),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3458,Z6801,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z166,Z3724,(R Z7162 u64 64),Z166⟩,⟨Z1162,(R Z4819 u87 87),Z1162,Z1162⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5394,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2878,Z5707,Z2878,Z2878⟩⟩,⟨⟨Z357,Z4000,(R (R Z7502 u88 88) u92 92),Z357⟩,⟨(R (R Z1356 u92 92) u94 94),Z4891,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2326 109),(R (R Z5478 u22 22) u100 100),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3052,(R Z5777 u32 32),Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u92 92),(R Z4412 u87 87),(R (R Z7653 u88 88) u94 94),(R (R (R Z614 u75 75) u80 80) u92 92)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z4994,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2579 49),(R (R Z5549 u32 32) u87 87),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3255,(R Z5868 u112 112),Z3255,Z3255⟩⟩,⟨⟨Z991,(R Z4675 u112 112),(R Z7788 u94 94),Z991⟩,⟨Z1969,(R (R Z5317 u22 22) u32 32),Z1969,Z1969⟩,⟨Z2771,Z5630,Z2771,Z2771⟩,⟨Z3517,(R Z6846 u92 92),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3581,(R Z6905 u88 88),(R u65 Z28 65)⟩,⟨Z1018,Z4735,Z7835,Z1018⟩,⟨Z2022,Z5340,Z2022,Z2022⟩,⟨Z2803,Z5652,Z2803,Z2803⟩⟩,⟨⟨(R u1 Z211 1),Z3799,(R Z7261 u94 94),(R u1 Z211 1)⟩,⟨Z1255,(R Z4840 u100 100),Z1255,Z1255⟩,⟨(R u43 Z2216 43),(R (R Z5419 u22 22) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2959,(R Z5731 u93 93),Z2959,Z2959⟩⟩,⟨⟨(R Z401 u80 80),(R Z4084 u32 32),(R Z7531 u94 94),(R Z401 u80 80)⟩,⟨(R (R Z1410 u75 75) u92 92),Z4948,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5503 u22 22),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3105,(R (R Z5808 u100 100) u112 112),Z3105,Z3105⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4512,(R Z7691 u92 92),(R u16 (R u14 Z790 14) 16)⟩,⟨(R Z1780 u100 100),(R Z5014 u32 32),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨Z2650,(R Z5573 u87 87),Z2650,Z2650⟩,⟨(R Z3316 u112 112),(R Z6585 u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R (R Z7008 u64 64) u94 94),(R u65 Z65 65)⟩,⟨(R (R (R Z1089 u81 81) u87 87) u93 93),Z4786,(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,⟨Z2052,Z5359,Z2052,Z2052⟩,⟨Z2834,(R Z5669 u32 32),Z2834,Z2834⟩⟩,⟨⟨Z277,Z3831,(R Z7410 u64 64),Z277⟩,⟨Z1308,(R (R Z4859 u32 32) u100 100),Z1308,Z1308⟩,⟨(R u43 Z2245 43),(R Z5441 u22 22),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2985,(R Z5747 u93 93),Z2985,Z2985⟩⟩,⟨⟨Z475,Z4292,(R Z7565 u64 64),Z475⟩,⟨(R Z1439 u32 32),(R Z4965 u22 22),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u113 Z2513 113),(R Z5520 u87 87),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3181 u64 64),(R Z5831 u112 112),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z923,(R Z4575 u32 32),(R (R Z7737 u92 92) u94 94),Z923⟩,⟨Z1856,(R Z5031 u112 112),Z1856,Z1856⟩,⟨(R Z2680 u100 100),(R Z5593 u112 112),(R Z2680 u100 100),(R Z2680 u100 100)⟩,⟨Z3373,Z6758,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3683,Z7125,(R u65 Z127 65)⟩,⟨Z1150,(R Z4806 u22 22),Z1150,Z1150⟩,⟨Z2068,(R Z5376 u32 32),Z2068,Z2068⟩,⟨Z2859,Z5695,Z2859,Z2859⟩⟩,⟨⟨(R Z321 u15 15),Z3877,(R Z7455 u94 94),(R Z321 u15 15)⟩,⟨Z1324,(R Z4875 u100 100),Z1324,Z1324⟩,⟨(R u45 Z2309 45),(R (R Z5465 u22 22) u32 32),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3018 43),(R Z5765 u32 32),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4364 u22 22),Z7624,(R u43 Z522 43)⟩,⟨Z1583,(R Z4982 u100 100),Z1583,Z1583⟩,⟨(R u113 Z2550 113),(R (R (R Z5537 u87 87) u93 93) u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3232 u64 64),(R Z5856 u112 112),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z960,Z4628,(R (R Z7775 u64 64) u94 94),Z960⟩,⟨(R u109 Z1931 109),(R Z5048 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2731,(R (R Z5612 u32 32) u112 112),Z2731,Z2731⟩,⟨Z3488,Z6812,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z175,Z3739,(R Z7193 u94 94),Z175⟩,⟨Z1170,(R Z4823 u87 87),Z1170,Z1170⟩,⟨Z2155,Z5401,Z2155,Z2155⟩,⟨(R Z2889 u88 88),(R (R Z5711 u32 32) u93 93),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4016 u100 100),(R Z7508 u88 88),(R u16 Z362 16)⟩,⟨Z1363,(R Z4895 u112 112),Z1363,Z1363⟩,⟨(R u45 Z2330 45),(R (R Z5483 u22 22) u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3075 u64 64),(R (R Z5781 u32 32) u112 112),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4444,(R (R Z7657 u88 88) u94 94),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1678,Z4998,Z1678,Z1678⟩,⟨Z2600,(R (R Z5553 u87 87) u100 100),Z2600,Z2600⟩,⟨(R Z3262 u111 111),Z6006,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z995,Z4688,(R (R Z7793 u64 64) u94 94),Z995⟩,⟨Z1984,(R Z5321 u22 22),Z1984,Z1984⟩,⟨Z2775,Z5635,Z2775,Z2775⟩,⟨Z3525,(R Z6850 u94 94),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3589,(R Z6947 u88 88),Z35⟩,⟨(R (R Z1036 u88 88) u92 92),Z4739,(R Z7841 u64 64),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2029,Z5344,Z2029,Z2029⟩,⟨Z2808,(R Z5657 u93 93),Z2808,Z2808⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R Z7271 u64 64),(R u65 Z226 65)⟩,⟨Z1276,Z4846,Z1276,Z1276⟩,⟨(R u43 Z2223 43),(R (R Z5424 u22 22) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2964,(R Z5735 u93 93),Z2964,Z2964⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4100,(R Z7535 u94 94),(R (R Z405 u80 80) u88 88)⟩,⟨Z1416,(R (R Z4952 u22 22) u87 87),Z1416,Z1416⟩,⟨(R u49 Z2492 49),(R Z5508 u22 22),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u45 Z3124 45),(R Z5814 u100 100),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4532 u93 93),(R Z7699 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1789 43),(R Z5018 u32 32),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2659,(R (R Z5577 u87 87) u112 112),Z2659,Z2659⟩,⟨Z3321,(R Z6591 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,Z7024,(R u65 Z69 65)⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R Z4790 u100 100),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨Z2056,(R (R Z5363 u32 32) u93 93),Z2056,Z2056⟩,⟨(R Z2838 u87 87),(R (R Z5675 u100 100) u112 112),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z289,Z3858,(R Z7429 u88 88),Z289⟩,⟨Z1312,(R (R Z4863 u32 32) u112 112),Z1312,Z1312⟩,⟨(R u43 Z2249 43),(R Z5450 u22 22),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2989,(R (R Z5753 u32 32) u100 100),Z2989,Z2989⟩⟩,⟨⟨Z488,Z4308,Z7585,Z488⟩,⟨Z1475,(R (R Z4969 u32 32) u87 87),Z1475,Z1475⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z5525 u87 87),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3186,Z5840,Z3186,Z3186⟩⟩,⟨⟨(R Z930 u81 81),(R Z4580 u32 32),(R Z7745 u92 92),(R Z930 u81 81)⟩,⟨Z1863,Z5035,Z1863,Z1863⟩,⟨(R u49 Z2688 49),Z5597,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3399,Z6788,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z148,Z3708,(R Z7137 u94 94),Z148⟩,⟨Z1154,(R Z4810 u22 22),Z1154,Z1154⟩,⟨Z2085,(R Z5384 u100 100),Z2085,Z2085⟩,⟨(R Z2866 u64 64),(R Z5699 u112 112),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z333,Z3881,(R Z7459 u94 94),Z333⟩,⟨Z1328,Z4882,Z1328,Z1328⟩,⟨(R u109 Z2314 109),(R (R Z5469 u22 22) u32 32),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3033 107),(R (R Z5769 u32 32) u112 112),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z573,(R (R Z4380 u87 87) u93 93),(R Z7640 u88 88),Z573⟩,⟨(R Z1594 u32 32),(R Z4986 u112 112),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u113 Z2554 113),(R (R Z5541 u87 87) u93 93),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3237,Z5860,Z3237,Z3237⟩⟩,⟨⟨Z982,Z4648,(R Z7779 u94 94),Z982⟩,⟨Z1949,Z5052,Z1949,Z1949⟩,⟨Z2748,(R Z5616 u32 32),Z2748,Z2748⟩,⟨Z3495,(R Z6823 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z184,Z3760,(R Z7227 u88 88),Z184⟩,⟨Z1174,(R Z4827 u93 93),Z1174,Z1174⟩,⟨Z2178,Z5406,Z2178,Z2178⟩,⟨(R u113 Z2921 113),(R (R Z5715 u32 32) u93 93),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4032 u112 112),(R Z7512 u92 92),(R u16 Z367 16)⟩,⟨Z1369,Z4900,Z1369,Z1369⟩,⟨(R u45 Z2334 45),(R (R Z5489 u22 22) u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3079,(R Z5787 u32 32),Z3079,Z3079⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4452 u112 112),(R Z7662 u88 88),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5002 u32 32) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z5558 u87 87) u100 100),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3294,(R Z6397 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z999,(R Z4696 u112 112),Z7805,Z999⟩,⟨Z1991,(R Z5325 u22 22),Z1991,Z1991⟩,⟨Z2779,Z5639,Z2779,Z2779⟩,⟨Z3546,(R (R Z6855 u64 64) u94 94),Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37133 ok37133)
