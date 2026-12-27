import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s35081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1711436585663037532) (lf 57349) (lf 57349)) (node (lf 10920940896786378440712) (lf 954870336271843392) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1613893) (lf 7674611221371986198536) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 129755123646526) (lf 1876131) (lf 1876131))) (node (node (lf 900812294115631236) (lf 3178789) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1360147564766511142) (lf 138549740404776) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 100344827939109294114947084) (lf 801728704534691860) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 136905372803241)) (node (node (lf 114909770817679) (lf 3473761) (lf 114909770817679) (lf 114909770817679)) (node (lf 9002839869819446395028) (lf 139651802185806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178546321) (lf 1071954578587369522) (lf 132505178546321) (lf 132505178546321)) (lf 140203907735787)) (node (node (lf 105014166282395) (lf 12080930868) (lf 105014166282395) (lf 105014166282395)) (node (lf 1414197357364789290) (lf 927853686846767180) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 761931) (lf 12617826342) (lf 761931) (lf 761931)) (lf 136905641205941))) (node (node (node (lf 7158066364012550996100) (lf 14093884496544365527102) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 13422952464) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302181895) (lf 882793497290637324) (lf 5302181895) (lf 5302181895)) (lf 7047258149)) (node (node (lf 42334217707533) (lf 3424567) (lf 42334217707533) (lf 42334217707533)) (node (lf 131954281644176) (lf 13423247412) (lf 131954281644176) (lf 131954281644176)) (node (lf 44535523139655) (lf 93468420816916) (lf 44535523139655) (lf 44535523139655)) (lf 15906726059)) (node (node (lf 1220629) (lf 3342701) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 6641584558137745408030) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632852) (lf 134153036365940) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129856913489)) (node (node (lf 123158188531870) (lf 14228414548) (lf 123158188531870) (lf 123158188531870)) (node (lf 4362592311) (lf 950349691261059092) (lf 4362592311) (lf 4362592311)) (node (lf 2056415) (lf 855787294702420010) (lf 2056415) (lf 2056415)) (lf 8523800679))) (node (node (node (lf 11074117765) (lf 3293443) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 1080973871396290576) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 101164465455116) (lf 119310502109321) (lf 119310502109321)) (lf 15369543845)) (node (node (lf 1171471) (lf 3195205) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 136351656640566) (lf 64325255864371) (lf 64325255864371)) (node (lf 8781650092566125265038) (lf 765702107344224292) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129722466349)) (node (node (lf 450583) (lf 3449251) (lf 450583) (lf 450583)) (node (lf 4362543159) (lf 7084360464600666636328) (lf 4362543159) (lf 4362543159)) (node (lf 974919) (lf 6567788577942053109796) (lf 974919) (lf 974919)) (lf 1085498367919587536)) (node (node (lf 99517413531813) (lf 16912769148) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691372703) (lf 1540179) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 855787295239290930) (lf 15101305037) (lf 15101305037)) (lf 13872496543863466033208))) (node (node (node (lf 11208351879) (lf 3457297) (lf 11208351879) (lf 11208351879)) (node (lf 15906349229) (lf 123155906297886) (lf 15906349229) (lf 15906349229)) (node (lf 13893214411) (lf 91268994875406) (lf 13893214411) (lf 13893214411)) (lf 66528037642281)) (node (node (lf 927828394321764486) (lf 3244369) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 99517816152213) (lf 16107765872) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595533) (lf 11141382182) (lf 132505178595533) (lf 132505178595533)) (lf 139104127590573)) (node (node (lf 1269787) (lf 3473791) (lf 1269787) (lf 1269787)) (node (lf 136901614297269) (lf 8265096202707324796972) (lf 136901614297269) (lf 136901614297269)) (node (lf 1630359) (lf 12617809956) (lf 1630359) (lf 1630359)) (lf 66528305913909)) (node (node (lf 819747502366670982) (lf 109962706837548) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 106115691421881) (lf 6567680476157833232392) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457348696) (lf 114361557975096) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 8389615723)))) (node (node (node (node (lf 1204357) (lf 139104664527037) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 116561655914580) (lf 12416524455) (lf 12416524455)) (node (lf 97926681115943859833552900) (lf 7010591485112017682440) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 129755526299716) (lf 1892515) (lf 1892515))) (node (node (lf 2885804043) (lf 3326245) (lf 2885804043) (lf 2885804043)) (node (lf 11611218065) (lf 105564659515436) (lf 11611218065) (lf 11611218065)) (node (lf 130306155323589) (lf 1062937482922655764) (lf 130306155323589) (lf 130306155323589)) (lf 9150666052579048063144)) (node (node (lf 10805715085) (lf 3162467) (lf 10805715085) (lf 10805715085)) (node (lf 31339772796967) (lf 138552693194836) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609906966672) (lf 882806692772347960) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 140203907735759)) (node (node (lf 105014031999119) (lf 13087719478) (lf 105014031999119) (lf 105014031999119)) (node (lf 139101174472885) (lf 1080977173689270350) (lf 139101174472885) (lf 139101174472885)) (node (lf 680011) (lf 129753513033766) (lf 680011) (lf 680011)) (lf 139104664330421))) (node (node (node (lf 4630585349) (lf 140204578824383) (lf 4630585349) (lf 4630585349)) (node (lf 3020251147) (lf 123154966773776) (lf 3020251147) (lf 3020251147)) (node (lf 13490512007) (lf 10738565132) (lf 13490512007) (lf 13490512007)) (lf 7852564549)) (node (node (lf 81000834017446539126980612) (lf 3391803) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 123157382692916) (lf 3691421747) (lf 3691421747)) (node (lf 100948774286038799349235726) (lf 9002812830075578630164) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16846250155)) (node (node (lf 5704687637) (lf 3408241) (lf 5704687637) (lf 5704687637)) (node (lf 105015642742935) (lf 8264952079822667284510) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 12751994942) (lf 134704470204565) (lf 134704470204565)) (lf 1657386792662171728)) (node (node (lf 319523) (lf 15033720928) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 116010826072120) (lf 8523358271) (lf 8523358271)) (node (lf 2056395) (lf 104465013653546) (lf 2056395) (lf 2056395)) (lf 17114800375))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 11611234469) (lf 8265069165716397735952) (lf 11611234469) (lf 11611234469)) (node (lf 128107132035209) (lf 104463000387596) (lf 128107132035209) (lf 128107132035209)) (lf 16040927463)) (node (node (lf 5301723147) (lf 3342661) (lf 5301723147) (lf 5301723147)) (node (lf 31339638464533) (lf 112163071557696) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843434573) (lf 855774099891798052) (lf 62127843434573) (lf 62127843434573)) (lf 110016382146554406048989228)) (node (node (lf 12282159251) (lf 3219847) (lf 12282159251) (lf 12282159251)) (node (lf 8120639543) (lf 7084369471799921393704) (lf 8120639543) (lf 8120639543)) (node (lf 1777875) (lf 93469494558756) (lf 1777875) (lf 1777875)) (lf 16577880243)) (node (node (lf 125906229502117) (lf 17047249022) (lf 125906229502117) (lf 125906229502117)) (node (lf 105565935550622) (lf 1062972120357503038) (lf 105565935550622) (lf 105565935550622)) (node (lf 16980353229) (lf 8560145031993947045938) (lf 16980353229) (lf 16980353229)) (lf 136905775456441))) (node (node (node (lf 1122313) (lf 3375385) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 139648580960286) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197963) (lf 7010591488410552565774) (lf 13893197963) (lf 13893197963)) (lf 13282196222757368004648)) (node (node (lf 44531361898509) (lf 3490133) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916265447573) (lf 113263388508236) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912858284177) (lf 855777398426681386) (lf 114912858284177) (lf 114912858284177)) (lf 8855504637150434525356)) (node (node (lf 221203) (lf 9664225296) (lf 221203) (lf 221203)) (node (lf 106115288703145) (lf 9298023803242437673012) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510288981) (lf 129753378816036) (lf 6510288981) (lf 6510288981)) (lf 112434528969722038816768052)) (node (node (lf 1035927981061849222) (lf 1116987276527599660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691389089) (lf 9002650693891923230728) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709622460577) (lf 134152767569976) (lf 123709622460577) (lf 123709622460577)) (lf 17114833147)))) (node (node (node (node (lf 1204359) (lf 1139548161054703804) (lf 1204359) (lf 1204359)) (node (lf 11342749833) (lf 1135043458626453624) (lf 11342749833) (lf 11342749833)) (node (lf 117111478853765) (lf 720657313635139596) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 134154378182736) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 3391789) (lf 13624254603) (lf 13624254603)) (node (lf 16174653585) (lf 116559775957036) (lf 16174653585) (lf 16174653585)) (node (lf 130306960629901) (lf 6789140490831622602772) (lf 130306960629901) (lf 130306960629901)) (lf 9150666052578913616040)) (node (node (lf 14027071633) (lf 3228009) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407855638) (lf 138553498501216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1745107) (lf 1071957877122252856) (lf 1745107) (lf 1745107)) (lf 1144046262788374758)) (node (node (lf 8191210140627843072142) (lf 13087801408) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 138551351550132) (lf 8855446073854818779212) (lf 138551351550132) (lf 138551351550132)) (node (lf 104576584825608356753915930) (lf 8707664936990316838954) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9298276040563618382004))) (node (node (node (lf 2483200005) (lf 1148555359906676926) (lf 2483200005) (lf 2483200005)) (node (lf 128654404575394) (lf 139647641436176) (lf 128654404575394) (lf 128654404575394)) (node (lf 128106595147973) (lf 91268860657676) (lf 128106595147973) (lf 128106595147973)) (lf 16443580645)) (node (node (lf 112709673787525) (lf 3375425) (lf 112709673787525) (lf 112709673787525)) (node (lf 819754100241744018) (lf 139650057355316) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 131405666967755) (lf 9002839851673342902292) (lf 131405666967755) (lf 131405666967755)) (lf 68727060930667)) (node (node (lf 98966046916740) (lf 3539313) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076626847213796245654) (lf 8264961087021922041886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 1062963872007028816) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 132507192107217)) (node (node (lf 1368227) (lf 16107462768) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 1728672) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 129753781469226) (lf 1810525) (lf 1810525)) (lf 16577880247))) (node (node (node (lf 2617319431) (lf 3293449) (lf 2617319431) (lf 2617319431)) (node (lf 95119232770189) (lf 94568603549726) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560226109437932765320) (lf 129751768203276) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040911047)) (node (node (lf 87420906365063) (lf 3440973) (lf 87420906365063) (lf 87420906365063)) (node (lf 11363716797751741530132) (lf 131954281152576) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 62127843434513) (lf 1062939682751217700) (lf 62127843434513) (lf 62127843434513)) (lf 139104127639757)) (node (node (lf 819742003734659206) (lf 3441021) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3825639465) (lf 9150449844055423057960) (lf 3825639465) (lf 3825639465)) (node (lf 1777815) (lf 8707664933691781955620) (lf 1777815) (lf 1777815)) (lf 68727597867123)) (node (node (lf 8412526037914533249156) (lf 810740302842593320) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139650796011678) (lf 15838576723) (lf 139650796011678) (lf 139650796011678)) (node (lf 778271) (lf 134152364916786) (lf 778271) (lf 778271)) (lf 1121531563521933528))) (node (node (node (lf 2751602697) (lf 3490073) (lf 2751602697) (lf 2751602697)) (node (lf 7449436199) (lf 105564391079976) (lf 7449436199) (lf 7449436199)) (node (lf 59928551710789) (lf 8781505941087655018510) (lf 59928551710789) (lf 59928551710789)) (lf 136904835915977)) (node (node (lf 1225023080250851336) (lf 3359067) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702591025301) (lf 136353133035596) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556937) (lf 1071950180540858410) (lf 123709085556937) (lf 123709085556937)) (lf 1957999)) (node (node (lf 86871821664394) (lf 10940039198) (lf 86871821664394) (lf 86871821664394)) (node (lf 864792845495992488) (lf 9371810780636921724982) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 794713) (lf 93469628776486) (lf 794713) (lf 794713)) (lf 136905641320661)) (node (node (lf 57727112241189) (lf 954870335466537012) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953559201) (lf 828750301493657608) (lf 12953559201) (lf 12953559201)) (node (lf 1013431976714698912) (lf 13154877508) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 17114816747)))) (node (node (node (node (lf 1335435) (lf 1139544861982818492) (lf 1335435) (lf 1335435)) (node (lf 128104447385737) (lf 94567664025616) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670170696942895236) (lf 81373255860236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1876069)) (node (node (lf 13624500363) (lf 3162419) (lf 13624500363) (lf 13624500363)) (node (lf 16174817425) (lf 138550008840236) (lf 16174817425) (lf 16174817425)) (node (lf 8707854109071898132620) (lf 8560036929110215540756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 109412288176133265261412394)) (node (node (lf 10403094675) (lf 3178861) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 139654083887216) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 107764757299268) (lf 1744981) (lf 1744981)) (lf 1144045712696983758)) (node (node (lf 123708011454623) (lf 13691543628) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592311) (lf 950363984375562252) (lf 4362592311) (lf 4362592311)) (node (lf 2056413) (lf 7010591503803715354666) (lf 2056413) (lf 2056413)) (lf 2023543))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 900825488254566416) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 846774595876175884) (lf 119311039013061) (lf 119311039013061)) (lf 15906676933)) (node (node (lf 7527046280383705464964) (lf 3506497) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1089971177395601554) (lf 113261912113206) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131405532684431) (lf 104463537258516) (lf 131405532684431) (lf 131405532684431)) (lf 68726792478765)) (node (node (lf 954862087049461892) (lf 3252619) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558581) (lf 9371810767442782191646) (lf 35737953558581) (lf 35737953558581)) (node (lf 729111) (lf 1099008062188847212) (lf 729111) (lf 729111)) (lf 16175194321)) (node (node (lf 88255274414894044227608610) (lf 16644333688) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228309023) (lf 1004407181514620964) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 7010591508201761865778) (lf 6241820749) (lf 6241820749)) (lf 2039929))) (node (node (node (lf 10134560903) (lf 3244301) (lf 10134560903) (lf 10134560903)) (node (lf 12684992677) (lf 13423067166) (lf 12684992677) (lf 12684992677)) (node (lf 1663051) (lf 828750301896310798) (lf 1663051) (lf 1663051)) (lf 9076870068535266164902)) (node (node (lf 113810124955783) (lf 3440975) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702591025331) (lf 13691846732) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192721) (lf 103365234393126) (lf 62128917192721) (lf 62128917192721)) (lf 139104396091597)) (node (node (lf 1261056277933637652) (lf 3359103) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8120705081) (lf 9150404810258172526636) (lf 8120705081) (lf 8120705081)) (node (lf 1827015) (lf 9002839860469435924516) (lf 1827015) (lf 1827015)) (lf 68727597867109)) (node (node (lf 3691307015) (lf 878307491728326696) (lf 3691307015) (lf 3691307015)) (node (lf 175926223028280) (lf 5460875831733246869512) (lf 175926223028280) (lf 175926223028280)) (node (lf 1826975) (lf 1098981675520393272) (lf 1826975) (lf 1826975)) (lf 1121531562716496056))) (node (node (node (lf 900799099506311300) (lf 3440927) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228177935) (lf 116559507521576) (lf 4228177935) (lf 4228177935)) (node (lf 59928820162573) (lf 129751902421006) (lf 59928820162573) (lf 59928820162573)) (lf 136904835899593)) (node (node (lf 9731956877) (lf 3318163) (lf 9731956877) (lf 9731956877)) (node (lf 134702322458773) (lf 123159127523406) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556881) (lf 103366039699506) (lf 123709085556881) (lf 123709085556881)) (lf 7584211023)) (node (node (lf 10551960982613777399822) (lf 13087604776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1116998273120780456) (lf 9150539929242110165056) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16711885013) (lf 8560090982201348735014) (lf 16711885013) (lf 16711885013)) (lf 139104933028069)) (node (node (lf 31338833158153) (lf 1116999922052169780) (lf 31338833158153) (lf 31338833158153)) (node (lf 614467) (lf 90169080578056) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 15973449838) (lf 1892581) (lf 1892581)) (lf 1711436586065756268))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139105067245757) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 1008913531800387648) (lf 11342766245) (lf 11342766245)) (node (lf 46734412128261) (lf 93467615510536) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925351) (lf 130854635290686) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3195173) (lf 1138699) (lf 1138699)) (node (lf 1360147563424301070) (lf 139649252048936) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 114912724082885) (lf 828750302298963988) (lf 114912724082885) (lf 114912724082885)) (lf 132506789159081)) (node (node (lf 14026940559) (lf 3490145) (lf 14026940559) (lf 14026940559)) (node (lf 9002857884217955877012) (lf 123159530176596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132506252353681) (lf 11946688562) (lf 132506252353681) (lf 132506252353681)) (lf 132507192090831)) (node (node (lf 105014166282391) (lf 12080144436) (lf 105014166282391) (lf 105014166282391)) (node (lf 1414197357364789274) (lf 1008918480139583564) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1007709) (lf 104464745218086) (lf 1007709) (lf 1007709)) (lf 136905641074869))) (node (node (node (lf 872488965) (lf 14093884494345342271550) (lf 872488965) (lf 872488965)) (node (lf 8560118005452542083208) (lf 112159850332176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12027736546106338197510) (lf 936836692819181580) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7852630117)) (node (node (lf 42334217674757) (lf 3506487) (lf 42334217674757) (lf 42334217674757)) (node (lf 131954281611408) (lf 112162266251316) (lf 131954281611408) (lf 131954281611408)) (node (lf 61028331806735) (lf 6789203541226405904404) (lf 61028331806735) (lf 61028331806735)) (lf 16846282987)) (node (node (lf 5704425491) (lf 3162479) (lf 5704425491) (lf 5704425491)) (node (lf 101717107859607) (lf 9297915704756752678942) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771093) (lf 1540256) (lf 134704738771093) (lf 134704738771093)) (lf 62129722695761)) (node (node (lf 1008911880453079184) (lf 14227767363) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 35738356211743) (lf 122606553661476) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728715) (lf 1044938479052324906) (lf 1728715) (lf 1728715)) (lf 8523800631))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 1351139264859291684) (lf 7600977371862391160848) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 128106595131529) (lf 855787292689154060) (lf 128106595131529) (lf 128106595131529)) (lf 7449944167)) (node (node (lf 2080514063) (lf 3227973) (lf 2080514063) (lf 2080514063)) (node (lf 29140480991253) (lf 138550679928886) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092016033906830) (lf 801730904363253796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68726792233005)) (node (node (lf 3691241495) (lf 3506553) (lf 3691241495) (lf 3691241495)) (node (lf 66524816023607) (lf 7527082322370501181480) (lf 66524816023607) (lf 66524816023607)) (node (lf 581655) (lf 91270471270436) (lf 581655) (lf 581655)) (lf 7852679219)) (node (node (lf 99517145063557) (lf 16912449603) (lf 99517145063557) (lf 99517145063557)) (node (lf 140200686117047) (lf 1728700) (lf 140200686117047) (lf 140200686117047)) (node (lf 16980386013) (lf 936852088532107314) (lf 16980386013) (lf 16980386013)) (lf 13872496543862660726840))) (node (node (node (lf 13355835527) (lf 3522833) (lf 13355835527) (lf 13355835527)) (node (lf 15906218125) (lf 131951999451166) (lf 15906218125) (lf 15906218125)) (node (lf 15772262603) (lf 93468018163726) (lf 15772262603) (lf 15772262603)) (lf 13282196226605860044900)) (node (node (lf 927828394254614662) (lf 3375445) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702322573477) (lf 16644636792) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912858316945) (lf 801734202898137130) (lf 114912858316945) (lf 114912858316945)) (lf 139104127393965)) (node (node (lf 2080595987) (lf 3506559) (lf 2080595987) (lf 2080595987)) (node (lf 106115288719529) (lf 7084369478396991160372) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023575) (lf 104464611000356) (lf 2023575) (lf 2023575)) (lf 68727329300565)) (node (node (lf 1035927981128999074) (lf 1008900885470511148) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12953575613) (lf 6789041405042750504968) (lf 12953575613) (lf 12953575613)) (node (lf 1585320401457315920) (lf 127555697705016) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1024123)))) (node (node (node (node (lf 1335429) (lf 139104664395965) (lf 1335429) (lf 1335429)) (node (lf 11342766217) (lf 123158725681248) (lf 11342766217) (lf 11342766217)) (node (lf 117111747322053) (lf 101164197019656) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 130855037943876) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3162407) (lf 9597722763) (lf 9597722763)) (node (lf 16174653609) (lf 13423181868) (lf 16174653609) (lf 16174653609)) (node (lf 114912724033677) (lf 1098966279941685268) (lf 114912724033677) (lf 114912724033677)) (lf 8855486620552901755048)) (node (node (lf 14026940557) (lf 3309923) (lf 14026940557) (lf 14026940557)) (node (lf 34638307680295) (lf 139652204838996) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855446076609906933904) (lf 936849888300892216) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 140203773485263)) (node (node (lf 8191075032088930599054) (lf 12885426211) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139101174472877) (lf 1080987069293920352) (lf 139101174472877) (lf 139101174472877)) (node (lf 1007691) (lf 6789203553321033809962) (lf 1007691) (lf 1007691)) (lf 134705544077493))) (node (node (node (lf 1409392645) (lf 140204310388927) (lf 1409392645) (lf 1409392645)) (node (lf 7181017131) (lf 131951059927056) (lf 7181017131) (lf 7181017131)) (node (lf 15503843527) (lf 6567779557548658819084) (lf 15503843527) (lf 15503843527)) (lf 7852564517)) (node (node (lf 9887797121270128132100) (lf 3506491) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3691405331) (lf 131953475846196) (lf 3691405331) (lf 3691405331)) (node (lf 100949364644900102929465358) (lf 97866467393556) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 15772246187)) (node (node (lf 10182981059645083369476) (lf 3457393) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7010591510958326464662) (lf 8855247890182446678046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 936856485370658884) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1657386792662138960)) (node (node (lf 352291) (lf 15033172035) (lf 352291) (lf 352291)) (node (lf 69823350956063) (lf 116012436684880) (lf 69823350956063) (lf 69823350956063)) (node (lf 1663131) (lf 107763548586026) (lf 1663131) (lf 1663131)) (lf 16712130791))) (node (node (node (lf 7231862348606289805445) (lf 3178761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12684992683) (lf 8855364976076177129488) (lf 12684992683) (lf 12684992683)) (node (lf 128107668906121) (lf 107761535320076) (lf 128107668906121) (lf 128107668906121)) (lf 16577798375)) (node (node (lf 5301854223) (lf 3293511) (lf 5301854223) (lf 5301854223)) (node (lf 64325255864357) (lf 113262583201856) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523155985) (lf 882795697656070180) (lf 44535523155985) (lf 44535523155985)) (lf 110016824868412175078228012)) (node (node (lf 10671546503) (lf 3375485) (lf 10671546503) (lf 10671546503)) (node (lf 35737953542185) (lf 9150404808059149271080) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827033) (lf 6789203550022498926628) (lf 1827033) (lf 1827033)) (lf 16846315699)) (node (node (lf 6641602578041397330052) (lf 878296495940796446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139650863194294) (lf 14161526846) (lf 139650863194294) (lf 139650863194294)) (node (lf 794719) (lf 104465550524466) (lf 794719) (lf 794719)) (lf 136905641238713))) (node (node (node (lf 1140924423) (lf 3408153) (lf 1140924423) (lf 1140924423)) (node (lf 8707709974640019669132) (lf 94569274638376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 101164599672846) (lf 15772246155) (lf 15772246155)) (lf 13282196226605860044840)) (node (node (lf 44531361898505) (lf 3539285) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859493557) (lf 116561923440716) (lf 134702859493557) (lf 134702859493557)) (node (lf 132506252353743) (lf 882798996190953514) (lf 132506252353743) (lf 132506252353743)) (lf 9298240007368015970476)) (node (node (lf 221195) (lf 13087408144) (lf 221195) (lf 221195)) (node (lf 136902151184565) (lf 918844287226576948) (lf 136902151184565) (lf 136902151184565)) (node (lf 8120901717) (lf 130852890460196) (lf 8120901717) (lf 8120901717)) (lf 112434676543674628493180980)) (node (node (lf 1384489) (lf 819754099167117364) (lf 1384489) (lf 1384489)) (node (lf 12953575585) (lf 6124985639985762959368) (lf 12953575585) (lf 12953575585)) (node (lf 1013431976714764496) (lf 1044939579771912254) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 16980599027)))) (node (node (node (node (lf 1335431) (lf 1139548161054572732) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 1144052856904466556) (lf 15637749925) (lf 15637749925)) (node (lf 125908377247941) (lf 6567707499954620760076) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 130857722298476) (lf 1990819) (lf 1990819))) (node (node (lf 10403045515) (lf 3522861) (lf 10403045515) (lf 10403045515)) (node (lf 12953395345) (lf 123156845821996) (lf 12953395345) (lf 12953395345)) (node (lf 8707854109071898132676) (lf 846766899831537684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1925227)) (node (node (lf 1204243) (lf 3309929) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 139653010145376) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728707) (lf 1098979474886524984) (lf 1728707) (lf 1728707)) (lf 1080995317913796814)) (node (node (lf 8191210140077751713934) (lf 1638563) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138551351550124) (lf 8855446074954330406990) (lf 138551351550124) (lf 138551351550124)) (node (lf 1827037) (lf 9002812842170206535722) (lf 1827037) (lf 1827037)) (lf 9150688575524852891828))) (node (node (node (lf 4630683653) (lf 1148553160883421374) (lf 4630683653) (lf 4630683653)) (node (lf 1053936882281627786) (lf 900806796556615696) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035271) (lf 6567806579146423091212) (lf 128107132035271) (lf 128107132035271)) (lf 15638241477)) (node (node (lf 112711552868493) (lf 3408193) (lf 112711552868493) (lf 112711552868493)) (node (lf 1089971177462849698) (lf 105565330604086) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 131405666967751) (lf 101165002326036) (lf 131405666967751) (lf 131405666967751)) (lf 62129722712141)) (node (node (lf 116558232961156) (lf 3178869) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651826838) (lf 9150404802561591132190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 13959954512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16175194349)) (node (node (lf 1400995) (lf 16107044931) (lf 1400995) (lf 1400995)) (node (lf 516127) (lf 1826976) (lf 516127) (lf 516127)) (node (lf 6510321749) (lf 130853293113386) (lf 6510321749) (lf 6510321749)) (lf 17114783975))) (node (node (node (lf 4764803079) (lf 3326217) (lf 4764803079) (lf 4764803079)) (node (lf 103915460059277) (lf 98966650126366) (lf 103915460059277) (lf 103915460059277)) (node (lf 8560262138234951729288) (lf 134149814779916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040911015)) (node (node (lf 113809185431687) (lf 3490125) (lf 113809185431687) (lf 113809185431687)) (node (lf 103916265447603) (lf 136352327729216) (lf 103916265447603) (lf 103916265447603)) (node (lf 62128917192781) (lf 1098968479770247204) (lf 62128917192781) (lf 62128917192781)) (lf 139104127639725)) (node (node (lf 3825377289) (lf 3473789) (lf 3825377289) (lf 3825377289)) (node (lf 66524279119913) (lf 918844286421270568) (lf 66524279119913) (lf 66524279119913)) (node (lf 1728711) (lf 9002812838871671652388) (lf 1728711) (lf 1728711)) (lf 66528306159701)) (node (node (lf 8412526040113556504708) (lf 878300894658461736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 15839420524) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 855787295641944120) (lf 1843423) (lf 1843423)) (lf 1121531563521933496))) (node (node (node (lf 9740061023700435124228) (lf 3522841) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228210703) (lf 13423149096) (lf 4228210703) (lf 4228210703)) (node (lf 42336231399437) (lf 104463134605326) (lf 42336231399437) (lf 42336231399437)) (lf 136904835915945)) (node (node (lf 1225023080250834952) (lf 3391835) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 103915996881045) (lf 138552156323916) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579145) (lf 1098971778305130538) (lf 132505178579145) (lf 132505178579145)) (lf 62129856929871)) (node (node (lf 1302559) (lf 13087522846) (lf 1302559) (lf 1302559)) (node (lf 9150449853405433594024) (lf 918844287360794678) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 991321) (lf 6789203551122010554406) (lf 991321) (lf 991321)) (lf 136905641320629)) (node (node (lf 31338833174537) (lf 1008905283517022260) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953526433) (lf 1044923083607834632) (lf 12953526433) (lf 12953526433)) (node (lf 1013431976446263456) (lf 13960183888) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 1144052860663513322)))) (node (node (node (node (lf 1597579) (lf 2089087) (lf 1597579) (lf 1597579)) (node (lf 12416524425) (lf 98965710602256) (lf 12416524425) (lf 12416524425)) (node (lf 8412670172895966150788) (lf 765699906978791436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315726437)) (node (node (lf 1155085) (lf 3506485) (lf 1155085) (lf 1155085)) (node (lf 105564660367504) (lf 139649520484396) (lf 105564660367504) (lf 105564660367504)) (node (lf 8707854107422429315212) (lf 6567806583544469602324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040960235)) (node (node (lf 12013707411) (lf 3195245) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 138555109113976) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 114361827065936) (lf 64327135043605) (lf 64327135043605)) (lf 1974385)) (node (node (lf 123708011454609) (lf 13691805772) (lf 123708011454609) (lf 123708011454609)) (node (lf 532543) (lf 1004407179904008204) (lf 532543) (lf 532543)) (node (lf 1810587) (lf 8707691958588081111082) (lf 1810587) (lf 1810587)) (lf 8523817079))) (node (node (node (lf 11074084997) (lf 3195139) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 918844284810657808) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 8707664920497642422284) (lf 128107132035269) (lf 128107132035269)) (lf 15906676901)) (node (node (lf 918828891648401546) (lf 3522881) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1482805) (lf 116560447045686) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297862) (lf 127553281785876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 68727060930661)) (node (node (lf 116560313360516) (lf 3375481) (lf 116560313360516) (lf 116560313360516)) (node (lf 3825655861) (lf 1080973872335814686) (lf 3825655861) (lf 3825655861)) (node (lf 680007) (lf 15839002732) (lf 680007) (lf 680007)) (lf 16175177961)) (node (node (lf 88255274378863047984037892) (lf 16643981379) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341879) (lf 14161313828) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 8707691962986127622194) (lf 8389369941) (lf 8389369941)) (lf 66528306077753))) (node (node (node (lf 11208302727) (lf 3293453) (lf 11208302727) (lf 11208302727)) (node (lf 11611185293) (lf 112160789856286) (lf 11611185293) (lf 11611185293)) (node (lf 5302231115) (lf 1071944681774759950) (lf 5302231115) (lf 5302231115)) (lf 1908841)) (node (node (lf 711647915559436422) (lf 3457359) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103915996995749) (lf 13826064462) (lf 103915996995749) (lf 103915996995749)) (node (lf 12396716465226540220432) (lf 1044926383753330726) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 139104396091565)) (node (node (lf 10330573028832359645192) (lf 3383707) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 8120639529) (lf 918844286689706028) (lf 8120639529) (lf 8120639529)) (node (lf 2023647) (lf 101166076067876) (lf 2023647) (lf 2023647)) (lf 68727597867093)) (node (node (lf 88859811120682653817520134) (lf 109964250382376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 21475369022) (lf 6051171642093026263048) (lf 21475369022) (lf 21475369022)) (node (lf 1843297) (lf 12617973816) (lf 1843297) (lf 1843297)) (lf 1121530463204868280))) (node (node (node (lf 7379454313395251101828) (lf 3473695) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449600039) (lf 123156577386536) (lf 7449600039) (lf 7449600039)) (node (lf 59928551661581) (lf 130851414065166) (lf 59928551661581) (lf 59928551661581)) (lf 136904835899561)) (node (node (lf 88520417992841) (lf 3375457) (lf 88520417992841) (lf 88520417992841)) (node (lf 6936804533563976614036) (lf 131955220676686) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132505178579089) (lf 855781796473192498) (lf 132505178579089) (lf 132505178579089)) (lf 8523735147)) (node (node (lf 10551960982613777367054) (lf 11544059948) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1116998273120764072) (lf 9298113881832055013440) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 15101272265) (lf 101166210285606) (lf 15101272265) (lf 15101272265)) (lf 139104933028053)) (node (node (lf 57728185999397) (lf 1135014320561684532) (lf 57728185999397) (lf 57728185999397)) (node (lf 1614019) (lf 6567788562548890320904) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 16376103028) (lf 1925349) (lf 1925349)) (lf 1711436586065756252))))) (node (node (node (node (node (lf 1106053) (lf 139105067180221) (lf 1106053) (lf 1106053)) (node (lf 101716168335525) (lf 1135014321366990912) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953940561512599404548) (lf 8560090965708674318344) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990887) (lf 134153170223166) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3227941) (lf 1006739467) (lf 1006739467)) (node (lf 1360147564766511118) (lf 98967589650476) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 130305886871693) (lf 103364831641620) (lf 130305886871693) (lf 130305886871693)) (lf 136904835670185)) (node (node (lf 88520417976457) (lf 3514795) (lf 88520417976457) (lf 88520417976457)) (node (lf 9002857885867424645268) (lf 131955623329876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8265082710607389065360) (lf 103366442352696) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 140203907735783)) (node (node (lf 105014166282383) (lf 13087703092) (lf 105014166282383) (lf 105014166282383)) (node (lf 1414197357364723738) (lf 1080976074177642572) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 761883) (lf 107763280150566) (lf 761883) (lf 761883)) (lf 139104664461525))) (node (node (node (lf 1409359877) (lf 115457101795695841518534718) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 113259361976336) (lf 1400875) (lf 1400875)) (node (lf 13893181639) (lf 1062937482385784844) (lf 13893181639) (lf 13893181639)) (lf 7315693637)) (node (node (lf 9887652990688889487364) (lf 3522871) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1080969475229286544) (lf 113261777895476) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 61028197523471) (lf 7010564470111323176980) (lf 61028197523471) (lf 61028197523471)) (lf 16040943819)) (node (node (lf 46732801122323) (lf 3285391) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802102669479) (lf 9371702681051725103134) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 1062953976402378814) (lf 121510330671253) (lf 121510330671253)) (lf 1657386792662171752)) (node (node (lf 123158188531856) (lf 14228676692) (lf 123158188531856) (lf 123158188531856)) (node (lf 69823350956087) (lf 116010423418930) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056403) (lf 1062952877561839658) (lf 2056403) (lf 2056403)) (lf 7986798647))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (node (lf 1351139264859291660) (lf 8265060158517142978576) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 128107668971721) (lf 1062952875548573708) (lf 128107668971721) (lf 128107668971721)) (lf 7047274535)) (node (node (lf 43432789811215) (lf 3260741) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987412517) (lf 139650191573046) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 828752502127525924) (lf 1712209) (lf 1712209)) (lf 110016824881924623630630988)) (node (node (lf 3691175943) (lf 3539321) (lf 3691175943) (lf 3691175943)) (node (lf 3825655849) (lf 7822230227550390878248) (lf 3825655849) (lf 3825655849)) (node (lf 974871) (lf 6567806592340562624548) (lf 974871) (lf 974871)) (lf 16846332147)) (node (node (lf 125906229469349) (lf 16913031292) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200686117023) (lf 1540191) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832804045) (lf 1071960077353467954) (lf 14832804045) (lf 14832804045)) (lf 13872496542763149099064))) (node (node (node (lf 11208417415) (lf 3178773) (lf 11208417415) (lf 11208417415)) (node (lf 103915460010125) (lf 136350046027806) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 6789203537927871021070) (lf 13758980235) (lf 13758980235)) (lf 108807751488355205487820840)) (node (node (lf 1187857) (lf 3391829) (lf 1187857) (lf 1187857)) (node (lf 134702322573461) (lf 16913072252) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085573321) (lf 828755800662409258) (lf 123709085573321) (lf 123709085573321)) (lf 9298240007368016167116)) (node (node (lf 2080595979) (lf 3539327) (lf 2080595979) (lf 2080595979)) (node (lf 136902151184567) (lf 7822284277342989189172) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798002143725928598) (lf 114360215797796) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 68727329300533)) (node (node (lf 1035920284480454790) (lf 1080958479508570156) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115691421857) (lf 7231763262812585050120) (lf 106115691421857) (lf 106115691421857)) (node (lf 123709890961569) (lf 9003074058645175894072) (lf 123709890961569) (lf 123709890961569)) (lf 1040507)))) (node (node (node (node (lf 1597573) (lf 139104127525053) (lf 1597573) (lf 1597573)) (node (lf 15637749927) (lf 1117009268907638868) (lf 15637749927) (lf 15637749927)) (node (lf 112713432342661) (lf 12617580552) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 129756331606096) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 3326247) (lf 10403029131) (lf 10403029131)) (node (lf 12953428113) (lf 112161729380396) (lf 12953428113) (lf 12953428113)) (node (lf 130306155323533) (lf 10738630676) (lf 130306155323533) (lf 130306155323533)) (lf 9150634525732254580904)) (node (node (lf 10805715081) (lf 3178857) (lf 10805715081) (lf 10805715081)) (node (lf 93694038668630720082395158) (lf 131956428636256) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8855446076609772716176) (lf 1044936279357980728) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 140203773452495)) (node (node (lf 8191210140627843104918) (lf 12886237248) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100905971885) (lf 8265069198701746569292) (lf 139100905971885) (lf 139100905971885)) (node (lf 614427) (lf 846774597889441834) (lf 614427) (lf 614427)) (lf 9298276040563618513108))) (node (node (node (lf 2483134469) (lf 1148555360443678942) (lf 2483134469) (lf 2483134469)) (node (lf 352267) (lf 136349106503696) (lf 352267) (lf 352267)) (node (lf 8486430125394151096454) (lf 846766899294666764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 6778560549)) (node (node (lf 9887797121270329483268) (lf 3522875) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 92487031301390908245950482) (lf 136351522422836) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929432590) (lf 846777894947979284) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9224444023324234301610)) (node (node (lf 117110136283283) (lf 3482023) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 9150395795362336374814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 1062957274937262148) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1657386792527921232)) (node (node (lf 417827) (lf 15033983072) (lf 417827) (lf 417827)) (node (lf 516151) (lf 134155385176180) (lf 516151) (lf 516151)) (node (lf 2056347) (lf 114360618450986) (lf 2056347) (lf 2056347)) (lf 16712130743))) (node (node (node (lf 1105927) (lf 3211529) (lf 1105927) (lf 1105927)) (node (lf 11611234445) (lf 8855446040869469945872) (lf 11611234445) (lf 11611234445)) (node (lf 8560262142083443769540) (lf 114358605185036) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638257863)) (node (node (lf 87420906365067) (lf 3375437) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864341) (lf 116561118134336) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192783) (lf 936838893184614436) (lf 62128917192783) (lf 62128917192783)) (lf 139104396091627)) (node (node (lf 12282224791) (lf 3391869) (lf 12282224791) (lf 12282224791)) (node (lf 4362543157) (lf 9297978760649094119464) (lf 4362543157) (lf 4362543157)) (node (lf 1777863) (lf 846774597486788644) (lf 1777863) (lf 1777863)) (lf 9224480056519836713138)) (node (node (lf 8412526040113757855906) (lf 878300893987373086) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1144019871287656606) (lf 14966833214) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 778319) (lf 9003074055346641010738) (lf 778319) (lf 778319)) (lf 136905641107641))) (node (node (node (lf 2751537159) (lf 3424537) (lf 2751537159) (lf 2751537159)) (node (lf 4228210727) (lf 98967321215016) (lf 4228210727) (lf 4228210727)) (node (lf 8634004080183119200394) (lf 1071960074937548814) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13282196226605860028456)) (node (node (lf 44531361882121) (lf 3359063) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973625493) (lf 123158993305676) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085573265) (lf 1044928582776586282) (lf 123709085573265) (lf 123709085573265)) (lf 9298226494919463764140)) (node (node (lf 10671579283) (lf 918841536031588368) (lf 10671579283) (lf 10671579283)) (node (lf 136901614280873) (lf 954873084245606452) (lf 136901614280873) (lf 136901614280873)) (node (lf 729173) (lf 134151425392676) (lf 729173) (lf 729173)) (lf 112434676557187076642734132)) (node (node (lf 31338833174565) (lf 878301994975412276) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953559225) (lf 6789068426640514777096) (lf 12953559225) (lf 12953559225)) (node (lf 8302034753247350751392) (lf 1062953978281427006) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 16980599019)))) (node (node (node (node (lf 1597575) (lf 1139548160517701820) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 86871082516496) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670172896167502018) (lf 6789068428839538032652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 134156257230956) (lf 1597603) (lf 1597603))) (node (node (lf 11476787339) (lf 3359023) (lf 11476787339) (lf 11476787339)) (node (lf 16174817449) (lf 131952938975276) (lf 16174817449) (lf 16174817449)) (node (lf 8117504253868195217548) (lf 9002749779680795328532) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449976939)) (node (node (lf 3422724115) (lf 3342697) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 136355548954736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990867) (lf 12349341752) (lf 1990867) (lf 1990867)) (lf 1144046262788374734)) (node (node (lf 106113677910161) (lf 1638595) (lf 106113677910161) (lf 106113677910161)) (node (lf 138551150149804) (lf 9150593983432754987092) (lf 138551150149804) (lf 138551150149804)) (node (lf 1810643) (lf 97867943788586) (lf 1810643) (lf 1810643)) (lf 9298262528114529304756))) (node (node (node (lf 4630814725) (lf 9408965512754617893054) (lf 4630814725) (lf 4630814725)) (node (lf 1053936882281627786) (lf 6641584550441164013584) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455614601) (lf 846770197829599244) (lf 114912455614601) (lf 114912455614601)) (lf 15638241445)) (node (node (lf 774698310208405636) (lf 3440961) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8929043885775664726162) (lf 13423263798) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858267791) (lf 1098981673104474132) (lf 114912858267791) (lf 114912858267791)) (lf 62129722712109)) (node (node (lf 116560313360530) (lf 3277173) (lf 116560313360530) (lf 116560313360530)) (node (lf 9076653868811560468630) (lf 9371765731446508404766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 1062977066146562152) (lf 729159) (lf 729159)) (lf 132507192074449)) (node (node (lf 1466531) (lf 16107724912) (lf 1466531) (lf 1466531)) (node (lf 1040447) (lf 950357388916310052) (lf 1040447) (lf 1040447)) (node (lf 6510321741) (lf 134151828045866) (lf 6510321741) (lf 6510321741)) (lf 17114783927))) (node (node (node (lf 2617368583) (lf 3178765) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884139) (lf 100066161770526) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262142083443769480) (lf 6567707501054132387854) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16577781927)) (node (node (lf 113810124972175) (lf 3539277) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716973740197) (lf 138551351017536) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395921) (lf 11007164452) (lf 53331750395921) (lf 53331750395921)) (lf 139104396091621)) (node (node (lf 1261038683465875464) (lf 3506557) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8120639541) (lf 9150539916047970631720) (lf 8120639541) (lf 8120639541)) (node (lf 2023635) (lf 97867541135396) (lf 2023635) (lf 2023635)) (lf 68727329415253)) (node (node (lf 1368103) (lf 819747502097350696) (lf 1368103) (lf 1368103)) (node (lf 175926223028280) (lf 720652915320127496) (lf 175926223028280) (lf 175926223028280)) (node (lf 1827023) (lf 882808893406216248) (lf 1827023) (lf 1827023)) (lf 1121531563521802424))) (node (node (node (lf 110512261177481) (lf 3359007) (lf 110512261177481) (lf 110512261177481)) (node (lf 7449600043) (lf 112161460944936) (lf 7449600043) (lf 7449600043)) (node (lf 59928820162629) (lf 107761669537806) (lf 59928820162629) (lf 59928820162629)) (lf 128108608430249)) (node (node (lf 79724190736521) (lf 3490139) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460773) (lf 139651667968076) (lf 134702859460773) (lf 134702859460773)) (node (lf 114912724066449) (lf 11409817642) (lf 114912724066449) (lf 114912724066449)) (lf 69826572574799)) (node (node (lf 10551960965571011592206) (lf 11274616867) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1116998273120780468) (lf 1008916280579457088) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101272277) (lf 846774597621006374) (lf 15101272277) (lf 15101272277)) (lf 139104664576213)) (node (node (lf 57728185999399) (lf 1080962877555081268) (lf 57728185999399) (lf 57728185999399)) (node (lf 869299194305118368) (lf 1062937482117349384) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 843877) (lf 15570796648) (lf 843877) (lf 843877)) (lf 2072701)))) (node (node (node (node (lf 1335443) (lf 14093884496544902529118) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 100065222246416) (lf 15637881001) (lf 15637881001)) (node (lf 1630279) (lf 828750301762093068) (lf 1630279) (lf 1630279)) (lf 7852597349)) (node (node (lf 42332338626571) (lf 3359031) (lf 42332338626571) (lf 42332338626571)) (node (lf 131954281644200) (lf 100067638165556) (lf 131954281644200) (lf 131954281644200)) (node (lf 8707854109071898083468) (lf 6789167512429386874900) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16846266603)) (node (node (lf 12013723795) (lf 3244397) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 139654620758136) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632900) (lf 127555966599272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 62129856946281)) (node (node (lf 105563922088080) (lf 13826023502) (lf 105563922088080) (lf 105563922088080)) (node (lf 4362592287) (lf 14161117196) (lf 4362592287) (lf 4362592287)) (node (lf 1827027) (lf 9002839863767970807850) (lf 1827027) (lf 1827027)) (lf 8121147447))) (node (node (node (lf 13221568645) (lf 3227907) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 927851484065415184) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 97865930522636) (lf 114912455598217) (lf 114912455598217)) (lf 16443547845)) (node (node (lf 918828891447050372) (lf 3547567) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638579237) (lf 123157516910646) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191291231262545068174) (lf 9003074038853966594068) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727060930637)) (node (node (lf 1237015) (lf 3408249) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 9371954882630858309662) (lf 66524279136309) (lf 66524279136309)) (node (lf 679959) (lf 15973220462) (lf 679959) (lf 679959)) (lf 16175177937)) (node (node (lf 88255274414891845003001860) (lf 16644595832) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216672799) (lf 14161477688) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369933) (lf 9002839868166017318962) (lf 8389369933) (lf 8389369933)) (lf 13872496543863466164312))) (node (node (node (lf 13355786375) (lf 3326221) (lf 13355786375) (lf 13355786375)) (node (lf 15906218149) (lf 113260301500446) (lf 15906218149) (lf 15906218149)) (node (lf 7181279307) (lf 10738581518) (lf 7181279307) (lf 7181279307)) (lf 66528037642343)) (node (node (lf 927820697673220230) (lf 3490127) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915996995733) (lf 14228717652) (lf 103915996995733) (lf 103915996995733)) (node (lf 114912858317001) (lf 1062940782262845478) (lf 114912858317001) (lf 114912858317001)) (lf 132507057627309)) (node (node (lf 1261056277933637640) (lf 3408255) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 106115288719541) (lf 1080973873275338796) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826967) (lf 1062952877159186468) (lf 1826967) (lf 1826967)) (lf 68727597867061)) (node (node (lf 127005875314855) (lf 810742501865848876) (lf 127005875314855) (lf 127005875314855)) (node (lf 175926223028280) (lf 6124958618387998687240) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 104465953177656) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2056315))) (node (node (node (lf 900812293645844612) (lf 3490079) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449403407) (lf 131952670539816) (lf 7449403407) (lf 7449403407)) (node (lf 100344827939109294114947140) (lf 738678309751390228) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 128108474212521)) (node (node (lf 9731956873) (lf 3408225) (lf 9731956873) (lf 9731956873)) (node (lf 9002857885867424759972) (lf 136353267253326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132506252353737) (lf 936846589766008882) (lf 132506252353737) (lf 132506252353737)) (lf 8523735119)) (node (node (lf 86441664369572064459407374) (lf 13087637548) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228276267) (lf 9371954901322555981888) (lf 4228276267) (lf 4228276267)) (node (lf 16711950553) (lf 855787294433984550) (lf 16711950553) (lf 16711950553)) (lf 139104933028021)) (node (node (lf 57727112224777) (lf 109964250579008) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630403) (lf 7674593206973476683784) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 107764890763326) (lf 1990885) (lf 1990885)) (lf 1711436586065690716))))) (node (node (node (node (node (lf 1138821) (lf 139104664527069) (lf 1138821) (lf 1138821)) (node (lf 128104447402149) (lf 112163608428579) (lf 128104447402149) (lf 128104447402149)) (node (lf 11953940565910645915652) (lf 846777894142672904) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892547) (lf 114362363281476) (lf 1892547) (lf 1892547))) (node (node (lf 2885787659) (lf 3309861) (lf 2885787659) (lf 2885787659)) (node (lf 12953428137) (lf 100067101294636) (lf 12953428137) (lf 12953428137)) (node (lf 121510062301381) (lf 882793497827508244) (lf 121510062301381) (lf 121510062301381)) (lf 9150666052579048063176)) (node (node (lf 9731940489) (lf 3539297) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 136353669906516) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 855785095008075832) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 132507192058063)) (node (node (lf 105014032031887) (lf 12215148598) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138605) (lf 1117004871196672076) (lf 106115557138605) (lf 106115557138605)) (node (lf 778315) (lf 114360350015526) (lf 778315) (lf 778315)) (lf 139104664461493))) (node (node (node (lf 2483101701) (lf 140204578889967) (lf 2483101701) (lf 2483101701)) (node (lf 368683) (lf 116557896908816) (lf 368683) (lf 368683)) (node (lf 15503794375) (lf 1098966279404814348) (lf 15503794375) (lf 15503794375)) (lf 7315693605)) (node (node (lf 9887797105876965343236) (lf 3359035) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 116560312827956) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 8707664924895688933396) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16040943787)) (node (node (lf 5704425477) (lf 3375473) (lf 5704425477) (lf 5704425477)) (node (lf 105015642841255) (lf 900814494077648926) (lf 105015642841255) (lf 105015642841255)) (node (lf 134705007206549) (lf 1071961175657136190) (lf 134705007206549) (lf 134705007206549)) (lf 13577312605488510992464)) (node (node (lf 303139) (lf 15033172003) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 122607493185586) (lf 4362592287) (lf 4362592287)) (node (lf 1728667) (lf 12617859114) (lf 1728667) (lf 1728667)) (lf 16712130803))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 1351139264859242508) (lf 8855355968876922372112) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 119311039013001) (lf 12617613324) (lf 119311039013001) (lf 119311039013001)) (lf 7449927719)) (node (node (lf 5301739535) (lf 3293509) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412501) (lf 13423345728) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412365) (lf 103365100175396) (lf 53331750412365) (lf 53331750412365)) (lf 110016824881924623630630956)) (node (node (lf 10671546515) (lf 3187075) (lf 10671546515) (lf 10671546515)) (node (lf 66524279136297) (lf 9150395800859894513704) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038938879508502) (lf 846770199440212004) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16443662515)) (node (node (lf 99517413499013) (lf 17046986878) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200551833759) (lf 1827004) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980353237) (lf 12617924658) (lf 16980353237) (lf 16980353237)) (lf 136905775554793))) (node (node (node (lf 13356032135) (lf 3293461) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 138549069316126) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772278987) (lf 846774596010393614) (lf 15772278987) (lf 15772278987)) (lf 13282160193960349040680)) (node (node (lf 9346855575561) (lf 3424597) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916265447589) (lf 17047289982) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178595529) (lf 103365502828586) (lf 132505178595529) (lf 132505178595529)) (lf 9298240007368016167084)) (node (node (lf 253979) (lf 10939924496) (lf 253979) (lf 253979)) (node (lf 136901614297257) (lf 9150449850652492824628) (lf 136901614297257) (lf 136901614297257)) (node (lf 1777753) (lf 127554355527716) (lf 1777753) (lf 1777753)) (lf 68727329169461)) (node (node (lf 8486322021408760414342) (lf 1080971124496269356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575609) (lf 7674485120582419595272) (lf 12953575609) (lf 12953575609)) (node (lf 123709890896033) (lf 129754720993336) (lf 123709890896033) (lf 123709890896033)) (lf 1007723)))) (node (node (node (node (lf 1138823) (lf 1139548161054703836) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 1135023667417153620) (lf 12416524453) (lf 12416524453)) (node (lf 125908377215173) (lf 104462731952136) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 130855843250256) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 3424553) (lf 11476770955) (lf 11476770955)) (node (lf 16174817453) (lf 113261241024556) (lf 16174817453) (lf 16174817453)) (node (lf 130305886822541) (lf 6567779561946705330196) (lf 130305886822541) (lf 130305886822541)) (lf 9150666052579047833768)) (node (node (lf 14026940553) (lf 3211625) (lf 14026940553) (lf 14026940553)) (node (lf 93696104730989123407855654) (lf 136354475212896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 696403) (lf 1062950677867495480) (lf 696403) (lf 696403)) (lf 9372026984762366017742)) (node (node (lf 8191210140627843104910) (lf 12885450816) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105565801316524) (lf 8855365009061525962828) (lf 105565801316524) (lf 105565801316524)) (node (lf 1007643) (lf 8560090984400371990570) (lf 1007643) (lf 1007643)) (lf 9298276040563618513076))) (node (node (node (lf 4630618117) (lf 1148555360443547838) (lf 4630618117) (lf 4630618117)) (node (lf 94569476931722) (lf 138548129792016) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912455614661) (lf 90169349013516) (lf 114912455614661) (lf 114912455614661)) (lf 15906709733)) (node (node (lf 112709673787531) (lf 3350935) (lf 112709673787531) (lf 112709673787531)) (node (lf 133602945179827) (lf 138550545711156) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644899552838074382) (lf 8707691946493453205524) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1941613)) (node (node (lf 117110136283269) (lf 3506545) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 7084369466302363254814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 13154648132) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507192107241)) (node (node (lf 1351843) (lf 16107044899) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 1310803) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956932425629850) (lf 127554758180906) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114783987))) (node (node (node (lf 1006706695) (lf 3227913) (lf 1006706695) (lf 1006706695)) (node (lf 15906218155) (lf 92369580261406) (lf 15906218155) (lf 15906218155)) (node (lf 7969930299079227113608) (lf 127552744914956) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15638257831)) (node (node (lf 113809185431691) (lf 3391821) (lf 113809185431691) (lf 113809185431691)) (node (lf 64324987297813) (lf 123158187999296) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412305) (lf 1044925284241702948) (lf 53331750412305) (lf 53331750412305)) (lf 132507057873069)) (node (node (lf 12282159239) (lf 3416479) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023605) (lf 9371765736944066543656) (lf 66524816023605) (lf 66524816023605)) (node (lf 2023641) (lf 7010564478907416199204) (lf 2023641) (lf 2023641)) (lf 2007157)) (node (node (lf 8412490009117514285188) (lf 918841536971112478) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139650863194270) (lf 14161576004) (lf 139650863194270) (lf 139650863194270)) (node (lf 1040479) (lf 129754318340146) (lf 1040479) (lf 1040479)) (lf 136904835801273))) (node (node (node (lf 1140924421) (lf 3473689) (lf 1140924421) (lf 1140924421)) (node (lf 2886000655) (lf 100066832859176) (lf 2886000655) (lf 2886000655)) (node (lf 1679437) (lf 12617629710) (lf 1679437) (lf 1679437)) (lf 136905372803303)) (node (node (lf 1225023080250851340) (lf 3424599) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702591025317) (lf 131955086458956) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178595473) (lf 1062942981286101034) (lf 132505178595473) (lf 132505178595473)) (lf 9298240007367613317292)) (node (node (lf 10671579275) (lf 1144021517400522768) (lf 10671579275) (lf 10671579275)) (node (lf 136902151184553) (lf 9371900851529957670964) (lf 136902151184553) (lf 136902151184553)) (node (lf 8120967257) (lf 846770199574429734) (lf 8120967257) (lf 8120967257)) (lf 139104933028083)) (node (node (lf 22542605918217) (lf 878307492533633076) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557171361) (lf 765699906710355976) (lf 106115557171361) (lf 106115557171361)) (node (lf 1013431976714764448) (lf 12752224318) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 17114816755)))) (node (node (node (node (lf 1204363) (lf 9335178535360133824700) (lf 1204363) (lf 1204363)) (node (lf 128105521160357) (lf 92368640737296) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412634141899923931268) (lf 9002677717688710758412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8929278100447367282850)) (node (node (lf 11476885643) (lf 3457327) (lf 11476885643) (lf 11476885643)) (node (lf 16174620817) (lf 136350985551916) (lf 16174620817) (lf 16174620817)) (node (lf 8707800064226900869260) (lf 90169885884436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7315742763)) (node (node (lf 10134659219) (lf 3391851) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 138554572243056) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728659) (lf 104466222415934) (lf 1728659) (lf 1728659)) (lf 1144046262788341966)) (node (node (lf 123705863954577) (lf 13690830883) (lf 123705863954577) (lf 123705863954577)) (node (lf 1564735) (lf 14161084424) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 846777896424374314) (lf 1810635) (lf 1810635)) (lf 9298276040562678857908))) (node (node (node (lf 9463472261) (lf 3162371) (lf 9463472261) (lf 9463472261)) (node (lf 128654337392778) (lf 900814493138124816) (lf 128654337392778) (lf 128654337392778)) (node (lf 128106595147913) (lf 93467883945996) (lf 128106595147913) (lf 128106595147913)) (lf 16443613413)) (node (node (lf 918813498284261508) (lf 3473729) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1089970077883973778) (lf 112162400469046) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 131405666967695) (lf 12617678868) (lf 131405666967695) (lf 131405666967695)) (lf 68726792478797)) (node (node (lf 954862087049461892) (lf 3309941) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 7527136360068471586846) (lf 1515577) (lf 1515577)) (node (lf 974937) (lf 15570567272) (lf 974937) (lf 974937)) (lf 16175194345)) (node (node (lf 29140078370853) (lf 16643981347) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 950360687451242532) (lf 8523341855) (lf 8523341855)) (node (lf 8389402717) (lf 846777896961245234) (lf 8389402717) (lf 8389402717)) (lf 16577781943))) (node (node (node (lf 9597689991) (lf 3195149) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125901) (lf 105563719991326) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443753096) (lf 6789068429939049660430) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15503777959)) (node (node (lf 113810124955787) (lf 3359055) (lf 113810124955787) (lf 113810124955787)) (node (lf 101716973740181) (lf 139650862661696) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843418129) (lf 765703206855852070) (lf 62127843418129) (lf 62127843418129)) (lf 132507057823917)) (node (node (lf 1261056275651919880) (lf 3539325) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4362543145) (lf 9298275998224501112872) (lf 4362543145) (lf 4362543145)) (node (lf 1728663) (lf 846777896021721124) (lf 1728663) (lf 1728663)) (lf 68727329415221)) (node (node (lf 3691323431) (lf 878301994170105896) (lf 3691323431) (lf 3691323431)) (node (lf 175926223028280) (lf 76974940848136) (lf 175926223028280) (lf 175926223028280)) (node (lf 2089183) (lf 1062952878501363768) (lf 2089183) (lf 2089183)) (lf 9187586568371679461560))) (node (node (node (lf 756683911430455428) (lf 3408159) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7449436175) (lf 113260972589096) (lf 7449436175) (lf 7449436175)) (node (lf 44535388872717) (lf 114358739402766) (lf 44535388872717) (lf 44535388872717)) (lf 136905372803301)) (node (node (lf 88520417992845) (lf 3539291) (lf 88520417992845) (lf 88520417992845)) (node (lf 134702859460757) (lf 116562057658446) (lf 134702859460757) (lf 134702859460757)) (node (lf 132506252353741) (lf 828760198708920370) (lf 132506252353741) (lf 132506252353741)) (lf 8523751535)) (node (node (lf 10551960982613777399830) (lf 11275624488) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1116994424628740264) (lf 1080973874617516096) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 14564368585) (lf 7010564480006927826982) (lf 14564368585) (lf 14564368585)) (lf 139104664576181)) (node (node (lf 57727112241161) (lf 1116991674574110772) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 10738532360) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 15839232108) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14020088513050675347548)))) (node (node (node (node (lf 1597587) (lf 14093884496544902398014) (lf 1597587) (lf 1597587)) (node (lf 15637749897) (lf 105562780467216) (lf 15637749897) (lf 15637749897)) (node (lf 6912860231) (lf 103364831576076) (lf 6912860231) (lf 6912860231)) (lf 7047258181)) (node (node (lf 42334217674763) (lf 3408183) (lf 42334217674763) (lf 42334217674763)) (node (lf 131952939434128) (lf 105565196386356) (lf 131952939434128) (lf 131952939434128)) (node (lf 1695823) (lf 9002776801278559600660) (lf 1695823) (lf 1695823)) (lf 15906726091)) (node (node (lf 12013756563) (lf 3309933) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 139654889193596) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762089264516544363790356) (lf 129754989854828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 62129856946257)) (node (node (lf 123156108132496) (lf 14227767331) (lf 123156108132496) (lf 123156108132496)) (node (lf 8523358271) (lf 116009215361044) (lf 8523358271) (lf 8523358271)) (node (lf 1827019) (lf 101166478721066) (lf 1827019) (lf 1827019)) (lf 8523800691))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 1008916277358231568) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906181) (lf 846777894411108364) (lf 128107668906181) (lf 128107668906181)) (lf 16443547813)) (node (node (lf 918828891648401540) (lf 3178821) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638579221) (lf 131953610063926) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092566125297806) (lf 134150351650836) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 68727060930605)) (node (node (lf 253975) (lf 3424633) (lf 253975) (lf 253975)) (node (lf 35737953558569) (lf 6715425583125804515368) (lf 35737953558569) (lf 35737953558569)) (node (lf 778263) (lf 16375873652) (lf 778263) (lf 778263)) (lf 16175145169)) (node (node (lf 88255274414894044026257412) (lf 16912449571) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 14966784056) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 101167015591986) (lf 15101305045) (lf 15101305045)) (lf 13872496543863466164280))) (node (node (node (lf 10134610055) (lf 3375377) (lf 10134610055) (lf 10134610055)) (node (lf 12684992653) (lf 116558836432926) (lf 12684992653) (lf 12684992653)) (node (lf 7181295691) (lf 90169483231246) (lf 7181295691) (lf 7181295691)) (lf 66528037642341)) (node (node (lf 927828394321764490) (lf 3539279) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 134702859460787) (lf 15034024032) (lf 134702859460787) (lf 134702859460787)) (node (lf 123709085573325) (lf 1071947981517602854) (lf 123709085573325) (lf 123709085573325)) (lf 139104127590605)) (node (node (lf 1261056277933621256) (lf 3441023) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 101717107974313) (lf 1117002670294368300) (lf 101717107974313) (lf 101717107974313)) (node (lf 2023623) (lf 1098981674178215972) (lf 2023623) (lf 2023623)) (lf 66528306045013)) (node (node (lf 127004935774343) (lf 819749701120606252) (lf 127004935774343) (lf 127004935774343)) (node (lf 21475369016) (lf 6272532570977943535624) (lf 21475369016) (lf 21475369016)) (node (lf 12986944728738600517712) (lf 107764488110136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 8523849851))) (node (node (node (lf 900812294115631238) (lf 3522847) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7449600015) (lf 136350717116456) (lf 7449600015) (lf 7449600015)) (node (lf 100344237589254090412032012) (lf 765699907515662356) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 136905372803273)) (node (node (lf 10805715087) (lf 3440993) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759956) (lf 138552290541646) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085524113) (lf 1062947379332612146) (lf 123709085524113) (lf 123709085524113)) (lf 110621361578709332567834702)) (node (node (lf 88521357615247) (lf 12080021539) (lf 88521357615247) (lf 88521357615247)) (node (lf 1414164371210584090) (lf 9298276011418640646208) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 16711885001) (lf 1071960076548161574) (lf 16711885001) (lf 16711885001)) (lf 136905641205973)) (node (node (lf 57728185999369) (lf 918841539252813888) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663171) (lf 91268592222216) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 114361960628286) (lf 1876163) (lf 1876163)) (lf 14020088513050675347548))))))
set_option maxRecDepth 524288 in
private def p35081 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x219e28888669ef3035425e4f778a2217142974f758a2214ba7b9c40b0a553dc645c887d02f13dbe288852a9edb24144814f6b8d361cbc7634f6982360ac27b3c38f1a4539067208158810304fc788407f80fe00140404f658b86204a77bc6771ded3d8e43a895b1ec322c41ed4f5f86820f7274bc6490c5e3a5a7aec5d1018605ea7adc5390bc13d661548dc69eaf1dcc3c086169e971ea42eb876f0ef21fa47a54f558ba20ecc0bb4f538fb218c43ca4f0d8b6e3c327a8c8fd1e9f253c4a68f4d8fc61fea7a5c82d1e931c0438286169e8f0cec1884eff8b9e3bfa7a2c95b11f53d0e43a81769e8317641e08f3f829a063277fc5e111f6256c43a89591dfd3cf60b780cd031523962b6850f11c9229645e88a49e77388c79cc3d91e6f240c48288b89e0f16cc7834f358afe19fc3ec4f3391f63cc64ad89589e5f172436c88149e5b173c3d183a5103d3c1e0948f069e5723ec7114f298b9e1e8c1de881e9e4f15c42f04f25903e3c8e4ac895b1e4322c41ec4f1f8dee208278ec1670fc617440a182a9075e0e0c454894f10ee05da78dc7a3074a3c1278cc7a31e093bf62e98efc9e2f109422a4f159ca21fea789c94f12993c462e8839d02ce05da787c8e9120a25543fd4f0d8fc63c2e3fd8f099ca2388a473c94111cd3c1e28785690a4219b47114f058b9e1f7c76f881f1e072534780c94f12b92396290815910d723944a7886a9dff05dc2a2881e9dfb15f47774efb8c9220b277cc7fb0bc23946728894c9def1ea42eb866f0c2e1fc4380882c9deb14443bf86a30c2d3bce3b787790c2d21f6482887c9de31eb43ea4eef8b8617ba776c5630fa93bae3e08ee9920624144a14ee787b23b9643a8ee392b622c2770c5d70f5220ba76fc7df0ff511ae23585ae8ddf174c3774edd8f523b6e3c18ed98af21f520ddc03503753b5e2e2840b0a59195e32b86550ac93b5635387109d631ed44174e958362195c74a4e538362394c19285650cae3ac2729c1b103c60dcc3d58e529da7183c301805b03c93b4601f80bc9d9f250c766c90510e13b2e31786889d9318c43444ec78c5e1ba212bc0f9016908d6350808f04ae08d2762c8090c6e1bb205fc637102502ee05d8007017d3b0e2bf85649d831a841184ebf8e7618bc327820d0d110b960da82e49d7b18f43c74ebb8d3609aa75cc64f041a3a22730c54d0a9e3982172c11b05ca39b275bc5bf0a5d3ad63d68eb38afe1a143eb4eb180ce0792757c09504653ab61fb847b0811231e47c88c68923121424885ae9d57046c754c03f02611b2e34b86ca9d4f0f9c1514ea5849a08d274ec71d1d393a8e04380aa9d430fdc28d84069d3f06d4301860b03d2004415c4e9d8d2a1b1a74dc5770ac93a66023852902713a5e397868a9d2b019c0f34e538cae15923edc0471ca51f4e3e9854f0fb5244649c891090af252442b4e938b92204a748c60b0e2120de41b8002907720ec0014e8f87ee18a428d84089d1b06bc02282f303a524de2bb852e9133251c44c487382ba21264248872908716a424c476b8ed620660958843126d204640885991031106e1fd841a926b019c2b249258c921a2a462c6490d1120fe4628925126920e608a8743035a22fc4628839107e226449a82ad06921da2745c1af008209940e54e8980c20792735c1e103c6003c3018236924306bc7354845908a2482445c947111512e60d780490c820742031c3fd00c612e4328842c9d0f1a7434f85ae9d0b06bc31f874703a6002415a449d840606bc74281cf0bf217ec24e4e85800a001c0f2860304653a0e35082329d030fec0248641082d39fe1fd80490c821062433c5790a61210e4218866893b07940078232892f12742cb84969cfb119424c4e7b8d9639e60558e77923e216e47c885a9ceb2164461c939118539ce0d780490c82073a738c91d110b24e44424e6f8d56026411a4e6d8e8e0ada735c63f0e8e0adc00481d297cf09bc5f34e698d4e08ca377c5bf0aea17b2375c6eb0bf61bba733c95b10e92e2631c880e81c3151c43c894111dd037e06f800f01c12e063a382e30f2528f65c08a3b1482132451e4b8197022e142658b889703135c2688b809ccb0f74731c93f128222d2730c5d30bd220b42d484ba8d23174c2bd84ff0bd91a3e34885f90d1d397e2e985110aea159272ec5d30afa17ba72dc5d309be118425e4e4d8baa393272cc08f049a02d272bc43f086215925cdc6a70e252e665cc8b9b0ac9395671a819308af05bc010445188ae15342284e5387f614a431e841a8d471a9435185ae8cdb23f4335c94f11c917d633685f50cd539464a788fc88ff116c23f48dd835e06c41114847908e2372725c57b0ba6139472585970bd514fe2a2853f103d393e2ea842508c2137425e4e4d884a1302725c4250ba6139425e4e498ba613c42e085ea9c8f11842494e458e960ada38bc6a7046d1c5638b86030e29390e0ae8e4190ea256c4344e3f8f6a0f3a71ec5d102ce1f940bc8e3b903e38e643e890512c538de04b82349c6b051c0b681929c671c2c06e4e318c621a1a717c6d11c5b1b7c30b4e2b8da61b8430b4e2986720e64713c2a906210b4615482d09c4b15cc1a487c09c47172c2b485b30bc138860a181769c3f172c26c85710bc538762da85cb09aa17762b885dc811b023404885ae9c37046c15a4e19834e06ea70bc03f016d) (ReplayFast.packedGroup 6 0x174c2f645eb8ba617aa0f2c1b103c9078e0d881e283c306c40f045338a2214ca296c5110a5914c6288853088db0ffc236441787f6105a25ec5d5097917ce2e985f2885b0ff42164237836608da118c1b3046108ce0d98232897f175425f44bb8baa12ea261c5d5098520d62eb8834905b175c41648318bae20c215bc1b5056d0ae60da82b8856b06d415a42b1836a0ac2159c1b50565386e0da8e1a832317640c8418b8bb2062a0c6c5d90319063e2ec818e905f175c41748338bae20ca843c57b210d42ce3f48ee0a1630f0c7f64f7b8f5e3dea11ac1b304693ae60d88eb89cdf06cc737449d84921272724c57b1c9138d62ec8e34a15f196c3e950ad8faa1f4c80a87a71f5542ae3f887ef0e0a3bdc7ab87d2832717640c950a9884e1592853c6bd1a7542960088136a14705042eec5710b9605747ca85dc90e715c44398e22a143118424c487390e6241a84fc57f213b19fc3e8509b9faa1f0284cc03700ed164e1e38592a12f050418a500d8a221e148064efb8f663bea84ac7e91d6140fe094903e8d9b1b347e950938baa10942b2509187763ef2847c2cd059e355a846cfd910ed3cf62ec8f3ca117116404d8498a113196c22650878ba6170427885eca10b2554469c90511a5420e47489549f5b174c7d650818c6a1a2a068c7d50fb21dcc77b40cd819a0344010507f88a2113c318864d0d1121d649d895b10ea3f0a2f0c5cb0bc141f63ad907b8fc63be2802c13f200941e61da8fbc929b253c4a687faa0ef24f43de507589f20672839c7d1101e196c3578726a0e30ba41b8506f8ba204fc0bb4f5b835e3d6a836c39b07b541ae7c9815ca0d304847ba50678fda1fac30b506589c6124a831c6610f361f0a817d02f0fa5418636a906090db21b44a088b507b121c6482887102a9408e3ce9022a0c31b3430b505f8b863f3282ec2e9071d416e3bb87871e913fa62e787e51fd141663e1893b12b3256c2e78959103d3bbe2e98eee867f0cfc7db4fa58b963e942f050579dd21f0a82ac95b12b23c02829c8fb20a3256c4ac8f1f8fca3c7a827c6d910213e763d6877d06c21f5278fc3b50b9e3c7a780c7e51f3922a678088a89dff3bfc826c5390a6e38ea825c5d70e1220b441887b507913de62ec842509d23de2824c347208f1e743e150458d5e2052758c5d9078e3ac2821c5d90e120354416855f09813fde3f285cf1fed147e287851e8a5714ac7b9840f0dd1410681083dea07f1d84472503d8ba617bc2f5903b8a060672450c8791282228480450398d363f4a5aec66116b914be2bc852ea06f0cfc1ee5035835e0bf2819c7a90fa940ae17e902b05fd210600188f910813c9e2e88f269cd306cc7345031827e0562817c72f102140b6038815c9c4317441de8e20a05701140e74fc38ba23f0a7c2c4251f0923a648288e890c722f443148d792b6235a741c03900ed057e0d98e8282ab057c29c8154a0530eec80450279e62249a812c7d11ef63bda811c14103ae3edc18a889d116140860ac901f9f2622d2297c5110a5d407629c853706293dce2888f729daf144476b501b920e406645d83de925724b44954eed8aa23bb280bc5c90db2203a80ac7ab0cde1f42809c5650fa219fc21650118b92203a807c6610f854036207852a926f14442e38789126d402e1d483dc8a5f1dec297500983ae0c52803c961112f24b444b50058fc61e6c7fd4f8d8ba23e32801c7c1065b0cb44a65001873a3ffe09f83d91dca3c427b8c39d0ba2030c7b883da9ffb3c4c4594ffb876e38ee2e78e3a9fe315cc7f84ff98b9e1f941ac8fe89fbf3f7c3e04f258b9e3c927fbc3b5103d3fd62b0855f065d3fce23085ae9f470e6c7d14eeb8ade388c3b08eea9f7b172c2db87df1f793fc60ac8ecf0f810cb64a7893c86570cac2b1832c9fdf1f8c3ae87fa9c7738ec0bb4fed8f6a3f1e2eb8fc69fd70d741fa4fe98f360e7c7924fe7896e037a7f2cee307b53f8e1ac8f3f87360f622c9c59b0b263cfa7f0c75b1e993eee2e98fba9fbf19ac49e4f058f363c1277cc5cb0ade16dc77c4fdd86223f6e1c1889f1fb3253c454489d92b622727ebc2a91b713f56798893a91db256c47685469fa71ebc3d986169fa3204c40a869b0c6e1ba2794c58f1e513f3e3a787c09f9b174c27e857b0bd522ee45e88ba9f97258446dc92d11b53f2636c84fb09313f1e3f4882e9f8b1e242e388129f870ee47104fc18f3a0cf47134fbf8b961e743f283b11f7b207c79985e09f77140c2f84fb9875a34a27dbc39907b13ed62e783bf1e3d3ece16681569f6303547274faf8c9e1a2a260c4ef09813eb62e084f70bd53eae33b8fa90c2d3e762e787a31f393ea636687ed101d3d6e31a81cc8a5f171c2974903916222e44ad890510ea240c7ad81769f4f1bdc3954eb78a223ada7d2c39f1f453c9e793813f120e05dc43fc8bd10fd3e8e481890511720f6a7d0cd051a420b2c6634f9f86823e2a7cec3bb103d3e6e2d688129f3325044504f9782b23e5647f8f93928221b27c8c6bd1c293e3e3d587a70c2d3e3677381769f171f947c34f89916222e44ad890510ea240c0bb85850bc13e1e1d28f231e593b8e77189589f0b1c2425d4f838bae0f140c685ad105d3d0e2e581670bbe23ec4ad813f07663d0a7a2cf4510e93e0625b87129eff1fc43f786169efb00fc098801701793dee28a87ef0e99)) (q (ReplayFast.packedGroup 6 0x431c54b91b90a3a3c042008a9b200a1ea41a287d90d0a29aa8dcc74f0faa1ea47808a9aa00b05747568069200a29aa756c0711d5a2a1a8dbc0c502e946d654491a7152646ce71191b191f646be7338f5582ce3d528d6c3c31efe20ba8a9c16722a540163429004a3571af454651a987722a1a8d3ca19032a29425b0c56d0ae22d82435c07110d546960388eaca347232444451a1950a1d9c54c519f8e1a1c2c30b519d8c72105a8ccc82d105e1bc41cb91990959466e4a587f691971f8c465519991be21fc0bc5197818605e28cac6050f1d464e31e8414a3231a0c27e8454915b22b44ab446588ca126a8c7c943231b3db42f047458e8a1e3a8c5c08b0169462619e87c0a30f1f744075185884a12ea8c1ce2f20ce203a8c0c58b090145fe7b690b68d9b1b54366517d8b5612628bdc63d0831034e0698020a2f301840f451778f76343a723c4e11c8d45d63d487d881a31ea406851738fd245c63d4882ca2df1e8c871516d8cf6185a8b5c641083545a646d8900a2cf0ebc0b390b8a2cb16340ba5163884a14228b0c65b0e59457e34d86e89d8315d4760515d8af613f42f9515b88021d3c7b751598b823972892c5770b8e1b642798ed7081644928abc3c7031945561aa87c09fbf3f7c2905153876e41ba8a8c043082d447688e8960a29f158c0c6514d8d020db43e9486b90d614828a5c5bb02521d9c2905149829a1ed41e3832ea28f16a424d51458f6a0f1c41a514380d2114a7e7cfcf1ee94506342867b082d436e0b390daa27f1f7c895c79b225544f60088130a2771e0c1b687d4a273257c0a08546a26f20bc41683970de205ec255913591b621ea899c12911c944c683385ae8d3f205440985af0c6e1a7c37450ed8ae204a4876512f86aa0564896c5450f8140168028452a2571bd440e51298926010c20c51278b8617aa892c493092e1194891c03f0169448671784630925447e3d882af0e993ca62c5881c9c433ca4710511d91b612aa88dc7df0f36207288cc0c3077e05ec71c881e9d9f43f47679046a22f005c0985115812a39a2889d0fd22233b3c712510f906e2202886c0370172003c03c510b8d5e1ca2884c7e5220f1e6c40f51058dfa208a834c74f20d1411e1a49046a207109425e5101a02a419c40950ff82820cec0ae50fd82820d240ae50fb8f363ef287cc4010a3938f60a78e3ca1ef208c4b190f590fa05ea879c57d0bd543c673388fb0bc1201640285aea1df3ccc2f050ed8b661d8433650eb895a3f2c41050e9908e24ba873c147004143963cd90e38fbe207a870c6bd0e51412e2bf86852096114a86fc63d082d1e5e23084ba8f231e5c2fe8790a1bb15f42f950db8fca0ebc71d50d98b1a12a2336c5df0cda148286bc7e91061210642088f0a1ab41bc43e89630dee208a869c7b5105d43462bd85eaa19f18cc20b50cd8aee3dd2435c86b02ad432e2df85750bd543263a78e24a18f1d6c71250c5809219040e950c391f60ab2860c573055942fe3f4882ca147116c253504b8abe1f5a821c6850fa540a623e858b0ff940162af87d89f7f011c20b4fab88c212f27c4c6f70776208a7aac13f1ea93e162e085ea9e871f7c7da4f0b8c6610520e1c1c50386106a41dc025024601cc41d884c9deb10942264ec18b7e17ba756c34521453a9601c803d0a5901760a7805d0ac93a762098f6e9cd71be43944e558e9e04842984e3d829200824adc66f1f55253e3b88ef48a5714442954949a086412a4a3c5b71e1525062e58f889207172c4814839858220e249fc5d91ca924e60b39004925b1e8c81449238ae23d0a48dc56f1f7d245e1db8e3c922b139c7c244c18baa13020ddc62d0375242e0d88ec0921306cc73549058c363a7247cc1b31d8122f60d98ea48bc7189475641798ba205e2156c5cb0bc506b60d682ac880b0fdc202440787ee101a204c3f7081106e60d381b8837f069c0df44a98b9a12a2290c50f0a411476287851c903f173c40f417d8ba205f20bac5d102e905ee2e8817a9043173c410481d8b9e2072412c5cf104912be2e684ae895b173425644a78b9a129a255c5cd095506f60d381bc912722f444948ad917a22b2477c90511dd000e49c8002909f24e4427483b929220ea460c9491181220e4a4888291ef252448d4861925a21822a3c9410a8d223e4a0888e91eb250449f4699929e1a6241ec94f1079233e4a788ce9123253c44848cb92b6232a453c95b114d22564ad8894915f22bc48a48c9915e2322211c8f90845214647c88508bef251c2fb4837928e20da479c94712451a6648b86988bef24242fb48f1921617da2c8c8f70b2123be47a8590919723c42c8483d91e616422a3c8ef0a8d108e4658422800720f400150bd8f363fee3f281671ff542ee32281db8352076a85cc14302ef17440bb50b78ae2177e2e585de86370b643a3811d06360ad27b9c5770b8a3dca411c5cf104538963ce8e24a01b171c8064efb8bae3bea85ac19b1f753da60da8f689d1f00cc7474eaf83663aba75ac3671d693a260d88e88970318fc5c04e6d836a39b2490c2e312413a161718e849c8b06d4722471783661c5a0e9c1af03a507460d781d0882b0fec20a441987f610623a6c5150e9938de0d98e36839b06bc0e641cf835e073a0e5c1af0395079e0d881e683d306c40f4422f836608ba2f8c5d30be117be2e985ee8bdb) (q (ReplayFast.packedGroup 6 0x5043b38eaca3e70d146ee50ab8f5220bc8558832a3e30dac3e950d58f360efc86a51ef9e2621da8f6c3b31bdd245e0618916a3cf0ed46ee4c4f8f76313a8efc57d23b70d9477851c38b8615f48e151bf875a37728d3d0531c45468603880f0a05f1df43e94b618c5e20422c8c3c5216511662fb88be81e72a2407984590336066454a8a910b2224e682f8a8a8b23294450c8a990b222a5c5b08a8712722a6c1e187b5105e16647e68a8a96c315b45288a19027e459c43c8f93205a477a2c8cb610b222a1a5b0ca990b7615b4287813f16c2468454281291d5b0cec4724b618afa04fc4be897b06d6034454d87df077a1e8c2e891cb10f221f42a38963083a209437886fd151e13ac25d89e58b2e17aa22cc0f31512279454a8a91152611648588a9b16c22a5c3cd8e2311f63cc47564eeb86aa3baa756d0b11fee2a6a5b0c4590b230d948ed44a187121df48f0881088b32a4c54885b316c22a1c0a08459152e12848d38a5112362a6c3f483c510621c2454784cf237e477a250c1730532067a22cca87028216cc4be897b205e2a6c3d18459234e0ec425091e7150912861c4877d06d620443e986d90d022a3453584d51d5911663d181410b9616cc2878167075e459c43c8e6710fa21fc47d896321ee13143f285470b22209420e84a108b21bc425d8a8ea05f1fa47a587a9216620b41f483e5205d47ae09491e986760562816c35b2059479e094833b0552056418891e5913a21a28f1c05b2131478639d87d2a3bb00f420d51c787fe16ba4f2cb6101e62a2454a8a9115262a648e389e51536388c47f88f523ba2a5c3ad879b0f820d6c8efc29514d547765498e2311fa19ac8a58a8506ba476e3d691da93cb2a6454883c30f6a20bc3ee89e5152e475e3ad8ef893cb279454551c795322a4c5488b61150e431c54b91d7150e16cc3d491dd234e29441e288330e122a3c26791c723b547763d4916710ee19ac8a58a8506d6476e79a8a8aa2ab1d748aa51d3876631ca5accb590bc1431e8638f5d9dd2388a7a9c90710c603c24f3c3bf1eb927963d483c3105e1fbc1b2857f1e6a27944f38f52a1ef16cc2ef4fd78e1212ea34fcf451c4503ce54480f31522476c34f8a8a9fa3399c8a9486ba3a621a234fc86b152e170c0cc8a51033628642e9857b1c9217ac26284e5151e031434f90b115361e6c48b469f827e2a1c1a4879d0d3e2a6c1de86f521ed1a7e546845b0b7204fc38d87e9226e15543d78fd11fae1d3c4728129150a0e2434f816102ea21ec46d86f909553f5e543881307120f941598a85075e3f5a7e8c7e907d20fbc7e8883090d7170c0cc8a51027e25f44bd819b143215f48e18a9b21b62a1c1b287ad1f3a1f543ec8a850e9e04a4545856d1c921a145468a6b0b7221aa86dc13f0f46436a8e1c7e90f5242cc41683e907ca40cc3ec88150ef21dbc32491c2a3b72a2407981990336476a88cc13f0fbe1e6c88c51db95162a645288a190e3639243758a8d09ae1af470684e5151e031406f8c78a3a319ec3e94f5386ca1ed48e88f532065476606180f0a3af2a6c848c7a3212147563b38f4ca3a7399c8b340f381e62a2a8e8c7ad20660f0c3ec882f10661e048e7c6491efd4736417883320661f643f887ef0c9218c430b51cb87723d728e4cf7f1059471e1b78ead14d541f67118b59875e059c47d8e67217103ce5b08a8901e6153c2bf8b5915222a4c54b85b30bc223ec798907d10e62a6a83ec3eb1f8d08061ad866100e208025acca9301e615fc5488a9920fa2a5a0e1c3b302f103ce5498a8901e6070c5ac8b6115222a6c2d98e2311f623f4798866b238e47242908129150a3fdc3cd8f9d152d47263a78ff70f321e6c3ea8a96a38f388c47d8f31153647167808a86a287059c1db87e51dfd43b602081d2a0c71e6c3e048738f363fda33ec6750cfa185a0e1cb5916c22a4c85881c315222a1c2d98e2311fa23fc33588f50a4238940948a97150a1df481941c38b961fa4858874f20662a4454b8a870a1e388c3b0814106921e7447d88ff150a21cc47688f51f260e24034841d208e0564409865b0cc204842e4845314d6070c1824b5996c2450c5ac8a929c4318dc3c94b599522388c47f88f5066e2d641b1836514d62a6c8318a9696b3388c47d85b3066e388426c8ead14d60dbc1b48a851c4623fc7c9812921da05640a08b589c433cc473391a7150e388454d514396c2450c54951c38d36185a8a1c3e91f8e1ebc3d987990abe1fa441890b321620fbc19b91430e9e2a4419b8e2311fe23d43e08a96a287204434d897b152225f45438617028218bc31c914310e503ce0798a90a3830ee46ee51bf80e20d6c2ee40f381e62a628dec8f1118e1012079c0f3152546d67a191619c72454a802c07123760d6c4a187bd9d9a0572079d005236a03942dd8a8916c20fcc38d8e2309b223ec47e88ff120e2404798866b1e2623d4431892b237a1474290803301e62a5c3de8a9b0bae0f0c3da8833105e16943f8819f029a0ccc84986570e251ef63ef879b0fee1ef438e881c8d771fc438940f38f5a1f64342916114d61af435d80f31cea10128dec3f30e9e1d6c7788a96a3770d6c33087c481e701c407880f3010a02aa8b2c0c522ca12aa802d005152546e634287d8a00b46d42dd8a8916c20fcc71184d911f623f447f8f310cd623d47c98a870282) (ReplayFast.packedGroup 6 0x2d66303860d0e25184e300800b0c2604c43c78f7491cb07a43d9865310691f8643a8f5d0fc216dc5ac47e186d22abc939836910ea3d743f088e515624ace0a1879d0ade0ef4910d29324421782949d05511f52d6647287e10ade2d62939c8e502861f8443a8f5d0ade1624939887911fe17842c28fc2a4e7171c19b88f520d238942a7874f24e5486e2698922a0d323d47c990689daf15dc7b98ed70e9e048490d47e186d21f8243ac36f06d22ab4959819906d2294c0b385890b7e15d494981211eea0da41b18a9d0e9e21d47125293a5660da41b18a9d0332294c0b383370ae64a4a95ac57302b14ace7608588a0d315cc8348e248ddf16f4377515b8b16129a834d06902b11bbe3ef86bd0aea16fc37784c508b644fc4ae88cf1e2611f48ad87f6a4371e7490d4fcf9ede3f3c7ba52ad85661d2c3a4882ea4df3dd47b7811b1f9f011c0984e418f3a15cc8b3816710f2390447a81211f9d3f563e08fd5103948e62bb8ed69ebb0da45544457807e010c29640cda46603340a5d2330322063c0a5845692373f4c4194849808248e22c4c84924de0da42c48aa891e3022c06e458990920da42c487e186de2ab22c4d2ad123621241b483630eb63d7454e445d804a3c4c46785b70b961af4269842308fa101c45f85f70fc21ff2211c58908b6117447688f100a6108a958c5b7255f15c42f0491b86d2246a956c8eb10920da455752ab8cce4a8e457888891d72124937836911d62aa290ac5a9092544be04a871691d721241b7836911d62ab234fc69f217123ae1b488eb1237212455348eb90920da41b18a9d11d61d3c4248369225e246c558512f8b6644bc1e2907d14a544be4c289810fd215c47e388310f661ebc378912f10221abc3668e2d15562a8c26985df120224ac394512f87de3ee2475c8eb1ebb3d7471248eb909223961b483631539212690a88e50ae64a8c3b085b302521484335893d11d6212489752a98c161e4a951d21506c64a8c55d8141072e4a447e08a5f1f320f144af8f0116154a9e64282c3198d4a8e1b19215157605049518b0b242f3c044529216a5474a8c7e387af06c60da455d82b30552340c952c3ef1b8d4a8e90a857311ca0d8c19b8b090eba16dc2f088ff11ea1f043ce8abaa42b0dbc90a8b06a5071e8c7de5265a11a0e0a90ac8e506de4a0c90a523382da051c0c6521586de0d8c56085b30ad20cdc0a0923291cb49bc1b788e5161d44468d184049fb7059c3f18fda96630ebc0a1926302ce228c43e817c91cb49bc932836f06d20d8c8888b03025215cc19b88e516620564434889d157a485c5894b3182822af2472c761254604a419b88e5072e0f145988141242a3f02951c1290f224a8664583ef1969239609483371f8e2af43d7814105520acc4728c810b620fbc7105111a4de0d8c5818337157a04a409f87610ae644440ac4e2d8d3638b2652c3ad19494a7e3338073253b2144489529b896e142294cc037016d4a5e263929588b612aa7f8c74f1fe14a4e1dc8e40a523498c9339166a4bf04a492f526f87e649ba8c8c57b23214a3e3ad8e04a51b170c710cfc70fd21ebc4098e2110294a0e0948b06a1cf052c873526f86c60da41b7926f066e2c1c5568ac125061d9c58d85c325134844571528382822b8c5838aad02524a0a938c5c124e13f6e15483af1fb6498a943c4ed0be149be937928725121d74945cb090b864a2a939c7e924e54a26943836906de4a24945d21115b94a262e1925ca50f4994937812919194a160a0813f14a94a0e90885b111c94a068a785ef24ff153c2a88f82a4fb15ec27f8454a29f166c2cc83c5229e49e61e2882ea4ef457456e52198b824862937d26f06de0da493b879124f149ee2bd84ff0be549e6557875b1a7d49de1b485c324222a8293ac4ed0e2549ce40983e11f8d49c627c85f0a4df0da4553526d8d7a1f8c3fe52638286498a756c1291d5949ae30586e8a4d311b42d7526790fa228a932c369026941ee3ae907aa4c70ebc7e052618b6e482a477c8ef12a9497e2dd88e4a4bb1e4469f4e418286390485c4f0f9e1e148292dc3ad24b3089c6d45257910a216292ac6c30ff9494e46b84aaa4a315442f7520b8eba482a927c11702a149363028792a14b0014852524b808a492631f81d2a48f0ebc67d5245800e005c09b491b8b66246a921c13f1c8241ba920cfd50f8548fe2c185e0886711142198564a47b19343258564972b15b42b9857117292d863188b60a47737ec6e382c51ac147fe8ff85dea47318ec13481d287a317642eb83d0a46f05047e04f979f2e387291ac14102b148ce0ac92319f2a1782917c7610b723f7a841d0831dbd48b61968edea4573db42ef52298f823ba677485dea44f15cc47a8f930f8615140ac5225800e08ca756c5bb1d59488e27585f0a44316142c18e3a914b22944b2521f9e02257c90ecf9302b1486e0a08ff0a43313dc2f8521787623f0290ac8a324273b340ac52118af617ba907ce25241b3f54780520ba0063fba84dd09b1e01482621284e708a9481e26c90b687470e8c0a1894107b14816535835b23cd391e36c8e46a397050c8e551d38186474a901c0c318e548061b287ad1e6947fe4ac88faa3fb3d1487b51fb80e2055209dc5c90db2124a09ac13b001204d251bc071146d47e63ad87c0a3ef23ec7988ff6a3eb15fc33f844c9d5b)))) (q (q (ReplayFast.packedGroup 6 0x4ab461549dd9f8e1ecc2af87e9106232a414c88e592fe1c4a16cc1c716663f1c3d787e9106242cc8588fd31e921a6c35388151022171c2e4879311ca27746e382d905720fd400b800913e604244f589f593ea27dc61a823d185927de11f92cc93eb31146ae823b1b4927ce14f80b704d527ae1e9828d01e527765c08dc691cb3f1c3d78b330fd220c47e9869b102a171c40885c90b86166c7a4919f038e157c2b1854f21620a1c14988eb0a1223947428211042627ca472c3f501761a9c34d89eb11ca0ae400b8e3313b923961e988e493d70f4c00882b911cb30ac0794865838e2ccc7e3855f0a9e1fa441890b113d61c04385869b10ca20544728e9f0b86172402d82930a1208344f9c455147a370a4f5cfc71fa61fa47e3854f171220c4858887516661ecc3d781e311ca23ac149801113d60ae40e249eb96660fd47e38563216640e4946859b13bb064c0cf497f81f2042c25e493f800a004409948658f66078a0e3c1c70fd220c46d18b331ae62cb2403c72f1d95024e0bf809301b51b8600d800d01791b6e6f68da1047e310a0e2c1c50f0e0bf2185c1710b5d072631d81ce838f2ccc3f481c7102a093c8588fc70f5e1ecc59987e9038e205414381c921661b6c765825d0dc235bc40a8b2b1b520c2c6a381f113aa275c71546e196660df46f741c98362079c00a8e2a838f21941538b331f8e1ecc3d7855f0a9e1fa441890b30b8e170c2e489dd0dc207040e381c90836201c7a4919f25a60a34284844d147a37ca403c8650dc207045998fc70f6642cc858801503ce201c177828f04924b4c595897f1afa374c184893e92ff0df46b78d97061624fe0fa89d6900f1b84599825d10211b862e38865054e2ccc3f488311f8e27ac34d88070dc225fc8bc893e93d72ccc153886513ba17242e18fc70f5e153c3f48831216620443c389f3001a25fc7a4919f0d4e09ac143828d007e00dc021850905f641fc51e89ea93e7219459988110f0e0a9c4ee87e910623f1c143828f051a27cc13586a70e2e006c7e949f3a1623f1c3d981e321662ccc969886510221e1c2e485c70836170c3d7855f0a9e1fa44188e59016e006c045919f0a1211344f9466d8ad219b24f9ca3d0a1236b46c3826f18ed27ae1f98d1a93bb17242e38019001606bc0d989dd100e09ac14680b693bb06bc00e800b127f04cc181486596663f1c3d78799216642c496788650b62171c2e1893f0c021e4c40889dd0db60a1c6f589f713d627cc4e88e2113e937ae0d782a72475277696d89dc927f24fc6d1cb331bdd24fe599893f165b0df46d34b2b9bd60df46d14b2990c6241a51ac56923f924fe1128b3310ca170c2e385b10fd220c43788fc70f32158c85990b11ae60a341438249051e1c5c0078007002e006c04a8139127e2ca49538a34965342cc7e390b110ca170c2d887e910621bc43cc83f3146a0aa452a83b31dd128d654e8a35165a2cac5948e21164128d68b383ad10f6225c51a4e21868e354251ac2850502030c0eb8a3490cb2ccc7e387e91062205434d90b31c4221944c090b10552261a96dc2a913bd4b6626f85eaa5af311c11d8da6a5ab18fc0e652d396c21a22968c3ad15394b3e3f48831047235cc599845ca59b09046a352cb8082072a964c58906ed40e65998fc70a9e1fa441890b31c4220545c4903899532ccc7e385550a9e1fa485985d7017617246548e209a970aa46df48658a9e1fa42e38b8910c90236046912296670fc45994b898b8e1e145c48f6e90cb352c00d8864a58f0b1465f52bb9a7608fc67a52b986fa33d2599cb3307161fa44188d7324c7089c67a4f5d857a3352774cddd057a358a71bcd9f057a35226dece6f0d4e38dc2d74d919dd21f0a6b9c6a70461354e0eb8d7a9a97171c3f48fd30f0a4ae44074b3396660e2c8588d4b150d35462b7866120ae17826a5c3ed06923452664c05f06ed2cce85890b307123d745998ac09877341c15e8cc8986708440e54b3385522ab2596cb2d05522cca44fc16724c60ebc44f4c2b986630ac11e823b187530ae6a8823f185530ce6c88d45048230ca632cc651b7121962a7897f22f23f4c00a88649953023422b80b498cb09b41398d7310ea3192647cd4b1952354c1668c8e99530b2c1648ca89a9736f465182cf1a954ae62a78fcf1ede18e48bc4f5da1620e249568d0289231a6c24880b502e23d740c85179803a007c7e94f5d81aa1c4a72ac63b0399260e01f813892ff002c0068fd2913f227c7ec837e90eb194c8bc4865826200841fd852c8fc315bc2f046d5a526178222ec2271b4d0c4e2e386d50f0a203a095c4ab0b02177a02fce5508020fec95c88751eba15c43f085890a320dbc1b48363066e07ac1498a531302260c4bf8a1b155a2a743ce814125762a8447d88fd11fe15dc76b8411113a23d47c990691546389482390fd02b2166c2d885c709aa01bc0358aaf0ea211741898315022a0e5c0959233031e0634432805f106e020c0104e5590ea3d742b8858906de0da41b18337155a2a740a092bb154223fc2bb88f51f26389472a8158a58b16d42ef52c3878a0332960c5b509a6177a95fc0d901ae008295ec08b016d4ae61b4836325722a7222ec8cf0b961874322845d0846199c23e890d0d6e17da95dc5710bc216d45518ed715414ae61f483ef075a37ba95bc0450a6549ce02280490a59) (ReplayFast.packedGroup 6 0xe2450743818c7a0e02796c7df1e5943de10590f6900f192440352d98b824b62128c08f04a130ce01d8c32a607025411753018afa40ca8abc14d22ad452e2b6914a922b175c48a41bb834e06ea485c24f12154bfe12788f88bc700bc2f1524f8aea493a940c1992501492e17c924aa5fb170c879500d8aee403297dc7e5073e441a97cce5f219612d4031865109fa1c4a8e1d1c31df9456e37a915b10414b861c188ab1fb221f44ae92e08f6724ac39647af8f661ebc7bf8f4910613a6e2888e9aa0071e6c8018edea5ef375c61f847b1ba94bc61fd83fd0c0e17fc2bb92f0941f1df440849fb941e27c43ad89fa941f1d843ae8a0e9e1f1d9c787522ba456255297ac5750b7e3dba975c3ff0c1a0ff430384ed25d54bce1fd83fd0c0e17fc2bd84ff25e3113422780750d114bbe2e085eea5db1fcc2d752eb8e2212ea64acc8f19620af464a52e98e22130a973c00d0bfe4b9610881cea5c716b440a52e182ce0edc40f92df8a8a05da2eec0710bb94b76270813b87f60ffc09d52db89de4b5e1ff83fd1fad47d61fd83fd23e94b4e1098f80a59f15e429652cd8252269251aca3502ed4af60948ca2a55b053419952ab849e1ba245ec08f11794a9e1ac92b49dd71e6c7754469819e11a425e528d93c21b9434e882ca1c3135c8704ef589ce3bd2927c5bf0a590e06294841886ff0e042c7837ea39b493c08b8005026145b6339916c900315f43d491cc8ff31fe42c18800a41b1afc3944e41875e0d2472051fd828605d28f1c5830b1e3c9a8bcc8fb1e6227aa898c573241a411a59ac3b31669444e10981ce966b175c2ec83ad076a2cd287bc10723c541fe1ee8ee3104535761e985d70bb20f3c6ae5039836608cc3068020839301040e44fd5811e08ba7c0c635179301040e74bb997722e662ac855b0aba152c5e48b989dff193c0f14ee982ce41ba74fc635043200ec0e74e338c061ba25e4c241179138b639d82a49bdb2aec1d88b0a9bd711244924dd39a9e06fa6e4c3af16710c9e193831f0601370e3a18115035936961d683b507362dc26d1c65303c5368603081e09b1f1a543644d8d80b607926c3c05b03c135f602d8d798c9e07926b7c28d033d2c961da8b24894f129c4104d5f8b6e450a6aec39b1799353e92b80a49a8f032c0bc4d45873a1f942db8efe9a83082c02d8d1b8ca6079266dc05103b5333e3218666995342dc15685810a6a12a2632c56921ed310e3d185691f792236457888c9873194c7444c358592357a187c32705650c361878545061930b62bf807c985700bc2028e75014d30160138e1897f7019c03084bc97e71a841278eae96c3189c5998e710d912d7e321862125562cca5aec69b0ca61cc47c04b33805a38624fbc43d1d0127ae37e882093d31be426684aa93c700dc07a92bc93c31a6c37249df991a33541648d1493bb15e42e3877b1edd2756383842b097523ae2e4913091cb110c319803d0831219631786370fa119ee29a85430bbe3d140bb460f829a0f040ca8190894f25844b188db1eda129c300c5350bbd124679c85e086ef19ec3eb4303807a18cc221841684a3094402080bc838f1e6c7ea41c59f8e1ebc5998303038a007c0e390b10572371a181c1c716661fa40da81af03660ddc181849111ca002c00c80b910ca123c40a430396663f1c3d990b3050e0a3c969830286ef0ddc146849191d60a640d98b33036a183c0d7801d0016006430081c71f8e1ecc2aa85630fd220c42eb8c2d10ca205437481090921219600580190b9202f21bbcb331f8e1ecc3f48831216621941bb873725a50dde0d98b33036a06bc0e3828706ee239661688e51b8123ae0da81c71b96239685883ad13bd21961818287036606bc0058019036a071c5998865017230b44bd4865836606bc0da81c716663f1c2af854f0fd242cc85885c910261d3c1bb8c2d13d2277c4f08e4908a6278c034856f22250dde005801901690c0e59981c7036606d40d781b106ee0c0c6a28d4f04da35021bbd0b113aa0eb40da81c71b950c0e18181b1036a07c46ba4303836606d40d888ea85b318e431e8810838b2ccc7e387b30f5e0b640e28e2b13b907160e2886505b223943f48fc70a9e2e2459990b321620a4c4f583f506060dda475cd8f1af209b46e443038fd220c47e387b30bf627dc2a78b8913d62ccc389829316c2071c3d790b321621e1c408863b0c7230ac4758a6b06060ae4008800900fa2fcc66d81ef199d23ae5358b5d16bd0c0e5358303127e23ac6aa89f393e607f40f88bfa93e735e40f78c0491d700e403e41c590ca0b6447289f70fd23f1c2a78b8916661ebc85889f3186a07144fb87e91f8e153c5c481c7106242cc858829f11d62a1454b8a87067a31946c54c3590ca0b644fb8fc70f5e42c415987e91f8e153c5c48b330f5e42c40e2c787102218ec0e2829e93e71fa44f949f78fd22ccc0e3883121621ccc14788110f0e35cc9568d8d1b8209b46ba49dd90221e1c59981c721624ab46e348e585b217ec5998fc70f661ebc2af87e9106208e44ee8e2d0d9a18dc409859713ee239405d4c2d9a9a363411d8c389857157c2a78c2c93ef2ccc4ee863b13ee30aa616c4e9089930ae96b8d60838b23ac0e28b81860a2cae08d82b893ef1fa411c89f39ae620c24eec2390bf6071c59987e9106242c440a88110b2e1e1c31f89dd1ae6)) (q (ReplayFast.packedGroup 6 0x3c4c992500982860ee480454238c7218dc7b74fc38eba1472450c143077222847e154219c422acaa0fc3b32485237e46f887f02e950669d08ad4a82f4e84a0b927b158d505ea0b9418a83b21dc7aa541b852e29c2a0cd3a1159d3eae2718faaa5734ae46815417a7422b542b991b127d550561d78f26a82704fc72181749e1f16ec7874f278b6e3c9aa08d08d0709503e2db940da3624aba8fcc56b23f1502e2b585bb0eb64ebc1968f4ca813009c0de523fa47e441a499c5f71265501e0eb8ce0a80b39dc36453f7873a4fdaa01c46109c61262a00c621037d4fb699b872ca4e716ec7f047f781be317222bc47d27621fda025c4111d4a115c939804a9ec73d8c0bb4e619cc21c2427585970b3212ec2af882c9c7723ec9f68e3aa7ff15bc9f553fd8aa616ba9fdc5bb1e994fe61ac9242a7ef240c1ed53f58fc64cb43fd53f39e6e4faa9f8c4df0bd94fbe10a8e8aa7db16142f047458f2216a42cc8745082618dc24953eb8b6e1782914c56f2451251680c8944a25b14e48964ebd8a5a3af47ba53e9874e05e2814c5bd2051254e4958952a7cf211c45c53e587a64f8e1c88d22a7c3140c2f943a38ade0d0c1d147bf86a61efa9e1c45b278542a63db90a8a7bf1cbc40753dd8fd24f6e1e4882ea7b30f3469453d78b7a3d329eacdcb19720b0c6b153d39df6185a9e8c7870eee185a803d00705094f3e27590caa79b0d3c7f453bb89ae02849dd93b4a7973b9c0bc53c98af64f1e27285ea8f7f19843df483d9cca1f0223fc4cb08fd14f6062845b0b7a17440b3839d0fc605e429d88770a7a20f29e2d1ef22cd4f0e26584a8a78317e43894eb78aea3ada9dfc54121454ef62bd842509ca113a5b7c75d16dd4eee077886311a92d8e1aa834916c54ee60508c50a76f215c42653b589ae028436084809cc31c2427592231cc217aa29dc5d10a754c9e3da882c8a77116c06284cb264e05d429d93b3907a21da9b3c45b26cd4ec6200874f25e93c3e0948f0e915b0ecc45653af8f3a0d0c3e046878c5e1a1a9d6c45b261949562de9254a7571d6c3fd53a9877e4392456c7e30b7a22b25bdce671e622dea9d3c8d7095d4e963ce8573116222d444e88f51f260c4471282c702b14e8e2748e4ca4271324065932e82fb1324065817d226a4cba44dd21311352df61ce83b716f946562fc9194a7430d64800539f8bfe18443c7539d83d210ac32984c2a73717fc3038688a6fb17e49be52ed8c2218341ff92ec96df1d6c5b752e98c0e0ff430683ff25d12cc60618b309fbf15ac7ef44718ba2059c3f18470a733015c06d47b186660cac3d882b6a2d701248b553978f3648ba398c73110594e5603f8bf6a7271e6c3f283b720b14e46176938f808a07429c6c4490d1d4e2e022936097032e0417e53898bf617f43f9538782360ada9c2c79b220e1984920538383c2078c0328656a1bf15d475b90df249d026604c8236a70310a474d526b8bfa49aa767c0710cc23b3a3d9c7b312a5433e21d90cea6ff190474642d782360b5c15a537d8c061b929bdc54f0aa20cba9bcc5fb0c161e3a9bbc0c509514dd602b8076a6e30f0c8694d0fa6e2343a9b9c5fb0c161e325e4c63f04b62f229b8cc8902a62fd29b7c25d0dd54db6195833302920ada069c24d01a54dae09f91b6a6d31ed441953678fc6232c8cd454b8a9616ba465c5d111954d960639294a4a7116c063925290e321c44a15363898e4b129b0c63b03a5034e04780b8819f033c069535f8c7e07429aec4ef097d4d6e7c9902c90d721ac816535987d2348a9abc7e910294d563cd9334a45f0d5491753539bd20fbc69f535187d637729a7c791196122b692a822711594d361da91fea4ab1f8c92a46cf8d9e185a456c8ad07094d2e1db9108a6930f0c1fa53478d860284240518981aa063a8b1c45322c61142234c42508d114763ce918888e33c4c33585bd0ad61d6c28e847126194d1625f84c3084a143281fc355207d11c623887f6a687135496252a98bf64aa217dc1af05f54d0611383848a5715dc295533f8b6a4aba99ec58f02f14cee19687bea6731cac99bc92b116d4cd609f8ffa9ee3059c7b8533387523c8c872503fa45e151481f53318f361bdc83fc3a920fd43a626b86f9265e43a4870532f8df24a52996cffd07b54cae002800701b54ca62bd84e51e2d4c9e22d80c502ea4c8689a84a8a3030eac9938e671e624c8240fc92712523cc4467881f0b064602993c3591e4140fe2dc903e92b31e6c1d583dd1f1a22c42c78958a64b1d74991c6bd0ff14c861d58b7ba20e163c8374b698ae60d643e148d391a624ba5b2cb690eba1d6c5b24b6996d21d845bd531f87fa144c2b2531d8d821ca2765cecb0c5e38ca98dcc53058a30f298ccddf1bce11ec62053178bf6180c3465315836a06c4198531388aa113c988c63308354c3e02b803700f5292626b84d309922922986c50f0b7220f2010c9a1134a00823e2c989130e00823dfc7bf0a6e1f12985cf3125f5232e0b388caa4a3063c0c8859b24a148be2b98129245d4c2627685ed0a9a154425e85ab03152d861208b609c431e74710525f8ece497a44fc2a9113d49b62de926ca05b15cc81651bb8ae646ea767c5731d9d4c1e3b38946a5571a849554f898f463e22336c5b30cd930d61668c3489430dac25050478ae6411a87ec57321f944ee2bc913aa60b) (q (ReplayFast.packedGroup 6 0x130aa64c011002e0372a63c8750ca6037c5ac87150e263ac42fd8f7ea98b11ec5b054c38b6616d457554c188b64eca450c79d114135d61f08d74a97f26241d789729b2315bc6c847bf8eba1efaa5ec1970d212ca626a80a11c3a2ca407754bb92aa3db463254b9807652de31a81d0901b145c2888138900b203440254b58e8e0aca8fec16723f94e3e17c938ea967013c01180e700e552c630d86450e46199aa57c21b00ed52b6267944ea9570e24827404b8aee012a985d30b218152a646b8f311e51529e1a6925ea94b15cc1ac87c09fd70f047f554a38e1245ca9dfcf3111ae1bf49df881ca9431e54967878ea93f0bbc9af549d810a02a2648cc91058e3562665ccd318fa146c665549b8fd23d92354c6a9046152661c68a0ea92f3f9497d547d8b8e1fa4407547b997e37a41648d6c8233046409854518a2214543ca507f87a619d2664ccc906e920d63da88349e5312b425585411e511aae06a86ab032e165c2cd84bd0ac2062a412c6fd20fd163e267945111f651eca3e458d82f605e42a185450b1a163c2578fcb1049524e18f9492a92b008c30d847b0809524e10281e096eb45fc7c44a3994722dd2a48c3a51fca3cb2a47c50321b952361d5834d07b1522e0a093a507b149862b79260a913053c19753e982ce4fa2a43c33907a952167a594288cf319e43388f7ea09b059c3f2904d0559514646b8e6728a151f685b82ad0b0251f2a27c5b7216d4cbe0628e6711ae43641cb88330de2513a29ac4cf21b223ec29a530f8b6e515274ec77f0af23a72964d2c906e94c261a69000a02b132499746ab832e4c222c3c0f5261d026635580988847161c2115013a02a404a834c34920d1184e00e8612a00b15cc8024ed786923b5a8d6c7b52359520e1a885dca90319c43e8547f8a822092356c4630d593d462db8f5127d551ce3bd8f72a26b15e489a53778d0a114a99ec8fb0a7f0efc29f51358ef6476a29fce67267a14fa29ac0c5099e51cc15685850b0214d40bc913526ed51f629c88dea67b030c99e547b8b0a42da46fc0c511be12aa8b2c0c5099e51cc85b839711f620d473388d70de24592a3cc41d095d51de10682a2a8eb19dc3eb5473899e42dc86c88faa887032ca215471825219b2a37c57708a54b7e7338f311042208c2c792de8a7f3cc473383bf0a7e279aa36c8fb216d51ae1f98d5aa8d30ffc1fd849aa8cf1f7c3fe4fb39f6605728adc8230a82456a87ac9eb12c6032c87a492d868a24b2a31c07128c5519626c91a4a3c70efc37b91e31042258c910cf6d10fa4abc2c2906e877b15c409f83bd0f4648827bbc5791eed45fe8bf8962a8c70d140ae5461802a006c1fe80db0979436646b8e67018a05ec0bc854321b1517e09f817aa77f131c9df4e3b9e6e0ab249dc56f12752dee8f1813f0ade1e6c5bd8e3a88d313a423450f18b6a43c40e14fef8b6e3fba8e3c513238d2dde26c82ac947328e426c8b76a8bb126c24b84610a15516e6a48d69047e30baa2cc6d909e6124a17dc1b505f512fe23084bea8af39443fe53fd88c24ff426154558fc61afc3fe544d88c2138424c46838d0611327f9c5d51fe53fc691c8f7302423fc2242c48d090a12ea8b2d44d22c9514e460890ea2cb133c8b25451818a513a6a8c35b1aa1442e23084dd28921264378910aa89f4594a26c5430959512e1d98f268387059c0e1544988c213748c2544782f20a1444b887aa88720b441786f1072e510c0bc85850b1a177c8b484aaa88b1ed41e18832a88721ec73388db11f604aa7ebc46109c23f5a0e1c0c3038551062308914a87b13bc7eb5417885613027e4c5c91f91486e9c9895ca3673dec7a450498cc24122804c79d068e4022890c6f51595416e3f48f2e9c631fa4a14905b10592526005801d026119f63f489488ceb486c93893a1159e486c718867523662b3233ad417274226444c68ac700eb172427a80751ee6102c3ba84510cea448433e50cd8e9e4332a12cf750a6615dc740521ba742505c90d93a115922b3c8d8933e8f5f1ebc4175421a44e23fa9c9cfd9070948fe31c841a9c634e843dc943d2742505c718921b8b861a445634e31a74238c42b9923f0e36509490d939315ad486e9d08e31159e1c6ca128a71282e486c5649441159a16cc71188fb12022b1c733892b28421fa43da813f02ce3ba40ba8397018220d472786f115961334395544195921e247b98ac6a43716d490d4b4186aa0d6c5a0543f801217f415b4e319c624e84a16d35515ad38c69d08e310f720de4a164e31a74238c43dc943d86f650b691f8d149c6338c49d094171f762b42718d3a1159e4e84718923f86b629c2718d41727422b443da87e9105a34544a48739285a2b2c56484c71a651a1e77d86871c62203a1c0c047070124ee49d923f12854c2e98588faa80716cc53c5317a86e0f628c7d317046546368c688b8a0b31e6c82c87c30b06463a82cc79b20b102ce2e480b30dc6500a717c0450395205e88f8e2f102d50ee5fb8cd503de3382a1bc56f286d50e679b8e22a86f22c445c923f9e623db491f490392060f62a1acfe915cd3eee2e18fbaa8671e2475b52438242490aa18c35f10e950be5588129161543362e390cca85b405c1758f2ea8570e9c1ee54298fd2405aa13c599105d25363f185bb12994c961df81788f7f4c943df542595a219845385325927a) (ReplayFast.packedGroup 6 0x337432280510cd2243c48988c110a2101405080729d0b33bc6768ceb19ae52543229536970f2e1c74292bb23c318fc11c8d2305ea4782742c63f04721e0c2bc877b039a54ec10783951a3e1bac14a91750fb21eb474283cb29d633e28f0c80926f21bb25c3c2392b322e1c68f91e1284b28b40508af0a3c315e48f085311ce601248a0937f841e1f4a8f0c63b008a4e2c0e782ed04261f4a5c3d599170e28b411c857926fe171c11c92bb0c761baca7491e0970f08e405080ed170e567a9bfd42526fe3dba5c3c5c7284a3a34320900d13ba2e1aaccc2392b3a5094acc85c701da567e95d86eb0e7a34caacec239008a5674acf8d1f0c764e2c0e782ed0426341468e87bb1a41567e0228e8d05e618d431d81cb041e45daacec045047208fcace8cf31d1a0bcc31a81cb19da083cacf55998472566495d559f8f7633928bbcd3922ee34d268fcd1f2b3b08fc6735599ab32083c109959b9a7e34dc3dd8d14ab3318ec0e78e73256e14c42e385770dd61cf46978d3308ee28eaacbca1b0eba28baacac51b144e0284575559385ea4922a15c51b00661dae08a8743058e1daa772c3a71dca50aa9d2c14127494f9e7398530a03340644ab5325a7ce0f5a834c14120d14b7e1d592de9e5321fc4b2887b11b6031437a8f28a30b4c947dace391f6927962bd84e513ca4612ac8c57f0f5a0d9c8dc51a3a34606eaac7ceb90fa54ade02492b6ab1b455c2d69144ab17439c2b24f6187563f447b04ee7873a0d0c7739166a1d71bf487555898dfa561e3f28820a68f116c9a352fba5f63192257c58b095d40963d49024ab0b133c985558386864c5a9f9d3f307b556063f5911eaaff068433a51f7a3ee1f82abec19b1cb955ee0cd8ec0aaf315e43c1957786d640caabac7d10faa45b41b852a786b244b49535573a03e05529e3c5bf0aea4f1a025c12f00953dde3c18f76aae30694691556f801e02daab6c57d033217caab5c5770a6155a60cc8eeea8731abca33532581864c928cbc59b03250e9e1d39196a01750e480553e7a7ce12aa236c6a508d9390e09f83571c85559e0b3839d1e4d559679c93feaac71e446f44f119e9a252c4aa8e671eda3c4429c93eaa11b4234a8d556182ce3c9aaafc57f0fb1557631987d0aab715fc84944a78b6a131c253440d8b56166c27a840d01621252882c3b5220955662bf8454aaaf12dc38a4b2587662c929c7c63f271d509e3d494271cb955560da81b10655554e54083b5038a2a0aaa8c61f0809553e35e87268ab315642a685610aa648f410f84370d15553610e868a98ef31dc39c8c7aaa9717142058492aa9337e46d3954784e23602782c5bb0eb63c12aa2c7df29fd3f7e3b083551fbd105e1c487890b8e50cc86592f51022204c097863909121fb420b8fcd0dd15026330872a9ceb1df48a64dd386863e1a5bfc013003203724fdc515056d27e64fd89f896f339d40554b658482189c6e94a1196ca2dfc5bc876716cd2836315940893f328344fc87671421550e3548d7310591066325923d1cae10642bc868e9d871a2c34487ad1d85550608480f9031554fe2bc85c72a0954f606a860e82b70d14038815aa11f376c6b081ed1b01390e038856d1c863ba26ecc009057132b6656908f1bb13536a9e82c105963532a9ecd57058a36daa9dc2131eb51c0e3819184aa73009430e851b080e54dea298668a9d3083ca74553584b230caa99c039043603f49ba4e539ca64e0aa98c62704822cca88ec6fd018e447440e552f8dea13443ef90e1124e54b646b8f312146150440e552b86ca1eb419755298ae23ef29f8c5c127e1549e09a8cb6aa4b08346bc55239e3e5486781926ca58b15f41b585c307124c143be94f72a09394672892c4a0f315bc3cd9078aa3f192438885fb0d114b863f28167076e4b82a8ec7e50766059c9a088ab10fa3ba25e5cbcb2706360aa8dc7e3268154661f183ed1bb9129e37e845b094d43ee2b790fa926746341ed46fb8752188e3ef85b70ae253fc2f08fbd11f623f448387a10f3e3cc478988bb10421ff43fd83d90df6188c1a689330ed14ac683688b91eda4ac2257c541095d545e0ce8efcaa2b0d5c800551386863eda25fc4df097d54461ac9330aa1f3c7ca86c9652a1722ec836550980ce0792a83c5b70ae24634a6d52618f3a498297dd4a911f543be2b790ef25f5541640987d30faa192c833550382820d240ac550186823e1aa7fc79b06b23c92826d04d1fa223eaa7ec34d0ae238ee71d83d8a9f73f4c85f54f987564b7c7b054f78f0253d631787d2a37b0fdc8de54f38f5220caa78cc851a420b34682476d8c521db2a77c633083153b623a8404907f10ec20a476d8a363a8441f876c89b71c7c25184da9d2b08e411743238aa20c8c74a54eb9a2e0df46734e538646394aa74c25905ce073274ace9503ce01942b24e2d84c238b2a73c00f000e01eaa72c00f000e01daa71c71f1b1d11163e784450d1d06f631582cf006206f2a70c6210379537e69183e31a5153762d68192a9b70d047db5235868248d2a6cc19724f5434627f90d09f9712bc7e589eaa6430f140e246ab89da1aaa33dc0cb074e05e433d93209ec7059c7b152b9a57234a2a6bc23d0d955356a6a82c9058636faa6accb3057a32aaa69cc8d0586340aa68d4cd22c61432a67cd61196e0b0c6e354cd8afe15f428654cb88ce))))) (q (q (q (ReplayFast.packedGroup 6 0x565600381d2ab270f0c3da83651d4220baaa8c8a51e8d54e60fb90fca0870db48214f4782820aa47a34f2ba5be3caaa9bc7831d6d456e79888d70dea13448ad54eb87a6067261dcc3b19f553a626486bd0fbe519c37a8f29aa5a252a477c8ef24d9163637a8f29018a1632a09d4131515518e7f28820a8274844a09871b210e170c3758a99214e2a32a09d15d15294f0609a8c8ca76713ac2f953798dea1af470952e5832e523a95dcefd0a5e4ade0ce928787a603ca8e7c57d1f9a13f433f8f350b7e1f4c2af91cea4cf0f1c9b451fd82ce4ecc8fe51e18d364f048af51dda62a4f428e7c44d2ab218f48ee50df8016252486f4e478b92391a8e3c7ab0cde1f628bbc2f525a9444e0a0892ca203227471448398b8e14444ee877b0a5e1f4c76c83fb0c66011c4a4855b0f561e9c08c861720ce20e2595cb2b05720c1400491129d271fac749926a8f6f18143db90ed856e0cba856c5c70af21dec856503b805255427d7c78928f93e0600a801f02a24c7a763c3c306653a863d4857f0cf21f6274fc5390bbd3a2e3d494f3239e20ba031c06303253a162eb8da3270616948b84cd783ae335a671c1d719c53a0e18f8da29b8700e409b4d7789124672208c51113ba1dec297841110220464743852a96872d0c5424d358ae2347e0a094629a1327743bd85c705b2440267fce83007244f2679c141125a499c4f34ced83c6368c32a88329143059c4504ceb90fa459a673c191031e158c2d692788297078c6d081e10c0e00140a54ce38552335e1d68d769983006c00f8171238d31fe26a91a4986706645284bef83364a1a5eac07102ce504a5b6c19522ad04ae2b88071099e031c078885f10c2235c480812a96d72054175880e968b3b0481d90ca968704a454848399d0e203a41bc58907d23b02397c62f0e5e1b9a3ddc2d3056517d634d87330dd1178e3199150856b1c8c3dd81ff0be902260d58089009e20da09cc2270271079e08380ba83b7222c4898cdb069219a209ccce7027233942f18ceb056a342466086af04720b9c5ea820f19e60b9c31281cb1d1607340028009008a00ec60d85f90bfa18d463f8bef08f633b428d8b6b117e222c44c81db19e620e40fb8cd703ce0c1c18c8dc319c520e65a18f73168904e62f18ceb0c4a342466082390272339c41c81cb008a00ec63f815317dd04e667381eb0bc633ac3128d0919821abc11c883917aa54eca9a820319e633b45f78cd70f76191474286692a72306c4878c7f008204e25b5c0331d4120e641c82f3006631fa2f1cd09198208e432085e319b22fba2f1cb6b0bc633925b5cd091982012411c864103a60b9c67345e3a3c2342466082390c822db215acd09198208e42f18bef056a083c6728b6b19d619048f08b6d9d1a339a5b5cd0919820ad41098ced0406335c32285e30c36083c0f586af19ce2fbc014840119ca08e441c8bd519e633fc3dd80451a6a19a460d890f0273230409c483985e60bd463f8cf310723a8215acd0919821abc11c8e7319d6189415a8ced0c6a54ec7c081cf183e306c02282f508f631fc67988391d1d0ad66848cc104720ad402281cb05e6339a15ac5e317de342466082391ce633ac01486250d5e31fc6198c1f183611eca4a88bf1116347c004883925aa073467985fd0a3633fc5b581db858e338c15a83070632335c028864503ee076a5b5cb6d16d6171495b4cff98fe33fc5f7483985ea20e268fce7319d6072cac9883999e6146c41c4c339ce633ac31280411792072c679851b1d42339c41cc2db05ce338c41c8ce4827300a420395510a3211bc09c80171da1178e6848cc104723a7c676861b00761abc6198cd9042218fc3208cf319d6347c60f8c1b05b60bcc17385e29a3f041c68f4e2d80b201da696c00f0169347ea7380b49a3b08347d74d19843a1f2c1bd42578116095a684c23d19e92f5611c92d5249618fc92490ed00762f54684820f1a1e08fc95d4cff82a633925eacc1117aa083c0a98c1c983f347c60f4c898a3634ba5c3c51b1a59223639d8ec69033086c1bd4769970e223411c88191a3e342401d8e9f042230cc66c95931ce60aec17982db05ce18643b4823f19e633ac2f1cc7f19c6339428d88390bc51da66968d39191233fc8bb802f0ed134265fa823f17dd206644682390c7633645fb47698a361d0c08a88190ed1336601d92e4990f00f48ce488d911a2e1e67a823b19a9223611c8b8722d6321c3dc8d091a3e346431d8e2d008a492c9c581cf1a420b8417681eb0406084c3148cf91a0a33644468d1c9c5b2e1c8b58d091a32347c11c8c8526f254dc0a98d049a1334246438b8722d608e469a94eb0c7653a4aca87d30e7654ec1098e2d07121baaacac63b10120bd4376860b0f2953ae11f806929d618fca748d0ea9d708fc644916b1a5a565469c4d35847234d2684cb8722d608e46738d091a6b492c74682f30c3218ec69a4d099a124aee67291e182a631fa684cce70472083c1f6829a990f08e495d863b170e45ac8f094eb1a323a34a748c8702a63422a9bc2ef041e3952a75c239257653ac31d8b872a6e0114ace8e8d2716073c6908d1d05c20bb40f582030c5233e46828cd9111b0c243228cdb111a19a2a9bd379191953ae39d82131d954de631d95951a4253a40a98d129a6b08e4a9d8023008a56740e581eb04063a1411f8d351a5a) (ReplayFast.packedGroup 6 0x174c3d4896d1f021664a2285eb0de2131446f896a93ff006c00f817302e2059c2898a1325da16c429d896a92cb56f40b9819b2afa49ec2cc896d142625944e4496d8afa174c3d493711f01259622d81670b9a454c43b930d141121fe50285cd02ce116ca0e87e3261a56f4500453b827e14ea09dc1731bfa04ec4cd887f1c9227f243fd5d30b8215f42e98513003e006c0b892ed0f523e045ac9444827737f477e92fd027621fc27c896a90ff27fc0cd896c827726744cd813b136a4bf426285c30ba6059c09f91b7018a05cc66087dd0fd22724256c87f12ca21ec46d86f5076e51fc2564a138fca1f8c50955c3873e5732ac4c5b32ba154463d495c32a2147d627e91f49bfb37f4ac4899cabab01c460655d38afa3eb2ae7c50123e957363f286f5104156264e4839f1fca56226fecdfd12e64c24ae695cf2b8e57461fd800d003e006c00a802113ba2712ae3c0811cce23ecae355cf8f52175c2be8f81138a3e744c255cd810221dc7899001066e5734ade93010e9e4fec4d255cd82ce0e7479389ac90cf1d3c43355cb82ce1a7a838c3c7216537f66fe90712b9222e483655c99eda571e71189ac9bfb1ea4a8895c3138a1ea42be93bf001a007c00d80151bfa1f12ae2c74f066e4c026fec7a92a2241c41fd8399068215b47db88b3116a3c4c7c993fb246a146c69781831bf9570e85981831df941c683889a4ab833e8c9f555bf86ae0f7a838c7a90af24efc2eb931f07f627741e9800d003e41c409883912b7e14b2838c5790f521e0c76e913b1ede14c483895bf8b32348c0c1882eab7b0fec006801f249e4bd4addc783026156e681995af8e9e4feaad6c56d1e1d402e1a6900a827713dc09d493da3f21d6c4a6893caaa34a048fbc7e9198135663cd91f6992b323c64a82bf05863562a88c5d30afa4c7aa77c3c1029a54aaa5cc219297152ee3ca8eeca93f0f141fa54078c0e00543d6814d07820ccc14981e496570654ad38b2aa7bf1eb49dfc5d9029a4c7a738c5a50b421592363c6950c4e1b1c7388c04a5c7166c97152fb86aa44ca95dc25922ed47a62e38fa91ede0fec30b46d78b8e3dba367c6d70d9d47563188ec285e7011417981ca941b0b2c506515b8afa1f42883c24919b1438e10a949ea13716dca5d91d4a06b05048f4502ba93e1f42799c12902b11f863f291071e661f82684cd0907f627727e4c2a91a053e969f5853721c52cae1c48b2a9a1315e46844f8b8ae24a0a595c36b0efa4c14146829929ee1f4c749829316563d9e81a902a96871d3c91449e9a9de125a183ca6b16860c1c4f481950296501a5a1ca6b068a0f1454d839714d6075c3d18f0112be3e6484b49e994d60d140d881d7075a35ec6c183e11b0118062e48ff28b030ce47c544179536105c2088b4315122a4c37b8f1f12c2258c46d8f6d1ece2a1c307953d01822a3c26689e9095a16043004f679e3e257c7cc8141125a35de1498a6a9687105c2088a9915263c7c4b18f6d0ae24b047119511151a2a4454b9473151524e637a952c894f133437a92fa882f105c2088a9915262a5454d8939152e129c5428299279a2a22253ca9b12722a5c25386d90b922d0c40a83891ff22a2249cca9b094e24e43be9017168716a42d695411f9124e614b8a6b150a24e41a88b4306ca3d9a5a1c839168656ba49cca9b150a158454344a7829a2a1c2538561876235da253c97b12fa2a142538a97069215c43d185610e9e426a2b0c6d9202e20443ee8389076253fc54444a78ac615442e4877d202e1f443f5895a882f104454c8417152625f44bd8a97152a2a6c5468939150a1df42b884a7151e03542778fa522b615442b08563098212f43e885970b524f7a8adc18b0322166c2d6881307120f2a7d2c77d029a0d84ac0818b0fa6166c4ad4939953616d42b884a7151e24e454383b112722a1c6bbc7a32aa23c0249cc5712a7a3e9454444a7a6c623ec3f293be882f104420b8a93150e2a6c546814d0fca0ed42538a8f01aa2a2c0c585ab1ef1105e2088a93152a2a6c54685b50ade1e7478087e50762257c8ff8f99098e2a3c54580d51ef20a5c2d58a6b03160d1c0eb813d0629104620884170e63065ca094417953210440b98417151230cca094417882e1c6c1e982a088231cc454c941314a2456c5438411082f24e454a44118336105c38d8411150a4a4454b44118336105c2e195ad07a603cc2e992bb13ba1dec41c804707de10446bb8810ab6f03940ce515b8e622a1c5288a8906824002790c3a522b63c829e0d0db14a12c9e2a793dc8e632a649e08a9b0e6242c43f48eb1164e4e8454446878fd21a1a593c5c328262c9c83ad0d103391cc6ada8a9b152e1fa499387b52162170c77e92fd0afa3e741c7949b102a1de4398907522bd56d684a8a9aab6715f47ce55b180ba3a9403b55af826a32ca95bc74f101d105e0ce8417256d56b62f890cb256d56063bb9580a9d7070c52853c1a7823fe454c93c1282653ac54b95a982224bf2ad2ca972b462a52a75d5a529d6504a9e0ca992b4a2a249e0841701e63bf4ad48a50a7832a6454493c101e630ccad5d1352b5304fc85e8a96a7833b045a193c0ab4b5694544819907823b04ad38b43026a0ed465c55a787123faaad2c3d32826065c49c82a0ab4715f4ad0c7ad0d020d9c3ec559f87521f94a31559d873637baaccc3b31a51)) (q (ReplayFast.packedGroup 6 0x280438c85770bb6003400f801b002a00842d995c72b9243bc4b98955139242547f089c48e330d6438c87b5277e4e844b947198ade0fec1fe89c913fe0e7c82c8501211105461fd800d07fa00542bd815109fa1c62500c3fb001a0ff400a89ad0af6054427e8359089e01dc8008973032e4f824ffc96b2b0a2722178c00d003e26744c8899513fa0bc400d8015136a133450087c50ade0ff4156930b11f623f44e48e671e26175c3da808112e6053474d80210b663f844e287e913fd28062b78343073238ea178c0e3132a0bc497989ac85e327f44ca899101c626745008a0305e120f63ce8343073220f2501c9ad12d626d430685ff1406266c5028a09138a1b943ad8f90941316e422d835907be3fa481f88b313922614467949b276a0e344be4a058ad6146430885ff0e9e1e34006801f003600541ac93a107be25cc7f488b5139223d43f493af1d621f12178ca0113fa26544c880e3134a26b4501899b08de0fec97a924f136a183430885ff13de2714372878f0d7a0bc417b83591bad280e2bd83fb07fa13c4226844f043e4e6a296c00d0aee0fec2964a0193fa2654500856f134a26d44b5857716ee23f478989db138a49b42db8f4d0e9e3dcc4cd49db87f60034296c01f0b8e276c2964a0193fa26444ce800d003e006c00a85b3136a25ac26690ef216e272447e89071e2622ec7f089c50fd22804a8987c494031ed44ce85b322ca25cc4ffcb59228927f607189bc93b7276c7b749f18936042c249494d929a23f24f7c3fb001a007c92792f513b71e2409848ef8fc6173422d88ee93b35434ae149d79ad2314411d8db0939b0e7c7824965873a351a433c8a70f9b0e6c9a0471980ee113a341c57306b62f522eec79b0fca15bc9a64591a49e492c97a42b98ff63c4c83b415187f60ff42bd84fd0d0504ee1e38eb1029a5372071c99d1bfa038c2c889cd099e04ec50285b7216e241c4318151018e03c415c857f13f90ae61fd83fd00d24ddc4fe4151933a133c85b890710c6276403880c701e104ee09d80e30e322734433815105721ea4072899d099e183430382950a161c4c4198df307ca34ca15cc7a90bae4c7c2bc80e5001a005403c899d07f6184400f801b0bfe276c06e85dd06ca0dac3e682b903a204dc0638bdb17b22f945f08be9058a146c4f845dd8c0e00540f2860d003608dc308801f1d8e0ae40638bdf17c62f745f0830904e204ac4eb415181c60394006801510ce01e438c899d139a133c3d4860d0036181c2ff855102a217743ec89650d161cd411b80dd03ca276c5fe8be71801276e03889da92cb1c643d481510bba15443ec860d0c0e1a0438945dd827a038c433899d139a133c19b836f12ca17744ed48678e321ea42eb857f263e219c0a8c01f002a511441983c502a1219e38c87a90bae15fc98f80e301ca219c5ac49cf8afe0dbc8dc48678afe0fec00683fd1e6a19fc1b78e2d08a5164638c87a90bae04ec6fe8867140642c42c88f810afe282a433c71901c637f44ce8867099e45cc3788e1d24a623ea433c991133a133c3f487a90bae42c42c88f810ace219ca2189ce90cf1fa42eb85c919811c664f788670e32267407189cd099e15c4156890112560dac4e293050efa128435787d30cb61cb44da49ef939a27242db914312e627342db899d01c62724267800d003e006c00a89ff0f8a4f7c4f6c57f1329273609d89ac895b03143f284ac90cf26746fe813b01c627244338a08895b13442564867801a007c4b68131135a133c00f8611056e42dc8a189ff11fa3c4c43389ef139a53bc4f6486787f6426c7a688671401282609d89ad139227144ce80e3027625b41fd89dd1402261426790b711f63cc49669471141215148824a098e9e42dc47f8f930ae20feca418fb302b225e44ca8069066e412a500c00d003e006c00a80209397059c9b540e381c6272438c813b133a003400f801b002a25ac4e989ad1396269450087c50282282443f8973297e28d2500c719140226141b5813b133a25ac4d689cb12da501c491897293a7003400f89d32af204c2504c60d0c0e0f14a7982990e25280638c82bb003e184415b800d0262274c50492cd140128263d486110bfe0d941e190b129760cba500c01f0c220aec15b800d003600543e282a91955274e3d485d707f615e42968599105e49e41e18f80939713344ca95cf136924b664a8c8f05820b1464847199bfa2642071cdfd132225ac40d86070c1a1c6400d899d0dfa0ed400a892d01c6274c4e58c7107ca31b24e5c60d003608dc0658db3044e272a4e9c6fd125a183400d823719e2316c11380cb13970a344e5492d8dfa0ed40ca8a01125a05044e94a018782349a496c1950dfa184400f8607002a0ae40f4892d13a63444680830919bd274e006801f003600543e2492d801a007c00d801506de0dac3e283b50f4644144af8f991e8e24b44e949ffa2fe3c024b7c2c919ed25b64d689658b6e562243fc16712e51c3e2d6880e827704ec6fe899110fe04ec4b98dfd132215f4777896525021c3c8fa89948e1f27244e2846f133a183430385ff0e1e1b949bc89b492cb04ec6fe89911336170472e887f833225ca09dcdfd133a04ec43f89911dfa170c3fa81730ba6066c66087dd0fd2574422d81670b9a16e4986853b10ee454c4b7487f90fe259422d85d313fe04fc0b381730afa) (q (ReplayFast.packedGroup 6 0x185c3ec923d1d16060c8e652db87361fa41e98391069a376c96d8374a6d315d475e534da6d205342d681930f6a1fc497c8134a5df0e7452f51958b5a05348ca8192986b1ed43f78599232a39149c394c9186a15f47389369096617aa8cac7b525dd30d63da87ef0fd20dec9b6832f1d1239142fc91950012074461a52cf803e00341fd8131259d4d1e1ba8ddaa6830f4c3f483912b394c7e3f483d307220d346ed52f3905237ba6bfc26f04ee35fa6e2cdc503414bbe19a92ed98724da26e2ce530afa0dea633c2a918ce3712974c7e927c933ae3f483d307221fbc97482b315860e641548dc1105237146758a6719f2319e1cc82a91b8206146338277290e0dfc975c8a7116133ae15483990fba059c1c18ceb11554ba696e87e92612299a7ffc34d1ffd4b763f4839b078e0f4c1c88deea5b71fc46f78ddb063e20a46c08df92a9209f411b809518dd4b5e012876a93f7145c4fd512989be118489490a08f671af43d9926ca5a70aa46db437786da0dda41fc633107d08161028e82a58f08e46b952c38ca650c474440fb81f64dd294dc217296d48fe01e923ea4c318840f886450ccd492e288851705d2370a913c7330d361c4a8fbc73f0fb147d61058d7c8a9715242a544db81d611d426d51e990d205528dcc357168d3b8e2fc85fb0e212e1626c8b849c0f005400d80da995b06141f580ff0339313699e8e2297072e0c26b84d3147d2e0e51d84d9170520ae2af882b0975312e6268c4b1c0e11e47044c4d989a383423b8c50989b11d423d8c4c99270f747718820986b32b461a8c93059632d28dbcbdb0345300e6508c0302a6367a75dc7111daa3aea8c5d45d0a1945fe7f385ea9c7f38fc1e448e1804603b403944dba192230c47084daa2ef046c0995165855a16dca2b515b84c20a8220ac415232655728aad19f22e51db639c929a806700cc3b643238ac60c8a5b2c02d16c944ae0ca92c2a22306c4a63504d873a413282cc56f20b138c62118e3099bf00d466f51058ae6540a5f4c5bd17d143d6314942a98ff16d463f4ce7878a339a874c7b52a85438e2119484a1931894a76509b867a4982846c10d295d422631394d6881318b42044a0d83f2283283bc7a922b51cbe34d872e8f770c5c3dd470388ce1c0a5a0c3ff1681412e97480e2a0274bac0714fe18076438a134c25b25a5072613481c89d3b171474e4f91a5ae038a79bd2db01c5108e96e80e287f30fe42114f2181c6404a40bc5c9102d38ee2b993f89bfb0cf49d24dd7818e43a26b4c5d527f9351e26b931c9a6315cc8aa4b41a8c2038a49ac3591681102601a840887a30c246e541e987a207a403289349a57059c0e18d2787664232680c389156133de01b918a99e345dc9f34cdf8c5a44440dd4cdd808a0bb40e54cd78c4e386264acc9124ae54c2648c02d08f203a4054411f85be047c7364c8f85860b1c6b6450b8a0e4bbc2854c77981607bc6ad4c718b920e52636c6a11d89316e9638c969497131c5254c17839a072c2fd9224831f4c0c0c74c139a6211ec6954c01982a305c1608c1297fb189c6024be989964d1a0c7c18f02df05bc117496f858625ba3d8c14d0f612f9e53681d715392f966928cef04da33725f1c55f2ab12f8691982b119f52f7e0f18cd697bb0efc87a4bdb8b8606742f8467b88b6131c33d4bd98a9e42fa5eac0c718dd23b63ce814111d92d661fd800d003e04c49cf853096871bf41d488229427066ca474a0b833649ea2c6c4d10b1928261a08f20940b17040cb8e5c94033e4c91a49ff8ae2536c79b92c0933b52a4a3646ef9e8a513a178c3fb001a007c2bc85c51ede56ec2e292ce82a30eec7c540e381c626f417880e3133a054437789b5099a27fc4e2856f0b6e177c47e8f131fde26144da88ff11ea51544be8a0106ba0e1c0068611003e006c2ff8015140a00843c681330eb60c148dd81c112f128164e2856f0b6e177c47e8f13136a23fc47a945512fa2814504828712f128261fd91bb0e9e55ac4ca4a058ade26d44e285b70bbe23fc47e8f1328aa25f4090828712f219841ad922694030e1c0068611003e006c00a87c5209225e41b481c121922e024ffc4cd13fe23ec86049ff801a007c00d80151cce3cc443f89c9264242c44b991670f8927f63308df493df175c4ff487f8fca44aa377c9ad02a226d4178899d001a007c00d8015140200844f789c50fc61bbc9408ec110fe25cc4fe819b133625ac2de853a8ddf27142df85750ba6144c00f801b13924bb40b881990bda1bbc4cd84f11329280628c861101c617fc50087f50f1a1d6c0a887f50c1a17fc4fe899b0dca3e42500c15105e2038c500899c9407170c2e99550940328042e989c50b8627f44cd89950af64bccab4896b10fe25cc66087dd0a7528062dc899b13fb39244ca415182a227f44d649ffa64247da4fec3fb07fe27f42d885b50b6e266c4e29459132927f64ce82f1053225ac26790b711f6399c4e589730c1a006c00a80c7046e03744fe85dd139127f61e28c6318e609d463b415185e227f40cd8151132927f68ae89948e33031434142f193fa26544c8899d05e21c645018a01001a184400f86150036181c2ff80150f8a1e741a189ff134a541c76b89c5133647a42da84c7168527fe28c89fe85731d6c15c4a038aee28044ffc00d003e006c00a80210f8a0d641cc8f3a8e33) (ReplayFast.packedGroup 6 0x2aa42d683ad153a2db40a6836509ea286c0c984d9096e3782309c3631552503c0a44363842e07a454f85991cba0fcc10b898513020b467508aa0842f05240f487e9042e0b4454f8aad15524a045298363078651141d9861314a655ec8658a1b1fce480a309c791251e2a9a1b1c2d103d22a7c10b8aa92502294c0b38aad0ae605243f48cc9153a0d241d78363154e1d6cab143638fde1fa42cc924326d10b4610b814905a20d8c9408b0f0eba0d54309874490e329ec1598abd05522f7a309c7ef0fd21e4410b82d106c64a0458781490b5a1f742cc8613157a21c49c38ebd0aee2b7a309c3550ae60504154879d075a482c2c28fdc86c70b4410b814906c62c3c53083551fb62af41d994452a324bca1b1c7e906c61e4416881490c260d543ae8745a6a637ea309c14906c61f74ad68b0686c70b440a4957b219613141b18a65145a3c740b38ac1288a1bc43098afd09ca2b8a309c13f11be116c5718e4915e10d8e168859906aa1d141b18a631f9a29621b1c7ef0b321fa49b493871d8215d48ca82a914aa511430992db06c6226e1f88dda86c70d8c1f789fd149d1d162cc87e90fde4da409083550ae62842168c21703d21fbc3f4859907222b3c569857306aa1d149b48121270e226c1688a571423059ca0f489ba54a2aca3a2c13514221c660948acc85a30f1c3f487ef0b324d349b44217829207a410b8ad320f62a7a10bc14905a2085ca078a52842f1d1416882170fde1fa42d6859910e24e1c38c8ebc90e30f0c3da924728891d160a482d1155a085c2cc8a9d27fe23fc83487198aee2a82229c16728290b460a4907b05a20d4453f82170ae205242db87dd1ea24fac3a788fd1e261ff43a2829516290b460a482170ae216dc3ee82d108a61d3c38c93eb11fa3c4c3fe8745162a209ea22870909e91d1635e8af11ee62b8a38cc149281e299227ac3c30f6a16b45b6814d248e064ca648e4488a715c47a8814885a3052410b87ef0fd2166456081411e3a29941e284530e9e05042b88ae30aee3af4090889b05a1114e2b8859908a606545168ae30aee3dcc75e8af102423e5a229c5ad0b32063491985511f9d085e10b8aad154e05243ee91d6842f15c40a487dd20f63c3c58341498fd22b943f481e915aa052410b8cfb1636114c09a8791161204a43b092a088a71fa441381e915aa05241b18a81042e33ec58d835520de1fbc2cc85771d7a04849c387191622114c5798f730e9e1d1427a84f3145e2c5c038887123751c66940957b278e299c517871915fd114e3da87e90b5a16a42da8453162e2454a228aff248e131c4918a6688a715cc33094212581052641387b520de1fbc9b687e919f627044e281e915aa1664a228653235a476c3c8863d0c6205249c38cb51d7905261978ff50aa2052475e81311d4a114c57251db8fd233ec58d88270f6a41bc10b859923b60cbc2a881491f9e04d46588b08a3b71fa44e08827138a07a456a87b520de1fbc9b694450ca646b410b8cfb16360d542cc938719622c2429986411ab651ec1678cb299630d540948761196133ee41387e9138227140f48ad52b262b92652c36526d6476a434c55126d63bb2413d06f0fd207a456a82170fde0acc56182a910d2209c09a8b0902523292413d4f30f521fa456182a9138227143f785d7129e15e44138a6719f62c5c932cf490efe4092413c2a9104d33ee3f485d713821ea44e294f3129e0dbc54087ef250233ec5888a2f0ae213640388d1f18fe21bc57988611d3a03c48cf80c715fd21a63f482170fde0acc56182a924ca21a465ac57715c921a63f487ef05662b0c10b82a9163649943ce81410b323af40908cb510d222741d68f46a4cb2b0c19d813525924af45844cfb832a0eb467d506f8fd21f7410b839703d22b541e18ac3078a299c0b382a924ca41ba96dc6330c623dba952c37525a5491e0a6833503260cbc1b18c38a32b4a946df4827875e209c923494f8b5a16642bc8ed90fb219244a74dc186ca20026dccdb9104f0fbc6e0478f85520eb45f046138b321fa43098b59104e1fbc3c78f7f1f9e194408b8e70a1bf13948cf84df21bd28463c88a10996b0d5495a4a118722284465a42178fd22aba0f4c7e9042e07a45574dc5a65a1ff2190c3c91bdd07a610b81e90642541c5544321842e0c8454e41e986421fa41e9839103d21ee41ac934683d3085c556857d0b3239743d483210fd20f4c1c885a50bae0e6c6e28def25e6060c0c281e89b8b16642be85eb1cba0f4c088819c86434b74190821719d72ab49d08a5298cf0684691432187361fa41e983911bde4ba41e985992329085e3f483d307220e6c6f78dc50fd20f4c1c892e925b60c843d485a50bae20a410b819d034a06142be81e983d237e463787fb84fa36020f4c65703d1085e41487e907a60e44675839b25d24b6c98f832106e24ddc19b87a90fba371c1ec88b31e260f240cb8c670ff61d3c1638217196e15e409a4c678b6e319c55e42178fa2085c91d4dc587a64ba4190934103060f22190d377263e1fa41e9839107364ba496d8dc5064237ba6e2c3670f5216646e29195878e06840ce857d022217aa6e2c5a50bae0cd48ca8dc4a6ef4c7c3f483d307220e6c3f782b3062e37ba9bac7a90afa4c049b5c6310fb14b3e15f8cb6a39b1ea43f787f10b4a16642eb8135129215e49678ed90efe)))) (q (q (ReplayFast.packedGroup 6 0x8c411785fb2b29081e7488207065624847194e918f5a1f4c3ec89210aa254aa719c7ad1dda0cca64bc6d901751d16a6a8745192d381600b80090169360e2e381349ac7023c7684cc7823600e409849fb93f6331a455c8ab10fa454a690d47b1a420b2c1668c969a4332cc1678d5a9a0b06dc1a88d5a99fb059ca08916699f308949c94207840e3d6a666c03b0395331e08f85ae8233184c08c9268997344f41c383f482f313641d98178990b030c5aa4bd98f52557a5abcbd91ddd1bbe0e184d90ddd0f461e883871a452d5626c8f531c3d2d3e71c89e683c70cac32981e296971ed40a683332b1a30e40c840dd80ae539406e4b23818e4052438c16710e127465a589d11f420b9459149d193a22d2e6828cf9057a0b0415f8d21198e4e3c64243d187a22d1e1f18d228c0b18147484b3f8a7e1bdc49387289647341466382c91909078e0f181e50f6a5222590cccd1a160af467e49d193a253c473680091c65274602293870bfa0742438c7e523091e3e26c922a82f3030c0b381791e8a43021e8d117050e0fd412c838b04962d3c1e891890f1e2744592887093a32d548694871aa32358c5ef82cb059238141728cb88f1f566459043d187ea1e3c4e88b3f168e2c8c1d69233029654646c182b107a11e3e3c78b4b164648cc15892b88f1f0fd43c78b57075a0cf4a8c478f90e23b043c7909c90e31e444388d3e969f445c1438d29227a2d3c3d69189164a2d544175189a46605340c887b10f6e3a228bbc14926e12d3e1da83ad169d44f63d48149105d445e1f68d22a1d7031c87550edaa423c02621c3b11885427684e8a4ea1bf3e8c711509da13a29ba850d51b0d7e229c8cd509d88a629ea591ca6d164629bc7ed8a4e969b15cc9054b2396464a445a64be39e6a19fc5f1506588c2419283dc583038d41be0cb8efc9e973d2c7464e9f90be218473389011d3e05d27eec57d25b13f3e1ed88b111723cc47b68fa49f930ea4aa24fbf987a355411d8d949f2f0d0c4a287c29e1f0af41608d6c9d7b0f8c0e242fd826a45dc17e4c9584823252752c39b075a0ecc5974b4986ae2d22481c167073a240a746c57f0f524272728c36f22da1f4a722d2f51f7e3ada71bc4eb21b938ce171935e9b1f1c746c74de18c4a00bc2024dcb812a03725a4cdcb16920d245a84dcb86820d645a54dc19e6a15fc1b882eb0fa136e631081fd1c3136de02881ef00e535d62fc8e328e9b1dbc3a648f181f223c267dc5070a16121c241854a984b04e46128cef04763342671c5790ac933262e290a0996b18d4109868a8d1318d41098688986b172424a4c238afe113a609cc131845099e31d82671d192f9e1e2819523112f867e7813486fb0df471b4bdfaa32358c15e8dca96ab1fbc3da936d288a194c0f28011029e43b2596cda704da3602508c5751f9d27f66f78b2d1b8d274e3f787f11e92246a4a7c349237d21c63ae876716a9209e002913c8d07030c34147459ab60afc6aa466d89a639449364613800e445a168c57905a118261fe80e31e6e381c38484c286c70f941f7880085a34b6c3bf87d083d309b46704149829207a43f4839105a21fbc1b182b31eb22aca1b1c60903d205242cc861306c606748688ac686c70524304821706c60d9c30987e907220b442d68197078e053461a81928c2716b40d081a5078e053407f81928c1305243f493e286c707a40a48217132226347508ac682930b4410b87a90fde1fa42cc83630c260acc0a483e70c1239742be930126ea47341f285eb0fb2528421d8ab506764b4a304cabd06760aa41f18db68293085ca7987ef0c260acc16883630f5205242cc85d70e8a181c3048653104e2004336482786de209c55e8ce314f51d1610b94f30c260b441b187ef0e8a0dbc438821729e61d142cc882787e639723a2c613042e0b441b187a902921fbc3f887e90b32175c33692810afa4c049ba85eb1f021f643ca90df0e6a1c4a336c9ad13522af44a78ead1605184e1e1821706ca55541b18613135a564c56f461387860d94aaa87ef0fd2477c40093752b7a1e5227ac3c31b810d8e10b82d10f5205243f7861306c60f0ca2283652aaa4db432984f50cda209c4da8ea115c119b6531920114b113d60b383c306ca55543d487dd07663d5443b8fd90cd60e0c8a582a70cda54ac4348f7e86c70b443098149042e1fbc159836309ea0aa419d83c5075a36e45f0466d93a6269227ac217078a53cc3f782b305a205244c38abf0e8a0a6438487670252287455c84cf0cd90d8e1b1914b11c6399c7568f5514a90d8e27a87a90fde16942eb836313a615e44fe8a6314aa3bdc81282a90fb21dfc1b78f492706293ca7981d71ae927f63d48f1d157e1d1477b94f307ce1f623a2cabb157e26242bc92648c271f740a482d10ae23c3c38d82170f521fbc2d6859927d63d4447d89010e9e399c49586130e8a3d5452f83c529e61bc44fe8a2716da06541598fc9157527f626c872b0cb61f442bf8adc8e8b1ea42d285990bae274c2bc8ed91eea3dbc3e88fcf06de011c33c92db022e106620c868a8c2700744d085791f9d13d64b88f1d130d0d8e52f8f1d15750b464c08217130a0d8c19b82d086c7085c0f48a9f0c26294c1e294f306c6377402f83651b462f9c6c143638c26294c0f48a9f06c62aac41392d086c7085c0f48a9f0c26294c1e294f306c6) (q (ReplayFast.packedGroup 6 0x10360b39184842f085c57542838b0a160c921421789362aec0a0840d14be059c1d781771cce22c410b83db1599085e206849b1576050452f83af02ce05dc73388fb0ae20a0c10b8b0508a60ab45848add099a1ab457b8a911c9e512411380c10de2511a206c49b1576085c582840d159a0e641a08f390ae2387c15685ab144d103624d8abb0506085c58289a1134a4c8458485b70b122c1c1a4879d0b26289c89585391b22133456e8af7081a2f9a29cc6610a71164e2db84d91c3e469447e8a791e260a1ca2a8a908b130f144d089a50f5244f493c836b1d422b7224dc589159a15c424d8a5f25de04fc4a083da8937126c2c48acd042e2c141418593160e0d641cd83dd11723db486085ab899a3d3c56e4593878e15c485995c11611126e2c48acd042e2c1414187b50bae176c51381a509b2387c47d89071202399c431892b0102297c1e3814d2b1a455c2c981910de2169c2d580c10e5203bc357809b15ba126424d842f087215922c4c58914be059c14190b128962c2237dc3c306ca35ba2c4c283134226942c4912b0df62db22c4ca27042e2c140a6828321622c242db87b51c3e23f447f8f13111e51545488589160e3fbc553835d1d8e0754100828714f116260a683c30f6a53cc1b28eb11d8e0a1c2d68c3903250a0e5858217160a0a0c8188a26850716245858217160a0a0ca878acc85070a0c0a689a1134a0f040ca80cd031a1bee2068adc8b1315c41418b0b042e2c1455d8f011f3e15844ae8963159a2a9c7898f6d1c3e289c2c48b0716562c242db9455051a2a422c4cf0112be23d48248539852629e2141c283161513ce7e888fb16ee14e429b8ffa8507297c10b91e31609085e10b8acd0b120a0c4d089a50ae213cc84a83c716124fac48388bb10023f8c58344f3842e2b342c489a114be4bbc0b393a11e4e13ca2c4c217159a2c2c1cf87e50b1253fc5834589933e268c10b8acd16161bec58482830b12297c0a6839f0bb61eb471f8777154e289c0d28bb129fa133c56e955b15ed1dde2e48e3f05222a441c78be28b13085c566828302ce35149d0930916122c1c71f8aa685070a0c55d44f3960e438c5844283842e2b341cc89a12a0e0d045848f9f1616438c583816f29162a9a10bc589161216dc4d089a50ae213cca078a5f029a37fc58587b524ce3ac43bb8f830de21c2410b819515ee0d7414785e1144e031c7638a9111f607541138895050537fe2c48b091bfe41e45834dffa53e13ca3bbc3c306ca1dda279cabb209e491c1e28299144e2b74a2084f315ee133c1d68dfea48f2aec2c48b0921fe2c1c3ce8b0b1bda54a287fc9a1134a43fc1e2913d06d642aa87fcabb0ae22c2c6f69282a09f1624584845314bd16269239321161616241e090ff160e0ed42b8893b1a520fc482782950e9e29e41ad9062a1ff17247d9828f07e22a445f1d0d308b916262b8924726422c2c55d8ded02821e8c2c48b07069224ec90b87c1154e1d3ca5545898532289c36c9305154e3d1c4518ecd1a3e43fc53c806915ba16245f152478532289c52f8571027e491c55d90b1161642f4583929fa4022b72923d16710f23e4c68f829514f1490e97583829fa7490c8ab4957aa16255a7a4c7a31b1533be1138cee9adf35bc65c4e3f86c21eb42e484231f3a56043be8551262a491a3bbd0ab22791ab62e4838b0dc64d5a0b7d05b071a50a43bb87870fd2175c21186d90b9238c43d78f490aaa3f4c71f84630d5a05bc2d7528f8efa50a27a2d1cb1e8a2dda934c4c301c549960eb83471af5491e4ad87d29aa340b42a28d50a48716b475844a186ba1df477684a09e9f3ec457b43a5874a15c41ec8f4f2a012dd626c8b74a31b0f1489e5031a0a6387a250c35d0f5a3e74250877d260a1f4c199857f29ee34727d9c365029a0f043d683332a563d040b681912b4e39b4ac74f4f8b064632728cf4f10ed240e3298c391eae3942400d13d06c242aa3d0c3c710011d960c6856323ed1d5e37b94f882cb16dc4814163827e0eac3ef948d0eae1d941a688b1116622d47928f8d1cce4b7c7898f930a6e1e840b1816528be519c7d990310d2a013c0128840a44b0d5c038906b87b63c9445a85450a6e41aa5f1c4f317c546be8d7894a88af1bd43ef85bd0d7a116ca9688cd1296115a90dc3b72b993fce2e08ff2a347468c20447078e0e505a905ca6b240730346b081fd1be9476e1a68b66a373530c2f04b67926a46e45b349839ea6260a8d9d1b329f537a66f48dbf1aaa0b2c6e851d7a59e371a8e6ccd51a0652d47b48f0f9a7e0b3c6464de99e1e356c1628de8a37f0144322929e89df0ffc27751bb87fa0ffc25d80e2a05f0dac817519ba44a073a8cad0150c2d445e1c48d011509434e47c86a9102940562e387eb0eea204a277c3fd09de038a17dc00b003a04cc17d4b3d87660ed459e4fa18b9a4eb24eac5a913aa419a7a9c017001202f2669c2cd19a513be27784bc9d2308bc118800f002e180c30581e5056e0caa680cd011d220e24a8e8a529157059c3f2822711560e12680cebd1a013b46047903899df04e46774e9187c60fc41c58e91031e327a748c38926422ac26cec0d526b9327e1138c9e9b2708bc98180970315362e3f28227076a486c7fb4c9f876a33a264ec5c70a65326e64d8c9d1b3a0b1c6c54c9b9936327c15f8d9299370b341608c9a9243) (ReplayFast.packedGroup 6 0x13be07180d509de412a0ecc3d3071d05160ec8145062946667719128a2b74f44830880ea22f456c95b50838ad61d6c8414e63a092398c81b4e65868639949d750a1a142407a4a2c75b23311f064a287c09ed34b640714ec787b2398ca524e7d8b7a53a2057c0af1cf90dde3c083769b1f0f4c8ed4cf18c36363a5a5c3c716952d261e98b4889b700a426d4ca58f5a3292203c61f080d32560428c9485e70bcc6784c91848232423b6c1030ed9155e3da8ec68647155c1914de183ee52c233ec2990cf9358e16e8f6884a7094c6b14db98716445a67bc0271b7131b623d8de081eb03d467b48698ac621a212ac25518d9473eae991cea19300a4864406180c2524a566c17515991c0e2738702a63f1c14380870901c6185a979c1031fcd2f361cb955297972f345e552ef8ef654fa974c3a92b0523b62b988ec99230214648414b8362052a749ce9310213f7e0948fde9c870e7472152dfa4720bdc7b952dda0d222d4a8952d385ba0b7c75b458b818e162a71cc2e905d63ada5a1ce392435162e37e83a91fca2d0ca3188b10a82162c9d352d181864f2a73ec4fb1cf9267626786fd133949a61fe83ff24d14b3e37881d505011d369d893228833395c20c40cf819e4e8a168c9dd07f614bc3bd85c70af21ea48b987e928fa0b443e8869b1df63da43a689490c2d4af62c1929e9f1b04fc1a68f8ca5731444ad852ad87523f3a952c07106ae057294bc7391be545a62639169252d394e3d685790a22394c19752a1869a4a7e79283d90a8a14dc81047d78f5a0d843eb4e53866a0d9c7295169a2d242da946c26f1b4d4a2e1378d80a50712f4071445d8366117276dc7ad06c23b6a83ace870dcd17b683a85eca4ef067469152479e2650e2921c7df2b593e6e2cd8f9a9fcb0ea41ed4b439fca2d0a77ac67f1de947fe33f857f1de912be1d486fd095e2d0a8fdd0db157d12be2578820a3db479419851838b92460a1d2c341074944a62e091288f2f137c3cb51e58aca195ca8451b991660f7a8d2d57307bd46661cd93f4a107420c290518d8c5e34728c2d137157d459637b83a90fbe518a89bc6f70752518a895c1491d611e1e044888129c11b7e3c386df202144061368c30a1ff065c7e9484b8a321fd43b3934e8bef17dc425501b869a406a850c2d30669407e3da83c725593c5601b94e7016d19de0d28d148cdf0d84180866e8c130ffc304466f86c21f4c33786771dee3dfc88f48dd9e2a4faa432c0130016237414b8078860306d4005801d035e04cc180433fa03e0cfa3bcc8650b861de4407508b8a6e440283ac59b0315254e4a987289ce30d047389234a0ab15fc3e8504f85020c241bf4fab8c161c4a371c6e320213e1606a8faa89f313e47c24fa788b6032c8cc8543226d21be437874f125641ca4b2c9651ec73e8443b4f4f8b8645cc3f4877d260241dc407836d1d2d21b61a0886d2469371635e8dc48e4b1af43924f038b5245c2651c2a9194539c61cc886c9a8f41d490848d39a8e234c9da44ab8df213440638729095603bc357908a9bdb255c93640639fa60f1c0a687b509e217a475892670b5a018c7384b95873a04fc7b14b2b9eda3872157d33d1c39085e781934a82eb0abc0ba819924ee0abc0ba819925160abc0ba928116162c1410b952315d505d60ba8b2b055e417c56e4b2b960a0abc0ba85c314be04fc10b8aeb02ce2cac58581c5072e2b740be93c915ed2cae52f8b2b144e0abc0ba85c322a612b457b93c915b92cae157819b24f62b72456c7df077e15cc1ad938482eb2c2452f8175160a0a641478a271a562a420baca5f02ce085c5758175051a22b4548417594be289c0b387e3042e2bac2de853b15ee04fc15784d715ba15ec9e484e5084a165c25e80c102ea21ec430932b23b201a498949a5800a55ba4d0c4e50be5240e3d486fb90ca4a322c4c35123f514e69a2850889373e4c68f42af960615c410b8aeb0b6a2e541578b090b124c8458587e50a722aec6f6849b0f462a9c8ff8b2b209d14e69908b0b1f660f041f885388b130abc5848b030ae2085c57585b514be46e48a188fb1616399c7d342af960615c45ca821715d61bec1578abb21fe2c14960858911f6415458542af8df62c0c2b88b95055e4634585929f12050abe5818571134226941578b0b1e9e240e581821715d62c1482992c0855f0f040a6952b055e1eb493c94450b5a1fc448146fb960615c410b8aeb0b6a2e5452f91b92286114c47e8b0b15763c4c37d92551521413e26a8a2689430f0425050278986165c2d488129e73347c8f29112972b085c5758b030b6a3ce45ca8b09160e0a6451384d51c3a23ec7338fa70bba2c2a7fdc19f1a452e565818f39172a085c5758b09160a4b0447d8e671e623e9c7f7cf1f16153e9e99090b114be459c55d4f8384fe1ca279ccb03172a085c5758f39160a3e0c92a828f15213e0e4aa8f6d23713d3e3f1821715d60a641478a271522135436191649e73085c3368aea9e4f46bc9364dff8fc642826c8c7d30f4e1e524eac4e11c8e0b644ea490386d605341998903032535be7d390272235351679893a896db3f5462349d3831e04e23d7c9d30f5d25061f58dee842f085c7248adc90c735cc354917090030dac89e4777878647b2356c35d22ed16ae1f585388b270fac8f6421788de085c5814539876a37ba24dc5611575))) (q (ReplayFast.packedGroup 6 0x5721bccc6f1a4606640ef8def03060f2c73085ab07b622cc789887506f20a2c05d8c4717c62424216c0c715d2028454743799cc22f0c5e383790afa1ea474285651b0209bc13e8da71bf21c5c382800f085921d60ef8def079639842d580e30af6417c7e684fd0b3237cc43a828b0176311c0748909944628bc92a8a1890eb2f0c5e3837927061ea479a91711d1a36041b887010e0a09bc7ab81b31b4d205640a8aed0132348c148811102122a4c6f98c47044e11e49bc4815a70a02641479570864303a40758c47221a303204cc177064202643bbc1971a451aee8908ad68133348c0cc809914562b441cd8def030a31bc0638afb1c962b821d7cd8104fa37e204ccd2303322f0c5e382a1013228f41d7857b0eee0534758926721521aea3bbc19903be37bc3bb818518dd1dde0ef8def0b560f6c45988b71e2624ac3bb8a23144a49b426486f9145e1ca42e187e920891dde48480c71bee2ba435e89a115fd16ae50f80c71595077e1cd83ad156502666918199013206146f7827903be3ac49338599096e4f246f985ab15b1077e0ef839b158d077e4f2912f10ea2cb204ccd2303320a846378e4b013204ec0ef8def04f30e6c75241df872e2b1c1ed88b11e62077c78f8a3083bf0e5c1ed88b11e6224240ef8f1f15e9077e6fb84d70d7a37cc2f381df102a1f7489b8ae683bf3c7c58f40999c9631bc691819905460a843bb83cb1bde09fc13982791bf2369c6c080991daa077c9ce477783322b1c1cd8def14420e5c1ed88b31e2624243bb89a18b864d5a3bbc77715b124268b0824f17a91dde9368ae48b57135c51043e98af626821d7c7151bf21bdc9d2432182ee2c3457683211a460654567937d073641b45498def11620a2479889091e3e0f1c58943219a462c345768a2909ae37cc28681a5270a26a44d685ab12822c4c1f98287075a376c53d8abd06b6564c587421d83d6087410d820f041237d46068d611b02188460292a324c105de5e08bc5075e0fa48d68c67064249dc0bb93930a0643cc2d885992b464bf47308f37264e1c1438087772612400419b8357260225dc7ab8a6c8eef2b2456a8acb02ce3d543f194c082ef05dc9c94471a85a2b4a0bbcb450eee05dc9d0900106ae0a5c53f417795922b4c5668167027e0ecc0bb8ac710ee417c2388ad48eef39843bb4c6787d2319a8d6c3af07d2295c5308321235a296c73087770a060e6c8658a5f0b72296482f8a670fc656b45298297149e0d5c6ed93f506c21d6c5324b4989d637ca1bccb4906f1423e4a592548b27089c54443e987d2348c2c985ab14d10fa61d783e9211e39845098777a56e1dda847c3e90f5229841d98def078624244e78ade92132af453d81d71b02368c6d089091bf231bc5eac2771b4d0fa61d783e917aa398484792b781be31bc065c0c3019628925eace610eee066c8ae8a588eef297450a80df17a90fa65308b0f0eee4ddc55e43af87d20ebc63392b70b86351c99bcb9514b14ade2e18d47158d45861cb83db266e1abc3948cad04c631bc0748c46895b09dc63743af87d24e6c8b093a30afa4bf49d383af2b6644d43d6836502ea376c3ec92b70252054c606844915410ebe2e184ad27920ebc86d8ab4875f27241d744ad8b8655f407183af21b6454c55f8a1d095a2ae21d7c9c7158a4b141d78ab106764d029d3c97112e629a49628a530ac2295489a836502ea04a495b53a387d245849cd85c327464e9c5738d23076e25029d3c13f0b8643449e4871501be37e463793a5217a030c51653a596321be458053a394d2298c37b8df90e2a4f2452c4be38b861fd45f18410a2c34e6c5308b0d1626458478f539f9a8236029cdc3e9038a0e5c9a65393879e37bc9c7c39d1d4b0ed456b40c5943e031456543219d4a0c829c2ca9315da28a405d80a1188d4df6360822726f337dc97f8da6a6bb375c52e51ad94d20e7c9ae4f2795fa059c4774c2795a61d6c56649e1a78a49b237dcac91ee2288a1f4cd2326f23c9c6138a610336298c4b88a5b14ce25cc50a86bd09ae37dc6f9937d0df617a42f38a65270a46b44f08f7f14aa20c41a483e8a70b18dca118dfb0eb6297a9bccf270b26348a9bbc3af06924d0299dc75b26753c9e9bb8f2714c6296c6f68a66a6ef2e54793536ba4da47bc0404f2794ae2b2456a8f2715a14cbe99788b0947b28f42838df28df71ea42be86fa984f309c9b5935d073a0e7c534536b94ae2b2456a8ad1267a2b5a9b4c5bd28cd4d7e1068d80a6bb0f3c6f7508f8336348a613cc271bee348c9be86eb07e64dbc14389411bb6358459281f9211e3634606521b8dee28c2613cd23184e250290ad215152a2bbc3618b16a42b46ac20886c115e546ae35f91aa984f485461383b51631309e35e8c26a42b0ed458f4c278b562bd2610cddb1ac2423c0fc8d4118192f9609c8be498233044610851b184d0ae63cd87df0571124e0a68d92811b485424b84930b4602327d0c7e51f42257490d5359899254b299ed33d24d941d6a119074a6a7184c891534f847234041ca534d9282348a9a5c6c318a14d1e1f88efca683376c9ac8deea67b3f444a543e987d2376a8f3c3c123cd4cb6230954aa6471dec09a52b79072549a8edc3f31a45115e26484569e330eec78c4b698cb62da2850c14d078e1ed485046b38d6621021bcc3791bb51f0e3ce83430f85) (q (ReplayFast.packedGroup 6 0x37d43218df70c36034c606804f188e0ad4486890f111623046368df10c82012421c823903a6073c101820f1b02376c66d8153061232dc1708dc6887308746fb804f188e08646fa861b0132176c3b68df9056a243c4608c6d1be210e438e80d308ea2a5453e82490406552223acdf51bee186c15a890f11ee2414904847514d6080c6918d81195a21d223ac099051e0a2c5388a1714ee3e8ca56421d809e311c6fb80990bb61414286421981a630340278c471bee0264109873f208a10ec6f8847b144601c453a40d3809e311c6068df7013202442828e85208902460278c471bee2de451d8df081171cd410c404f9bee0264045810b01f2041c6f98c6f009e094412d82691b4e09bc6c082031ce637c4228847515b1013e6068d61009e08e411e8da7011e39a405e8df90086136c6f8408b9bee02642ed80bb049a096c6d38d61043a278c01b89a1016e3c54048808b1be6034c4288df503e24e7c31e48519be6026418184371be212f423a8ae9099e288a069ca1709aa29d2045c0d30115087605d825b049a369c11c85db181a013c6f9821d10a231bc1398d2312820692428c0bb0472096c6b08bfd111222bc313824d1b4e1db46fc82711b023ae415a8df48c7b3a9463745e397aa37e221fc31f1bdd034e2188df503e243dc6c0408b806e041c0698da7047a189c2188df5011610f46f8842d037637e444488af0569022e01b810701a6369c362808b0b0e01ec637805b2515022e01b810701a6369c105828b1b0202e4137808a88631cfc22486c4883723cc192c4d517090c8e5258a46843b35846068bc3178e07ac90181ef03f21cfc6c08ddb0a12143432784450646109410e8564856b1c74667404f9ac230345e18bc7098a30146f88043009e07ac90181ef03f2178c21f84311b02376c989864f06463a6c10ec3252705013e02184c50c4e30340138bfd110e22244288845115e281c02785f90c6618f46fa8dfb0e46378415a80731b02376c026821d03c9013e0218c0d22a2106c2bb8073009a013c0288c6f1b023ae478b88f0940f039426a84d901a6281c3644c059ac2189c606802717862f1c23a90c919be231c0f5920303de07e448f88871b02376ca7181bf0c9e37e419187371dfe079418c806723aa48ea052c0a509aa02aa5f1cd61188e3034011863907f622345f180ed1be610cc21d86211be922366b08c0d047208ec2fa8da71bf21a845f992ab111a31bc38d8df52406188432194b3253a199a5f1cc4706f2358401180a510b222144278cf71bea2f8c6378eb91b6e36025f1c73b2556369c6b08c47296609dc0f581ef03f237e46c08ddb118a19242fa81b11d063a2c75d402b810e1a5c65b86c9005639e25bccd610482303401180990bb62de46f9843b1bea480c67b888710b62054637876d1bf21c745af4b799ac209043138c0d00462f0c5e380ed08f21bfc0568df910b2221470c81eb240607bc61086330e6e23143248d8106461f2472b4b738c76097466c4b5b98da231c48f86250132176c5968cf1010a37e43b68c6e96a7092488a4b4981d21772194cbc3178e09c46c0827504163a246d08def0652195a216c76d1a8210b2596c02f16f21012314c25d06f230342008df308a2290439d82132a7618a49b78ecb0efa37ea219c0990bb610cc6fa8cf7110e216c40a8c6f0eda2fcc6918df91b4e32b45a444338e7a0de404c85db17862f1c31792ab1b4e2cb40528859110a30140f581ef03f236046ed8ebf0c9e0c8c3e48432965b0394073850918de12dc75c8b2c948303b423b8c2a94773584606802f08f631b41208cdf1192480c0f7885d1b02205475c8c6e8433192410c9080940f1a5c6d348f39476134c52046ff815a39dca7146c5821e14322eec4770c3e30aa282c71b181a02642ed8b531be61cfc39c8df51bf2177424f850501ca0a4414b810318de02143628df11d022f8a362c61b08f630aa2eec6951bea190c30d8c0d01321b146f88e811ac2480c1208bfd16c2220444485b511e622bc37f85dd0cc91b1634a86430c36008c23d9495140e22fc46391bd11e6247c48986ff0d8a199c331879b0b6e07fc3a8922896a703b423c8a3b05220a5c5ad8b53048208fc6b08da71d0212746f88d810c4a07dc0f981d7185637d46ed8b73010654ec1b0918e86f3021c04283791b4d41162ed850d1be603b423c8a3a9ffb04346914c8788f211dc6fb8c871be13a9613b8df89d0b04446914c67978a11dc6fb923f1be12f8e6b0824124152f1623c847b1be610f46f84bc19b4e2d2613a8dee965b551c6fc4a3d981a358490181ef0c5e34746c0477788f21dda4d0cda70422082c1358d8113c624261378c6e90eb09ec6f74815810a039c052477781da288a2d5c3192475022e0458c6e885b4a2c637416382c63b7c7fe948c86f32fcc6374321896e2e6a0bbccad1a4502660bb8099102a1ddc6918199064206146f7827903be398475892670b321ce47e68df314422b6c2658ad88643348c0cc8c6f06f204ec13c85ab158e0f6c4598f1310ea0a2c5f189090176311c1908b49085921d614d807f1442303406380e701d6311c6f9825b09d61cfc9018a768b5709e4637905f1f9a13f472585bf1be616ac1ed88b1116a3cc47c989a101d221d4623828b017526865128a2f14621f8c4f54875818e03ac5808a7715ee3fdc1ab856d0a8a) (ReplayFast.packedGroup 6 0x2474461903b1be208746c0827d2a9231bc1249302843b01242378203093a39cc6d3825b188e021c01180aa835337e4024846f19e2247c42d891d110a358467b8c0d0352369c13b8c6f0432311c0de9546843300b475141bd8416015c47894490b0d06a6024846f19e224744428d6119ee303448f885b0e3a1a540d48d8103e254c413e8c4718de093407a41a99ac233dc606804908de082c7698d87117a311c0168b61280202ac0fd80851bb631bc18c9533299d034e6fb8df901a618d410981a9181a441c6d38d7d2a8d06a66fc804908de06f410986350d2a12741248d81039e3d6c5358e730352191c02281f31be232dc6ed83f70c4a0bbc16a8dfb03cf371c747874308b1034e6fc81bd009237e46fb80d3181a47d46c080bd043e03f402b8dcb289201fa0bbc107006e3962069cd611bf2034c623817703ce36020bbc27d04f631bc0bb8dee83cf35840138627009211bc5e18bc71d7208343278c6f03ca3bfc40a808501ce019c032885916ca1bfc4428df32a621cfc0fc8ec31bb618c42d540d39bf2034c0decda72a9203e675c84ac81a7093406980899b0209f404440d3849a3ae41068c6f14d63bfc0fc8ddb063e09fc6f740bf99be37c205ec27d18dd029607a8c6e81171124045409980460214a5993b7014d023e727871281134c0c6374061a076514c15a4049809201845b9804900c2022462383791ac2023c6f980bd014a034c6fa80990476369c5f98c6f01d22d246f886390bea37e472684a31ffa289204cc0a5011e37cc05e8d61009201840448c4706f202640278a8d017e109426a8c6709a637c450c840f152a03f42fa84c081a7023c6f98d61009201840448c4706f21cec3178303255637c46d3823b017d02960478df3017a358402480610112311c016837901322f0c5e38239049e02946d38859110a02fc6f88303007a11046fa8621166607ac0f88d811a8237e413b8c6f01fa3a247168656817f18b423b8b2c817b01240308089188e321c56c408f9ac201240308089188e02642ed84c50e7a043c3628509086a023c37580bd1456288c50c823b1b4e2fcc9558637201a289c632890112564c743789026817b012439e8d61011e1bac03080990bb61b1421e8df10112311c05e823b0142369c9558637201a37ec5758d230a3632dc01c82fd127e423205ec08f00c202642ed80490e7a1b142238435021e142426286af152a2a3405e86f10e522cac49740bd8dd637e405e84c32996165c2d480bf0dd102f65f983291b4d023e03080990bb6012439e86c5088e093c6d3842d1bf20ca4256408984c6079a030c049011e18ec12e85f51bf202f462380d31be646ec04486291be245ac73985770426080c22a8d81084e09c403086a11b4d034e024808f0c76097439e936f0dd21a7407c8e8501a503e68b58fc52189034e024873d011e18ec12e85f50132176c10c936f1aea00cc6fc91630a9e42fc06980f9243628aa07cc049011e02f4623863b04ba17d46fc80a115de1bdc57a40d3811e012431d825d0bea37e454a86f7153500ce3fa82132a761a240e78e7305761ee43be80451be237ec0198cb6817b18ec12e85f504a201040e48da704ae080c6bf8c6e811f303402480991ac2034c6f9808f188e0de407c8df5017a2f8c6f8862d148103e660680d31be6023c62380ed00920de46b085dd021637c431c888c817b1cec3178d1d2556106c6c08da704e237e47b582891d2d023e069804904c602ec07c8c6f037a087422880430c7202f42fa808f0bc508766378df30092026439d8f6b1bf239342518ae909a62bea0dec04904c602ec0698df301322b642698ae10e760a5c9018a7281a730346b0802700921cf40698c4704322f8c6f8862d086608e411d888d24d6369c31b862f17e637ec6fa920318de52cc42688531106230445794e1141a06f420382bb0ec248ec6ed8cb70cd2386c18c86451b010866024873d0132176c742850c8217009c6a78cf681a7042c13180ba81133a046f8847715b1018631d81af232a1bb2027ca8d098e2a3a024c0611ffa37dc0278c47009237cc23c80610112084401d8a2301d2024663780fb1a4502260308ffd009e37dc62380491be611e46b08241151a09ac04c8a2301d213642678ad918de2bbc57480950e0608da030cdf7009e311c0248df308f230343bb8061012202246fa84510e462bbc14b82911ce502266068061012201246f9804f188e37dc3bb8479013218d410980891be245ac73984b905220a345778ac90e3e37e44628edb29322adca838af281131894520808518de03fc69140619bee013c62380491be611e456c4049809e311c6fb80990bb601242188df50c3601846b089f71be200bc23d899718da2d6c4638239047e244c66c8da70c7e12746fd88111b022bcc32291ab0d72198c3a891bc80c302642ed8049086237d40278c471bee09040308bc5087a2d6c6f840618bb610c46fa810f0d8a1c6c39c8df900c207ac03f406184822d7a024ce8501a6013c6238c0d004637dc10e804918de039c4b48a2308f637c421d8df500c207ac0ff8e730972376c11c824905da0b5440a8da7196e371c42a81150111018630d80e7004652cc50b884d0406215c6c088150d8246fa024c0d3181a02642ed876d1bf208646fa804903fe07dc6ed8d8100c212745e040498132176c3b68df90432)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a400780010092194c913846100062fec0f2820d041237d46ed890b1b4e03e411d8c47017e231c44394e1141a0b2415e8dfb196e0b946e340038002003c32992270e6601242468b5d09ba311c637918d01310006007804908de37dc0018df50c360004623804d00c207ac0428c0d1a8236040fa8ddb010637cc24b87230c8239cc8839391047200ac6d34083801e02146068d411b02013403081eb0105021603081eb009a003c0018df503ee07fc6c08ddb187212741028c6f1b4e09cc6f74061809a01240078df7000637d4000861b08de01846068d410422360432280851be6125c39186411ce6441c11c8da70d2e1b2448e89110ccd02166a08d810422020e0878739010631bc9468249053d020e08784b701b90186024800f1bee000c6fa8001188e186c01180611b02020c6f9872301da46fa041c0611b02003c026808318de09bc6d382491ae5020e0078739009237dc0018df50002311c011804d08de2f0c5e392f32aae2d4c6d381a710b2230c81d826d1be237bc2418487030e20a42d740618092003c6fb80031bea0004623804d08de080c61c809118dd01360018df5001e3584026920303e24e7a026c049001e37dc0018df50002311c016824108de54c4443885b043202ac6d380830e2d000630d846f0112369c0d5869700023584020825b009a07ac5e481cb1ce637ec6f883f700c230346a08d810c8a034a030c1f703fe36046ed820505aa27f2026c0011ac2096c0448da7009a30346a08d8104de0292026c0011ac2096c020846f005236040448da704de095c63740298ca6080c61c81e51ce631bc0268df1207600a4464885300e603940759297053d00060448da70d2e11bc11e8061181a35046c081f11a82360432280891b4e08f434b861b04de31bc02b88f1096e37cc39186c91232247444588851222335c0dc8665000200c485d8cb7067a54cc6ed40618c3611bc67b88871112231c422903b0d9237c4391848b1be5000e6fb800f00921cdc32480611b02049462380ad000632d4045800f03d618d40d48da70c921cdc65a8689009211bc5e18bc7004607cc0d38ddb10b21f244618c6d04de37c4637826d0972395c6f7836b06c206241e44003815a07ac00780611b02049439b8d6103de30340018da704d609bc63780fd053d000e0308d81015a35840f78c0d0092003c0928c47005a37dc1208c2103d6192439b846f173602546378e4f00aa021434580ab0c6621640018df0812b2e6c2308ed501fa015c19080950546036c24c83f3229d02b6024800f00c236040928c470c921cdc6fb80ad1ac218d41098cb50352369c0bb808b981a022c221849682ef01242378051004605dc42c81a683530924353919a834f021c11f80aa82ef230c4278c6d11c237c421d8df2815b012400780611b02049462386490e6e37dc2378241005a54c4443885b043202b40558da7010a2e6c63784b7199237cc24b80ed11ca3032001c035000504960448da7121202246d380bd9a4632b41368dee81131a9c45e4061801e192439b804917862f1c75c820d1b46079403380651d8617ec31a8ee30e261ed42308bfb1c9e47942228c2114e5003e6fc8061001e360413e8c6f17e65522007c0891bea01840078b73181a0974024846f040607247398c471be20de430f8c2b148203946f9873d053d003e0308df90092358400780891bea02f46c0812518de2fcc6d3823b188e123405f8df3118e1c844899260824b02f41d740bf8c4211bc2478df1006a101205ecdf9011237d43218d610c42003c030804908de02f46d3823b188e12342478df31be21c8401a8405118e244c13b866718de06f490140bd9216018204cc04908de3034901809181ce0262044c0610112552403080891b0237e45f980bc811337e475c8c6f12162f52007cd6100c2012423780911bea18840078da7011236040f880bf188e044e10c9257166502fe237848f017d022603080f9181a37e4044820b14d607ec6ed827718de09d421f8da081f301242378cf7110e216c4638219207603e2007cd61012202240308df917e631bc00787fa81f337c42478c46801f35846fa8621009211bc11a815f188e003c0038017010600b40558859110a3864a0081eb03f60aec0f08ddb063204c4a6740918122369caa480f91bf102460308df917e631bc04891f50ff5000e4618885034e0fdc3168409000606fc28c8113024a0aec6e18cb6812301846b0808917e631bc6fc8c0d012207bc4858d80812329ac13e935e811301846fc804908de08e4131824f0dba311c6d3821910b2221413b954904ea31bc6f78eb91bea188467b8b33181a07ac0fd80fd1d4e376a030cdf91bee024403080891b4e08fc62390f72a91022611c808919b212742fd8d811d5e02f2069c1f51bb6337416a81e7196d02266fb8d61048205dc6234061812208e46fc8df70d2a01242378c0d01a602246d381ab047e311c02082691bea186c32181a91be2018401491bd03d607fc5e481cb1bb637ec16a87431b8d06a673982032a8d022624e808881a737dc0488d61047a369c120823916d9018660680611be102466fc8df7009211bc0698df519e2247446181a9043a30340488d812a92084488382490c7e19045358dfb1be207d47478ddb19ba32da048c03b042212746d38277012108760d48df9009211bc678891f10b6) (ReplayFast.packedGroup 6 0x30e2049c0930977392456344838d762b4206cc48315a5024e2e085d3098612ec01584df25b217c42a4854d033a396c06c80930c0a3fcc35187f2898f0d649988234887310e458344c39c9213dc90c8fad219606742a4854d0976396c06c80931fe60e4c9c486dd225112ee7248ae515ce3f24516858b15f912b6a808ac089472c6c7fc8b1e83bb16ec0ee449d88b61bd4469448f869a41aa246c5730f363f7c3b0907a891715cc1ac9273127a25542a287bc890f0d5c1458a7e89072b5c3ef8acd0392252c798827921c911de49e879d1569101652b8a05080911d652d8e7d14b911a652b90db156511660b38fa088af4d5459b445582ce14ea228c7df0dea3ca412e4447a486115c513443988722c6a222cb4f1e85110656b938f1fa216344a58acb04ba4fc4564443fa4da2b2221ec355156110e65569243163910d658f8433a6aa299a216c5bb039210b44aa865b11d243e42284431939647bca2a442da6760722203c4071b922dc2215c51120e9101e1db8406884f4cf4564440f955a2c6c094884a88132d0c8a9440787622cba202ca5715922b5c35586bd26d21f7c56586bb26b2252a184c3592742406418443f7810e2d921f9d2df14b10ebe1e9819d2742421c52c43ab8f3a425a181cb1515562bbc81f8b0485fb0c0c1bc82fc837f06fc55b437986f23f8ca6d8ac086f322cc78988b524da2bc455b9273037f06fc57543299bda296a190c39b1b890c0e18182fd20da22cc7898b95061349b452d43038f6a0bf4850814d078e07548368201916a223c4598f1305da49b45788a2324e608045758a751cbe3adc1af82df1fe90bf658a8aef05df4e8453183590ae60bf455f879d073221b4763812105dd0bf61ac87b5029a0f1c17682ef20324f5a177c74f0eb63adc58242ed85d20b7419742b5936626bc555825714c509ee13d82b522ca29a4170d36b15e90ad613d82b515ea0b563558b0109921af49d2895324d90ad68b2827b963209ec13fcf6114c509ee58c87df15de0f4c13d9491157d09ee3558afb08b6065c58c857d0ba61eb40a682790dfa27ac4b08ae111b61a4427f85950bda1594060947884b70f4c6d2825a84e749b4789827284b70f6ca4888b304b62ada13ac95704b909ce45994da84db1af4789874d119e3c4c81442578756095a134c6f509a2483212ec6bd26d1096e35e8f1326d1095e0b185851f19094658e87e5226e2c52127c14107320aa4714830d06fe150413890a2849b3fa4562409d9fd22bd2035c45b06b20f7c45a8f9311ea22cc46784d7138626fc2b9879d246a41a47cb8e2521fa0094584865d0cbe1d4c28d806b0b72048c23f847d013a1aca124c19706b23fe48008a68846b3fa458c42239632162c57d421d86b20f7c45a8fe91f2623d45588209161508667f48a30841f400452c42098ec20822105c41d0a822da422a420982524a9a102c79d0282389a0f3c79b153e079c564420395aa1f7c0e4894b1a8a295a0ffc3b521d507ee92a908517d106f60de8a2c83eb173c3d191391e5907be4e68a5e83cf1d7469885bd245907762de8aea83b70d6458f8a67027e25620e8c33105b6088a0e4c5bb275506fe2ba85bf20d106f6532853f11623f920dcca31145e273451341ab963a1bf457e41a98b761d6c2b59002812b097414f405b9b1a195402d8d791b0e0d9404a41a7864629320c4c12d126d061e77987d282ef1ea482a415f823a0ac201dc03b03a104961fe83ff250503e677987d0806f00ec01b40f5897620ac21591c88007000c32c40ed8ede3a4a075c6cd217d036e31b94f4804700e401140d3896e444205fceff00cb193c6bc806700c900de6168036817b001469640ada3e244f2055c5991085029e2cc9146814b166c8be408b9bd6022a032c0651d850266224807e812b1f64048c57f00fd023e31a89248117192438a87111dc61a94881892481131aa441640858d5220c2041c51119c5018654081d7158501463538b9b08d208da026ce81199239fa024c239046100de81587d8806b1eb41b08f3480671764ac5402b8f2e153496c40298fa21eb41b840278fe23dfc48d81dd0791008e8528076801f15342a786592391000e2a687d08003003c00087330d36000c5b9825d0c763034373802b1bea008c0f581f7039e36040028d1a8047003c00087330006097431d869b0dce00ac6fa8b73181a01242378027188e0de401180291b02014401984891be603b405393b700e500ce024846f001e0004001825d16e63034399863b0d361b9c0158df5005236040138c4706f24bfc6d38df10c3e30ac13680e5269a0a82015c6490065009e5b98c0d08de123c13481c91be237d4101820f0c3e40ec6c08ddb117e231c32281da8007003c0008733009211bc5e18bc71ac2000c0f58c21005630346a08d8103e237d431785591d2e201c22584430f9237c42b28027006a18b42028da71192217401b8c470476086201bc037020e38b2015cd610d361ccc03481ef240628f46c086491d72023a001cd610002003c024846f000630340138da70056311c016823b043221644428e19037618846f88df5043e110c74b402b9a823604484826301e9009e97f8000800701a40018d81004e369c13780bd18dd009e000800f00922f0c5e381b3049e2fcc11a815f1cde31bc623801b012e0264317864911d61cba001cd61004e)) (q (ReplayFast.packedGroup 6 0x6a450586ab03732b9c3ad8edf12963cc456d829910fe2b820d4c56b0056288c51880bb14320ae40d486c30cb60cdcacd8c291a7609543b440d9895a1fd401881b929b2036457394d9139a2b720dcc1b9143d12b6018849d0712066451784a3a4f62b9224ec031090e536457394d91ff22b1a243ca1f06b20862241c02b15e5082629d8b00837b2974a978a68806300c410481bc88ff32346448d3e837b11fc3fa81bd006205d458e8483155a04d43c887670252452c4718e67191606648a98a64890700c401581bd08fe1fd41c3848301ca2a5ca1280bb049a4574571448388fe06f40188387152e06646958a6488ff00c40de84579636170c1f89288843b0e2458d41bd80620394015821d037a1fd41c4838b026a02ec208817501420946680835502520fb460a41bd806205d4128821d037a1e4458f875b085f04d4a178cbe837b00c4072802b070e2c7c05d8a9b0eb606f2128c03102ea4d5410e85b90f3600c412882e90eb6420c92e81990252294a174d22f155d09461e980e500560e1c05d82510eb606f4136c0f3282506f601580a10379094607280bb14ce10440cc80a115ca4574126c6eb242a314210ec02b006208742e183f1046b484456c421d80562bd49aa802b15ea00ac575803101ca2bcc52d92430eb606645518d3f070e4dcc17a8ec501762a341188c24838f13f42728482837b1b0c6298c5126e63b120d5d215097500c60188ad3037a00c4072802b035606747608acd038e40fc10e838d153d08760728a890176028461441c788ae2bd20d5c1bd0ae600c401581ab071a2a7c56b8ac906aa15843cd87e5156648bc0a68acd158e15d4288898d13222b5c2e185d320be4f2480690a90906419c0e3874f023106ae0188ad70056039405d803115120e3c0de81ab0142087486594330f1238e409792f518a631048678c4e843b2b3456385b91512170c82f93c915a2127456541bd80622b5c0d58031158e2b5406c90cb09fa1394568952f159506ae018802b159100c60d5803104a2417c57141ab80622c740158af101ca0e4c58d8275162a06f458e87e5095a05341cf8ae30af63f342ca8487163a0f6479288b10f323cc484981ab104100c61ac802b046a00c41c780e5043a3b040ce943506b208742ba89db219614442e185730ba640349e483df116a23d47c99069049a05348548fe9138e419c08c874f0f824a9c3cc81211cbe10bc92741198a22170c2e98a111d6e203c00486d3023102767f48ab0806300ac1ac809d0fea0e3420880a101ca02ec1ef8c4111660bac17482d305ce233c6298c19187a30bc31590f500621dac2dc847f286a170c9e48fe9160108d60158359013a128c26490cb0b7e131413682351f9a50d2136c26d237113262518fc909922c2a25dc6eb277112365c48e4481c317440a1879d01c2459a015c02b091a13e42be8e4915c5123601592710336392456393a124e2065c7248a5884af12345668a5f154e2c2c4cf89a304ad12362dd875b03de04fc97d8ab1139a2a7a0f7ca5703de29a2134cad3172a2992111c359041d009e1488392801f009c00740438f5215f483b82eb0fb100ae2e0802b0afa17bc1f880430975018e71c8edc80873924510802b00861ea42e0857d0bd617bc0ce806325b2392411187e91f8e3d3c0c282d1071e04d437194b515b62ad45508add0552031c0948c5484470e443d4857d15ca2ad41a081411f6e22cc45a8f131f26088c0388a7322760db4adc8adc844705740aa856d024254dc56e4043897600ac02182230afa4b647248ae704d2289450d834d2b860e7c79142698b162b6a111d5d3012739245704043808600acad9857d25b2574c7248ae101262882021c02b2ba615f496c80430446287c51891651455088e724802b2ba615f496c85c10bde06741348223012615f4218c361029a1f643ea82df28ee0cc2111c02b0afa4b64ae9822315a109a6724802b2ba615f496c87ad15c2024e5738ac715b6282455a404395aa28bc57f858b163d00ae021802b0b82137c1f885f080873924571802b1c92010c0498db907e23b040ba8ae115b605fc75e8ae682ff0d5437a848c8127010c0158e4915c22b945108adb01262b9c9408a5902fe05d4104c3f11d8105fe09f85bb0eb64bec550838708622a2a049c79b227e257c4b088f5125634c41348aa1070e2a2a021c02b07e24862015c5c11c92174c0498043041200ac26f846125b217c486591b70a9215342a78e5b030a05fc7e38805233108267248ac70412024c7248a2117b613140ce8ae31dde153c27b835914b22b6c99783de89ef2b9c1d7d18114b1082610490cb1c9215d42e08ae306b20f7c45a9069156a018ca1a42098086024c7248ae315ba0d641ef88b511ea3e4c1048aa101af0e341504043812617047d686d909ee48642a691b7075e391ca268e5b0086035c12f80b4875f39245638e4915c6024c90c84f7236e3eb42ba854f06b20ebc4b38219144e38c484a9429026a0dd4a5a8a1b143a04a465143af86b2024c90c84f7236e3eb42ba854f1c920ebc84a8fc7030a264c56d8add1c62031c09a8aa106ea04a462b43af86b23924a1a40938976392457180930a0a0ebc1ac85c11c920f7c3f188b3116a3c4c0e48add219615d48348063156914167248ae489b7499c09d9111214113262dd89448987499c09d90a10516) (q (ReplayFast.packedGroup 6 0xf4412c814b01ba50ea0d5c0d7006206648ae81630afa55a401580bb0356504a0b1c0d901ae06640188e5d0b363d042d88ec102ea15f4ab4802b15e62adc55187671e31036606b80310afa55a40158387017603640b181e703731bac5728a2103722a2a0f3c03101ae06641b5857d1cba166cab683e30ec9071e8c98f0b0fa5058e0b180d9805600c406b83870afa55a40cc915d0229035e01880d701b2061ead48efc81b3035c06c8b1f030e2c640158af515ae0b549b58a68830f00c406b80d9163e2b5c9728b4514d22c2c09f94a71562061c0e38ae6830f00d457340d981b200c406b8ad5030e2b44202802b084d061e9728b4514ae2b3409f818715663ab454f8ac7038f523c8e7867f06da37042af810d24f9061ead18a7102322a7c1a8925e823300d456341158dd6485469d40d98062035c08c802b01b209ec08a411981b200c41c881190fca0e4ca808a5503ce400208cc57d207a16c43d68361006a1f543a78ae51dbe252c7e88a58822b2c5c3ab8a6681b300c406b94d925ca0364572827515c1036606b803125ca00ac13d8af281af036456b8031022a061c56283410282035c1ef8ab1023222c48459040830f28c42be8f9d15620d3408c91a515ce01c4ac88a8282330484297942e81b3046450f8031022a4bf406c87e5030e2a7c2b08ab3041e2b1c26284e5038e56445658a712a5a01c41a891e8841f04842978718830f00c406c8115041e046450f8efd033a2b444c6899125fa13142e187f50056174cad9838d1566369405d84110f460284360881f173a3124628872d054a06046ba8e870cb60db40c34119823200c408a820f25fa170c3fa857d0056035c1c78223049257444ee877b0a5e20e4023812112920cdc86787d10f561eb43d38da51c56461c94f424995ee139456e42238352543c5554219869a04a494f40d7822a083c06b41198056083c018811525fa127c283821904461dec297883902420cdc82e839f02321f7494f4223841e088c4ec8b04844700c408a820f00564bf424f85070432088c0d4c34d02520e7c0d4422393b22aaa10cc77d071a410c152420f822a083c82f8ae6842f0284077420f822a417c563811520be2884018811520be03641078aa1073e1f942b0848f156a568c0a9420fa0be1fd4015838d1cea02ec208807f02a602845eb42038f5a0f2a0f7c4cb15b5076e04081bb82ce3d8a0dcc0a1269504561c8811515ae2c7c01581b9033a29a40dd82e1163106ee8ae8ae68373045456b8b1f01b206e46f68b188373045401881b9158a2b9c56b8341146200c47e691cf0b7e0db47db8b0b150606ec45a41b9806a076c1c941158722045456a8a1f01b200c42be81b9033a295c220846903de2b420dccad503722acc10190ed15a1080e0dc8ab3158e287c7e691cf0b7e0db47808acd14e2257c0ddc56d093506e63ef85bd0afa1eb40a683610faa1d3c16f8edf065e252c1cb8f31104227ac3788ac713ca2b2a08ac115072106b61a0834d1539054e0388a72822b00c42be802b057606e40ce90dd1d820e4c3f282392a02080c3d683610faa1f6468a82f705be0bd41ab883f191a340c66a8d2f02a604540dd8bf71102112444c8a59035a1e7c99a420387524f620f7d0dd0afa1eb41b091f683731f941c99501037200c42be802b03de2b0c12d8abe83df1eb421841b9aa0200c40dc81db1569079e1ab828b14dd076e38d857d0056174c3d693df029a3b6cad18361082a01fc3ea87d9238e4c543b98f5705be0bd43678693066235e48f289a517762ef45e98b9d179e2e5c0fc94c4837300c48e7867f006a0cdc1b68da51b821e6479241a98fca4a7a06cc0d9006200ac57a8ad900562b2497e905f09ca2bbc4ec8ae881b303641c8417f95ea490c55140d981b2058e0158ad881b300ac018848301b200ac5648af522ca2bba06cc035156e2b24a488af4806300ac01880d902fe28b40b185c321a22b8a0b1caf103de2c6c2de8aad163a26ec4db8ad30872058c760819714c905fe0d48031005606e41f88db91d8205d42e1921103b63eec5f78ae70f3648bc577817f15d1076e5119397146106e60d480d9006200ac0dc957b144628c450d9597145e16f43cd8edf065a34c20dcc1b903520364018802b02ea1e440ed81e7042e2c7a0f3ca0b02ea1e6c10181e6837306a406c803103323b040ba81db14162b9c01880d903520664760817503b600ac3cd86ab14160664760817503ce07740dc41e785d22bca0edca311436490c51741a981b200c4015849d0352076c2e190d103ce086456b843d041d08665a284c7158d079e0f38af5156240fc58541e78f360ebc5648a9f245e2b320edc03101b212740d481db04ae432c276850309fe2b9c01581e7056a2b649b58474842f2dbc21741a9943e286c1a7821881b300c406c81a9145a07be5058ae28353036413480d9006228b4a6c8ae281b300c401580d903520e241c3843503de282cabd8ae704070f4c566875b03ba3b7c4a58f31275229620f7ca23142a28c450c821724a906a606c81a921963b040ce84ff04462b1a0d4c1a90fea03640f793a115ae080c56641a981b206a40ed824908e2295a124c5c31a8e092483f8a5884ab4e8452d41db83b62b520d4c0d9006228549d08a1e81b300c406c8ec1032e066424340d9805612b40ee80d907a60e1c56681990062) (ReplayFast.packedGroup 6 0x1fd41c6841102960a820c0c7e90b86174c28885751f5e2e248af86e921ae0604743414ba12a398482f81df029628820dfc5750f1212320a5c1ef156a0d041ea8adb116e031c430821680d700c4035814b037e295c4b9897106c506fe01880430afa4a044c8898d01ba2b1c0bfc6850545052e018806b0086196c2be80d70296299c4b98971142a037453184d70f65052e01880630086035c06c814b02fe06fc50e8273145506fe32d87a90afa079c2ca8599105e45c41cb81830de206fc32d83db116e24ac39281d509962b848498afa837f2afc26b81be83cf196c2be85eb098a06fc2be85eb098a07561a0865b03aa2c147db856d116a3e4c68f8a7d0d0a2b820eac6bd27da0f7a0dfc7b3157d05fe01880430afa398433f80e3132603720a5c57d00624f7c85081b1029503660188063008628bc4e089c5161215b40a58ac306820e641ea8ae5116a1a147c98d1f150101ae06b8031005601ac0bf80d914ae28541c380bb14a202841268e6103f6297206cc0d700624a041c98ad301b22acc3ce8349037e16fc49e8acc837f4a045598ad306921e740dc8ad1158e49b42bd893d12a241a456641b9a5023f3456340d980624a0450f80d70f6a05348508eb1078e499c09d80d925861fc4197911115a24be416f84b709ae309c708417f80d60f4c1c9817f033906ae1948a6282ff035c018802b02c628b40bf8ac1068205041cc8379162a39840d58afd0b7e2c1c2b680c707aa2b8c45888b511ae3e4c9e1815d1a3e1074034919114fd06ae7e68ae282ff1f8c06b85bd01b20c8458a4163806200ac0b185990b7e3ac41bc80311d620f4c06b835905de077c1ec88b1116622d444e8f1311ea05fc3ce83ab23f20a2c0eb8a7882ff49cc55d416386b2035c018817f05de3f3406c81630aea4b7455a417f806200ac1bc83df0f6a053485083c703aa08020b1c3591f9a036455a879d127a2b7206cc4c3006101ae0188a6716364a0456a806b0b3216fc2f285e71d622c24561850f073205043ce8ad506b215cc1ec88b511ea3e4c3e190fd0cb62b94034932904162bfc2e6854680d70364018928115aa28bc06b8b1715ca15ec9e484db15fe01ac56140d99f9a2b9206bc0d7006200ac4cc899b01b215f472e804321ba509c2cc865b01ba13141cb917115de1bc40bf802b0062035c06c80430cb626644cd857d01ba2bbc0b18a5b284e0e5c77e8af31cba16c41c39577151a1d3c0b38dfe82ff2b2499c83da82c739742cc91710de2509c1cb8efd15e643742628ec115d64a04564872b125224c478988bb27f657141eb40d98056036406b85c30469036601580d715e20364579803102c6296c9d08ac91d822bac3ad83871d8200ac69f93731d8a34ec14c921481b300ac06b8af30062058c52d93a115920e1c06c8a2282c73b0457592811fa62b24a058ab681af00c401580d70336065c0b18af102fe2bcc2e18d471e9d05fe06b802b0062058c578806315d6065c52d819b159202048008877066e3c4cad7930082c700ac06b819703360954564414b86c21e8206ec0d11dee0bac1698f7a81af00c401580d725020e1c1c48a2315e6296c06ccd2b1519035e06b802b0df5035e018802b01ae010c0318aeb14b626644cd8a2315b22b2433c86850ada3ac453a8ab7067e347a06bc0310056035c57592d31c72296c8a48af115922adc1ac839907ba06fc45a40d78056296c018802b15e22b64564856b0af60d6406b8af30b861fa4893905f212a4f242628aef156e2ba41ef883d116e1d3c495880f0d5e39aa06bc02b15e20d642b580310eb61f8c245806905fa13f4216403181ba2b9c06b80d901ba29a40b38031163e1f8c0d5802b15ea16f450583e9041228c2018c0d7268e00c206ec02b0062035c06c80dd0296058c0d58ad91d8205d486e8a5914422b84276845915b5058e01880d7029603645098a150056288c2be813f03563b0472e8efd1c6e05d42d88a2f144a05fc0b18a1a82ff116c28783871432232c8474163a4be3ab41a88a1d2b42285a0a5c0d703563b040ba80dd0446052c0bf816301ae00c40d58efd01ca03740158387017606e20bfc16301ae00c40d58ec102ea3bf40158af3022a0e1c0bf4163806206ac06e802b1c6e2b640f3822302c62b6a111c03101ba06ac77e8ae483cf036406e8a5882c716f43ef845481bb058c06e80d7141600c40d590dd1dfa0fa426281e7144a28bc2288a2a83cf00c40d590dd098a0fa477e816301ba03640f387df044609744a58e671272454c52e42238062036406e816303563bf41f490dd098a39742d881e70fbe088a0f3ca67162e2bfc09f81e68447298c22a8afa83cf116c37a816711bd058e06e802b15de06ac1f4816315d106ae1f880d682c700ac06c840914b5037606b803122ba0fbc8e740d981ba035c06c8a0b15cd036601880d701ba058c0cc8e5d0b363d045628ec102ea03647568ab082c715f4ab48b1e81bb037406b8163006215f4ab4819914163b040ba814b15c9058e06e86ab00624b9406b8715141615f4ab4802b070e1bac90a8ae10dee384a06ec0d701b200c40cc8ec10afa037472e859b1e8205d4ab48ae515423ab455a414ba4862a8206ec16301b2035c0cc80310afa55a4ab6915d09ca037450d8a2f144a111c51540dd8356035c01881992ada139472e859b1e822d1c0cc9251050e)))) (q (q (ReplayFast.packedGroup 6 0x5247f69327072e1bc406e834f07aa22c4733925301ea4f242588a59033a17bc1d381610a9503d60e18a5c81bb3dc4529406f80860e441ac8031212a00ac031806b0b86077c1ea88b1113a235c03780dd279237f455a40dda46e036655f8b23157101be021839106b200c484a802b00c6077c1ea88b511ea170c0a48a9d222e3892035caa3069e01ac52d81671dc901ae1a79095156e0f7c1cc8dfc80c7417c563806300d62f6c82f8e6100de036206bca5d154a4a4455c406f83de05243da8fed264e01bc1cb86f1069e035c52e816725a1035e22d80c7264901be0a48a53154a059c7d3406ba0be2b1c1ac8aa1212a077ca458ab480c7417c56c4051808608e40288063072a1fd42e183f11cba115a028c051005608e405d804300620524031928126e20e549a7806b0142285450e8227113d01ae02183f11d8204d41e982511599018e11c8043071d014611c8043006200ac4cc899b00c62bc40288ac923860e52031c02b00862a8c018814900a22b24940937114b64a4455b405183b2010e018802b00d605cc02880430b863bf41c4838d242203741508ac720fe2b8a021c051006200ac021806f01ea15f486e890300c60e1cabb836b242a0bdc0a5406381ae0144760804324f601bc07a90dd09da2b94035806326d62b1a031c06315a1052e0878d0e81eb01bc028804324f63b0403580d7006200ac07a838702ea48540a5816317de13b42cc85f30a9e0f8c41741638b72143c0b18f271629058e2dc850f0eb64d9c56d414b80a2128c02140f580d60144021806f01ea19d456981e301ad03d656a907f163501be0218299004e010e015806f00860e1c0288114808701bc028806b01ae010c5688ad502ce3b0456685b90a1e23bc0b1404380de014403580d7006200ac07a857d0086240ca1390dd0afa3b040b9814b07d20f241b0937526021dcc57090a702f9052e28586850296429c0dc414b961228bc7218a8081eb079c037c0311cc20144035817301961fda028c0510b860e2403790d1158e00c4028806f00d60e2407a811102e62c9c89340f580de0444028803100d605cc3f493270f6a170c2e98cc1224e154407a870b0e1a052c4078b6b23b9052e0378051224e15441c4838d005600c4035817301ba1fa49938fed072e1ed42e190d11e9e1a1c404915f0c76043414e835f03a20c9c0908ae302ce38ea07ac05100621fa4993838d0b8601bc868802b00d605cc1c480dd037e035c8f0880f2326042462540dd8ba6170c3f48cc11cc240f406e85490a9e006400e90bf08da0c2a06cc3c90e72435a028c06b02e600c40d5806f0336076c2be87a9008601441e4882f106616643f8864924ea17aa031cb0502962bea028c02b0afa00c44818063008601ac06b836126ea4c043b982df02fa01444c8898d01b23a2c276919f1e0603d2028c05126d62b82028c5bd26021d3c9ba87a90afa174c86895910ce216542cc91ed017e45c4417813d00a20e5c0fd86bd1b623624728826f02f507ee4d889b5160a1f8c0b3919f12ca2bea0bec9c1138a2b5458b813f02ce0e740be8aff233e279457241db80de066c0d581db219613fc0f38ac683b701ac0ed80d703ce16f45688c270d7a1f8c8d787fe83cf01ac0ed80d703c64e8403541e3a6d62c520edd419163506ee0f19444810b35cc04241b995f614f451541ab80de066c013417f86b20f620a5c7e303b503665658acd1eaa1f8c0dd406f80d605cc1f8819c80d700c4035806f0b8617c406c850309da3bbc2a487e9071a174c5ab8dbd0fea104401591e119dd0366035806f00620e342e18b570be20e2439c82a080df01ac03780d924f6296486e84ed24f600c402187a91cba166441687351df64a041c987130bf60a2434540d9805601bc2be803100d6437402187a91cba1664416873512061bc42d880d701b2299c5318a1514b21af486e84c50cb60fa42248a5d08b6553c493892911ae233c94a848101ce2fd206cc02b0afa00c486e80430f5239742cc882d0e6a240c06b814b01b2429c570414ba1ba00c402187a91cba16644168735250205fa06cc0312502036456a406f80d600c4037927b14b249ec76092811fa62b1c5718ae515ba0d6423b406f80de01ac06b814b14ce298c50a8a5907d24d720a5c0d700624a040a58ad5143e2b446eb8163958e0fa4565414b80623f4c06b816302950606697847b1a75058e015816306f22c520b1c0312502058c1c9414b9fa628bc58d8ac3162e0e641a183d71162235c57283e916462bfa037c06b22ba2964018928107260a44018928122ba2b1c018928107264574037816315c501be8ae8ae480d701ac0cb806f0b86434452c40dd8fd2170c81e854f217e4f7438287012b02456a037c06b032e25c44b9819b14ae00c40158a6700de15f402180dd035501be035819714ce066c52b802b14ca01bc1848a6280df01ac0cd819714ae0d642b98a67168a140c52f875b0fc6122c034842d14b101ae018802b00d6170c3f4838d00de010c8b9877d1ed6203a037c06b071206743fa838d08220e242e180d7057600c4015909502962b4c4c78a1f156606e45688181159a01bc0eacacb27922b1a037c5b90a1e1b0426b814101420d242b985cd08b64eec9da88cd11a2235446788ed1f26224c49484a521fa4ad468f8245048e1c9c03781230f0d052e01880d70712) (ReplayFast.packedGroup 6 0xda476e81750b760e1c0158f4d12962af40f18a9283b700ac1c383c50f5249e455e81db1525079e1b48edd02ea0e1c819914d037200ac55e85bb005607540f1894b28aa2c320f1c8a714c20ee40b3951a83ab00ac54941c980562b3c0c3c14b06d2010c76e817503921d3c0c381d514ce41f456141d586d23b747868174830f052c02181c90e9e0da476e81750f52061c93c83c50fba07540ec8ac303b71aa492d41d98fba251a0eac1750b6615a446e8a988393052c02183691dba05d40c39033229a06e40e1c1c30b664abc47d8e67039207467aa8a66839316cc95788fd1e264c3c5318453157d070e54c81bf950e114c52841b987e249fa0c3c387029701ac56a8ad30f5215c41b685b727d623f47898f4d0e9e3acc563406b8f72010c0a5818700d606e43da85d700562c441ac839b20020f5c53088b3029a428478992731606144456f857723c906e601581ab86b22af453d81df204501ae0c3806b06be052c01583590736400453083c71bb901ae015814b0f7201ac54981870056052c1ac8b11157a1e7449e8b031e7e22cc789828b161a49b45768ed715bd061e3dc80430296060e0158ace82fb0e6c49985b30b6a060c584414b82fa052c1cd856f06b20f6479d88b916123db42f085b503072bcc96f8ae482fb052c3dc804315a9052e9ff890711763f8c0a5416d83be05fa0a5c7b90086052c0b1d40f14ad052e3dc80430296287c0358a89005606940b18fd31565058e9ff88ff1f2623f478987b90fc63be461391051a6a04845388ac7051648e421f8ad082971ee4021806b15121f8c77c8c270a224ffc47f8f9311ea23ec44e85d702962acc0a690a10f6a0a248f28577158d052e1d6904721fa0d241d581f7051229c207ac3ad1a0d03760158a6081b324cc45885850b06219a044cd731b26158c04440858b6e4c3c266922a80d708e4021839280c705ccabf40538b6e1e3c9874043870e014c54c8a97070e00ac5498063152a503c52887e30b6e3be43ad817507da0e1c4be897b078a1ebc0158a93129e2a1c09d9445008603043788709151a45a45474063870e00ac54985710cda2a343f18ef90eb605d496f8a8a80a7014c0318a67043a0fb41f88d1506923f4c561406380a6018c53283c5070e021411383f11fa633a41d68ac080c7014c03193ff11fa3c4c2db87e324aa01ac0e48175070e03641e2808507e204e2031c02b00a629841c383f1078a00ac7e9818f157a089c03140d987e6296a06bc02b25be2b7a039c3b32a35014e03791b100562c4499f8e2315e62b9496f8174804b388482390fd220a23b432e802500a617dc039406f82ce349c7aa406ba8ae4ffa031c349075a0fb46cc40438b8a010a028c69b1069010e209878b1ede14cc16e937a806308e41c9402b808600c4015814900a2018c0cd957b00d6170c1c5829916ae3bf45f791e1101e4aa438985f9249901ae02880632af6066c0218031029201ac2be87a9142644f48b890dd07c213b49ba93010fb21e5477d8faa80d755ec3c88175141605249b8813525922a84658840f06762b02031c05100d6061c028806b0b864344563803100a201ac2e190d1008600ac03193370b8643441ba81ad156a05242e981970d563bbc5ab85490aa23cf423685af02da0ac46a58aa080c7170c86890ff1fda0e5c6758fff14b10146018805100c6035c037804302924dc494080d907c644f206ccaad1636299478e8ac081af00ac018804300c601ac06b80d92a2e2b4a06cc02b0062010c031806b01ae545c556930914c9035e84a80d7145a287c50d8a1d05a20ce41cc8141144e04a42b6902107a9035e84a85c30292035c06c80dd01ea052c5698ad10afa1ea48b882d1041e135c0a0833b0de22b342dc856d226621bc0ac414b81ea42542e181490ba60ce40a5857d0f5244f48b882d11dfa4bf4a888779072e1bc40c184c507aa22c445a889d11ae3e4c0b184b309ca159428a899322a9058e7a385450a6e15048518f3315ed052e19c8b1509ae0e641ea88b115c6227445388d72792093c57e40f5a12a170c0a48aad153e2aac8b881ad09ae0e6437883d5154222c49e488d726ca2a9206ecaa315922bc419c839905a20504a438aeb116a04a42b6921c81b342542e18ab3156e2b040d6913d072e0f544588ab511ae4f2406c40d78292417c57191710e724bf2035c0430721018e028804300620524031928126e201bc0358a2f143628547ed8a1c80df1fd41c5841080d7010c018814900c64dc4940802b072a01ac03780d70f3a037419e8b3114ce16f45a640dd805600c4021928102924dc41ca80d700d62aac52989e1155d035e0358ac3153a2afc3df828714dd01be0218063051e0e52035caa315e6296c7ed8ab680c7010c0318a1f14360d3c0359001142901ae0318a1f0062010c1c8802b1446286c1a787b9212a0dd450e879d055248bc6df8a271ac652d475b406380860e442e18031029200ac031806b15922b4454f84d700de295c0b3929115661ed47d381d480df2a7c84a8b63212a2acc2e181df040a228c4238ac727922c8c565406b805600c402183910b8601ac0378bdb098a03741ac80f507be22c4733814b01ae4f2452c91671569052e1ef88b111ae229c44e814b073a43620a5c45b14aa0e641548fc1061a0dfc2a1826f095103d65298ee7153903765ed84c50b86)) (q (ReplayFast.packedGroup 6 0x3cc48e241d197f207b46054073845e3092037c073001e07440378a6883b7063c67441d180620fc42db87e30ae24fac47e8f130ffa0f8c0e841d5831e3662039c23900e60e4a0e8c23913a5070e61b82411a91058e37e900713d501ce1f8807281bb0ed492c4073876a537a029c02b00a62c44039802b001e014c589407380a6058c039800f01ba00ac5be83cf00d901ce029807300562c32039c38702c6014c0158a6115263d0c454807282c7058c029802b159e4594586416380a600ac0b18b0c810b0dac0a683c10109058e1c3805300562a4c029802b0386058c51441c38d7e0e1c0ca8d3b11f2498a0b1c6bf1e3e1bdc11383b512ba258444888971256091414280e9241902163d683332a560b7c0b14053801e014c58f8053162e014c04287e5226e2b52042c053162e003c0428053163e0e1c54c821d030f1e6c1da8d8b0b0a1f82042c053001e2c7c0298187070e021454c41bb9c4623ec7988f011585061e76d818682c7563c0c840859e3e1bdc11383b512ba2584a8c8ac31fb2225c827405382c602142b893eb11f63cc402981bb10e62c520ddc5710fbe082c3a787ad06c21f542bf8ae0830f469c0ba4183aa7a2bf20b1c085024715c482993ea810b003c58c8053001e02140918edb21be2c2a091cb1d0ade19b457a83591ea21d6c58592df286902b60078ad6810b003c56b83870ae24fac47e8f13261e2a6a029c053001e4ab4a838ac480a716dc056812300a602140a8d14314c5021602983870b6e02148a18a54810b3c044ae8f13261e4f02029c05302a22afa029c38702a22a1c2b8866d010a014c55b8ab9143a03547278ab48247003c0918a6908a62b12091c00f16320e1c0078a9b0ae219b4029808515ea28c458084611ef22b9a056c00f015a11a45b88453167102b60078ad115ae3694559916f12ba258c7898f6d158e49b456492df159a319426c818680db0684694406b86b6403a007c0ad001e00ac58840438b0a160c3e6400f80d601b4056804307a600ac4d489ad02462984007951514f5048e021802b015a01ac03683d307261ea40dd828b03062b7a036c06d015a010c01580d7972a2982052c36d0f024742036c06b015a010c1e9839300560f4c58687e302c629ecadf88b1116622d444e88a71e263e4c9368aed01ae2c0c2dd93fb0ffa1d543b186af0d620e6c0368abd078e0d840a68b4b034a097c07f8111014a064a036c56d06ae00ac4d589a7028221b40ae8123024e01b40eb83150f4a2104116816b0709058e01587e30f520f4c1b6839b03862c0c2dd8163157a452483682a71162229c1c1816122ae0a240d2416386da00ac1a083d911663c4c7a6874f02c5070e1b6802b0f521e0c0b1ceb315bd01ae056806b00562c3a007c7a906da058c8a6868127b61e048ba87af1052003a0dfc74f1d1906ee1b0914904120b7c8a641638d02076a056c043015a4ac45ca8a66815b010c1e98393008602b40b1817d8ae205f20b1c02b07a606947e98162815b02b40218571073606ec1b09149054e41b414189328377010c0dd839b015a2b0c14883410ae22c5c4368f3b13fe04845848f7715e506ee9588042817f0e6c05f416387a6077c0a5c5b7017f15c449940ad808601ac9588b1a811f1e0474540438296058c021836b011e02b430480bf02ee0f0c16f81ba817f058c021808f015a0e1c0a580bf008618241b581bf13820f8c85541bf8c120dac015838710c642740df90ab07ca01bc52a8345044e33920dfc06f12e102fe54c81bf03a902b61b583c5053253cc38480e321562dfc1f88ce6811f058c021836b1dba05d41c3814b0bae023c1e180ad288a4dc439785a521d206ec16e82df1c6602fc319822303730fc4677408f8386058c0a581b900562c440158b0d0fc6010c1b58edd02ea16ec015838703aa1afc047874f0ffe2af40f1894a811f0e1c021836b03aa1ea481987d30a9a15fc0e88d730e5e1924047892507c617ec41783f1053e1c4c2d4897f1849074602183e329e5070e0b1804306d63b740ba83870296175c0e183c3015a51149b882090c9216942d487f103761c4c16e82df206638cc2a680bf187218cc25e84c5044616cc2b485df11f6399c0e882171246298a111c0f308fd070e0dc816300860dac76e8175070e070a0dcc163070e010c3d492790b5a052c0dc8be7053d085e784930e83730f14a7987a924f21fc41b587130c9206e43ec41638056058c567420b8b6e23720bbcedb0cdd058e56a816302ee052c104d0a124ce30e409d41e78cb6553a0c1c67f1b8105de0c1817703cd07662bc87d082ef05dc5ec8ac682ef0bac0bb8ac6830f287c2668fb11595060e0c1814b1dfe2acc53883451aa5060e0f3814b07260b4c17582e70f9e0aec0c1898d132240920c1c7cf1dfe2acc53881df03ae2f2c6a1824b04be3a9c1308d71186203941fb8d88829700ac0c387b506be052c02183c32aaa20bc3f787f1015a45b40c189ac815b0f0c3da80ad0fb20b7c9bd4183830e1ed40a583c3008620bc3f887ef06be555476d916d02ea060c3a781d91389060e1068e328297052c0c1407382ce01ca0edc35f0f6a453479a886522ea1dcc3c08609263e076a102c7830af21f5a100c773223d07ee47d8e6703df3d5452b41e780d62b4a0edc00f22e107267c28712830f00ac0c381c900862c440ed81e70e9e) (q (ReplayFast.packedGroup 6 0x140218061004a4a3c0e394c3017d02167d185e080df01840028043004a0e341c4802b212a43a40d0860919ea021403793a1044e2942037c227152d010e0378025000a0e340e481bb1162229c08c8a970ae2010c499406f800a0e2401281d100c239d41c687f500de22c406c8f310a3214bcae8812120ba05f48568f01130d074600280611f3a159c76d8e3f2986178448388bb20da00920e4c39b004906ee1ed83df073e0d6458e40d9916222e47988f6d1c462c2c7808aba80df0f6c1cf95bf150501860028389004a01bc0ef838d00c20f6c45888a711723db40a781c701b215bc49985b50b8e22d40dd92df0aee41a455b41c7800a0e341c4852f20ba3b720a7ce231522010c957406f800a01bc030838d004a071c06c856f029e06ec1cd92df126616d412a41c78f6a0014ac08389071a0094015877d216645cc1b08edb1f3a3bb43e983970c924c542b3829d126602944b69183298501be0378060837715bc83688b11172229c7b685e100862a2a0a7d06d25d615bc83688b91eda388c2f080431521036654b857120da02b61cd80d880c300141c6802507360f6c45880611e620464056852f02423b6c1cd83db11623cc40a7817d958a15c4738414f8fca3c048c2411987360f6c45888a70ade50dc4998043153502b658a8f1f1639018645888b91e623db47118fef160900960028389004a00ac0d28061015a046452b8571143e26340b790f1159104660028389131a0e34544816f0b26022405d8769183502b6002838915ae0e34544817d00c200141c48025071a39d414d4061800a0e240128a1f15a213640308ad7015a295c08c8ad303f6430208cc13f000a0e240b387e9004a287c26c877d0f5242cc8b983970de23ba451a887b159a24ac2e3857920e502b6002838900c22b5c1c68025005606942c9808919e90186002838915a20094013d031143d009600283890ae20094564802700c219f4565936311f6399c0f78005071215c40128ac9004e018433e8acb26c623ec44e909503be2acc0a080ad15a61e741a4831503ae506a056c00507121df47468ac680c300141c48025159216d456b80ad000a0e2456b838d151205f4013800507120e343be80611b4a2b1c280909f0cfe164c1e581db0abe0434aac4061800a0e2408c4027800a0e240128ac90b6a15c40158ad109a6177c47d8e6700c22b5c0138a571dd20e5c859814e804f16d42b8800507122b4426985df120224ac47f8f9311ea23f446788fb071a2a24360898b004e2b4c0378ab302821e7488290fd1c4a411c0908ac70cba197c49b8acd0a361d4c0bbc3f908f901be84a8004804f00141c48ad1071a1df48b986f1053a009c39340618b6a15c426990530bbd00960028389131a01bc0b78005071200ac0128a5700c2053e0318ad280c300141c4802500de1fa44c8877d2166404436f86d100c20f22012c0050712053c002838915a201bc0bb8ad301ca262c4c7838d1512172c566850f0b66388c47d88fd11fe23d47c981bb156623b4712841d0ea61d7c7c2802515961ad437987e708be08ac34c41bb800a42540374177800a1fa41c683890efa45cc808829d0da20db481987d30a9a19cc0e4406f800a0e240158ad702ee2b440dd8a570342059c9c7806f16f62b4a0ddc00507122b5c0bb8ad1131a26441c68a8902fa014e3be805282fb061c5694177800a0e248d38acd029f4b7c56340af82723492037c0050db20e241c68a890efa38fc80b83cd080e01bc3ee8d2510ee33e409c4085800a0e243be87a902ee4f72037c4071dd1018600287e90efa56041b08edb06024f4c3e940538b921b6427d80af202e16b405580b121ce5502013c36d215d003e3f2915302ce21dc7ec87cc800b009c0158b11000a009c0078b1e800b0014013817c800b009c0028ad5004e0e1c54c8053076a22ac5334053804e0e1c54c8053030e2c6a029c053004e17641b581bb02ea14443c18579229a4e0c561806115020d146bd4005804e00140378ad5004e0e1c0c38a9880df009c58d4005804e001454c8387004e2b52002c3610f5a009c029823915aa480476d800502ea071c14a83e307e20a64037807f01760bb419782df05b61f4c6088ccb0e760904687400584720d843d6805324023b6c14a83e3053201bc199832f05be1f4c6bc873b0e7e001405e89e880df0d842a8814f1dda56848e382df03ca0caa013c06f0056003c589802b00de009c58780851f922b3a042c02700de014c0158b0f00560ed4a8c835b052a29ea013c027010a1f7c037805300562b3c51483a9072648941458a7a804f02140138052810b1f7c037805300560e1c1b58a9303a2021455e83b103c61d3c3c181750b760754530819f02ce42e467e8877044a3c4c09c87fe83ab00ac55e83b11526089c14a83e307e229ec1a281d483c700ac514836b229a1f4c53d867f068a01c403f83e3181102160158a29070e2a4c0428d2b14c102161f8808483a30a6402940ada286295a037d2b103a201bc05641d1a55a01bc0e8800f15a609e487d41d1a55a01bc2b893eb11f63cc47808ab300de0464029406f87e201bc1c3800f03a22a6c2db914314a107460378387001e2a6c029806f03a20e1c83c8a9683a317641c3836b010a0a640f181750a221e0c2bc914d0fa60bcc9c18a6b0cfe28dc03f81d117fd078e1c38e2311f6) (ReplayFast.packedGroup 6 0x3d455e82b523e503d671188ff1f2603d469a89891d422ad207ac96b1d422882074c27504b603a49ff85b703ca23fc1848abe81e3285450e8a2d068e2282074ca1d145228ac12b8a2c80bb01741e8409986b61984688951f1a19017602e80f5044a03c4015828f01320f041fa409983ce026458f8b1710e2299a04cc1e700e203a486e857d0f5a1f6404c8bf681d309443f180e9162a103453241e7945e28c4515823524363c7c8ac90dd0afa1eb44b08a23098a1f6449581e681d301c41ad8bf100fe53949cc908718b24a6460e80e90602342c27280ca84a301c45348b1d06b6030c5f8827b18b108d650a8a2f146228ac4568a2c81e30a3c0784223a4024e52078c05d01ea08941118251046a03c41824235961a29844388b1281e301c42b885b727d623ec798823501e20ae678f8a6884a328545178a291abe28c211acb190a7e298a111c14d0445017611280f507860174115c02b07e9017607a828f04a208945a587b50bae017411541d586b60d44556405d80e201740ea8b1480bb01c41ad8bf129ca4e6462c805d1a1a198416b405d80fe2ea4225938d00ba342c84c80e9183908ae50a8a2f281e28a20eacb0f190a29920a1cac5157e1f7c50e928514aa3ed44f340f585ba0f4416d80f5157a0a3c5618ac50ae208d49f540f581ea2d1c0ea40f581ea050c15c8abc828703d4112822b145a2c741768f3881eb0a3c0a183c504ea096c07a8abf143a0d6c17040f5844a0d1c07a4143851e050a16dc225068a34520a1c27504b60b6c0a185b71c420bec50e43099f26354213ac275161d0bee55f8ac1157a4a1417d4297950216dc14b40f1a2862c640b380c309b203c2182ca67163e13cc58b430194c6299c53486610dee35ba0deca6314b6299c0de8a1485ff1b4c7158f8f29010b8670f82e111fe15149ad42fd8eba401217dd02d1f2a387a17bc38b00010bd69aa8a4e85e7298c9aa8b1485570aac53d42ef878a20020bbca7508021af40bb42ed8ae215cc58742eb8ac22872174c5711a6a3e545bb42e78f360b862b7866120ae2dda16fd35514290b760158d2283af075c5624143945e2b0c0a18a6685b728ac55f814314c50b5e515868314c5050e0a1886a83cb4ffc0f288fe85ab15c49188d3485a728bc1398a3085732b0c562907915810ad61d68abc85572c4c5888273157909d658d85b704e90a7614e8174854b293c53f8a8321aa29f214eca8314da3bac53d4297942e29bc5418a7d16ea29ea142c6f716190a0e5418a17149e2a0488c8a7e85031d2416b427ba9ca4e6213acac1162a51945164273a2260eec452916e84d32b0c5178f39163d09765168a650b1e2bf212dcabd161a3b3c51442578b6e388212ace072095082e66182bf1989035e2b8820a812b1df4817930506d6035c109809481e33a7c078425187860752127c135033e3232126c2cb18f90926201851e848f41c416842458c0e183438891ba8487031c4ce423591f6414455f422d9eba340a115c3471a2908961f691da84470f040c89233001e0fd43db87b101920a1c744421d86a201c45f642179c6a0ada104c07116a9081e319841883830db40e080d683f70f2c6f741ef8d5235cc8a241458fd205120f2cf931a69078ea72822e83bf06541fa41db878a407c976813a80a7014c79741d5900232e20e8c005170107260158df6838f00147b341bb86920eaa0d5c0e5170505f6002934e82df001417d416d800a31c20a7c005056d05160028fc48233001418740d9800a0bfa06bc005060903260028394817f00141c740ad800a0e42052c0052a69028ea958e52813f0aec8e6406f86ca081a030c005102d01562da867a80a7108c4ea404385be27ea01ac2bb13a100968488abe801f3fac002c02b000a00941c48acf01ae00ac0028025006a003c576838d15260e24021822700a6015414b8a29017606940508089183501560158b0f159e42540d54053806a00ac0128005135226b47a58ade808700141c4802b004a2b3c0218b0f06b215cc586800f15da0e3454986c11356269c15d839b044e0f5c45888b3116a225444e88a7112223d41bf82450486027c0518053157a1e747318145208e0aac88794e080a700140158025071a2a4c1138389159e0e6c01a87e921424b3c8a2404380560094002800f15da0e345498389161a1b0456780350fd245cc7588d73157a089c1a0829d06da02942fa8d9a806b0014015802507122b3c0218b13073e018473a8a7b006a2af4889889d116240da01ac02b004a00d456f4043805600140128389159e2c4ca878b0c801f00ac0028025071226a402a816f00560014012838900aa1b641c68053159e2c4c1cf8a93034a003c0218a6080a701540158005004a0e2456789a9135a018473a805314f65454530406196260e7ca4b8b0e80ab00141c4838d054200ac0128b0d000a00ac0128389159e0e3403092df1606035c2b680e500562b3c549950f1626089c1cd89ab134e425455e814106820f5445888b5112a3e4c91a815d00aa3ec457c40558df20a04142805503ae032441d40618056009456f4043844e076c6778493079500960028389004a0184021806f03be0e3405f80ad0ade1fa40b688b11172229c7b6814f218217843c485c7062613142c285830b6a50a47d48f910706266415391b2815b2a5c560857107320d0405683d8817f))))) (q (q (q (ReplayFast.packedGroup 6 0x2a0c1ad86610b8e2b9c2bb80f11ee63dd457a812128424cfa078ca8300ba1e2496a8ab1036e51aa074c05d01af294402090b11536450c2d995ab1521034e04585db1ff5022e02090b1000a0fc406b808b053234540ea815a811736e4002805d0bb6034c73992d5199a38bc0458c9d02ea05e412b40d79b720014858913502ea16cc06b829902f5035e2ed8129049d034e6dc83f100ba034c5358a9b14a22a5c1db90bd06a624ec970912d058a3312069cdb907e2345466a81b7057a2a0c9708a4e80b706dc59240418482017454c804100b60f041498a2f01ae1ed414a901f03de2c5c26c8227106604ec0698dac81af09040208293145e0a5412080f480b7010412085db00b60a5414980d680b70104149824114ce017406485db145e067c0a98b1709e64d2458f404180b6076c120804102ea16cca068a6680b7090402081750b662c7c02d8d591635016e0208241037a05341e08b1f02ea1eb4199805b2a7a183c14c8aff0182129c58b405b9502016c5174041808203a40ef80f1032a2d2a078c241008203a40ef83c315022c6c1ad80f114cd077e1208b1b00ba032458f84330782077a074c05d0192176c07481db033e4d22074c2411502010458d835b163e479c074404184823b6c540805d01922a6455781b706a2355c7398c17199a072c0e68e551baa365c60380410c3208a40388c3f25ee30aa12bc29d14fd09461658d3e844706548bb835d05262d2a0a9d201052a054c11142418fea0174064800080a3175c21594230b5a0144373423599aa34ec1208c28843b35b470a824118a5082689a817503f316cc0bd41e7962a478c53241e58ac22afa02ec28d00b9075e53a84d314f905ee2b885e111f6399c798817b281a0ae20dec1750b66299c8a18b1e819f033c07184e9237506ae27492f082f73d54531412b8256106c51f4179825208720bbc5a50b4248f4833405d85ee01720adc2a502ce293a077ca65161e2c745168b15055e1bdc061853f09b22bc412e885f124e1724077809b22162b8a035c57300d5050e26e932c82570c940d58b8a824705040ad40fb9af62ffc0fc8d4281eb04ac58f40d781ae2c42074cb1f16361e6c517891714cd035e5178a67162e05e458d405d850e0172065d1d72681023e6c887d880cf0ff41fd844c80cb1f7c06b405d80ca2a04147805d01960664047806512ee285c4bc8a7d149e04fc03384f5088a2a0a033c05d01960664032808f050606645278a17044a0f0c9b8859900ce511406183b30aa245fc63940cb80ca089404780cb03b62a0c53d8a7d2062285a065c06514fa29ec52786ef142d023e147806515020174047819900ca29bc53e8a4f142e472c43d88db10c229cc7248a7509ae484c8ec8a7700d213949948e4b277a432c9959310811f01740cf806514de29f453d808f14fe0a5c4bc8977044a0f147708ea114e5023e50b84d9289e23fc7c988f511fa233c47d85b70ae205044ba90c706921e7487e91051c4a411c0ba8a7302421d3c3ac87510cba3fc42bb81770a6101961478064811728c416f8a2c80cb01741f5806501d2089402e808f01ea032c8ef857d194a1eb43ec8199024601c40a1808b26563ae407d832b17fe302c171816f83da2fe2045c16f14c61bdc1da8e030116303a0b7c3bf181e05bc639414394d2030c1d98c0f04f631ca091ca15145e28c48da8a2a8197066411a80cb163a2c5453283bf027e030c0bd887d1636258c7a140cb80e206641ad80cb0286302a032c05d01ea0664047822502460fac0328b1f14ce2abc03880c3077e0d446348c0902874cac07d4065844a017404780f50ba603a40a187ad0afa477c3ec8ca528a20194195874726d9050e0918199028601c40de932b01f6075460541bd8332048c0658a65155a0efc061835118d1032e038819906b631ac605807f1c92392c06581bc828729a458c8ab1163a04fc17e4123833228545188a1b077e0d449a840f581ea017411280e9051e048a095d031162d048e0cf83c1029a048c09587ad0666016e03883b500b6303a095c12b16222c5c58d835b05cd04ae0958b0d050a2c3c176835b0cc2446c3cd9240825716dc6ac90311629048e5178a29024628aa07ac0e900ba067c1e0808f044a28c458f8b130ae216dc9f588ff1f260a3c0a685d9163208246a880c1163a064c3d685a7066647942bf8ae681d3023c074805d033203d4561828f028503d616980f504e604aa0b7c0cb1c9601fa095ccf314cd03d653481d7068a0ee48e588791f263e6480e8d1e81d3023c155828f02de03d45628a1d157e1bdc0958e1f04122ae448080c1156a24ac72780e881eb09cc07a416f8ae209a207aca31163e16dc16a40e9a1c22ada047c05d044a023c1e187b5051e5554074928126e251142cc86f100ce15442f58fe701ea21a43ec84f5124a139407140f581ea05bc8e98a6482df05bc16b4067a6e21fc42d485a5288a1ed42eb85571872346c32991e500ce1c4c2f484bc82df154409e85eb02de1314a04416f925e3b3481640f5942a28b41ad80f187663772074c08f00ba08940ed819e811f017411280e92502175c078857d0f524c047c087d907d644f4047957902dd03c61f580f119da03d452a8683158103d69328a65068a4702074c05d033e0f1414780e9145e2b0c58882e9162d03a611280e91dc244f4abc817502de) (ReplayFast.packedGroup 6 0x22c5448075120e22ec0378425011217540d294db150e05345d885648117017c54b857f011201445498a19001e2a1c03a88ff1f2634d44e78a6a81132a2c02f8a970f522a6c3d68a8707761eac3d387990a9e01bc4be897b00ea23ec798916f10463e2454c86f1152a418433f84e70e8101d602f8a9700a22a4c0378a191c3a388c03a8a8d152213642058ef51529017e0288a930112017c5488e2311fa3c4c04592731531022e0288a93011a2a1c00780890346022cada408d81120144549856f1432023452881a3239621e47338f9911f640245bb8a6b052a2a52046c08900a2017c94380511526023454d92e9151102360288a930112017c5488e23120e22eca8980ce8113022c54d806f01a229440618a87075a02240288a930ade25f44bd8fb919ea0f142c980bf011a39941508a990e9e1c24075881081a328640288a93175e030c543808b153615bc0378f4522ce038454a8e67083a23ec7eb93431519030e0458a9b00a22a4c0078fd315124e84528408b8f360144549856f00de28644bd808b150e003c54480bf073e43bc9858fbd0b6a136454c8a8d00a62a52045c051152615bc50c8f0112c63db404590311529022e0288a9314324d0c9f58e23151a2a645489125151501460458a190186014454b40c381862a6c0458a8908221fd40378a191fba03440cc80f314a2432c26284eb152a485459f40d180de3f742be84110fea4ecc08a40c381162a2420887f500de28644be897b250239845288a950ba2034454b857d09ea1ea47ee8a8701762a34375921507721f8c06185bd09ae38047068bd118a231e48fe829f07d620dc272932b08e63824760917b0fa903460458a1900a30144136408b87a601bc0458a9b1cc20a82045c39f01162a5c40d83d30056034c54a80d103f5034e8b2841081171044782808a81a3568c14d40998fbe4c1a03acc65289e430470e8a9115322a2c54b9473151901be54780751536026454980d31432031c54583d312fa25ec037833706b20d3454b8a850afe034415040d394322a4c2678571055a23ec7338a89001e2a1c8e58a51078a3ee4067ca89078a03cc02f8a972af244f204cc07515362a3c50c80c712fa25ec208809914a2037c0678a8918ba03cc0288a9709ea55e45438f1d1509033e1e9819d18b9026601592811512033c54383c70736026468b40cfa5022a2401583a12826026663781851bdd01d65478a19018e1bf40698a93013229440678075098a132c54694130b8206648798a89152e0ea41ac8c9280eb031c37e80d31526026452880cf2952217c49380d7103a4474a098a8b12c2116c0cc88db151a2a242e084f10752324ca80807509560d64ad28a8681af033c2a081fe81a7133c2b894a92185033e2c187df0822090c54940998dfa163c09f8a9317ba1f7c208406f9432133c0378f3e811b0e5c2b793f280bf2a4c50c8099034a001415d800f011a2a1c5468c7f069229ac02f8dda81332a4c2b78a19150a02645468e1d11fe23d47c981a5001e2a1c882909b0a3a048454c90cd1515026654981a5011b003c5438ed71515022e548805101163b040cb8a1881172944548805127422a24abd8a1880a316fc545805108221fd47e686eb242a0722028c08b151202641ac8a8b01ca10443fa85750b7e174c278840b1dae48e4543808d019e2a6c7e683c700a1033e99984108133022cadb94128117504c6198f71151205cc2ba85bf011602641e185eb288a4bcc8e940998822446454d408b8aea16fc7208a8680eb4684535406f916222e446b8f6d195101ae1a5834f14fd016e0be83e300d604e46688d25052a016a035c3e300ba0fb414a8e908097017414c8c9680830934641400f844a003a01ac2f31631003e035800f008242c40258a6902ce00d451882270766030ca23853516521bc45808af528922b9a01ac0412162012c0078035053227244e3817b0b6a16cc57a817500ea2b9a025c06b030e00d40258295001e010485885db041203ba025c00f00820a6402581e680d7017406b800f806a017414a800f00d60654037808b152901be007806b008205341e083f100ba0374981919721a501ae007803507820a540a6805d03220304035829300de022e8188a1880df1bdc1138f1f076a401a035c05d0782063c64f8a94801f0104007806b1f65003e02090b1163a0104858806b001e10f468a406b808242c401a83c1052a2c6402e8a9b029a06541f88a3109b2387c4808227125601ac0c9859b25c6434c3578c631f0636a2035ca9b044e4c0c6d34035808242c401a808b150601bc0358b1c80df01748588a9b078212840378d051561022e0458035008201740678099032a0a7a04cc099029a0f0402e8fb3032203043f28227076a058c0c1829e819f022c01a83c10082017414c809901a644d406740d3945a29fc0388227076a36a40f18c0e819f010401a8299078201742509201026a3a4403f82271805026602e83d3152e44d40798fb2811700d41e0804104820174902805d00d62f341138d591a5236a42d883f121a501ae1ad889b1a2900d602080d30532012c01a81e705ea1e6c04583b5127601aa045d33514c500d602080d3009642c401a8b1c80970a648588208806b010485880d301d20a6458c8a83138e022c3dc81f902ea171c0788ae7006a026455886f1274a062402580ce81e3)) (q (ReplayFast.packedGroup 6 0x18341fe86070bfe138c7c2812523761c4404a86e7092e03dc06140958b9227ba03cc05301c601e4271812507fa0fec07e8c23132901e604a8079135a0ffc02983fd01c625fc3fa806707f626d44cd95d109a63194480892b01ae1ea485f86f10e521abc0538c4a81af019c122806700a6040c82540958bfe019c30686e500f226b402980e307f60ffc1fe809501ae26d44cd897f09a6304a06bc05301c6029e2748994812b01e402980e303420354088812480f3014c07184ed024a03fc86e4069801e26241de897280a7014c033c99501c60fec8ff405393da02544b58053024226d403492cd130a007c00a800d003600842b68991014e01e406b806711fe241c7c988bb01be25cc09f92a5038225e206fd3df29b6262206bc079012a25ac0298121136a01a49668985000a007c00a800d003600844c88f6901be06749ef898901ae170ca88881313921f74a8040d7933626d430685ff01ae271206fc99b136a0fec30685ff1dfa271437286bd170e34e203cc96b00a604844da8069259a261430685ff0efa271403c8f691336035e37286bd039101e64b58053136a048403492cd130a1df44e2801f002a003400d80210e9e2534033406992d60fec28c85792b7a0bc429895d100ce266c3a788fd0d7a3c4c3fc4053812a038c1fd800d002a014c03b8991136a25e41ab807102aa3e4c47f80d700cf26b44b6920680a7038c2ea800d0a260ff400a805300d201e42bf868500ce131427289ad12da15c42ef88ff1f26055c09e81410aca1eb44c4405381c60fec02980d7a77a2652029c0e307f60ff44ca857f089e137402940a7854202561fd860d003617fc02e80a701ae08cc12280952b7a0bc44ee86e50a1a0a7c34294d125ce037a04ac0d700ba003400f85ff026603840e980950bfe017406b860d0dce03842ff805d0c1a006c119800d016a074c00280a701ae0954825804f13920ed436d8185183d038606b860d00ba006c11985ff01c21b9c06f40e1814e035c12a860d00ba006c11980df0002144c1ff805d1392013c07185d5001a007c00d801507e220147d981611e921f1206fc05d001a006c05a80df009d035e306805d003608cc00680b5009e17fc06b8295039e037e04580dd87e2309206bc73d0e6646ea069c05d07c6022a068c73d0115033e30685ff01921bb404540a78c2218542ff80a7263e18241e294f2814f038c3d485d50a26007c00d80a726421fa4858817116821804a668f80814f1ea4053882f24f20fac06140a78036017400680b50c1a17fc37380c9011633643d480cf053e084c3ec857d139e0fec05394d1025637ca067c05d0c2218542ff836f07ce0a7c98f94f2818701740278015003e006c0069039027218342ff86090dce34ea055c05d01910236a34849509c21b9a045c60d003608cc044c26b13ea013a03ac39905520f6445888b9114e3db403a85e0810316dc788406f828247aa02fd4d319a9014e342916280a305341e08190809f013c0298a88809f013c02883b515350146028805f14a24a04549800f01122a1a02fc04f2352013c1cb8051001e2a4c0cd805f15361ab4115405f877e013a029c05315360e7c027405380a629441d9804e80a7013c02883ad07362a1c1118a88809f014c027808b01022a4c037808d15320324ab0805f14a10236029804f01160204549800f150e4c8452881670d3e2a44abc82d08117013c0408a93001e2a1c03780511536023420b808a811b013c0408a93001e2a1c7c58a9a81170ef4528408180de504a029c06f00a6504c5494053952e013c0078a8700a62a54028808114a202261498306810315bc9108943010101be0298a95009e01440cd81951526003c528857124422a1c4a1806f152e02068248d7680df0144027819b1526003c543819514a20ef454d83d301e655e4168808a80a7013c14c8050809f013c549805100a61cc452840539512014c9d08a9680a7014c54a900106820d5c54395a314d5014e208805326d62a32029c57d09f20142027ca8900de022454b80bf009e02045288053152a134c5468a8b1c9e0304ab393e91532399ca3988fb1c462a42029c08114a2013c029808baac22a62029c97b0116342454d80532986450a040c04f00a225f44bd808101aa2a54383857102962a640458d091536014ca6186d515162a1c2bf867f0e061eb407c404f951e013c2b884cd15162a540618a51015602347a881bf153502ae26280511532022c79786d9082e042405540c3aac24c2454c8a850db2283a046c7df22f24faa044c06f151202fc0448a872a0e0e8c5288081152a1e741a1856f1532022c54d893b22121f8482c906312be16cc30e81411f263e640ae831125ae0562045c0510cfa416c02740898bb62a24028835900c6294404495651531022684a8fe91535020602884cd09a62a3c5468fb1151501be5448571055a241c45d806f02fe2a5a037ca890ae20ab448388bb11f6399c0378a9b01122a1c2b8808114a241c49f98a9881133d7c54440758b0a160c1c1406f951201bc03a8a5100a225f44bd8571055a23ec4838f311176561c3788f5f150e1bf437b8a8f152a44247fb80d509821c1c6ce8a970f3215342d4846706c2080430b8f5728e901d68268a8880df2a24a7e8a8480bf0bbca4f40519516017c54b8a190afe01d447d8e6729d6017c54b857f00a2) (q (ReplayFast.packedGroup 6 0x3be0068e3c81db00348b640cd801a0332075c00d233d03a6006906681c700344ad40e1801a185a06fc9d728b608f40e140dd83360b72034c80900d1036e0988135008e1b5a020c04101b60b2466940db9a260b3c66240d981b225bc10540d99902320c15e8c7c8083010464540d7815602b2069c9351b1e2d42068cd1504a23352067c3f100ba008402740c99db204d2061c0fb18ee07cc0b7400980ba2482003c00700ba001449083f100ba013c09c8008817302e40618dbb058e3792061c0b9059a0afc6e6400987e2002469d40b9997a329c1608cae800f001c05bc05d009e340406440b5a96a3482053ce6d1a41001e05380070012001402e80c91ea60adc736874b101e171c4c183ed1a41029e004806880cf017406e804e800f002402e804f000e0374002805d07da3df43a2400787da02e402e8e6f07c6001c02793031ae620c405b806707e206dc05a802b045e08c40c780970192202c2d785532996029c1498b251875029e29c80a71755019e2ae855b065e019a05bc25329a9019e004805d009e2cd45cc400787c602d402e8e6f00120014015804f260635cc064880b1006019c0618293045e3a440038097019e02dc2d740cf901a2edc5d082bf1769030e9a28539014e359205cc05d0d5102de59a8bb8816b017400480c9016a171c354880e816b02d402e8005248a08ba05ac3ed1259002602e88f907da0174375804f1a0220249358005016a0adc9c3800926c2348205ac05d0dd6013c6808809044e326c1338de8814f02d405380b70996133c5c840b7834e02d652480b5099a134452240b59492290c26c8b8c814f2e4c19184d5171d02860158f64811b0034005957481031ea4101400b811a002c4c640198ae20d34248400b8032002c04680ac804333d466a823b1851006600589c100162604050808d035e06d400c8971073600847e789c6804306d40538f59130d002e01089c713024f340054021814226042b8834d00ea4c244c3909512e100766c482711c2500660b28337010202b46a6401399aa340c1628d3e8017028400e800b0032004c4dc81310a5e402c01040a1814226a2053c7b5036206d41e3814d066902864c081af036a002c00e81310056533a04acc8f18b5023604683ed011a025402e804f1a0206cc0d781b51bd220241f18bdf014235546ca823d1b9d02860d981af06f90256055808d80ba1174027408b9402257a033c05d1fa9014e002800f00ba1df41b5902f260a03b431781d1042607440e38dd9039d007e00689b1000a1df440880db25de2c142b6801f161a16cc2f088fb1e623e747808abe803f003440880db0b8615f4a82401b88de028436186eb0176311200ac7e5024200546e98ad0802b483c3a783b102821e741a48f0112be3e6418882a7242e2aac06c81bb1f2644c41b4953914f9003600a800d0a5a2652006c9c5001a019c07183ff003e26b42db801b21de272448a8994803f007c006401b81162642006c00d132a005402981ab01c500362ff808d0c1a1b9400a805307f6006c006802b0aea493c97a8b591c2e0be4061400d8bfe023430686e5011a022c1fd800d003602dc0d2899b030230a2046c01501c602342ba92d8811b00542e280e307f60ffc046849509ba2652046c08d135a019c2b980e30c1a0ff42ff84850de227149f588fb1e62446c4e48fd704c61b9a046c01501c6050c4ca408b811a025402e860d0bfe1bb437089ad002a0fec01585910115023604a805d002a003400d808d016a55ec4d64095938a003c033856f00ba00541fd860d07fa17fc4c48095011a1bb44cd80a7136a4b0447f88f51f8641244c28979000a022c823865b132a0844a3740a781c6029c2738994811b005407183fb07fe18342ff808c812b005407183fb001a0ffc30683fd003617fc37080b50b8a3e1483289730dce0ef4a1e89c8811b1714046406980ba013c1f8823480cf014c4de401f802a4f3c0714015802a007c015861100a617fc0338094803f01a400ac06700a6003400f801b002a27144de875b004101a6029806900ce18442ff878d015a37ea034c9ad00ba013c067806901721afc4da40b980ba18342ff806700d21b9c30880530bfe019c3c68e1513f200146fb4069819e0174027861100a617fc033878d01c6003430683fd003601a406b8fd71f2202e43768295039e0344069821c81af003c0ba89c918862622034cf3709de01a44e440d3800a27e2067c0671389029e1fd8c4a812b1e346fd406780ce029c04a8053001a007c00d8015139226f40108973135a033c00792b31311033e626896b00a626f44c886751e561bc48dd810124d1019e04a80672026029c12a40678b86029c04a805300ce27244de918112e5030e11b8088814f0254053817501862724277805d001a006c05a89ad001e26244b580cf25263192067c3fb07fe131426a8c351335030e053805d009e038c006860d003e006c2ff80150b86066491185f12072137c3748cee814f025402989c9137a3fe44c84095801a007c00d8015012a029c01089ad1c46241c45d906d1321029e07180791329025650181c5072e4c84858800d003e006c00a8021131225ccae589ac80f3170c9e4406781c613ac5a090b51321014e06b807900ba025437080670c1a17fc3748053001a0a4c0e780cf01a642ca04ac07900ba019c02980e307f6) (ReplayFast.packedGroup 6 0x2ab412380508097014c0028aad07a6012c04980ad02ce0154555805b156205249fb85b30b6a2a9c551877b0201016e826914309a616cc5518aa128e62a9a02ac04b000a059c1e980ad00a62ab402a8f611561015600594a321c62a9402a8aa280a70d64002809d06b215bc0028053153a0e64a898f3b116a22e455388f51eda4ebc2f0874f0b6a2a8c7b98aa080a700140a48eb106b2400402540518096001455385690b6602dc0568a9f00a241c4558839f000a24cc54f4051800a2a745538399000a06b479d404b800a294a01ac1ad153e0cec55940338c4a1b2a012c0f30105007e5598ad70ac22a7a00dcc3d18320b1c62940198a2e532425a8032802b006400d801515562c6400781e4802b005400c801b162e2c642b8800f0049005600c801b0ae2003c55f81411632014c58a8349002a487a00ccad1163226c400f8035075200640288571009602142b88d5d0b6616dc2da8b05162e2bbc297812100b62afc02ec08b1e01016e74e87830af214440a68205001a48f4030404b8752298c0a895610b6616d40258b1680a301cc58c401995562c6400c93cd1629006600f8035155626cc4d78b1900322c5c04c862280332c6400f803500a22aac79d8b050a5e048495e801880a30d34555401f96320ea402d801f06b22c5200fcb19003e0144836405b803e2c641d49317162a0f74028c8b111723cc47b6805b1f4a2c5a00fcb19161a007c0288b170fbe01a402e8f87157d017602e8b15003e2c342e9802b0aea16fc03487ad01ca376c1b38a7d25725752034c341157e2c64586801f00a22c5c1cf805d162a1f7c2df8575136201a41a68357155629f4a9b8783040a04b40978f6f2282162ca318afb0de203d425f406984fe2c6202ecb19161a007c0288fc9162d01464d88069162a3e7c55f93cd00ba2aaa00fcb0d16322c140288071162e042455f8581155615b400f410980e22c5c5828b19073e1f9402e821915550176ad98072809f017402741038472448a080c6e3009d02ce059804e81f308e470240f784723f52078c23902d9038611c953a81bb08e435440cf84724922066c2392715032e11c88f8818f08e498140c1847239ba05fc261009d02f612c804e8177099402740b984be013a058c24b009d02be11c829a814f0a4402740a18516013a049c239017d01e6144804e80e32c6458287df2b5a2aac2dd839f1ff254049128b15157e29f42be87ad06ee162c7f2959f15f622cc3789449248e44a2028c03500362c340288b1715a22c64582856d00e2007e00f80739ff22c5200fc57d003e56cc1b68abf1e7229f2038cb0515de16e45558303025215f4570807900e22bec46c895f018e12ba028c0351632077402887df1f922c541cf9501244a2afc53e93f50e9e3ad457040718ada3e4c038923514fa564455f407180e215b47c988e702aa048c2908337157e1d3c7784069a19616fc2ba802b0a5e1dec4ee901500d2028440880470fda12248ce80f70a5501a601582d90f0a4bd201ac035161a014458c8a2b00d22bbc502827e80d32b8403494bd04fd01a61cf8069162e1f7c4d989af0afa174c2ca859b0b7e2c147b08a63032e1aac57d845b00e62afc3d6814d0aca062c20e80c10dfa3f2a039c45b0ada143c2de87df0b9e3cb478d81f512ba1d8c3aa841f084219ac789930d26d205a40b586b71082049c1244069a0de298c9848aab2b6647ea028c01b15a100d65158b0d00a2065c01a4051961a006c58a867515a22c6453186ab15f60d643cd882480372c3406e8051162e28ac02e804f0056006c0498aee80a32c640348aab0056158455f805114c64b8401a83b7054e44d409a80ca80a30174015819907823d04028923326063e6c73689fc80d3170c4d880f1162a1e6c99a8a6303324844570405b9c463874025cb0515de51cc57040418552287201fc041009600fc1f6805d009e34040348de88083016c3a3860b009600fc1f683f100ba013c68080050082184c11980ce80b7012c01f83ed07e201740278d01000a0adc9c3801700822024039404b807e001402e81cd039650fc05c403f9d7a0f8c06683f100ba013c002802b1faa00fc0258809296a003c59e80ae8097012c01f811b00ba001496583ed07e2013c0208d00807f012c28b805d007e3f5405d816d000a4b2c1f683e307e2013c680805b022e37a400281350016202429185290eea1e144f8859f08c6038432b8be480b7017400292cb07da0fc402780d91a01012e02e803f017602c400292cb07da0fc40278d010262036400280bb007e02c41f6813100ba4b2c02780a71a0100fe002805d25960fb41f8804f1a023814025803f008239b406c404b80ba0a7c02e800525963af406683f1009e012c02d804b00ba381405e8ed107c60fc402781e117c903361f8810100ba001400580bb07c603349a992cb009e03e468040cd8162033205dc05d000e0a6405d40f987da03e406c410187e201741f1818f07da0fc400283e301f2017402780b91a0204044048de882030fc41f6800507c603e402e804f184a02e61f6805d009e34040028e732576002472a8e2f193a326c05c8175047e04a460040fb8e363cec1ec8a7911723db4539923914ea075c2da90b681f348cc8c482b0801b00340bb40f7801a0bfa07ac00d257d00ce006803281e700347c740f1801a4b12030c00d00c1)))) (q (q (ReplayFast.packedGroup 6 0x30a00fc02b01fe0692001c0150006004a006c013002a007c001c0d71d3a17142bc85110bb20014005852f0ef6024c09681010fda03a400680250cae1944001401f803e287c015804b01ae083c5678ac90ae2387447f8f930b1240d45638a712b222aca00fc013002a15e42ec800501ae20e4297877b0b8e04b4018801f0f5a0d9c06140318126029a00ac02b0062010c00a8045066e0d9c0288b0b16060e9455d4051805615b40288b1300ba2af2028cda51e7501160218005026a00c4022804a802b010c0188005026a012c00a8045869a32ca00ac005002a0dc2021c04b00562b345678e2311fe3e4c0378ab3002a00ac0258acf1c4623fc7c9806f15665644563403180961c64002802b025250bc58183a515760054002804b025200ac5818719285e0e9455d959115b9004e025800500560684009813501423232009c0710026011429780d6802700ac0d0804b002614bc0628072802700ac0d08cd503d615e428c804b000a047469789dd006202fc02191a31a76004c23d8eab18510116002804500a2033c02140718056068406b8579009600143bd85c713ba49bc25c8012805300a43e9405184264dfa013c0052646035a00ac01500a20fb404980d7017e02f401380b30a5e012c0398c8d0e9e045438c402780a20fb404980bd0116029c06b80150f5a012c00285d9029a44ac061827900be0c5c694401580a20fb419b808b0f5a012c002802b01fe04340d085d9029a44ac04980d7017e029c05e87f5002a009c1cd80ed015a028c04280c301f601c468c80f48187001409a85110af227743bd87d1008e081a051c04b000a028c9ea40ad829a001418b821703261dbc07940518116012c002802b00a2032407f810d07e20684895809301ae029c3fa8839004e04d4690839b01da1d1408f87470ae202b408c89330186500a064c0c900a2012c00280d9026a20e406b40c980a21eb4025800502120324690410980a203be02582e513bd022e0258111007e024c06b80bf017a02cc4ef803f012602fc06b8111011605340778317013203cc0c640ef807e044406b8093017e02f403080b38f5a0014005804b026a184c288857913ba1dec2e380470fa249bc059880f25b603bc91e80e8811700fc04980bd01ae04440258005011604d42bc877b0b8e042208ec5290a4a0426937801281170fb4088804b000a042402f8cd50116346418c8d3703e23382028c0510179044601583f1034903d602580f513e6044416181f1197504464f982c3193207f45f54109809600ac0d1807281e7166c38740c58062010a047c55b0aaa0014005808f01e603a423540b3818a2e8a013c02b159e005456b8571004e0a8c78f89631eda4b0456480b3159613346328ac728e62b32013cacf00f2009a051c0a3026903b6025802b16261f941cf93cd0352044409081088143028438c40c5975a0b145d340b7800a3aaa050c0550252297a01fc03f01ad01ae05c80b1018a18c4050800500d6193c1068ec90d1a54946c6873f025e00442148e99089d01ae025804f01ae028406287f5017e047407680b700d60d4c56940ed9ab6379c6cf8c410c4e021c34b81271bbe1f6c1c0844308de030c076411d817e07ac05080c5009e04746ad8de71b3e310431380ed08de1f6c98c411d8256012a062c0d7014202fc02580051bd24e1c3a58d83101d02de025806b14e102860258d21009e012c002802b0c6202dc3a38e6d0f26047405080c500f206944ef40c5800a3b24062868f0c9a192c5df8e9a8143013c05080a7018a19da097c577026904b60a38be082570d341aa8ad28247048c50a4127805e189423d8e7a8227011494d81d9026d003e0078a3081eb359c6a181f717f102b607a8192801f003c175804a801f049c0078a1f001e02b43f2839f0226289c29781210221044e089900b0095049e007804b143e4f34516412380aa287a007c00f022700ac5144111a542012a084cb0f160614bc58840ed8476044a001c7ab000502261128d1480cf019c044406f8ada01ba075c145048d034e18e8280818b2d9c15d835101a501a601581a480cb0a4c01f40438e9e012c015804300aa0454530877b0ae2299c80d93ea8087013c52b80a115a200ac567804302121d3c05f80050016012c69b8d3b1e0e1c8c38e8acd1a6634f43b8877b0efe01e4979806501d6031462e406580562b3c56b806515a9010e02786850d0201e4034802b0ce632d408480b90f9602fc02580430222036459085270a52462a021c20d00861f2c3e380050016013c3a380ed023e1d1c00280ad05664db4405880302460f3a092c22d1a29048e2eb86a322e10456025802b00aa29847838a5e80871f2c084804b000a1654288859d0b461694021813517522e9415f8b9e8223012c002813501b10426015804f034103d60a6815e81c337a402540b78e8a012a04ecd4919420b3c6da409986361d1c08f87bb0319025640480ac80d300ac51c805500d22982045ca4f00aa29c2042c31f06e101c604a8d5500e23742041c04b00e73c3c66a4071859e32aa034ca3309b22cea030c05f0095016e6ca82c51b690156984804a80a71fd4056404b800a00ac0258aa880a3001495d80e10fa5012e0258005016e2a7a025c3d3015a014c0028aad009605cc02a8ab100a214bc090839f0fca20e419b929e80ab012c0b98053000a) (q (ReplayFast.packedGroup 5 0x18200ec025009e005c052804b003a01a4092401d804a013c00b802b034a003405280ee801b0094027801d002e0014014821b001a0dea014c025009e005c052804b00d20342012c0a5000e026c06f801d002e00a404a8025047601a466a402981360294003801701be00a410d804b000a02ac4048d21198e37a200ec017003a087c014c03f015d007600b804f043e007439b82a2803b087c00b802900ae007401e844300f50076003809b017e00b439f871b00523ae4625801d1b6236cc6d68dab0c4a538c48e88c318d9007605f809b189602fc018801d010e1a5c01740319c1609c46c2402f8c4a00bc73c86c8805b087c0278017054500a6003802923ea00c40168db304fa35c2018c00718c631ec1388c60805b0294027821f002e0a8c39f871b005a09dc707402d8d2e11e413b8d6b0c4e50146484029817e001c6d88e1304ee31e200bc029014a005c11d810d19a9005e0148017017e03f463c82771c2635041378d888053005c052809b000e36c405f810d004100960038d490096001402d8db5013a046c1658d9f1b86206406981d8802f029404d80070d5e037c07e810f014e005c0128d4918c636b43138c9508f2324442e884529c636cc6a08d7103e207b46d78d9f0c66110c324954c804b043c086802508f234ca012c087014a001c04d86af01fa019c012885d108a00a402990888053317c13b826f1ad635046a14025814a001c04d86af01be043407280a9005a335200bc0a5000e026c357810f01fa037c08680e51896005c0178025293a02a40438c62804b001c04d86af01be019c67a885d108a014c0194017800e36ac63a827704de382c6a08d84801b02440064009842a00ea003c0b10196030496380c7012600240248e9501ee037404b8007052a00fa003c3f107da001c07884650932152c6b4801719f6008e03280d6802f180c2fd8005081610ec954808f0fb1002600480491d2a182c00b814e80130fb4002800901c1007e110807c8033001489e8002802b012c61e8c2f05863062006c0050051002e01c804f000a01dc03f802300b24e043d48003800a002c00985d9002a15e404980d7017e20e4297877b0b8e203c09687eb00061eb41b381d901c6030a001c013000a00542bc80d70a5e1dec06d80031c6a0e5c2e38093017e203c3f587ed0fba20e419b87f5001a012c046879901da15c479280751589000e00a80d70a5e000c0028613004a385c2bc877b01b6004c00f923313ba011c2e3812d012602fc288800b0796020400c94c90166424c0264025800a00542bc80d70a5e1dec06d8013003e48cc2e3812d104e20e428885d901aa0f2c04083671e42) (ReplayFast.packedGroup 4 0x1c002802b034a002c00880bb109233ba008c00719ea012c002802b00e6277c02f874701321eec0368019005a0dd2005c0050c26040c05c4009801602e4004400b8022024a004c0a500160024620804b000a30bc16482bd1832331c61e40118012002c00380050096013c0088c41014a30bc16582c9057a314c60c8fbf023639b2008c0a50022001c0dc804e80230024008804b1a4202dc6f44011901202aa004c3ed001100360028370801300240838015000a00343a387bb00322062006c00900d200440068060802b0054034804b001a00240088072802b0024008800d020a020a008c00527dd0026006800b0096001410d83ed002200247f085fd00361eec00c837a8023002c00680151832012c61782cf18a60fb410d87470f7631240038c37000a0dc418c9100801b0014006821b07da0dea006c3ed004e492c01c8005001a00447548827026a000c08b85790f521f442b28437003d004600580270096001410d83710f5a005c98d8c2f297200dc0088112802f0014663400d8bae000a005c005002e0094027801d0436003403488191766002a006c029000e0094052801d0436003402780170096001401581a319ea017c3a387bb003234a41b9802d863207a2014c01d0436005c0028cff003a00340158025009e005c0d28099014a))) (q (ReplayFast.packedGroup 3 0x46007804f0026003c027800b009600140158011002a295c1a781a11a2a005e03c837a802b003c02780110056018c005400f801e024a008ca6500aa2b4a007c02300170444003800b0096001406b800f009e33bc0108809019a022469f82cd1919003e06b800b185200245fb804b0126004462e80e7001e02f40918fd30082027a008c7f5017a02fc69d800917ee001c67a800b185233540088d3d002a11bc844891d110a54c40f58c39287500560048bf7001630a4015876d0eee34ca008c27119c23ae469b81fd0e3a1b1a005c0050016013c07c8ea900220fc40054011809e001c025800519de21241f689de8017) (q (ReplayFast.packedGroup 2 0x2f400681210022003c027804b000a001c001912b001202d43a2400980220014007804f000e000c895800900150036008800f009e002c0028007000644ac06b803501d604d4659800980f20032003c00f009e002c002804b0256005c007800b01ca00240038c0b1b3e02e405e8c4100d6356c043810b1bc5) (ReplayFast.packedGroup 0 0x1001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35081 : (runProg 6 (evenMask 217) (s35081,get4 s35081 0) p35081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h29 h30 h36 h64 h76 h78 h87 h88 h93 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3184 u30 30) u64 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1014 u24 24),Z4568,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1731,Z6812,Z1731,Z1731⟩,⟨(R u113 Z2510 113),(R (R Z7814 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3488,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R (R u23 Z1170 23) u24 24),(R (R Z5086 u14 14) u78 78),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z1967,(R Z7177 u16 16),Z1967,Z1967⟩,Z2672⟩,⟨⟨Z388,Z3761,Z388,Z388⟩,⟨Z1357,(R (R Z5177 u14 14) u78 78),Z1357,Z1357⟩,⟨Z2094,(R Z7350 u16 16),Z2094,Z2094⟩,Z2815⟩,⟨⟨Z753,(R (R Z4138 u14 14) u78 78),Z753,Z753⟩,⟨(R (R u29 Z1488 29) u30 30),(R Z5789 u36 36),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u45 Z2299 45),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2987⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3235 u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1035,(R (R (R Z4759 u14 14) u36 36) u78 78),Z1035,Z1035⟩,⟨(R u43 Z1802 43),(R Z6925 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u49 Z2526 49)⟩,⟨⟨Z263,Z3575,Z263,Z263⟩,⟨(R u88 (R Z1251 u87 87) 88),(R (R (R Z5118 u14 14) u36 36) u78 78),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z1997,(R (R Z7226 u64 64) u128 128),Z1997,Z1997⟩,(R u113 Z2714 113)⟩,⟨⟨Z459,Z3817,Z459,Z459⟩,⟨Z1392,Z5195,Z1392,Z1392⟩,⟨Z2178,(R (R Z7368 u16 16) u30 30),Z2178,Z2178⟩,Z2846⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z4166 u14 14) u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u23 Z1577 23),Z6174,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2320 109),(R Z7597 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u43 Z3016 43)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3325,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z4872 u36 36),Z1114,Z1114⟩,⟨Z1878,(R (R Z7000 u64 64) u128 128),Z1878,Z1878⟩,(R u113 Z2558 113)⟩,⟨⟨Z300,Z3633,Z300,Z300⟩,⟨Z1311,(R (R Z5135 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2047,(R Z7294 u16 16),Z2047,Z2047⟩,Z2750⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z3861,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u12 Z1419 12),Z5342,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u43 Z2222 43),Z7400,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2887 u128 128)⟩,⟨⟨Z920,(R (R Z4182 u14 14) u78 78),Z920,Z920⟩,⟨Z1604,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1604,Z1604⟩,⟨(R u109 Z2357 109),(R Z7697 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3075 u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3395,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1136 88),(R (R Z5068 u14 14) u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1918 109),(R (R Z7094 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2646⟩,⟨⟨(R Z351 u87 87),Z3691,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1341,(R (R (R Z5161 u14 14) u36 36) u78 78),Z1341,Z1341⟩,⟨Z2078,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2078,Z2078⟩,Z2778⟩,⟨⟨Z618,Z3884,Z618,Z618⟩,⟨Z1443,Z5494,Z1443,Z1443⟩,⟨(R u107 Z2239 107),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2962⟩,⟨⟨(R Z983 u87 87),(R Z4334 u36 36),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1652,Z6737,Z1652,Z1652⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7758 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3202,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1020 88),(R Z4600 u36 36),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1756,Z6840,Z1756,Z1756⟩,⟨(R u113 Z2514 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3496,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1239 88),(R (R Z5092 u14 14) u78 78),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1981,(R Z7184 u16 16),Z1981,Z1981⟩,Z2676⟩,⟨⟨(R u88 Z393 88),Z3765,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1362,(R (R Z5181 u14 14) u78 78),Z1362,Z1362⟩,⟨Z2099,(R Z7355 u16 16),Z2099,Z2099⟩,Z2821⟩,⟨⟨Z767,(R (R Z4144 u14 14) u78 78),Z767,Z767⟩,⟨Z1558,(R Z5798 u36 36),Z1558,Z1558⟩,⟨(R u45 Z2306 45),(R (R Z7563 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2991⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3252,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1050 29),(R (R Z4763 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u107 Z1819 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2530 49)⟩,⟨⟨Z270,Z3591,Z270,Z270⟩,⟨(R u29 Z1255 29),(R (R Z5122 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2018,Z7246,Z2018,Z2018⟩,(R u113 Z2725 113)⟩,⟨⟨(R u12 Z475 12),Z3827,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1403,Z5242,Z1403,Z1403⟩,⟨Z2201,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2201,Z2201⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4170 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1581 23),(R Z6254 u16 16),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2325 109),(R (R Z7611 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u107 Z3031 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3339,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1122 88),Z4884,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1882,(R (R Z7015 u64 64) u128 128),Z1882,Z1882⟩,(R u113 Z2602 113)⟩,⟨⟨(R u23 Z316 23),Z3641,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨Z1321,(R (R Z5149 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2052,(R Z7299 u16 16),Z2052,Z2052⟩,Z2757⟩,⟨⟨(R u107 Z554 107),Z3868,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u12 Z1423 12),Z5353,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u107 Z2226 107),(R (R Z7422 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2934 113)⟩,⟨⟨Z927,(R (R Z4188 u14 14) u78 78),Z927,Z927⟩,⟨(R (R Z1619 u87 87) u93 93),Z6616,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u109 Z2363 109),Z7707,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3087⟩⟩,⟨⟨⟨Z141,Z3432,Z141,Z141⟩,⟨Z1140,(R (R Z5072 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u109 Z1931 109),Z7129,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2652 u36 36)⟩,⟨⟨Z357,Z3713,Z357,Z357⟩,⟨Z1345,(R (R Z5165 u14 14) u78 78),Z1345,Z1345⟩,⟨Z2082,(R Z7324 u16 16),Z2082,Z2082⟩,Z2783⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z3979 u14 14) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1450,Z5615,Z1450,Z1450⟩,⟨(R u43 Z2243 43),(R (R Z7485 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2970⟩,⟨⟨(R Z988 u87 87),Z4358,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1657,Z6746,Z1657,Z1657⟩,⟨Z2479,(R (R Z7768 u64 64) u128 128),Z2479,Z2479⟩,(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3206 u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1027 88),Z4724,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1772,(R Z6901 u16 16),Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R (R Z7842 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3528,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1243 88),(R (R Z5096 u14 14) u78 78),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1989,Z7192,Z1989,Z1989⟩,Z2680⟩,⟨⟨(R u88 Z399 88),Z3795,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1383,(R (R Z5185 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7359 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2835 u87 87)⟩,⟨⟨Z775,(R (R Z4152 u14 14) u78 78),Z775,Z775⟩,⟨(R (R Z1568 u78 78) u93 93),Z5828,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2312 45),Z7584,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2995⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3261 u128 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z4767 u14 14) u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1866,(R (R Z6958 u64 64) u128 128),Z1866,Z1866⟩,(R u113 Z2550 113)⟩,⟨⟨Z286,Z3614,Z286,Z286⟩,⟨(R Z1301 u93 93),(R (R Z5126 u14 14) u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2025,Z7255,Z2025,Z2025⟩,Z2736⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3832,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1410,Z5253,Z1410,Z1410⟩,⟨Z2205,(R Z7384 u16 16),Z2205,Z2205⟩,Z2869⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4174 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1585 29),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨Z2329,(R (R Z7629 u64 64) u128 128),Z2329,Z2329⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3357,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1127,(R (R Z5058 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1886,(R (R Z7033 u64 64) u128 128),Z1886,Z1886⟩,(R u113 Z2613 113)⟩,⟨⟨Z331,Z3674,Z331,Z331⟩,⟨(R Z1330 u30 30),(R (R Z5153 u14 14) u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2059,(R Z7303 u16 16),Z2059,Z2059⟩,Z2768⟩,⟨⟨(R Z559 u76 76),Z3876,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1427 12),Z5379,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u107 Z2230 107),Z7440,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2947⟩,⟨⟨Z933,Z4262,Z933,Z933⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z6697 u64 64) u128 128),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7732 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3437,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u23 Z1161 23),(R (R Z5078 u14 14) u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1949,Z7149,Z1949,Z1949⟩,Z2662⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3733,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1349,(R (R Z5169 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2086,(R Z7329 u16 16),Z2086,Z2086⟩,Z2787⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4122 u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1460 u76 76),Z5671,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z7500 u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z2975⟩,⟨⟨Z993,Z4448,Z993,Z993⟩,⟨(R u88 Z1665 88),(R Z6769 u16 16),(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R Z2485 u128 128),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3210 u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1031,(R (R Z4753 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1781,(R (R Z6916 u64 64) u128 128),Z1781,Z1781⟩,Z2522⟩,⟨⟨(R u65 Z239 65),Z3553,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1247 88),(R (R Z5100 u14 14) u78 78),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z1993,Z7210,Z1993,Z1993⟩,Z2705⟩,⟨⟨(R u65 Z437 65),Z3810,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1388,(R (R Z5189 u14 14) u78 78),Z1388,Z1388⟩,⟨Z2155,(R (R Z7363 u16 16) u30 30),Z2155,Z2155⟩,(R Z2839 u87 87)⟩,⟨⟨Z813,(R (R Z4158 u14 14) u78 78),Z813,Z813⟩,⟨(R u29 Z1573 29),Z6070,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2316 109),Z7589,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3318,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R Z4859 u36 36),Z1095,Z1095⟩,⟨Z1874,(R Z6983 u30 30),Z1874,Z1874⟩,(R u113 Z2554 113)⟩,⟨⟨Z296,Z3618,Z296,Z296⟩,⟨(R Z1306 u93 93),(R (R Z5131 u14 14) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2041,(R (R Z7271 u64 64) u128 128),Z2041,Z2041⟩,Z2743⟩,⟨⟨(R Z510 u78 78),Z3854,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1414,Z5276,Z1414,Z1414⟩,⟨(R u43 Z2214 43),(R Z7393 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u88 Z2876 88)⟩,⟨⟨Z905,(R (R Z4178 u14 14) u78 78),Z905,Z905⟩,⟨(R u23 Z1589 23),Z6320,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2334 45),Z7689,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3375,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1132 88),(R (R (R Z5064 u14 14) u36 36) u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1890,(R Z7058 u16 16),Z1890,Z1890⟩,Z2626⟩,⟨⟨Z344,Z3683,Z344,Z344⟩,⟨Z1337,(R (R (R Z5157 u14 14) u36 36) u78 78),Z1337,Z1337⟩,⟨Z2069,(R (R Z7311 u16 16) u30 30),Z2069,Z2069⟩,Z2774⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3880,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u12 Z1432 12),Z5451,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u107 Z2235 107),Z7451,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2957⟩,⟨⟨(R u23 Z953 23),Z4276,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6731,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7739 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3103 u128 128)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3463,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u23 Z1165 23),(R (R Z5082 u14 14) u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1959,(R (R Z7169 u64 64) u128 128),Z1959,Z1959⟩,Z2668⟩,⟨⟨(R u88 Z382 88),Z3756,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1353,(R (R Z5173 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2090,(R (R Z7344 u16 16) u30 30),Z2090,Z2090⟩,(R u23 Z2797 23)⟩,⟨⟨(R Z748 u16 16),(R (R Z4128 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1464 u76 76),Z5776,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u107 Z2271 107),Z7517,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2983⟩,⟨⟨Z1003,Z4460,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6792 u64 64) u128 128),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2506 113),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3191,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1016 88),Z4572,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1749,(R (R Z6817 u64 64) u128 128),Z1749,Z1749⟩,⟨(R u113 Z2511 113),(R (R Z7816 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3489,Z194,Z194⟩,⟨(R (R u23 Z1171 23) u24 24),(R (R Z5087 u14 14) u78 78),(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨Z1970,(R Z7178 u16 16),Z1970,Z1970⟩,Z2673⟩,⟨⟨(R u88 Z389 88),Z3762,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1358,(R (R Z5178 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2095,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2095,Z2095⟩,Z2816⟩,⟨⟨Z756,(R (R Z4139 u14 14) u78 78),Z756,Z756⟩,⟨(R (R u29 Z1489 29) u30 30),(R Z5791 u36 36),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u45 Z2300 45),(R (R Z7545 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2988⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3236 u64 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1039,(R (R Z4760 u14 14) u78 78),Z1039,Z1039⟩,⟨(R Z1807 u36 36),(R Z6926 u16 16),(R Z1807 u36 36),(R Z1807 u36 36)⟩,(R u49 Z2527 49)⟩,⟨⟨Z266,Z3578,Z266,Z266⟩,⟨(R u88 (R Z1252 u87 87) 88),(R (R Z5119 u14 14) u78 78),(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,⟨Z2006,Z7238,Z2006,Z2006⟩,(R u113 Z2718 113)⟩,⟨⟨(R u12 Z463 12),Z3818,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1394,Z5206,Z1394,Z1394⟩,⟨Z2197,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2197,Z2197⟩,Z2852⟩,⟨⟨(R Z827 u78 78),(R (R Z4167 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1578,(R Z6236 u16 16),Z1578,Z1578⟩,⟨(R u109 Z2322 109),(R Z7600 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3326,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1117 u24 24) u30 30),Z4876,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z1879,(R Z7001 u30 30),Z1879,Z1879⟩,(R u49 Z2576 49)⟩,⟨⟨(R u23 Z308 23),Z3635,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1315,(R (R Z5136 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2048,(R Z7296 u16 16),Z2048,Z2048⟩,Z2754⟩,⟨⟨(R u43 Z531 43),Z3863,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1420,Z5344,Z1420,Z1420⟩,⟨(R u43 Z2223 43),(R (R Z7410 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u49 Z2902 49)⟩,⟨⟨Z923,(R (R Z4183 u14 14) u78 78),Z923,Z923⟩,⟨Z1605,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1605,Z1605⟩,⟨(R u109 Z2358 109),(R Z7699 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3077 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3399,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1137 88),(R (R Z5069 u14 14) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1924 109),(R (R Z7106 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2649 u36 36)⟩,⟨⟨(R Z352 u87 87),Z3707,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1342,(R (R (R Z5162 u14 14) u36 36) u78 78),Z1342,Z1342⟩,⟨Z2079,(R Z7321 u16 16),Z2079,Z2079⟩,Z2780⟩,⟨⟨(R u45 Z631 45),Z3885,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1444,Z5588,Z1444,Z1444⟩,⟨(R u107 Z2240 107),(R (R Z7467 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2963⟩,⟨⟨(R Z984 u87 87),Z4350,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u88 Z1653 88),Z6738,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7762 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3203,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1021 88),(R Z4604 u36 36),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1768,(R (R Z6847 u64 64) u128 128),Z1768,Z1768⟩,⟨(R u113 Z2515 113),(R (R Z7831 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3498,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1240 88),(R (R (R Z5093 u14 14) u36 36) u78 78),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1982,(R Z7186 u16 16),Z1982,Z1982⟩,Z2677⟩,⟨⟨(R u88 Z395 88),Z3773,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1371,(R (R Z5182 u14 14) u78 78),Z1371,Z1371⟩,⟨Z2100,(R Z7356 u16 16),Z2100,Z2100⟩,Z2827⟩,⟨⟨Z772,(R (R Z4149 u14 14) u78 78),Z772,Z772⟩,⟨Z1560,(R Z5807 u36 36),Z1560,Z1560⟩,⟨(R u45 Z2309 45),Z7578,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z2992⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3255,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1051 29),(R (R Z4764 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u107 Z1827 107),Z6935,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2531 49)⟩,⟨⟨(R Z272 u14 14),Z3595,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u29 Z1266 29),(R (R Z5123 u14 14) u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2020,(R (R Z7247 u64 64) u128 128),Z2020,Z2020⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z484 u14 14),Z3829,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1407,Z5243,Z1407,Z1407⟩,⟨Z2202,(R Z7377 u16 16),Z2202,Z2202⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4171 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1582,(R Z6270 u16 16),Z1582,Z1582⟩,⟨(R u109 Z2326 109),(R (R Z7617 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u107 Z3033 107)⟩⟩,⟨⟨⟨Z87,Z3351,Z87,Z87⟩,⟨(R u88 Z1123 88),Z4885,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1883,(R (R Z7021 u64 64) u128 128),Z1883,Z1883⟩,(R u113 Z2603 113)⟩,⟨⟨(R u23 Z320 23),Z3649,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1322,(R (R Z5150 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2053,(R Z7300 u16 16),Z2053,Z2053⟩,Z2759⟩,⟨⟨(R u107 Z556 107),Z3873,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1424,Z5360,Z1424,Z1424⟩,⟨(R u107 Z2227 107),Z7434,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u113 Z2937 113)⟩,⟨⟨Z930,Z4196,Z930,Z930⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z6626 u64 64) u128 128),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7711 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3093⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3433,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1146,(R (R Z5073 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u109 Z1936 109),(R (R Z7136 u64 64) u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R Z2653 u36 36)⟩,⟨⟨Z360,Z3715,Z360,Z360⟩,⟨Z1346,(R (R Z5166 u14 14) u78 78),Z1346,Z1346⟩,⟨Z2083,(R Z7325 u16 16),Z2083,Z2083⟩,Z2784⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z3980 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1452,(R Z5617 u36 36),Z1452,Z1452⟩,⟨(R u43 Z2245 43),(R (R Z7487 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2971⟩,⟨⟨Z989,Z4422,Z989,Z989⟩,⟨(R u88 Z1659 88),Z6750,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R Z2482 u128 128),(R Z7771 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3207 u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1028 88),Z4732,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1774,Z6906,Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3534,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u88 Z1244 88),(R (R Z5097 u14 14) u78 78),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1990,(R Z7193 u30 30),Z1990,Z1990⟩,Z2681⟩,⟨⟨Z406,Z3799,Z406,Z406⟩,⟨Z1384,(R (R Z5186 u14 14) u78 78),Z1384,Z1384⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7360 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2836 u87 87)⟩,⟨⟨Z776,(R (R (R Z4154 u14 14) u36 36) u78 78),Z776,Z776⟩,⟨(R (R Z1569 u78 78) u93 93),Z5843,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 Z2313 109),Z7586,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2996⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3262 u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1091 u87 87),(R Z4775 u36 36),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1869,Z6960,Z1869,Z1869⟩,(R u113 Z2551 113)⟩,⟨⟨Z289,Z3615,Z289,Z289⟩,⟨(R Z1302 u93 93),(R (R Z5128 u14 14) u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2028,(R (R Z7256 u64 64) u128 128),Z2028,Z2028⟩,Z2737⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3842,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1411,Z5255,Z1411,Z1411⟩,⟨Z2206,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2206,Z2206⟩,(R u88 Z2870 88)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4175 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u23 Z1586 23) 29),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u45 Z2330 45),(R (R Z7631 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3359,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,(R (R Z5060 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1887,(R (R Z7036 u64 64) u128 128),Z1887,Z1887⟩,(R u113 Z2614 113)⟩,⟨⟨Z333,Z3677,Z333,Z333⟩,⟨Z1334,(R (R Z5154 u14 14) u78 78),Z1334,Z1334⟩,⟨Z2063,(R Z7305 u16 16),Z2063,Z2063⟩,Z2769⟩,⟨⟨(R u12 Z579 12),Z3877,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1428,(R Z5382 u36 36),Z1428,Z1428⟩,⟨(R u107 Z2232 107),Z7442,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2949⟩,⟨⟨Z934,Z4264,Z934,Z934⟩,⟨Z1625,(R (R Z6698 u64 64) u128 128),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7733 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3100 u128 128)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3439,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u23 Z1162 23),(R (R (R Z5079 u14 14) u36 36) u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1950,(R (R Z7151 u64 64) u128 128),Z1950,Z1950⟩,Z2663⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3735,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1350,(R (R Z5170 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2087,(R Z7330 u16 16),Z2087,Z2087⟩,Z2790⟩,⟨⟨Z724,(R (R Z4124 u14 14) u78 78),Z724,Z724⟩,⟨Z1461,(R Z5672 u36 36),Z1461,Z1461⟩,⟨(R u43 (R u12 Z2252 12) 43),Z7512,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z2976⟩,⟨⟨Z997,Z4450,Z997,Z997⟩,⟨(R u88 Z1668 88),(R Z6774 u16 16),(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R Z2486 u128 128),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3211,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1032 88),(R (R Z4755 u14 14) u78 78),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1782,(R Z6919 u16 16),Z1782,Z1782⟩,(R u49 Z2523 49)⟩,⟨⟨Z247,Z3569,Z247,Z247⟩,⟨(R u88 (R Z1248 u87 87) 88),(R (R Z5101 u14 14) u78 78),(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨Z1994,Z7216,Z1994,Z1994⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z440 65),Z3811,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,(R (R Z5190 u14 14) u78 78),Z1389,Z1389⟩,⟨Z2175,(R (R Z7364 u16 16) u30 30),Z2175,Z2175⟩,Z2840⟩,⟨⟨Z823,(R (R Z4160 u14 14) u78 78),Z823,Z823⟩,⟨(R u29 (R u23 Z1574 23) 29),Z6072,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u109 Z2317 109),Z7593,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u43 Z3005 43)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3319,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,(R Z4868 u36 36),Z1101,Z1101⟩,⟨Z1875,Z6988,Z1875,Z1875⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z297 u78 78),Z3619,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1307,(R (R Z5132 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2043,(R (R Z7286 u64 64) u128 128),Z2043,Z2043⟩,Z2745⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3858,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u12 Z1416 12),(R Z5281 u36 36),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u43 Z2216 43),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u88 Z2879 88)⟩,⟨⟨Z906,(R (R Z4179 u14 14) u78 78),Z906,Z906⟩,⟨(R u23 Z1590 23),(R (R Z6346 u64 64) u128 128),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 Z2335 45),Z7693,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3067⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3378,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1133 88),(R (R Z5065 u14 14) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u45 Z1892 45),(R Z7065 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2628⟩,⟨⟨(R Z347 u87 87),Z3684,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1338,(R (R (R Z5158 u14 14) u36 36) u78 78),Z1338,Z1338⟩,⟨(R Z2072 u36 36),(R Z7315 u16 16),(R Z2072 u36 36),(R Z2072 u36 36)⟩,Z2775⟩,⟨⟨(R u12 Z589 12),Z3881,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u12 Z1433 12),(R Z5473 u36 36),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u107 Z2236 107),(R (R Z7452 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2958⟩,⟨⟨Z960,(R Z4280 u36 36),Z960,Z960⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z6733,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2435,(R (R (R Z7740 u30 30) u64 64) u128 128),Z2435,Z2435⟩,(R Z3104 u128 128)⟩⟩,⟨⟨⟨Z190,Z3464,Z190,Z190⟩,⟨(R u23 Z1166 23),(R (R Z5083 u14 14) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1962,(R (R Z7171 u64 64) u128 128),Z1962,Z1962⟩,Z2669⟩,⟨⟨Z384,Z3758,Z384,Z384⟩,⟨Z1354,(R (R Z5174 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2091,(R Z7345 u16 16),Z2091,Z2091⟩,(R u23 Z2802 23)⟩,⟨⟨(R Z749 u16 16),(R (R Z4130 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1465 u76 76),Z5777,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u107 Z2273 107),(R (R Z7530 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2984⟩,⟨⟨Z1004,Z4464,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6795,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3193,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1017,Z4584,Z1017,Z1017⟩,⟨(R Z1754 u36 36),Z6834,(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨(R u113 Z2512 113),(R (R Z7817 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3491,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u23 Z1172 23) u24 24),(R (R Z5089 u14 14) u78 78),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z1979,(R (R Z7179 u16 16) u30 30),Z1979,Z1979⟩,Z2674⟩,⟨⟨Z390,Z3763,Z390,Z390⟩,⟨Z1359,(R (R Z5179 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2097,(R (R Z7353 u16 16) u30 30),Z2097,Z2097⟩,Z2818⟩,⟨⟨Z758,(R (R Z4140 u14 14) u78 78),Z758,Z758⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z5792 u36 36),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u45 Z2301 45),(R (R Z7551 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z2989⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3237,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1042,(R (R Z4761 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u107 Z1815 107),(R Z6928 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2528 49)⟩,⟨⟨(R Z268 u14 14),Z3579,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u88 Z1253 88),(R (R Z5120 u14 14) u78 78),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2015,Z7240,Z2015,Z2015⟩,(R u113 Z2719 113)⟩,⟨⟨Z469,Z3823,Z469,Z469⟩,⟨Z1395,Z5207,Z1395,Z1395⟩,⟨Z2199,(R Z7373 u16 16),Z2199,Z2199⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z4168 u14 14) u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1579,(R Z6250 u16 16),Z1579,Z1579⟩,⟨(R u109 Z2323 109),(R Z7601 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u43 Z3019 43)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3328,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1119 u24 24) u30 30),Z4878,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z1880,(R Z7005 u30 30),Z1880,Z1880⟩,(R u49 Z2579 49)⟩,⟨⟨Z309,Z3637,Z309,Z309⟩,⟨Z1316,(R (R Z5137 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2049,(R Z7297 u16 16),Z2049,Z2049⟩,Z2755⟩,⟨⟨(R u43 Z532 43),Z3864,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u12 Z1421 12),Z5346,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u43 Z2224 43),Z7412,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u113 Z2924 113)⟩,⟨⟨Z924,(R (R Z4184 u14 14) u78 78),Z924,Z924⟩,⟨Z1608,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1608,Z1608⟩,⟨(R u109 Z2360 109),(R Z7702 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3078 u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3412,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1138,(R (R Z5070 u14 14) u78 78),Z1138,Z1138⟩,⟨(R u109 Z1925 109),Z7118,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2650⟩,⟨⟨Z353,Z3708,Z353,Z353⟩,⟨Z1343,(R (R (R Z5163 u14 14) u36 36) u78 78),Z1343,Z1343⟩,⟨Z2080,(R Z7322 u16 16),Z2080,Z2080⟩,Z2781⟩,⟨⟨(R u45 Z633 45),Z3886,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1446,Z5611,Z1446,Z1446⟩,⟨(R u107 Z2241 107),(R (R Z7478 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2964⟩,⟨⟨(R Z985 u87 87),Z4354,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1654,Z6741,Z1654,Z1654⟩,⟨Z2474,Z7764,Z2474,Z2474⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3204,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1022 88),Z4684,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1770,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3506,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1241 88),(R (R Z5094 u14 14) u78 78),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1985,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1985,Z1985⟩,Z2678⟩,⟨⟨(R u88 Z396 88),Z3793,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1381,(R (R Z5183 u14 14) u78 78),Z1381,Z1381⟩,⟨Z2101,(R Z7357 u16 16),Z2101,Z2101⟩,Z2830⟩,⟨⟨Z773,(R (R Z4150 u14 14) u78 78),Z773,Z773⟩,⟨Z1563,Z5818,Z1563,Z1563⟩,⟨(R u45 Z2310 45),(R Z7579 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z2993⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3258 u128 128),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 (R u23 Z1056 23) 29),(R (R Z4765 u14 14) u78 78),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z1833,(R Z6937 u30 30),Z1833,Z1833⟩,(R u49 Z2532 49)⟩,⟨⟨(R Z273 u14 14),Z3596,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1278,(R (R Z5124 u14 14) u78 78),Z1278,Z1278⟩,⟨Z2021,(R Z7248 u30 30),Z2021,Z2021⟩,Z2731⟩,⟨⟨Z495,Z3830,Z495,Z495⟩,⟨Z1408,Z5244,Z1408,Z1408⟩,⟨Z2203,(R Z7379 u16 16),Z2203,Z2203⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4172 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R Z6288 u16 16),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u109 Z2327 109),(R (R Z7622 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u107 Z3035 107)⟩⟩,⟨⟨⟨Z88,Z3352,Z88,Z88⟩,⟨(R u88 Z1124 88),Z4894,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1884,(R (R Z7026 u64 64) u128 128),Z1884,Z1884⟩,(R u113 Z2604 113)⟩,⟨⟨Z328,Z3671,Z328,Z328⟩,⟨Z1323,(R (R Z5151 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2057,(R Z7301 u16 16),Z2057,Z2057⟩,Z2762⟩,⟨⟨(R u107 Z557 107),Z3874,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u12 Z1425 12),Z5361,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u107 Z2228 107),(R Z7435 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2942⟩,⟨⟨Z931,Z4204,Z931,Z931⟩,⟨(R Z1621 u93 93),(R (R Z6628 u64 64) u128 128),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7728,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3094⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3434,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u23 Z1159 23),(R (R Z5075 u14 14) u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1939,(R Z7142 u30 30),Z1939,Z1939⟩,(R Z2654 u36 36)⟩,⟨⟨Z366,Z3716,Z366,Z366⟩,⟨Z1347,(R (R Z5167 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2084,(R Z7327 u16 16),Z2084,Z2084⟩,Z2785⟩,⟨⟨(R u109 Z657 109),Z4020,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1454,(R Z5619 u36 36),Z1454,Z1454⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z7488 u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z2972⟩,⟨⟨Z991,Z4424,Z991,Z991⟩,⟨(R u88 Z1662 88),Z6754,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨Z2483,(R Z7772 u30 30),Z2483,Z2483⟩,(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3208 u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1029,(R (R Z4751 u14 14) u78 78),Z1029,Z1029⟩,⟨Z1778,Z6907,Z1778,Z1778⟩,⟨(R u113 Z2520 113),(R (R Z7851 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3536,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1245 88),(R (R Z5098 u14 14) u78 78),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1991,Z7200,Z1991,Z1991⟩,(R u49 Z2682 49)⟩,⟨⟨(R u1 Z414 1),Z3800,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1385,(R (R Z5187 u14 14) u78 78),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2837 u87 87)⟩,⟨⟨Z811,(R (R (R Z4156 u14 14) u36 36) u78 78),Z811,Z811⟩,⟨(R (R Z1570 u78 78) u93 93),Z5854,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 Z2314 109),(R (R Z7587 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2997⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3263,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1093 u93 93),Z4786,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1870,(R Z6962 u30 30),Z1870,Z1870⟩,(R u113 Z2552 113)⟩,⟨⟨(R Z294 u78 78),Z3616,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1304,(R (R (R Z5129 u14 14) u36 36) u78 78),Z1304,Z1304⟩,⟨Z2029,(R Z7263 u30 30),Z2029,Z2029⟩,Z2738⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3847,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1412,Z5257,Z1412,Z1412⟩,⟨(R u43 Z2212 43),(R Z7388 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2872⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4176 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u23 Z1587 23) 29),Z6306,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u45 Z2331 45),(R (R Z7632 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3372,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1130,(R (R Z5061 u14 14) u78 78),Z1130,Z1130⟩,⟨Z1888,Z7042,Z1888,Z1888⟩,(R u113 Z2616 113)⟩,⟨⟨Z335,Z3679,Z335,Z335⟩,⟨Z1335,(R (R Z5155 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2064,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2064,Z2064⟩,Z2771⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3878,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u12 Z1429 12),Z5405,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u107 Z2233 107),(R (R Z7443 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2952⟩,⟨⟨Z936,Z4266,Z936,Z936⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z6715 u16 16),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7734 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨Z186,Z3460,Z186,Z186⟩,⟨(R u23 Z1163 23),(R (R Z5080 u14 14) u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1955,(R (R Z7157 u64 64) u128 128),Z1955,Z1955⟩,Z2664⟩,⟨⟨Z380,Z3739,Z380,Z380⟩,⟨Z1351,(R (R Z5171 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2088,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2088,Z2088⟩,Z2795⟩,⟨⟨(R Z746 u16 16),(R (R Z4125 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1462 u76 76),(R Z5756 u36 36),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u107 Z2269 107),(R Z7513 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2978⟩,⟨⟨Z998,Z4454,Z998,Z998⟩,⟨(R Z1674 u128 128),(R Z6775 u16 16),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2490 49),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3232 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1033 88),(R (R Z4756 u14 14) u78 78),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1784,(R Z6922 u16 16),Z1784,Z1784⟩,(R u49 Z2524 49)⟩,⟨⟨Z251,Z3572,Z251,Z251⟩,⟨(R u88 (R Z1249 u87 87) 88),(R (R Z5115 u14 14) u78 78),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨Z1995,Z7217,Z1995,Z1995⟩,(R u113 Z2712 113)⟩,⟨⟨(R u65 Z446 65),Z3813,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R (R Z5191 u14 14) u78 78),Z1390,Z1390⟩,⟨Z2176,(R (R Z7365 u16 16) u30 30),Z2176,Z2176⟩,Z2841⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z4164 u14 14) u78 78),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u29 Z1575 29),(R (R Z6098 u64 64) u128 128),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2318 109),Z7595,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3321,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,(R Z4869 u36 36),Z1102,Z1102⟩,⟨Z1876,(R (R Z6991 u64 64) u128 128),Z1876,Z1876⟩,(R u113 Z2556 113)⟩,⟨⟨(R Z298 u78 78),Z3620,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1309,(R (R Z5133 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2044,Z7288,Z2044,Z2044⟩,Z2748⟩,⟨⟨Z512,Z3859,Z512,Z512⟩,⟨Z1417,Z5306,Z1417,Z1417⟩,⟨(R u43 Z2218 43),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u88 Z2882 88)⟩,⟨⟨Z907,(R (R Z4180 u14 14) u78 78),Z907,Z907⟩,⟨Z1591,(R (R Z6566 u64 64) u128 128),Z1591,Z1591⟩,⟨(R u45 Z2337 45),Z7695,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3380,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1134 88),(R (R Z5066 u14 14) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u45 Z1898 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2633⟩,⟨⟨(R Z349 u87 87),Z3686,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1339,(R (R (R Z5159 u14 14) u36 36) u78 78),Z1339,Z1339⟩,⟨Z2076,(R Z7316 u16 16),Z2076,Z2076⟩,Z2776⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3882,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1440,(R Z5477 u36 36),Z1440,Z1440⟩,⟨(R u107 Z2237 107),(R Z7457 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2959⟩,⟨⟨Z971,Z4318,Z971,Z971⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6734,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R Z2456 u64 64),(R (R Z7747 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3105⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3465,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1167 23),(R (R Z5084 u14 14) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1964,(R Z7173 u16 16),Z1964,Z1964⟩,Z2670⟩,⟨⟨(R u88 Z385 88),Z3759,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1355,(R (R Z5175 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2092,(R Z7347 u16 16),Z2092,Z2092⟩,(R u23 Z2807 23)⟩,⟨⟨Z750,(R (R Z4132 u14 14) u78 78),Z750,Z750⟩,⟨(R u29 Z1477 29),Z5782,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 Z2274 107),(R Z7531 u30 30),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2985⟩,⟨⟨Z1005,(R Z4556 u36 36),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6800,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z7802 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3201,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1019,(R Z4589 u36 36),Z1019,Z1019⟩,⟨(R Z1755 u36 36),(R Z6839 u30 30),(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨(R u113 Z2513 113),(R (R Z7822 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3495,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1238 88),(R (R Z5090 u14 14) u78 78),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1980,(R Z7181 u16 16),Z1980,Z1980⟩,Z2675⟩,⟨⟨(R u88 Z391 88),Z3764,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1360,(R (R Z5180 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2098,(R Z7354 u16 16),Z2098,Z2098⟩,Z2819⟩,⟨⟨Z764,(R (R Z4142 u14 14) u78 78),Z764,Z764⟩,⟨Z1556,(R Z5793 u36 36),Z1556,Z1556⟩,⟨(R u45 Z2303 45),(R (R Z7556 u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z2990⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3248,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R (R Z4762 u14 14) u78 78),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R u107 Z1818 107),(R Z6930 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2529 49)⟩,⟨⟨(R Z269 u14 14),Z3589,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1254,(R (R Z5121 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2017,Z7244,Z2017,Z2017⟩,(R u113 Z2720 113)⟩,⟨⟨(R u12 Z474 12),Z3826,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1397,(R Z5213 u36 36),Z1397,Z1397⟩,⟨Z2200,(R Z7374 u16 16),Z2200,Z2200⟩,(R Z2863 u24 24)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4169 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1580 23),(R Z6252 u16 16),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2324 109),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u107 Z3028 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3337,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1121 u24 24) u30 30),Z4879,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z1881,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1881,Z1881⟩,(R u49 Z2588 49)⟩,⟨⟨(R u23 Z310 23),Z3639,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1317,(R (R (R Z5148 u14 14) u36 36) u78 78),Z1317,Z1317⟩,⟨Z2051,(R (R Z7298 u16 16) u30 30),Z2051,Z2051⟩,Z2756⟩,⟨⟨(R u107 Z551 107),Z3866,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1422,Z5349,Z1422,Z1422⟩,⟨(R u43 Z2225 43),(R Z7414 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2928 113)⟩,⟨⟨Z926,(R (R Z4186 u14 14) u78 78),Z926,Z926⟩,⟨Z1617,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1617,Z1617⟩,⟨(R u109 Z2361 109),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3080⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3418,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,(R (R Z5071 u14 14) u78 78),Z1139,Z1139⟩,⟨(R u109 Z1930 109),(R Z7119 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2651 u36 36)⟩,⟨⟨Z354,Z3710,Z354,Z354⟩,⟨Z1344,(R (R (R Z5164 u14 14) u36 36) u78 78),Z1344,Z1344⟩,⟨Z2081,(R (R Z7323 u16 16) u30 30),Z2081,Z2081⟩,Z2782⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z3978 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1448,Z5614,Z1448,Z1448⟩,⟨Z2242,(R (R Z7482 u64 64) u128 128),Z2242,Z2242⟩,Z2965⟩,⟨⟨Z986,Z4356,Z986,Z986⟩,⟨(R u88 Z1656 88),Z6742,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨Z2476,(R (R Z7765 u64 64) u128 128),Z2476,Z2476⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3205 u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1026 88),Z4688,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1771,(R (R Z6862 u64 64) u128 128),Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3510,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1242 88),(R (R Z5095 u14 14) u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1988,Z7191,Z1988,Z1988⟩,Z2679⟩,⟨⟨(R u88 Z398 88),Z3794,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1382,(R (R Z5184 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7358 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2834⟩,⟨⟨Z774,(R (R Z4151 u14 14) u78 78),Z774,Z774⟩,⟨(R (R Z1566 u78 78) u93 93),Z5819,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u45 Z2311 45),Z7583,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z2994⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3260 u128 128),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z4766 u14 14) u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1864,(R (R Z6945 u64 64) u128 128),Z1864,Z1864⟩,(R u113 Z2549 113)⟩,⟨⟨Z277,Z3613,Z277,Z277⟩,⟨Z1284,(R (R Z5125 u14 14) u78 78),Z1284,Z1284⟩,⟨Z2022,Z7253,Z2022,Z2022⟩,Z2734⟩,⟨⟨Z505,Z3831,Z505,Z505⟩,⟨Z1409,Z5248,Z1409,Z1409⟩,⟨Z2204,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2204,Z2204⟩,Z2867⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4173 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1584 29),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2328 109),(R (R Z7626 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3353,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1125 88),(R (R Z5057 u14 14) u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1885,(R (R Z7030 u64 64) u128 128),Z1885,Z1885⟩,(R u113 Z2605 113)⟩,⟨⟨Z330,Z3672,Z330,Z330⟩,⟨Z1327,(R (R Z5152 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2058,(R Z7302 u16 16),Z2058,Z2058⟩,Z2764⟩,⟨⟨(R u107 Z558 107),Z3875,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1426,Z5362,Z1426,Z1426⟩,⟨(R u107 Z2229 107),Z7436,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2946⟩,⟨⟨Z932,Z4224,Z932,Z932⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z6650 u64 64) u128 128),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7729 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3098⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3436,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u23 Z1160 23),(R (R Z5076 u14 14) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1943,(R (R (R Z7144 u30 30) u64 64) u128 128),Z1943,Z1943⟩,Z2659⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3719,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1348,(R (R Z5168 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2085,(R Z7328 u16 16),Z2085,Z2085⟩,Z2786⟩,⟨⟨(R u109 Z659 109),Z4048,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1457,Z5642,Z1457,Z1457⟩,⟨(R u43 Z2248 43),(R Z7492 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2973⟩,⟨⟨Z992,Z4432,Z992,Z992⟩,⟨Z1663,(R Z6766 u16 16),Z1663,Z1663⟩,⟨(R Z2484 u128 128),(R (R (R Z7775 u30 30) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3209,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1030,(R (R Z4752 u14 14) u78 78),Z1030,Z1030⟩,⟨Z1780,Z6915,Z1780,Z1780⟩,(R u113 Z2521 113)⟩,⟨⟨(R u65 Z237 65),Z3540,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1246 88),(R (R Z5099 u14 14) u78 78),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z1992,(R (R Z7201 u64 64) u128 128),Z1992,Z1992⟩,(R u49 Z2688 49)⟩,⟨⟨(R u65 Z434 65),Z3803,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1387,(R (R Z5188 u14 14) u78 78),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7362 u16 16) u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2838 u87 87)⟩,⟨⟨Z812,(R (R Z4157 u14 14) u78 78),Z812,Z812⟩,⟨Z1572,(R (R Z6026 u64 64) u128 128),Z1572,Z1572⟩,⟨(R u109 Z2315 109),(R Z7588 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2998⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3317,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4804 u36 36),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1873,(R (R Z6970 u64 64) u128 128),Z1873,Z1873⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z295 u78 78),Z3617,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1305 u93 93),(R (R Z5130 u14 14) u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2032,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2032,Z2032⟩,Z2742⟩,⟨⟨(R Z509 u76 76),Z3848,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1413,Z5269,Z1413,Z1413⟩,⟨(R u43 Z2213 43),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u88 Z2873 88)⟩,⟨⟨Z894,(R (R Z4177 u14 14) u78 78),Z894,Z894⟩,⟨(R u29 Z1588 29),Z6310,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 Z2332 45),(R Z7688 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3373,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1131,(R (R Z5063 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1889,Z7043,Z1889,Z1889⟩,(R u113 Z2617 113)⟩,⟨⟨Z341,Z3680,Z341,Z341⟩,⟨Z1336,(R (R Z5156 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2065,(R Z7307 u16 16),Z2065,Z2065⟩,Z2773⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3879,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u12 Z1430 12),Z5415,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2234 107),(R Z7444 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2953⟩,⟨⟨(R u23 Z941 23),Z4268,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R Z6730 u64 64) u128 128),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7737 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3102⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3462,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u23 Z1164 23),(R (R Z5081 u14 14) u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1956,(R (R Z7162 u64 64) u128 128),Z1956,Z1956⟩,Z2665⟩,⟨⟨Z381,Z3741,Z381,Z381⟩,⟨Z1352,(R (R Z5172 u14 14) u78 78),Z1352,Z1352⟩,⟨Z2089,(R Z7343 u16 16),Z2089,Z2089⟩,(R u23 Z2796 23)⟩,⟨⟨(R Z747 u16 16),(R (R Z4126 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1463 u76 76),(R Z5757 u36 36),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u107 Z2270 107),Z7514,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2979⟩,⟨⟨Z999,Z4458,Z999,Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3234 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1034 88),(R (R Z4758 u14 14) u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u43 Z1801 43),(R (R Z6923 u16 16) u30 30),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u49 Z2525 49)⟩,⟨⟨Z257,Z3574,Z257,Z257⟩,⟨(R u88 (R Z1250 u87 87) 88),(R (R Z5117 u14 14) u78 78),(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨Z1996,Z7225,Z1996,Z1996⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z449 65),Z3816,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1391,(R (R Z5192 u14 14) u78 78),Z1391,Z1391⟩,⟨Z2177,(R (R Z7366 u16 16) u30 30),Z2177,Z2177⟩,Z2843⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z4165 u14 14) u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u29 Z1576 29),(R Z6170 u16 16),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2319 109),(R (R Z7596 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u43 Z3011 43)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3324,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R Z4871 u36 36),Z1105,Z1105⟩,⟨Z1877,(R Z6992 u30 30),Z1877,Z1877⟩,(R u113 Z2557 113)⟩,⟨⟨(R Z299 u78 78),Z3632,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1310,(R (R Z5134 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2046,(R (R Z7292 u64 64) u128 128),Z2046,Z2046⟩,Z2749⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z3860,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1418,Z5340,Z1418,Z1418⟩,⟨(R u43 Z2221 43),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u88 Z2885 88)⟩,⟨⟨Z908,(R (R Z4181 u14 14) u78 78),Z908,Z908⟩,⟨(R u23 Z1592 23),(R (R Z6568 u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2356 109),(R (R Z7696 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3074 u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3392,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1135 88),(R (R Z5067 u14 14) u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u45 Z1904 45),(R (R Z7081 u64 64) u128 128),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2639⟩,⟨⟨(R Z350 u87 87),Z3688,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1340,(R (R (R Z5160 u14 14) u36 36) u78 78),Z1340,Z1340⟩,⟨Z2077,(R Z7317 u16 16),Z2077,Z2077⟩,Z2777⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z3883,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1441,(R Z5478 u36 36),Z1441,Z1441⟩,⟨(R u107 Z2238 107),(R Z7459 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2960⟩,⟨⟨Z972,Z4322,Z972,Z972⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z6735,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R Z2457 u16 16),(R (R Z7753 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3467,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u23 Z1168 23),(R (R Z5085 u14 14) u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1965,(R Z7175 u16 16),Z1965,Z1965⟩,Z2671⟩,⟨⟨(R u88 Z387 88),Z3760,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1356,(R (R Z5176 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2093,(R Z7349 u16 16),Z2093,Z2093⟩,Z2808⟩,⟨⟨Z752,(R (R Z4137 u14 14) u78 78),Z752,Z752⟩,⟨(R (R u29 Z1487 29) u30 30),Z5786,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u107 Z2276 107),(R Z7536 u30 30),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2986⟩,⟨⟨Z1009,Z4560,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6805 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7807 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3183 u30 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35081 ok35081)
