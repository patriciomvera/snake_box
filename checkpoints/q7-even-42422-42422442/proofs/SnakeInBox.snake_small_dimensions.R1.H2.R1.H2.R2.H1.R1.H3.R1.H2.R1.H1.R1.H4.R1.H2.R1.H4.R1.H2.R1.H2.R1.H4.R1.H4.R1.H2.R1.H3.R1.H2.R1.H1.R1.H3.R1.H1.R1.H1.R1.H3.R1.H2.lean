import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s23323 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827139132686376) (lf 57349) (lf 57349)) (node (lf 97318121824393) (lf 1116998268757737518) (lf 97318121824393) (lf 97318121824393)) (node (lf 100344237589254090412032012) (lf 8707709957593427836942) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 893009)) (node (node (lf 110512261243017) (lf 756688302966538264) (lf 110512261243017) (lf 110512261243017)) (node (lf 91277957943850287122137102) (lf 9150449853951027707962) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 974919) (lf 6936741474914936373286) (lf 974919) (lf 974919)) (lf 137455329968348)) (node (node (lf 954846693886673028) (lf 622620) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138001528610987) (lf 950373881590972452) (lf 138001528610987) (lf 138001528610987)) (node (lf 794719) (lf 7231979464182001549372) (lf 794719) (lf 794719)) (lf 3195173)) (node (node (lf 106113677910169) (lf 7822347315643144585246) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691421873) (lf 7231970428395444469768) (lf 106115691421873) (lf 106115691421873)) (lf 15638257863) (lf 3342697))) (node (node (node (lf 1335435) (lf 13087752250) (lf 1335435) (lf 1335435)) (node (lf 10994736874783047434250) (lf 102266795671606) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532684431) (lf 90170691354660) (lf 131405532684431) (lf 131405532684431)) (lf 1675405039932047444)) (node (node (lf 13624270987) (lf 102264782405656) (lf 13624270987) (lf 13624270987)) (node (lf 837769598262853778) (lf 7822320312737077985344) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510288981) (lf 8781496947082539794470) (lf 6510288981) (lf 6510288981)) (lf 1148553160883421374)) (node (node (lf 12282159239) (lf 927847081589604380) (lf 12282159239) (lf 12282159239)) (node (lf 35738356244535) (lf 1098994318964588586) (lf 35738356244535) (lf 35738356244535)) (lf 876645) (lf 3178809)) (node (node (lf 1351717) (lf 1144006672784932904) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 720657313635139596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 136904835899561) (lf 3383707))) (node (node (node (lf 10000343173) (lf 878304194132918326) (lf 10000343173) (lf 10000343173)) (node (lf 15906250917) (lf 123158187999296) (lf 15906250917) (lf 15906250917)) (node (lf 5436448841) (lf 936845490254381104) (lf 5436448841) (lf 5436448841)) (lf 17114783927)) (node (node (lf 113260302033030) (lf 1116976278525280280) (lf 113260302033030) (lf 113260302033030)) (node (lf 855784546461073558) (lf 1144037459110920268) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272217) (lf 8781496949281563050026) (lf 15101272217) (lf 15101272217)) (lf 3293443)) (node (node (lf 1269787) (lf 954849988058660894) (lf 1269787) (lf 1269787)) (node (lf 69823216672815) (lf 630578718380752904) (lf 69823216672815) (lf 69823216672815)) (lf 1990891) (lf 3260741)) (node (node (lf 127005875314855) (lf 9150449844055423057960) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486430125394151096454) (lf 7010609501709550452748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040943787) (lf 10939121692))) (node (node (node (lf 10134560903) (lf 107215269232704) (lf 10134560903) (lf 10134560903)) (node (lf 26941189349391) (lf 139654620758136) (lf 26941189349391) (lf 26941189349391)) (node (lf 1745107) (lf 6567806592340562624548) (lf 1745107) (lf 1745107)) (lf 136905574121688)) (node (node (lf 3422724115) (lf 1008898681950502940) (lf 3422724115) (lf 3422724115)) (node (lf 11511308765289750265880) (lf 950373879980359692) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2056403) (lf 1044932977064607794) (lf 2056403) (lf 2056403)) (lf 3408153)) (node (node (lf 1302559) (lf 7822239229252087496734) (lf 1302559) (lf 1302559)) (node (lf 140200551833759) (lf 8560027915313891016712) (lf 140200551833759) (lf 140200551833759)) (lf 16443580645) (lf 3473749)) (node (node (lf 57728185999399) (lf 16643981358) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035209) (lf 6936723447322287325198) (lf 128107132035209) (lf 128107132035209)) (lf 1144045712696983758) (lf 139651063988252)))) (node (node (node (node (lf 155659) (lf 1597486) (lf 155659) (lf 155659)) (node (lf 128104984289445) (lf 1144024264971190318) (lf 128104984289445) (lf 128104984289445)) (node (lf 1695823) (lf 87970862792724) (lf 1695823) (lf 1695823)) (lf 663601)) (node (node (lf 900812294652502150) (lf 7084261376612771282968) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4362477615) (lf 1116994970222952506) (lf 4362477615) (lf 4362477615)) (node (lf 1827033) (lf 801731996895559718) (lf 1827033) (lf 1827033)) (lf 1126034063100707004)) (node (node (lf 116558434312324) (lf 16643981340) (lf 116558434312324) (lf 116558434312324)) (node (lf 9224227824150619963546) (lf 950362886608748582) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843423) (lf 8781505966376422457404) (lf 1843423) (lf 1843423)) (lf 3326245)) (node (node (lf 105563922088088) (lf 9150593953745941037086) (lf 105563922088088) (lf 105563922088088)) (node (lf 106115624304816) (lf 8781496930589865377800) (lf 106115624304816) (lf 106115624304816)) (lf 16040911015) (lf 3342703))) (node (node (node (lf 7158066364012550996100) (lf 13087801408) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772115115) (lf 136351656640566) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092016033906830) (lf 792724804620124198) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712114389)) (node (node (lf 5167620109) (lf 113259898847256) (lf 5167620109) (lf 5167620109)) (node (lf 8929061901273685835922) (lf 1116998268757835840) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510288969) (lf 6936768498711723900970) (lf 6510288969) (lf 6510288969)) (lf 1040481)) (node (node (lf 10330573011789929414664) (lf 1117002666804314140) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356211759) (lf 950362887279837232) (lf 35738356211759) (lf 35738356211759)) (lf 843843) (lf 3244349)) (node (node (lf 1315106069256880132) (lf 109962437656616) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1026930679425286276) (lf 1044923083876270092) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1049465172316979368) (lf 878288798956634136))) (node (node (node (lf 11074117765) (lf 1144021519950659638) (lf 11074117765) (lf 11074117765)) (node (lf 12684927117) (lf 123158724870216) (lf 12684927117) (lf 12684927117)) (node (lf 6510223433) (lf 127554087092280) (lf 6510223433) (lf 6510223433)) (lf 8121131113)) (node (node (lf 5435940877) (lf 9372062965723380514840) (lf 5435940877) (lf 5435940877)) (node (lf 1107989974220062870) (lf 9371954912317672259668) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761931) (lf 846773490995888176) (lf 761931) (lf 761931)) (lf 3293449)) (node (node (lf 10671579283) (lf 100066161770526) (lf 10671579283) (lf 10671579283)) (node (lf 96114251527134608856891422) (lf 7674485120582419595272) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 1597603) (lf 3424585)) (node (node (lf 1035920284480454790) (lf 9371846801737359360040) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485877828) (lf 8781496932788888633356) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7315742797) (lf 107214597963804))) (node (node (node (lf 11208351879) (lf 1144021520621748288) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060967) (lf 9150422830154240180278) (lf 61026184060967) (lf 61026184060967)) (node (lf 1744981) (lf 6936777502612443775012) (lf 1744981) (lf 1744981)) (lf 2056435)) (node (node (lf 12013707411) (lf 105557411610652) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399027) (lf 1004407180038225934) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056347) (lf 7674701316454277955634) (lf 2056347) (lf 2056347)) (lf 3375389)) (node (node (lf 10551960982613777367054) (lf 7822257243650597011486) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1144019871287656606) (lf 8560036922513145774088) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 15906676933) (lf 3391835)) (node (node (lf 57727649128485) (lf 954863182198259758) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 6936768483318561112078) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139654017630414) (lf 107212987531294)))) (node (node (node (node (lf 1204357) (lf 123156241842222) (lf 1204357) (lf 1204357)) (node (lf 1044931881915957412) (lf 954876376337989678) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100949364644900102929432590) (lf 765693304271880212) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16443662515)) (node (node (lf 2885787659) (lf 92369177608216) (lf 2885787659) (lf 2885787659)) (node (lf 12953460905) (lf 8265096210403906191418) (lf 12953460905) (lf 12953460905)) (node (lf 1728711) (lf 8707664934791293583398) (lf 1728711) (lf 1728711)) (lf 8523735103)) (node (node (lf 3691241495) (lf 927841584031383580) (lf 3691241495) (lf 3691241495)) (node (lf 1423172670715281436) (lf 116009885696042) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1843297) (lf 8707800054874742849596) (lf 1843297) (lf 1843297)) (lf 3424553)) (node (node (lf 303139) (lf 819747494782418984) (lf 303139) (lf 303139)) (node (lf 565315) (lf 8560226073697495678984) (lf 565315) (lf 565315)) (lf 1908841) (lf 3228021))) (node (node (node (lf 4630585349) (lf 14228414548) (lf 4630585349) (lf 4630585349)) (node (lf 11879669901) (lf 116560715481146) (lf 11879669901) (lf 11879669901)) (node (lf 5436465229) (lf 1044926383753330726) (lf 5436465229) (lf 5436465229)) (lf 8523800631)) (node (node (lf 5301854223) (lf 139648178307096) (lf 5301854223) (lf 5301854223)) (node (lf 34638441930791) (lf 9371954901322555981888) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973286937) (lf 8560090984400371990570) (lf 5973286937) (lf 5973286937)) (lf 991297)) (node (node (lf 88520954929289) (lf 123151745384476) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956063) (lf 116011093688376) (lf 69823350956063) (lf 69823350956063)) (lf 1892581) (lf 3350935)) (node (node (lf 1368103) (lf 123156577386536) (lf 1368103) (lf 1368103)) (node (lf 5302198343) (lf 8707610877302113878028) (lf 5302198343) (lf 5302198343)) (lf 7315742763) (lf 864780748853870616))) (node (node (node (lf 13221798021) (lf 954865386523361338) (lf 13221798021) (lf 13221798021)) (node (lf 846773498378748044) (lf 16643981388) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 123709085573321) (lf 1062952876890751036) (lf 123709085573321) (lf 123709085573321)) (lf 113643491687329514818043960)) (node (node (lf 3288440841) (lf 900806791724777500) (lf 3288440841) (lf 3288440841)) (node (lf 66524816023607) (lf 950362884595482632) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827037) (lf 7231970450385677025328) (lf 1827037) (lf 1827037)) (lf 3375377)) (node (node (lf 12550627467) (lf 10603823134) (lf 12550627467) (lf 12550627467)) (node (lf 106115691405471) (lf 846764700003172360) (lf 106115691405471) (lf 106115691405471)) (lf 7047258149) (lf 3490125)) (node (node (lf 26940786663461) (lf 9372062974519473537064) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035271) (lf 8707908114877520871436) (lf 128107132035271) (lf 128107132035271)) (lf 1957999) (lf 107215269134364))) (node (node (node (lf 1122313) (lf 116561319460940) (lf 1122313) (lf 1122313)) (node (lf 61026049810471) (lf 8265042165009354391606) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726248130400632852) (lf 8707664933691781955620) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114816747)) (node (node (lf 1220629) (lf 116553870065692) (lf 1220629) (lf 1220629)) (node (lf 67624193450035) (lf 950363984912433172) (lf 67624193450035) (lf 67624193450035)) (node (lf 6510321741) (lf 8560226096787239862322) (lf 6510321741) (lf 6510321741)) (lf 3490077)) (node (node (lf 105014166282391) (lf 7379562407478526738462) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362592317) (lf 7674638242969750470664) (lf 4362592317) (lf 4362592317)) (lf 15369543845) (lf 3408225)) (node (node (lf 31339370061833) (lf 954865381221548078) (lf 31339370061833) (lf 31339370061833)) (node (lf 5167996939) (lf 8560090969007209201678) (lf 5167996939) (lf 5167996939)) (lf 7449976881) (lf 1144021518340046878)))) (node (node (node (node (lf 1204359) (lf 139651063988270) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1144030862041055278) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 846758097833099284) (lf 114912858267791) (lf 114912858267791)) (lf 2007157)) (node (node (lf 11476770955) (lf 954846689523777560) (lf 11476770955) (lf 11476770955)) (node (lf 11289920815357227327522) (lf 9371954898024021098554) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2023623) (lf 7010609516003201613862) (lf 2023623) (lf 2023623)) (lf 140204310388927)) (node (node (lf 12282175639) (lf 864793387331960860) (lf 12282175639) (lf 12282175639)) (node (lf 12953559227) (lf 950373881993625642) (lf 12953559227) (lf 12953559227)) (node (lf 1013431976714764448) (lf 8781713131959281877052) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457327)) (node (node (lf 1351843) (lf 92364077383720) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 6272532573176966791180) (lf 1613893) (lf 1613893)) (lf 108807751456828358694338600) (lf 3539321))) (node (node (node (lf 2483200005) (lf 16644333688) (lf 2483200005) (lf 2483200005)) (node (lf 15906201765) (lf 109964048269376) (lf 15906201765) (lf 15906201765)) (node (lf 6510223439) (lf 1071950180540858410) (lf 6510223439) (lf 6510223439)) (lf 16712130743)) (node (node (lf 86871016292486) (lf 9150422813661565763608) (lf 86871016292486) (lf 86871016292486)) (node (lf 100617327796375) (lf 9150539933640156676168) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885013) (lf 7010609518202224869418) (lf 16711885013) (lf 16711885013)) (lf 3187075)) (node (node (lf 972865490711134356) (lf 10603577374) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638576082975) (lf 1062965523153518652) (lf 34638576082975) (lf 34638576082975)) (lf 1925351) (lf 3506497)) (node (node (lf 88859811120685952419553314) (lf 9371765736944066543656) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15503794375) (lf 6936768482219049484300) (lf 15503794375) (lf 15503794375)) (lf 15906726091) (lf 1008913529116033048))) (node (node (node (lf 2617319431) (lf 1144021520219095098) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877562298508) (lf 136353669906516) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 123159329751240) (lf 6494001601647080685604) (lf 123159329751240) (lf 123159329751240)) (lf 136905708437736)) (node (node (lf 1225023082331226124) (lf 11274616860) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 66524279021593) (lf 936823495659749384) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810587) (lf 8781496952580097933360) (lf 1810587) (lf 1810587)) (lf 3522833)) (node (node (lf 10478164980977407000588) (lf 136350046027806) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200686117023) (lf 6125057697579801018376) (lf 140200686117023) (lf 140200686117023)) (lf 7852564549) (lf 3539279)) (node (node (lf 31339370061863) (lf 622638) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107668906181) (lf 747685508603494414) (lf 128107668906181) (lf 128107668906181)) (lf 69826438094895) (lf 116559171977244))) (node (node (node (lf 4899282953) (lf 1008922877850550356) (lf 4899282953) (lf 4899282953)) (node (lf 34637770711055) (lf 9371954895824997842998) (lf 34637770711055) (lf 34637770711055)) (node (lf 9003002018649834406036) (lf 8560136017098110894116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846332141)) (node (node (lf 10182981046450943836164) (lf 12214255644) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648923) (lf 950352990869733412) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241755165) (lf 1062952873400696888) (lf 6241755165) (lf 6241755165)) (lf 3440927)) (node (node (lf 8191075032088930599054) (lf 9371810767442782191646) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362575929) (lf 936823494652919816) (lf 4362575929) (lf 4362575929)) (lf 7986798631) (lf 3539297)) (node (node (lf 89464347826477860678582280) (lf 105558217064494) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928820162629) (lf 1044913185855307790) (lf 59928820162629) (lf 59928820162629)) (lf 909361) (lf 819747502097350696))))) (node (node (node (node (node (lf 90117) (lf 1008898686447255592) (lf 90117) (lf 90117)) (node (lf 128104984289447) (lf 1144019866924613678) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344827885064449117683724) (lf 8781496933888400261134) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 892977)) (node (node (lf 756688309476966532) (lf 10200776728) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1450033) (lf 9371810782835944980538) (lf 1450033) (lf 1450033)) (node (lf 581655) (lf 792724797640802342) (lf 581655) (lf 581655)) (lf 137455329968316)) (node (node (lf 116558434312338) (lf 13825064988) (lf 116558434312338) (lf 116558434312338)) (node (lf 7010609527555859234970) (lf 1044957720103157796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 7674701321951836094524) (lf 778319) (lf 778319)) (lf 3227941)) (node (node (lf 123705863954585) (lf 8265096195010743402526) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691421857) (lf 7674692286165279014920) (lf 106115691421857) (lf 106115691421857)) (lf 15638257831) (lf 3178861))) (node (node (node (lf 1597579) (lf 12885426211) (lf 1597579) (lf 1597579)) (node (lf 10994736881380117200906) (lf 105565330604086) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125297862) (lf 846766900637040676) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712114419)) (node (node (lf 11476885643) (lf 105563317338136) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376620322978) (lf 8265042170506912530496) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5973385289) (lf 8781505954281794551846) (lf 5973385289) (lf 5973385289)) (lf 1040505)) (node (node (lf 1253401) (lf 954868679756480540) (lf 1253401) (lf 1253401)) (node (lf 35738356244527) (lf 950357389721616432) (lf 35738356244527) (lf 35738356244527)) (lf 942181) (lf 3211577)) (node (node (lf 1315073083908046852) (lf 100066832859176) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 117111478853765) (lf 7674512144379207122956) (lf 117111478853765) (lf 117111478853765)) (lf 136904835670185) (lf 3539327))) (node (node (node (lf 11074084997) (lf 878307492667850806) (lf 11074084997) (lf 11074084997)) (node (lf 12685025421) (lf 136352327729216) (lf 12685025421) (lf 12685025421)) (node (lf 6510223437) (lf 855781796473192498) (lf 6510223437) (lf 6510223437)) (lf 16577781943)) (node (node (lf 927828394254614662) (lf 9150539907251877609496) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1107989974220161190) (lf 1144050653250650188) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711885001) (lf 8560145027595900534826) (lf 16711885001) (lf 16711885001)) (lf 3449251)) (node (node (lf 2080612379) (lf 1008893184392413214) (lf 2080612379) (lf 2080612379)) (node (lf 69823216672799) (lf 6936606350433440595976) (lf 69823216672799) (lf 69823216672799)) (lf 1925315) (lf 3293509)) (node (node (lf 127005875298439) (lf 9371810772940340330536) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 7674692288364302270476) (lf 1646665) (lf 1646665)) (lf 15772246187) (lf 1335324))) (node (node (node (lf 11208302727) (lf 954870336271843392) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060971) (lf 7084387493895012302902) (lf 61026184060971) (lf 61026184060971)) (node (lf 1728707) (lf 6936741473815424745508) (lf 1728707) (lf 1728707)) (lf 2056315)) (node (node (lf 82814444134824463330082835) (lf 1116985074618007580) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 94300641436780481776779288) (lf 950352989393338382) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1728667) (lf 1098976173398360114) (lf 1728667) (lf 1728667)) (lf 3424537)) (node (node (lf 10551960965571011592206) (lf 9150404802561591132190) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864796144299327646) (lf 6494001586253917896712) (lf 864796144299327646) (lf 864796144299327646)) (lf 15638241477) (lf 3539285)) (node (node (lf 57727112241161) (lf 17046683694) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 7674593210272011567118) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139654017663206) (lf 10940039198)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102265520603182) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 123151745384494) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929465414) (lf 1044923084413141012) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13577299093589848621104)) (node (node (lf 900812294652502148) (lf 7822131139562495524888) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 401455) (lf 1144016568389828666) (lf 401455) (lf 401455)) (node (lf 1777863) (lf 7010564480006927826982) (lf 1777863) (lf 1777863)) (lf 134156258083004)) (node (node (lf 1237015) (lf 17046683676) (lf 1237015) (lf 1237015)) (node (lf 9224218816401005428890) (lf 950373881725190182) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827023) (lf 7674728343549600366652) (lf 1827023) (lf 1827023)) (lf 3162407)) (node (node (lf 123156108132504) (lf 9371954882630858309662) (lf 123156108132504) (lf 123156108132504)) (node (lf 106115624304800) (lf 7674701293364533772296) (lf 106115624304800) (lf 106115624304800)) (lf 16577781927) (lf 3457393))) (node (node (node (lf 1089541) (lf 1335372) (lf 1089541) (lf 1089541)) (node (lf 1053944578863022218) (lf 139650191573046) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1712209) (lf 801732003874881574) (lf 1712209) (lf 1712209)) (lf 16443547861)) (node (node (lf 9887797112474035109892) (lf 116558433779736) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1499191) (lf 7822347334334842257472) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 801734195918815274) (lf 8120967257) (lf 8120967257)) (lf 1040449)) (node (node (lf 10330573028832560988180) (lf 1144024264971190300) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356211743) (lf 1004406082808283184) (lf 35738356211743) (lf 35738356211743)) (lf 942187) (lf 3277117)) (node (node (lf 11342749829) (lf 11274911784) (lf 11342749829) (lf 11342749829)) (node (lf 8412670170696942895236) (lf 6936714439023520940044) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1117020816129196200) (lf 10939990040))) (node (node (node (lf 13221601413) (lf 864793393975787578) (lf 13221601413) (lf 13221601413)) (node (lf 15906349221) (lf 136352864600136) (lf 15906349221) (lf 15906349221)) (node (lf 6510223433) (lf 134151156957240) (lf 6510223433) (lf 6510223433)) (lf 8121131065)) (node (node (lf 3288457225) (lf 86864505847836) (lf 3288457225) (lf 3288457225)) (node (lf 9076653868811560468630) (lf 9372062998708729348180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761883) (lf 936845484885475376) (lf 761883) (lf 761883)) (lf 3178765)) (node (node (lf 10671579275) (lf 102265185058846) (lf 10671579275) (lf 10671579275)) (node (lf 96114251527134608588390430) (lf 7674512142180183867400) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 8929278100447367282850) (lf 3375437)) (node (node (lf 8486322021408760414342) (lf 9371873823335123632168) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485877768) (lf 8560145011103226118156) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1639370194860933196) (lf 102265520603164))) (node (node (node (lf 13355835527) (lf 954873085252239432) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060943) (lf 7379562420672666271798) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327135043605) (lf 7010564478907416199204) (lf 64327135043605) (lf 64327135043605)) (lf 2056427)) (node (node (lf 12013723795) (lf 109955994992668) (lf 12013723795) (lf 12013723795)) (node (lf 34638710399019) (lf 950373880114577422) (lf 34638710399019) (lf 34638710399019)) (node (lf 9224371956932425629850) (lf 8560145031993947045938) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391773)) (node (node (lf 86441664369572064459407374) (lf 8264979101420431556638) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1144019321196298398) (lf 6936741458422261956616) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 15906676901) (lf 3539291)) (node (node (lf 31338833158153) (lf 1008906378532012078) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769480) (lf 7674638246268285353998) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1144045712696983758) (lf 954852741804097566)))) (node (node (node (node (lf 1335429) (lf 123158389325870) (lf 1335429) (lf 1335429)) (node (lf 1044928033423917192) (lf 1117005965339246638) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405666967755) (lf 792714902036152340) (lf 131405666967755) (lf 131405666967755)) (lf 16577880243)) (node (node (lf 2885804043) (lf 756688305382555672) (lf 2885804043) (lf 2885804043)) (node (lf 12886352040) (lf 9150539925943575281722) (lf 12886352040) (lf 12886352040)) (node (lf 2023635) (lf 846767993437749286) (lf 2023635) (lf 2023635)) (lf 115457101795695841518534718)) (node (node (lf 10268893331) (lf 954863182198259740) (lf 10268893331) (lf 10268893331)) (node (lf 173727132655674) (lf 950362886877184042) (lf 173727132655674) (lf 173727132655674)) (node (lf 12986944728738600517712) (lf 8781587031169715273788) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162411)) (node (node (lf 319523) (lf 837761893560336424) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 8707800026287440527368) (lf 1614019) (lf 1614019)) (lf 8121032777) (lf 3277173))) (node (node (node (lf 1409392645) (lf 14228676692) (lf 1409392645) (lf 1409392645)) (node (lf 15906250923) (lf 123157785346106) (lf 15906250923) (lf 15906250923)) (node (lf 5436465229) (lf 1071947981517602854) (lf 5436465229) (lf 5436465229)) (lf 16712130803)) (node (node (lf 5301985295) (lf 7822239225953552613400) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 9372062987713613070400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 8707664936990316838954) (lf 8120901657) (lf 8120901657)) (lf 8120967233)) (node (node (lf 88520954912905) (lf 136347495530524) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576148527) (lf 127558314950712) (lf 34638576148527) (lf 34638576148527)) (lf 1925349) (lf 3375425)) (node (node (lf 30239724216359) (lf 136350717116456) (lf 30239724216359) (lf 30239724216359)) (node (lf 6912811079) (lf 6936741460621285212172) (lf 6912811079) (lf 6912811079)) (lf 7449960491) (lf 878307490654584856))) (node (node (node (lf 7231862348606289805445) (lf 954870335869190202) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062952877965000868) (lf 17046683724) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 123159329751240) (lf 1071960076145508412) (lf 123159329751240) (lf 123159329751240)) (lf 136905775554793)) (node (node (lf 5435924489) (lf 86866519113756) (lf 5435924489) (lf 5435924489)) (node (lf 31339772715033) (lf 1004406080123928584) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810643) (lf 7674692308155511570480) (lf 1810643) (lf 1810643)) (lf 3408145)) (node (node (lf 837756402512576650) (lf 113260301500446) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200686117051) (lf 882793497022201864) (lf 140200686117051) (lf 140200686117051)) (lf 7852630117) (lf 3359055)) (node (node (lf 31338833174565) (lf 12214255662) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 8781695091172493295628) (lf 128106595147913) (lf 128106595147913)) (lf 8523735119) (lf 109964249595932))) (node (node (node (lf 1677795335) (lf 123158389325900) (lf 1677795335) (lf 1677795335)) (node (lf 34637770743823) (lf 8265069186607118663734) (lf 34637770743823) (lf 34637770743823)) (node (lf 134704470204565) (lf 846766893926121508) (lf 134704470204565) (lf 134704470204565)) (lf 17114816699)) (node (node (lf 46731190509587) (lf 123151745138716) (lf 46731190509587) (lf 46731190509587)) (node (lf 105016045559987) (lf 950367283447365652) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510321693) (lf 9003056040948131495986) (lf 6510321693) (lf 6510321693)) (lf 3522845)) (node (node (lf 105014166282383) (lf 864777994974527518) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356228145) (lf 8560081958509419560968) (lf 35738356228145) (lf 35738356228145)) (lf 1892455) (lf 3440993)) (node (node (lf 57728186064937) (lf 1008908577555300398) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302214667) (lf 8707664921597154050062) (lf 5302214667) (lf 5302214667)) (lf 909417) (lf 92369915854888)))) (node (node (node (node (lf 1335431) (lf 12215148598) (lf 1335431) (lf 1335431)) (node (lf 58827831861259) (lf 1117015860944044078) (lf 58827831861259) (lf 58827831861259)) (node (lf 131405666967695) (lf 1044916484390191124) (lf 131405666967695) (lf 131405666967695)) (lf 66528306159701)) (node (node (lf 13624254603) (lf 1116976278525034520) (lf 13624254603) (lf 13624254603)) (node (lf 11289920813158002606098) (lf 9372062984415078187066) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1630359) (lf 7674692302657953431590) (lf 1630359) (lf 1630359)) (lf 1148555360443678942)) (node (node (lf 10671546515) (lf 1008908577555300380) (lf 10671546515) (lf 10671546515)) (node (lf 1548475) (lf 1044951123436044330) (lf 1548475) (lf 1548475)) (lf 1013431976714698912) (lf 3162419)) (node (node (lf 1368227) (lf 954855485616799784) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 6936615359831718608908) (lf 46734412161093) (lf 46734412161093)) (lf 136904835915977) (lf 3187075))) (node (node (node (lf 4630683653) (lf 16644595832) (lf 4630683653) (lf 4630683653)) (node (lf 15906201741) (lf 12885524544) (lf 15906201741) (lf 15906201741)) (node (lf 663631) (lf 801737501433020464) (lf 663631) (lf 663631)) (lf 17114783987)) (node (node (lf 927828394254614662) (lf 864774696439644184) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135801968418983) (lf 9371900862525073948744) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368537) (lf 7674692304856976687146) (lf 14564368537) (lf 14564368537)) (lf 3219847)) (node (node (lf 972861642219094152) (lf 819741997224280094) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216705583) (lf 1062972120223285308) (lf 69823216705583) (lf 69823216705583)) (lf 1990887) (lf 3547567)) (node (node (lf 88859811084653856798556166) (lf 9371783751342576058408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512007) (lf 801717703244398604) (lf 13490512007) (lf 13490512007)) (lf 15906726059) (lf 1144021517937393688))) (node (node (node (lf 2617368583) (lf 900825489529700416) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877964951692) (lf 139652204838996) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 15034097864) (lf 6567788577942053109796) (lf 15034097864) (lf 15034097864)) (lf 136905708437720)) (node (node (lf 1225023082331226120) (lf 864783491727163420) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 11511056563710617518104) (lf 1004417075240370184) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1827019) (lf 7674728336952530599984) (lf 1827019) (lf 1827019)) (lf 3391763)) (node (node (lf 10478164998020038606868) (lf 139648580960286) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105015911309471) (lf 6493992579054663139336) (lf 105015911309471) (lf 105015911309471)) (lf 7852564517) (lf 3375445)) (node (node (lf 26940786663433) (lf 13825065006) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595131529) (lf 846764700405825550) (lf 128106595131529) (lf 128106595131529)) (lf 110621361574202983892762670) (lf 116561319460892))) (node (node (node (lf 79791760605869319544422404) (lf 1144030866671910996) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61027123585063) (lf 7379562422871689527354) (lf 61027123585063) (lf 61027123585063)) (node (lf 729159) (lf 8707709969688055742500) (lf 729159) (lf 729159)) (lf 16443613405)) (node (node (lf 117108257235091) (lf 12482723868) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276715) (lf 1004399484933111844) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305045) (lf 1071960072789655608) (lf 15101305045) (lf 15101305045)) (lf 3473695)) (node (node (lf 8191210140627843104918) (lf 7822320294045380313118) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362575921) (lf 1044909887320424456) (lf 4362575921) (lf 4362575921)) (lf 6912794663) (lf 3162467)) (node (node (lf 97318121824421) (lf 927847081589604398) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928820162573) (lf 7010609502809062080526) (lf 59928820162573) (lf 59928820162573)) (lf 893033) (lf 837761900606865448))))) (node (node (node (node (node (lf 90119) (lf 1116985077504344104) (lf 90119) (lf 90119)) (node (lf 128104447402121) (lf 954873077803057198) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947084) (lf 8781505941087655018510) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 860241)) (node (node (lf 900803497552822404) (lf 83567984214040) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288719401) (lf 7822320309438543102010) (lf 3288719401) (lf 3288719401)) (node (lf 103367511432038938879508502) (lf 6936768496512700645414) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 137455329837244)) (node (node (lf 954846693886673028) (lf 14227767324) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150620029098) (lf 950352991003951142) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1040479) (lf 8560145037491505184828) (lf 1040479) (lf 1040479)) (lf 3260709)) (node (node (lf 123708011454623) (lf 9150539910550412492830) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 8560136001704948105224) (lf 106115691323553) (lf 106115691323553)) (lf 16577847527) (lf 3244397))) (node (node (node (lf 1335443) (lf 12886237248) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 116560447045686) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8191291231262545068174) (lf 1044925284241702948) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16443662549)) (node (node (lf 13624500363) (lf 109961363914776) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177395601554) (lf 9150485886046581620800) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120901717) (lf 8560172046994641551398) (lf 8120901717) (lf 8120901717)) (lf 8523817057)) (node (node (lf 31337759301641) (lf 1008911876090232860) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738356244511) (lf 116010288349232) (lf 35738356244511) (lf 35738356244511)) (lf 876647) (lf 3277113)) (node (node (lf 1315106069458231330) (lf 102265856147496) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1026937276696404162) (lf 87970325921804) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1117020816129425608) (lf 89620398440472))) (node (node (node (lf 13221568645) (lf 107214598144054) (lf 13221568645) (lf 13221568645)) (node (lf 15906349233) (lf 139650862661696) (lf 15906349233) (lf 15906349233)) (node (lf 6510223437) (lf 1044932980823097394) (lf 6510223437) (lf 6510223437)) (lf 9372063017957968363702)) (node (node (lf 1006739465) (lf 9371900836136794882072) (lf 1006739465) (lf 1006739465)) (node (lf 1107989974220161174) (lf 9150539936938691559502) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564270233) (lf 7674728333653995716650) (lf 14564270233) (lf 14564270233)) (lf 3547567)) (node (node (lf 3959660571) (lf 1116979577059917854) (lf 3959660571) (lf 3959660571)) (node (lf 69823216607263) (lf 7674476113383164837896) (lf 69823216607263) (lf 69823216607263)) (lf 1925283) (lf 3342661)) (node (node (lf 819747502366670982) (lf 900812289551695912) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535120437257) (lf 8560136003903971360780) (lf 44535120437257) (lf 44535120437257)) (lf 9224444023324234301610) (lf 1597468))) (node (node (node (lf 13355786375) (lf 1008913531800387648) (lf 13355786375) (lf 13355786375)) (node (lf 34637904994343) (lf 7822257256844736544822) (lf 34637904994343) (lf 34637904994343)) (node (lf 1990867) (lf 6936768495413189017636) (lf 1990867) (lf 1990867)) (lf 8523833403)) (node (node (lf 10134659219) (lf 1144006672784883740) (lf 10134659219) (lf 10134659219)) (node (lf 11511308769138242289688) (lf 950356287928270862) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 2056395) (lf 8560136024794692288562) (lf 2056395) (lf 2056395)) (lf 3473689)) (node (node (lf 10551960982613777399830) (lf 9371765731446508404766) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9371810785588751548574) (lf 6936723444023752441864) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15638241445) (lf 3424599)) (node (node (lf 31339370061861) (lf 837769590141796398) (lf 31339370061861) (lf 31339370061861)) (node (lf 7969930299079227113608) (lf 6936741461720796839950) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 131407344877774) (lf 13087522846)))) (node (node (node (node (lf 1106053) (lf 105564055535662) (lf 1106053) (lf 1106053)) (node (lf 128104984289417) (lf 136347495530542) (lf 128104984289417) (lf 128104984289417)) (node (lf 100948774286038799349235726) (lf 1071944682177413140) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1990771)) (node (node (lf 1138699) (lf 9150296712871999160344) (lf 1138699) (lf 1138699)) (node (lf 401449) (lf 7822347331036307374138) (lf 401449) (lf 401449)) (node (lf 2023641) (lf 7674647266661679644710) (lf 2023641) (lf 2023641)) (lf 2089087)) (node (node (lf 2080579607) (lf 900819985864507420) (lf 2080579607) (lf 2080579607)) (node (lf 1548349) (lf 950356289807319082) (lf 1548349) (lf 1548349)) (node (lf 2089183) (lf 8707746011679214305340) (lf 2089183) (lf 2089183)) (lf 3211559)) (node (node (lf 123158188531870) (lf 9372062969021915398174) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115624206496) (lf 8781505937789120135176) (lf 106115624206496) (lf 106115624206496)) (lf 15503777959) (lf 3482023))) (node (node (node (lf 872488965) (lf 1597516) (lf 872488965) (lf 872488965)) (node (lf 11879669925) (lf 105565599039546) (lf 11879669925) (lf 11879669925)) (node (lf 44535523156041) (lf 91270202982438) (lf 44535523156041) (lf 44535523156041)) (lf 1117027414004498644)) (node (node (lf 9463480452) (lf 123155503644696) (lf 9463480452) (lf 9463480452)) (node (lf 34638441930803) (lf 9150512907644345892928) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510288921) (lf 7010564482205951082538) (lf 6510288921) (lf 6510288921)) (lf 8523620417)) (node (node (lf 10330573028832560988168) (lf 113254932774940) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356146207) (lf 950373882396278832) (lf 35738356146207) (lf 35738356146207)) (lf 942115) (lf 3162431)) (node (node (lf 15369314469) (lf 113260972589096) (lf 15369314469) (lf 15369314469)) (node (lf 1026937276495052932) (lf 6936723446222775697420) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1117020815994978472) (lf 13087473688))) (node (node (node (lf 11074183301) (lf 878307492936286266) (lf 11074183301) (lf 11074183301)) (node (lf 15906152589) (lf 14227767372) (lf 15906152589) (lf 15906152589)) (node (lf 663625) (lf 936852087324147772) (lf 663625) (lf 663625)) (lf 66528306077753)) (node (node (lf 5435940873) (lf 10603446300) (lf 5435940873) (lf 5435940873)) (node (lf 35737953558569) (lf 9372063005305799114848) (lf 35737953558569) (lf 35737953558569)) (node (lf 614427) (lf 1044931877552980016) (lf 614427) (lf 614427)) (lf 3244301)) (node (node (lf 12550660251) (lf 105563719991326) (lf 12550660251) (lf 12550660251)) (node (lf 96114251522628260181950494) (lf 8559955857719852957704) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1876069) (lf 3391821)) (node (node (lf 1035927981061849222) (lf 9150539916047970631720) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485861384) (lf 7674728317161321299980) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1941739) (lf 107214866432028))) (node (node (node (lf 11208417415) (lf 1144024269602144328) (lf 11208417415) (lf 11208417415)) (node (lf 34637770743847) (lf 9150449851752004452406) (lf 34637770743847) (lf 34637770743847)) (node (lf 102762974726248130400632900) (lf 7674647265562168016932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056379)) (node (node (lf 12013756563) (lf 5100650524) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 950352989795991572) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 8707718984583891894322) (lf 1810525) (lf 1810525)) (lf 3440925)) (node (node (lf 88521357615247) (lf 9150422816960100646942) (lf 88521357615247) (lf 88521357615247)) (node (lf 1581121) (lf 7674611221371986198536) (lf 1581121) (lf 1581121)) (lf 16443547845) (lf 3318163)) (node (node (lf 57728185999397) (lf 1116992771199516718) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443753096) (lf 7010564466812788293646) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449976937) (lf 954870333990141982)))) (node (node (node (node (lf 1597573) (lf 136350381572142) (lf 1597573) (lf 1597573)) (node (lf 1044931881915957384) (lf 1008922871206674478) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912858300559) (lf 6936768486617095995412) (lf 114912858300559) (lf 114912858300559)) (lf 16846315699)) (node (node (lf 9597722763) (lf 10200924184) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 9371900854828492554298) (lf 1466419) (lf 1466419)) (node (lf 1728663) (lf 855775192826708006) (lf 1728663) (lf 1728663)) (lf 140204578889919)) (node (node (lf 10671562903) (lf 1008906378532012060) (lf 10671562903) (lf 10671562903)) (node (lf 173727132655644) (lf 950363986388828202) (lf 173727132655644) (lf 173727132655644)) (node (lf 123709890896033) (lf 8707908141265799938108) (lf 123709890896033) (lf 123709890896033)) (lf 3195179)) (node (node (lf 352291) (lf 864783491727212584) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 8781587002582412951560) (lf 1630403) (lf 1630403)) (lf 8121032745) (lf 3252619))) (node (node (node (lf 2483134469) (lf 15033720928) (lf 2483134469) (lf 2483134469)) (node (lf 12684976293) (lf 136351925076026) (lf 12684976293) (lf 12684976293)) (node (lf 5436465225) (lf 801734202898137130) (lf 5436465225) (lf 5436465225)) (lf 17114800375)) (node (node (lf 43433863667727) (lf 7084387477402337886232) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015642841255) (lf 927851479636213832) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 846770192461004842) (lf 15101272277) (lf 15101272277)) (lf 794689)) (node (node (lf 119307817394313) (lf 756691601904173086) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576148511) (lf 1044951124644003900) (lf 34638576148511) (lf 34638576148511)) (lf 1990885) (lf 3408193)) (node (node (lf 56628540137479) (lf 139649252048936) (lf 56628540137479) (lf 56628540137479)) (node (lf 4899528711) (lf 7674611223571009454092) (lf 4899528711) (lf 4899528711)) (lf 16040960235) (lf 107212584878104))) (node (node (node (lf 1105927) (lf 1008908582051905594) (lf 1105927) (lf 1105927)) (node (lf 1062946280492531852) (lf 116562057658446) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14027440328) (lf 1044942876427747396) (lf 14027440328) (lf 14027440328)) (lf 136905641238745)) (node (node (lf 5436219405) (lf 927828389891653660) (lf 5436219405) (lf 5436219405)) (node (lf 66524279136281) (lf 936823494854443016) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810635) (lf 8560136023695180660784) (lf 1810635) (lf 1810635)) (lf 3440913)) (node (node (lf 33537050976269) (lf 116558836432926) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115691372703) (lf 936836692550746120) (lf 106115691372703) (lf 106115691372703)) (lf 7315693637) (lf 3440975)) (node (node (lf 22542605918217) (lf 12482723886) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 720657313769357326) (lf 128107132035269) (lf 128107132035269)) (lf 8523735087) (lf 10939367452))) (node (node (node (lf 2751668233) (lf 136352529055820) (lf 2751668233) (lf 2751668233)) (node (lf 61027123585067) (lf 9371900852629469298742) (lf 61027123585067) (lf 61027123585067)) (node (lf 9003002018649834406084) (lf 7231970443788607258660) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846315707)) (node (node (lf 46731190542357) (lf 136347495284764) (lf 46731190542357) (lf 46731190542357)) (node (lf 105016045559963) (lf 116009886548010) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241820749) (lf 936852081955274808) (lf 6241820749) (lf 6241820749)) (lf 3359007)) (node (node (lf 105014032031887) (lf 7600923336363444011038) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592313) (lf 7674647250169005228040) (lf 4362592313) (lf 4362592313)) (lf 7047274535) (lf 3473761)) (node (node (lf 57727649128457) (lf 1116994970222805038) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772278987) (lf 846754799298215950) (lf 15772278987) (lf 15772278987)) (lf 7449944113) (lf 107213658374184)))) (node (node (node (node (lf 1597575) (lf 13087719478) (lf 1597575) (lf 1597575)) (node (lf 10994520702000933650442) (lf 1144037459110920238) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 113813078204559) (lf 747687708834709540) (lf 113813078204559) (lf 113813078204559)) (lf 66528306045013)) (node (node (lf 10403045515) (lf 1143997876691910680) (lf 10403045515) (lf 10403045515)) (node (lf 102816619585683) (lf 900825483691229248) (lf 102816619585683) (lf 102816619585683)) (node (lf 2023575) (lf 8560136018197622521894) (lf 2023575) (lf 2023575)) (lf 1148555360443547838)) (node (node (lf 12282159251) (lf 1116994970222805020) (lf 12282159251) (lf 12282159251)) (node (lf 1581245) (lf 1062965521945559082) (lf 1581245) (lf 1581245)) (lf 1013431976446263456) (lf 3227955)) (node (node (lf 1400995) (lf 1008898681950552104) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 7674485122781442850828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 4630814725) (lf 17046986878) (lf 4630814725) (lf 4630814725)) (node (lf 12685025445) (lf 113262583201856) (lf 12685025445) (lf 12685025445)) (node (lf 53331750395977) (lf 96767761121328) (lf 53331750395977) (lf 53331750395977)) (lf 16577880247)) (node (node (lf 113259295359110) (lf 7600923333064909127704) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015642742935) (lf 1117005965339246668) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272265) (lf 8560136020396645777450) (lf 15101272265) (lf 15101272265)) (lf 3227907)) (node (node (lf 972865490711134344) (lf 837756396002197534) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 69823216705567) (lf 1062965524495695952) (lf 69823216705567) (lf 69823216705567)) (lf 1892547) (lf 3178821)) (node (node (lf 88859811120682653817520134) (lf 7600923341861002149928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503843527) (lf 846753699786588172) (lf 15503843527) (lf 15503843527)) (lf 16846282987) (lf 107212987154460))) (node (node (node (lf 2617434119) (lf 900827140743299136) (lf 2617434119) (lf 2617434119)) (node (lf 26941189349415) (lf 136354475212896) (lf 26941189349415) (lf 26941189349415)) (node (lf 696403) (lf 6936723459416915230756) (lf 696403) (lf 696403)) (lf 1121531563521933528)) (node (node (lf 1225023082331209736) (lf 900812289282998300) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 11511308769138242404392) (lf 950352989259120652) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 2056415) (lf 8781587024572645507120) (lf 2056415) (lf 2056415)) (lf 3178773)) (node (node (lf 10478164998020038606860) (lf 6863008537417445982238) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 140200551866551) (lf 6936714436824497684488) (lf 140200551866551) (lf 140200551866551)) (lf 6778560549) (lf 3391829)) (node (node (lf 57727649128487) (lf 14227767342) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668971721) (lf 6936714440123032567822) (lf 128107668971721) (lf 128107668971721)) (lf 140203773485263) (lf 123158389325852))) (node (node (node (lf 92919001325703) (lf 1144037463741677664) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026049777679) (lf 864793388137316410) (lf 61026049777679) (lf 61026049777679)) (node (lf 729111) (lf 8781496945983028166692) (lf 729111) (lf 729111)) (lf 16443613373)) (node (node (lf 117108257235077) (lf 12885426204) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911276699) (lf 122606552809508) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843421) (lf 936853181466918968) (lf 1843421) (lf 1843421)) (lf 3522847)) (node (node (lf 8191210140627843072142) (lf 9150485867354883948574) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362543153) (lf 1071931485487300616) (lf 4362543153) (lf 4362543153)) (lf 16040927463) (lf 3309923)) (node (node (lf 92919941079177) (lf 954868679756480558) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 7674692289463813898254) (lf 59928551661581) (lf 59928551661581)) (lf 7315726417) (lf 864783498371137576))))) (node (node (node (node (node (lf 155655) (lf 1335342) (lf 155655) (lf 155655)) (node (lf 97318121808009) (lf 1117002666804314158) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114897932) (lf 8781587005880947834894) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 860209)) (node (node (lf 900812293645844612) (lf 86871619387416) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288719401) (lf 1008908577555447866) (lf 3288719401) (lf 3288719401)) (node (lf 1777875) (lf 8560081975002093977638) (lf 1777875) (lf 1777875)) (lf 137454792966332)) (node (node (lf 116558232961156) (lf 15033171996) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150620029082) (lf 950356289538883622) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778271) (lf 8707718990081450033212) (lf 778271) (lf 778271)) (lf 3309861)) (node (node (lf 123708011454617) (lf 9371900839435329765406) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557105825) (lf 8707709954294892953608) (lf 106115557105825) (lf 106115557105825)) (lf 16040911047) (lf 3285391))) (node (node (node (lf 1597587) (lf 12885450816) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 123157516910646) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297806) (lf 765703206855852070) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16712114405)) (node (node (lf 1155085) (lf 10201169944) (lf 1155085) (lf 1155085)) (node (lf 1089973376418857106) (lf 927847081589702720) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5973385241) (lf 8707908129171172032550) (lf 5973385241) (lf 5973385241)) (lf 8523817025)) (node (node (lf 31337759285257) (lf 1116998268757737500) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823350956091) (lf 122607358115888) (lf 69823350956091) (lf 69823350956091)) (lf 942183) (lf 3178813)) (node (node (lf 10773348921001831055364) (lf 105564391079976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 954873085387358340) (lf 846764700271607820) (lf 954873085387358340) (lf 954873085387358340)) (lf 1117020816129425576) (lf 107212584484888))) (node (node (node (lf 10000375941) (lf 954870335600754742) (lf 10000375941) (lf 10000375941)) (node (lf 15906250893) (lf 116561655005256) (lf 15906250893) (lf 15906250893)) (node (lf 663629) (lf 103364830920760) (lf 663629) (lf 663629)) (lf 2039929)) (node (node (lf 3288457229) (lf 9150593950447406153752) (lf 3288457229) (lf 3288457229)) (node (lf 1107986125593821334) (lf 9371900865823608832078) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711884953) (lf 6936777509209513541680) (lf 16711884953) (lf 16711884953)) (lf 3178761)) (node (node (lf 3959676955) (lf 1144001175226794014) (lf 3959676955) (lf 3959676955)) (node (lf 96114251527134608856891438) (lf 6936615357632695353352) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 1990851) (lf 3408201)) (node (node (lf 1035927981128999074) (lf 8265042157312772997160) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259970569) (lf 8707709956493916209164) (lf 57729259970569) (lf 57729259970569)) (lf 1941613) (lf 100066497314844))) (node (node (node (lf 10134610055) (lf 1116999922857476160) (lf 10134610055) (lf 10134610055)) (node (lf 26941189316623) (lf 8264979114614571089974) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728659) (lf 8560081973902582349860) (lf 1728659) (lf 1728659)) (lf 2089211)) (node (node (lf 10403094675) (lf 376860) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 950362884998135822) (lf 1531963) (lf 1531963)) (node (lf 1663131) (lf 8707709977384637136946) (lf 1663131) (lf 1663131)) (lf 3522841)) (node (node (lf 10551960982613777399822) (lf 7084387480700872769566) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1144019871287689374) (lf 7674593206973476683784) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 16443613413) (lf 3359067)) (node (node (lf 26940786647049) (lf 864791188308672558) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560226109437932765320) (lf 7674611224670521081870) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139654017663182) (lf 878307491057238046)))) (node (node (node (node (lf 1138821) (lf 107215269134382) (lf 1138821) (lf 1138821)) (node (lf 792726454291169416) (lf 139646433067054) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100949364644900102929465358) (lf 8560036929110215540756) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7852679219)) (node (node (lf 1006739467) (lf 756688303369289752) (lf 1006739467) (lf 1006739467)) (node (lf 532529) (lf 8265069188806141919290) (lf 532529) (lf 532529)) (node (lf 1777815) (lf 8560090982201348735014) (lf 1777815) (lf 1777815)) (lf 8523833455)) (node (node (lf 3691192343) (lf 100060658843676) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 950357389318963242) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826975) (lf 8560226102284798001212) (lf 1826975) (lf 1826975)) (lf 3326247)) (node (node (lf 123158188531864) (lf 11274666024) (lf 123158188531864) (lf 123158188531864)) (node (lf 106115489988768) (lf 7674728314962298044424) (lf 106115489988768) (lf 106115489988768)) (lf 9076870068535266164902) (lf 3195253))) (node (node (node (lf 2483101701) (lf 13826023502) (lf 2483101701) (lf 2483101701)) (node (lf 12685025451) (lf 12482871354) (lf 12685025451) (lf 12685025451)) (node (lf 53331750412365) (lf 846768000148668454) (lf 53331750412365) (lf 53331750412365)) (lf 8121147447)) (node (node (lf 3154370575) (lf 136349643374616) (lf 3154370575) (lf 3154370575)) (node (lf 31339772796967) (lf 9150593972437638709312) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901705) (lf 7674647268860702900266) (lf 8120901705) (lf 8120901705)) (lf 991329)) (node (node (lf 88520954929301) (lf 116553870311452) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823350956079) (lf 1044957720908464176) (lf 69823350956079) (lf 69823350956079)) (lf 106994141370981130044981282) (lf 3211583)) (node (node (lf 1026913085091496068) (lf 116559507521576) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630279) (lf 8560036924712169029644) (lf 1630279) (lf 1630279)) (lf 1925227) (lf 878304192119652376))) (node (node (node (lf 13221666949) (lf 107214866579514) (lf 13221666949) (lf 13221666949)) (node (lf 15906349197) (lf 15033172044) (lf 15906349197) (lf 15906349197)) (node (lf 794705) (lf 1044938478381236284) (lf 794705) (lf 794705)) (lf 8121032761)) (node (node (lf 5436219407) (lf 864777994168942620) (lf 5436219407) (lf 5436219407)) (node (lf 35737953558553) (lf 950352988990685192) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608356753915930) (lf 1062946276330897456) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162383)) (node (node (lf 12550627475) (lf 109961766567966) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405495) (lf 87970057486344) (lf 106115691405495) (lf 106115691405495)) (lf 7315726437) (lf 3457357)) (node (node (lf 1384489) (lf 9150593959243499175976) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 8781587004781436207116) (lf 128106595147973) (lf 128106595147973)) (lf 1941733) (lf 105564055535644))) (node (node (node (lf 13356032135) (lf 116559171977292) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 9371810780636921724982) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762089264516544363790356) (lf 8560090981101837107236) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114816755)) (node (node (lf 7748434236364146507923) (lf 113254932529180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 116008409301012) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321749) (lf 8781505960878864318514) (lf 6510321749) (lf 6510321749)) (lf 3473693)) (node (node (lf 105014166282395) (lf 9371783745845017919518) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356260921) (lf 6936768480020026228744) (lf 35738356260921) (lf 35738356260921)) (lf 16443547813) (lf 3375457)) (node (node (lf 57727112224777) (lf 864793387331960878) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302231115) (lf 7674647253467540111374) (lf 5302231115) (lf 5302231115)) (lf 909421) (lf 1008913529518686238)))) (node (node (node (node (lf 1138823) (lf 136352529055790) (lf 1138823) (lf 1138823)) (node (lf 1044931881915941000) (lf 1117009263874179118) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 131405666967751) (lf 801722101290909716) (lf 131405666967751) (lf 131405666967751)) (lf 9224480056519836713138)) (node (node (lf 10403029131) (lf 900803493190025240) (lf 10403029131) (lf 10403029131)) (node (lf 11289668611578869858322) (lf 9150593969139103825978) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 2023647) (lf 1044926379994841126) (lf 2023647) (lf 2023647)) (lf 140204578824383)) (node (node (lf 10268893319) (lf 1116992771199516700) (lf 10268893319) (lf 10268893319)) (node (lf 12953559227) (lf 950367284923760682) (lf 12953559227) (lf 12953559227)) (node (lf 1013431976714764496) (lf 8781695117560772362300) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3244331)) (node (node (lf 417827) (lf 900812289283047464) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 9002947931467330224136) (lf 1663171) (lf 1663171)) (lf 7047028777) (lf 3449251))) (node (node (node (lf 4630618117) (lf 15033983072) (lf 4630618117) (lf 4630618117)) (node (lf 11476967565) (lf 139650460008506) (lf 11476967565) (lf 11476967565)) (node (lf 5436465225) (lf 846770199171924010) (lf 5436465225) (lf 5436465225)) (lf 16712130791)) (node (node (lf 81605370723245044522893318) (lf 7822257240352062128152) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015642841239) (lf 1008916274136842312) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368585) (lf 1044928579018096682) (lf 14564368585) (lf 14564368585)) (lf 3162371)) (node (node (lf 720660063086346376) (lf 92369580261406) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216705591) (lf 1044957721713770556) (lf 69823216705591) (lf 69823216705591)) (lf 1876163) (lf 3440961)) (node (node (lf 88858040197222780681601030) (lf 6863008542915004121128) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893181639) (lf 792710503989641228) (lf 13893181639) (lf 13893181639)) (lf 16846266603) (lf 954870333587488792))) (node (node (node (lf 1006706695) (lf 1008913531397734458) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877965000844) (lf 123159530176596) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 15034097870) (lf 1099005863165591656) (lf 15034097870) (lf 15034097870)) (lf 1121531563521933528)) (node (node (lf 5436219401) (lf 92362064068636) (lf 5436219401) (lf 5436219401)) (node (lf 66524816023577) (lf 950373879711924232) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056413) (lf 8707709976285125509168) (lf 2056413) (lf 2056413)) (lf 3457297)) (node (node (lf 10478020865789331144716) (lf 123155906297886) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 140200686117047) (lf 1044923083607834632) (lf 140200686117047) (lf 140200686117047)) (lf 7315693605) (lf 3457359)) (node (node (lf 57727112241189) (lf 12885426222) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 666610813934665742) (lf 114912455598217) (lf 114912455598217)) (lf 7449731119) (lf 13086851100))) (node (node (node (lf 4899151881) (lf 139651063988300) (lf 4899151881) (lf 4899151881)) (node (lf 61026049810447) (lf 9150593966940080570422) (lf 61026049810447) (lf 61026049810447)) (node (lf 8117540287063797563540) (lf 7674692301558441803812) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16846250171)) (node (node (lf 46731190509573) (lf 139646432821276) (lf 46731190509573) (lf 46731190509573)) (node (lf 103916399648939) (lf 122608298491966) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241820701) (lf 1044938474622779448) (lf 6241820701) (lf 6241820701)) (lf 3408159)) (node (node (lf 105014031999119) (lf 9150449838557864919070) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738222010417) (lf 846751500763332616) (lf 35738222010417) (lf 35738222010417)) (lf 7449927719) (lf 3514795)) (node (node (lf 57728185999369) (lf 1144016568389681198) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053955576127045770) (lf 936826793187803150) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 909393) (lf 11275624488)))) (node (node (node (node (lf 1204363) (lf 12483584058) (lf 1204363) (lf 1204363)) (node (lf 10994736881380318601250) (lf 1144050653250650158) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405532717199) (lf 801730904363253796) (lf 131405532717199) (lf 131405532717199)) (lf 1675405039932162148)) (node (node (lf 11476787339) (lf 100065759117336) (lf 11476787339) (lf 11476787339)) (node (lf 133603213631667) (lf 7600959383852160712768) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002143725928598) (lf 8707709970787567370278) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1148555359906676926)) (node (node (lf 12282224791) (lf 105558217064476) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 1071972721200316458) (lf 1564735) (lf 1564735)) (lf 843877) (lf 3359031)) (node (node (lf 1466531) (lf 1116985074618056744) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 8781289767206029213708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 136904835899593) (lf 3416479))) (node (node (node (lf 9463472261) (lf 17047249022) (lf 9463472261) (lf 9463472261)) (node (lf 11879620749) (lf 116561118134336) (lf 11879620749) (lf 11879620749)) (node (lf 5436448841) (lf 846773497706807344) (lf 5436448841) (lf 5436448841)) (lf 17114783975)) (node (node (lf 113260302033034) (lf 9150485864056349065240) (lf 113260302033034) (lf 113260302033034)) (node (lf 135802505322663) (lf 1117015860944044108) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950553) (lf 8707709972986590625834) (lf 16711950553) (lf 16711950553)) (lf 3252619)) (node (node (lf 972865490711117960) (lf 864777994169073694) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638307647519) (lf 720652915320127496) (lf 34638307647519) (lf 34638307647519)) (lf 1892515) (lf 3227973)) (node (node (lf 88859811120685952352403462) (lf 8265006128515753967656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503777927) (lf 855760899175546892) (lf 15503777927) (lf 15503777927)) (lf 16040943819) (lf 92369915805724))) (node (node (node (lf 9597689991) (lf 105564055633984) (lf 9597689991) (lf 9597689991)) (node (lf 34637904994347) (lf 139653010145376) (lf 34637904994347) (lf 34637904994347)) (node (lf 679955) (lf 8560036937906308562980) (lf 679955) (lf 679955)) (lf 136905708339416)) (node (node (lf 1204243) (lf 92364077334556) (lf 1204243) (lf 1204243)) (node (lf 11511308769138242404376) (lf 76971384438796) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1728715) (lf 855781789896474674) (lf 1728715) (lf 1728715)) (lf 3375385)) (node (node (lf 10478164998020038557708) (lf 7084369466302363254814) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 140200551866527) (lf 7674584199774221926408) (lf 140200551866527) (lf 140200551866527)) (lf 15906709733) (lf 3424597)) (node (node (lf 31338833174537) (lf 15033172014) (lf 31338833174537) (lf 31338833174537)) (node (lf 119311039013001) (lf 6494001589552452780046) (lf 119311039013001) (lf 119311039013001)) (lf 140203773452495) (lf 136352529055772))) (node (node (node (lf 110511187370119) (lf 1144050657881211000) (lf 110511187370119) (lf 110511187370119)) (node (lf 91277957943850287122169870) (lf 8265006138411358617658) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 680007) (lf 6567806593440074252326) (lf 680007) (lf 680007)) (lf 16443482301)) (node (node (lf 83572884127876) (lf 13422362652) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015911211163) (lf 950362886474530852) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810645) (lf 1071961172301299768) (lf 1810645) (lf 1810645)) (lf 3178789)) (node (node (lf 8191210140077751713934) (lf 1116979577060163614) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779568176) (lf 7010609499510527197192) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16577798375) (lf 3211625)) (node (node (lf 128104447402149) (lf 1008911876090232878) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947140) (lf 8560136005003482988558) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315726385) (lf 878307491728326696))))))
set_option maxRecDepth 524288 in
private def p23323 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1c1a580f9028a058a24dcd93015616b45b38b6d032a00dc0e785250a4e088438a87170d761afc5bc870d0e3a0abc24d81b69b3b364c5b681951af2088417685b11706092c5c94d9781562d9c5b8819905420c5c1798b8b16f20dcc1588a228e4f2de401b808d1b2602ac2d68b6716da06540e78b710e4e2dd415789d31b2e2e0c1258b930b62088438a87170d761afc386871d037206dc293849a9b2f0c34176837713aa275c1a783028e4f00dc0d6808d003e364c05585ad16ce2db40ca81cf16e206646cf8da117060ddc4eb872705420a9c155853b03721c3435d87151b3a08842d98b948e4f02346c980ab0b5a2db40ca82e7043a1c4c35c87271b2d368601b808d003e364c05585ad16ce2db40ca81cf0332092c5c985b104421c5435d870d03720aac15882a105e62e2a6cfc037035a364c05585ad16ce15cc2bb8b951b3a2e0c6c0c24b1b01367600f8d9316da02ac5b88199061a0ddc4eb8d9d13aa0a8415382eb0a822e2c1ab85e29b3b008c00f815107da0c241a78d9b86a60a946ccc5410bc51ade35b800a9b2f0b9c18c83131705364e0558b71047235ae3018b928f23064c15782988e372d140558d6b16e11b9e3ca87288d8b05cc5aa468b82ee02e2341c79b0e35188636286e6806f00dc5bc43118d06135c345403786222e5c01b85590ae22e3a11ac3ad171d00de01b856b033206bc6c98b4501562dc411a8b8306ee0c445cb8051009a2e3c5a5815508d60c5439486bf0f22192c31040378ae200da1bdc06f093d00de0558b71046a2e0c1bb8311172e2e4c1bd8d93168a06645c78037169601340d74d958afa16a239fc64b0c3d154e2be85a687431e1c3c9403787fa00dc1c8855302aa11ac18a83a10e7e1ca26c9c199009209341bd81ae9ae735cc1894d8987260eb21bdcb9301562dc42b285ff172108d60558b71046a15942b58b910bfe2e4a11ac311172e15c45c78559072206640d782350492092c015804d16da0dec5a28b931696065404885b107fa11ac11083a10e261e6c39e43118622362411a8b829b2301a40e44d8f96ce36360e281c7002e14e41154d89862208dc2b78239033236240d74d8b8b062e426c4cb45172601440268b8f16960ff43654311862236060558d8086232db42b7819904962e0c18882e705da2dd46b88011035d0dee5b680ab16e216b41308d8900d22d22188c24d168a092c5c18b6d032a15bc0558b71033206bc006804d169636241bd83109b132db40558b71033216b413181c90b122e526c3c0e91ae136163cd870a8ae306640288571035d360e1fe85ca9b032e4c3018b709aff0e5403584210b0e0f026bec5b1043d16de2db85b909d5070e1cf8b8e8243152c01481c30a9600a43218121059135ee00f8227054d35e66bc821f168a16c41268b929af3024410e4d759aea0c4a6bbc0e1052d0c460aa8091062235d610e8d738d9a1c9a3c7c39300a215c41d4477f872601442b883ac8d9b1e6c389449b800e0a6a055c199048208f411f822d17262e0c5a28b6d0b62024405586cd171e15c40d781cf03f608241488b6716f22e442ba849b169635cc083854f072611a42398b970c9a18843c786bb0efe16641e183a89ae7065406f80e916ea0bb415782230e2e1e5438e829689370e4c5a28b8301e205541d483ad096e0fac24d8d5911ce09bc1368b5516922e2c6b6c17303111e0e27f84788ef705c40c6473f8f2a1cfa366c23f168a00dc1208b9307fa15541c8823d170608b45b680ab012216c40ca81990d9a06bc29a856f172e172c3c187850d721afc389873f04460e8417382ed08d62dd46b68b4a8d9b08fc5a2824117260ff42aa823d045a2db42d8819903f608245b38b910aea1b3435c87830b951b365c98b4507fa15541c880910b6206545c187130ef6088c29782e705da18345ba82a701d22d2c365c155120102ae04885b1032a0664008802b00a201345c78b4b072215541fe815501561b2c36686b90d7e1c4c39f822307420b9c176846b16ea2e5c6b8c611054d35be1c28b549adb03a41534d6b818e2d226b4c19500b609bc0dd4d678da235963d086f4818315a434040bf817e005c0604cfd8c2218b255ac44d088e10ec55a43719aca33f41b88cf49acb0dd41bc8d029ac72e0c1bc8b789ac3085410785650b49357e2d282090abe09626aec489090e027405084ea9a73027c2dd822a8b5b2d9c5b8825d16d916ae2d685310b552d862848461096a127a1ecc1dd03a22d821e7c3d9079e127a33bc5c10bc917866ad85e087db19dc33a854a829734e40bf814b00510f9e1f6848b07cd356e2df85bd09d53566262813a9aaf131409e4d558f3e1d726a9c4f708de05646a8c75f1a9f1e5c3764d4d89e605642898d4b8dd61e7c3b84d4987de10026a3c50d093e1a542754d458ce61a7a6a1c66d0d1135063398615054d17a62e0822a8bcf17a429c85e69a7f04b469ec6f50f421b7a69dc64106cd0c16263813c827f190c2a54137827e123c09b4303860a13a41814d39823605240bf4d378ac2169269ac28f088e02a406c4d338a0e050c6944d318b9a173c2a54d2f829a05ea696c83b1072152a695c62b103a206c2a54d2986563492693c8af14860b3c5144d2582220592691cb95172617c45b84097812e026c2754d21832a09d4175821e9a3f03a41524d1d8322069a68dc0470159) (q (ReplayFast.packedGroup 6 0xa820bac2fd02ea0d8a0dfc57d0bc502ae0c885510c9e069416e87010f3a1c8a001c60d16da2de40198b5f032214cc29c85af04362d14123824317262e0c2ab800316ce074c0d286ff0e021e6c3ce870b0e261c8c0558b8b01be2e540df82ab046a2d2436e836d05220b74323864f0b4e2e4236ec6dd06b606245aa46dd96aa05cc36e8366846b024c1378220837f18345b685af00062d9c5bc803316be074c0c8821b168a091c5c9855704862e0c0d286ff0f36037c5ca870b0e2602ac5c581bf05222d542d7823504de2d240b983690dbb177405f423580662d7c0c882211afa024c17386dc81bf09c406f41bf80662d7c0c88b791706155c0e981a50dfe1e6c385871301562e2c5aa83850525037e2bb80de81570ac40df400396f200cc5af821b168a090c5c182471726155c2d785390c1a2db40c882350352069400181cf0e3a2e2c1b782eb01551c760cf82b5038d08d61218b830b5e00cc5af81910dfe1e6c389871d04460b9c11a471d8e061e543948b7904862e0c29c819f01262d2403481cd056a2e2c1b782eb062508d62d7803316be064411182eb0e3a2e2a10dc5af0c1a2db40198b5f032200d40488235172609142da8b83172a086c37f879b0e26088c110852905ce09c45c58b670e3b0ad42bc421b96f200cc5af81910352068c2a881d31722086c5b342358c1a2db4048803316be00d405385af0a72067c0c885c70aae096411a82e705e6088c5c587170e261e543cd8703036a069c139826d039e2d246c88b66846b08d42a0871b833e0a9a11ac03316be155c01a8191002203b40d487030f2a1e1411a46dd9692172e0b98362846b00cc5af85570b5e150c2998ad715b6172c11a84ff1ab61b162f78b948d7f13ec23c460d8c1a1afa11ac3fd04691afe1188b45045e2e0c5a5815504662e4c0198b5f0322155c01a8b8303521c0c3ca87291ac60c52306c0e9045e2e0c1198b9304622d1435f803316be06442ab803516f206a438287870f26067c1538d710c1a1b0e39f8b968d7f00cc5af81910aae00d45bc81a90e061e5439482e705f62e2c1b783128d7b1c2c38981be8d771b1405c46b98d9a1bfa330c76d0e8519666c286fe8af716c404881b50d9a08820dfc26d05d6087c10e8525000a06fa1cfc39108d60e7a2bcc19f0a7215040e68019055115365ca8b8b0a5316cc690424b833e092c239c017003e073429d82a88497067c23981cd003201a41548b490a82098412544738a7216241158b9504c62db21d6c56700662d7c015803d00722e3c5a5839308e60eb2291c1910ab6069224dc7030f2a1ca418944858e261c2c10f821d0a4a00140dd424b84562db20dac09100662d7c01a8b8b03221bfc0da8221043a14842d882eb1a3a2e4c5c18245049506d638b86bf0e3a06d45b387150d761c3437f803316be00d45c5803316be06442428d1d0a3e06e41588b78890b00cc5af81d316f1070e25b849e836b1bfc0198b5f006a2e2c0da8b910386086c5ba424b96e207945bc421b8b06066c0198b5f03222b5c56d81a9034615342ad855d039e2e5c5c785a70b52194c1e782b900da072a0e1c6ff00662d7c01a819105de06a42918299055a2de20dac6ff00662d7c01a85511a3a07b45bc40ab9ae6088a01bc659091a1982019c03301562dc401b81ff0c0e2e4207cc151029e00a202ec069039900ce6c980ab0b5a2d9c5b68195006e073c5bc803300ba2dd415781b90e1a1aec38a8d9316da06546bc8d9d05da02445c18249168901760198b791b2602ac2d68b6716da065401b81cf00ba2e2c15881b90e1a1aec38a8d7905d62e0c124824b168a2e4c04885b10441037e0ca870b0e2606ec002822080bb01745ca80ab0bf22dc202ec037006602ac10a8b791b2616b45b38b6d032a073c2be805d055606e438686bb0e2a35e417380df1692024c11085b11726093438d40df8556364c05585ad16e2066407c837d13ae00641ab8d99054d01760558d930b5a2db40ca805d1af2037c10d849a81bf00dc6c980ab0b5a2db40ca805d042a15f45bc8b71044216c45c9824b049a2e0c5a283770e4e364c05585ad16e2066406384851691017601b80ab042a15f40198b790e4e364c2d68b6716da073c5b881990e2a1aec3868d69169236045c18377090900ce0558b791b2616b45b38b6d032a2dc4292852900ba0aac15781b516ea126c38b86bf0d7a070c1bb8b830492365c5a280df01d2024400580331695126e6c98b6d032a06646bc822105ce02441518b450c220924126831083872de45b3805d05622e2c1578b75055615dc5ca85730e4e364c05585ad16e206642428b49018e070a242c9d7090a006405c835906a2178c2a082a2890b366c150405d8156364c5b68b7100ba02440e1cb45049a35aa02ec03703562d9c2b985290a4a147c5bc87271b2602ac2d68b6d032a073c5b88199093608845ba87130e2a1ae435d87210e7a1c340db800100aa016c5a480f917160dcc02e82dd05b62d2c323812301d204146b0802908d20f0c1c981c281f31c9c6c980ab0b5a2dc44e9837d13ae0d5405c405d96ce364c05585ad16da065401b81cf0a4a088438a86bb0e1a06dc02e805b000e000439787130d721c8436e849b16ea15e42bd82150aca2de45b88ad915aa0dcc16e82db096612143b286c30df2192c3238ad9172e184431686a308d2) (ReplayFast.packedGroup 6 0x1a402e82170389088e5bc803316be000c5b881e5043a0234155824b033e09144c782170b06073400680ac811b000c5b8847300062dc46b58589011a000c5b8821f16da097c5bc8373075a1bfc3cd872d0b6a178c346834706960bac0b08b83049e01a4111424f80062dc405c82239692031c1278b44811b000c5b8821f16da097c0198b5f043a0eb437f879b0e260c7c0cf819115b6005c011808d048a088415d85af0b6216cc5c98b950b12178c0e482170abe152c30a869c843f000c5b8821f1692088c04c80c71689088e10e8003033e17a411585bb1a45087e10e8003033e027c69c85e91a4508765bc800316e20b9c1118b8b06e608745b682f71706126c1d6405d8b06017210ecb7900062dc41118b8b05ce00cc5af81e5033e064412f8523075a1bfc3cd87130e5a121410e821f16ce023404985af0b122d2403485e3039a02e434682ab02c20d32291c00316e211ce2fc8b94875b2de40198b5f00062dc40f283ac84470b9c1798b7900662d7c5c1800316e20ddc0f2822285bf028c2754245833e11ca112c6e70e05088e24d83ac82eb130c24f40df898e04ea02ac6130cb5000e02a82451726000c2fd8b908007037c02a822f16da090c5a2803316be00d41228b930b62155c0018b7903222b5c56d817505e60e0416f8b6703a6069c38187950f0a08941118d83171d0b7e0cf82b50b06080c0e3417580aa08bc5b68b79033e2e2c291857b16ce09cc0ba40df80aa08bc5b6800316f2067c246849d0c2604ec07482a71a3e0bcc15d852316cd015602a8b6d04662e4c06f86c4844b045415b83628447158c1c983cf074a0ea425d804f027506a60cf8d8682eb1c5c5a440df96f201545b6803316be06445c182331726155c1188b45006a06a438187950e52000c09185c104462e5c0ba82fb17160dbc06f422380662d7c0c88b791706155c01a81a90e061e5439487010f3a1c8c0cf8d630c960c4c17282df05ce073c0e982ab1b1d05d6308805516da02ae0cf80aa81bf18440cf831305ce02ae6bd822a80ab2de40198b5f0006048c56b8adb00aa2d9c0e985230d7a0eb45a486ff0e021e6c3ce872301560a4410980df172a15f46b182db05ca0aac3258175172e088c2d785b10bc617945c98697083e19ec275422380aa00cc055821316ce2de45af81d317060eb437f879b01be2e5400181230e021e743918d6305ca192c5cb85610c220b6c155857d0e061e5439487130d7a2d2410c819f032208945a28259012216d4111854b05ce009c1544225833e025418982e7015a004415440df8b66037a055cb8316f200cc5af805516ce074c1d687010f3a1c8c0018123015609c41128b94854316d412c422586f20b94323864b0c9e2e5c5c885610aa502ae0198b5f16f2074c2918d631ade265202acb7900662d7c5c1819f032202ac02a81ed1722160c38b871d16922e2c04982730e4101560018123075a1bfc380879b0f3a1c4c3918055033e00cc5af81910a9a071c00c80690a7616241548b49172a0b9c04985b304ee0892055c03316be2e0c0c881cf075a1bfc3cd8713015616242948b95169206d62d9827701260882055c00302462e0c0e7803316be0eb4380879d0e46015437f879b0e26067c0c881cd003201a45a4809304360b9c11185b1036a2e4a02acb7905560ad416d836f1715000e0cf860d16da1c2c5b3800300d201545c1854d052202ac29481cc80ab01543068b6d04861c540488b44815701543858b670c1a2db45bc82b5171615ec5c1836f13ad01560cf870b16ce000c38b8b9100d20a843068b6d16f200cc5af8055170614a40e682ab056a2e2c1b780aa8a5301a42a682a1075a1bfc3cd87130a7607042c48b950b6614a45c58727003e1aea393c19f00662d7c0c882a905ce088c04686ba8a9b0a841d686ff0f361c4c0cf81c9038a162415a854c8e2f160c1018d9085432de40cf803316be073c0f68d8b039101563068b6d04862d14048803316be00d41228b930b62155c3858b670006067c0c881a70dfe1e6c389822300aa2e2c199827506462e542c48d9104062e445bc803301562d7a02ac24517261c2c5b3800300d2067c15a81c5039a080c2c48b910bda2e52001c70b16ce000c3068b6d033e2b6c5a4805504e609dc5c58b95056a162438e81cd039e006403785e30bca109434b84d50e2e2e0c17982a08e2f0c3434381b596f20eb438187950e520de41238b45062a0c4c0aa82e705fa2d2a02ac60d16da024c3858b670006067c0198b5f03221c545c18727036a0ad41d686ff0f361c4c3678221043a16cc1738b950b12179438e81cd08120a4402a80b702c20d8a1d6c03316be06441d641b580662d7c0c88b8b05d6087438b87130f2a1e6c38181b5034a2d142ab824717251c9e5bc803316be1c545c1870b16ce18345b68191039e07b45c885830e3a2e2c390c36f05d635d238ac60d16da00cc5af8191048a090c5c98b450aae16c401a82210e2e1e5438181a88e1718345b68b7900662d7c0e985230e422d2435ec05b04de064435e81bb0a3e14940d286b904691af60c8870b0e1a1e6c3ce86ff0e2a069429082348a4700cc5af81d303222e2c13682b10af62e0c35e879b0dfe0eb60d285230346155c5cb83ad172515ee0198b5f032209141218b930af62d12390cd6f1ada2d5236ec7870e550bf6074821b833e))) (q (ReplayFast.packedGroup 6 0x19726bbc4bf0a2d357e086814302c51d863a787609aa712d43ae4d4d8ada0ea2695c4fd0a351e862c481cc8f3f171c188479d8cce1a7a297c00b0a5d1e6e320869c8f2f158c1d445218a4204a23c6c4fb096a145a3c4c6670d35102e1f7840a8f0f13cc6cf47818932197a3bec04f07511dde31480368edb0104022847680cb019424f43ff87fe102c3a9874a8ed7357c2d547298a061ca2153c507054d1aee27b86ba8297143c0a5463188ba354a280c5011a990f663128d2a856718c415941a78aba069a11ac19d1b19064e0c982348537076c1ec4197832e35da0b3c50702cd06de0c981b68533065c14d4297832e0a62110c197052d06ee0c981ba8373064c0dc4195832a08821cec391073906960c881a4881b140c206447188ba11c2236c45d08d905ae283816a82c7141c0b141698a0e05a2349c5050d25104628184108817140c205440f8a06103a0d1c19103451bc63bb86f08e031e74380474f8f1a1d3a36bc78d0dad1c463cb87108db71e7c36d40e38f3e038a3a6c79f0e991d9e3d087668e631cc43c447698e621e023a2c7310e891b263b686c88e4b1e1c39246b78f361ada396c79b0e591b3e3cd86ce8a5f1df429744cf8ed6133a3b3c767099d1b6e3b484ce81c71b6c0714da38aea06f60c981bc9b4304440b2c50702c9367e25685138a02144a6cec11502f534a62838d28869b14341a64d6f898e35ba15dc50d057501760cd805c9b23066c6c84d39833a34e267ec56f19f935c60cf8d709a8b14346a24d41833e35022f4c19d0bd106be0cc81ae874b0e4c1d243ab87260eaa30bc4650c2d03be23380ee8397066c0e541cd8336073228dc5090a35146628485188a2f142428b41c9833607220e3c19b038d07160cd81c488ef118423b43f7872e0fda1d3c393074d0ea61c983a8884b142c212451d8a1214721e0c395078108ae0ce822a884f142c21344238a16108a214c50b08511a6e286869a8d3f143434f4b7580062dd2154c19f05510a960cf82a48547067c1514d1f833e347a182c119060905f6287817c82f3143c0bc417b8a1e05ea34ec50d0d391a8628686a0968b0d6c5a2471d8c761c7238bc19b0e2d05fe287817e9b370ee424f472982c61334206424b895a140409687290495365e29d85a6869b18fc1a64d938cce08726c7c50b076e127a1e9c3d3093d362e31a865e8ea31ddc3a84d87823204ea6c1c6190cb5360608a87469afb060c1ae4d7b8cae1a042c885c70c1535e6283810d02c91c2e27b80f50e1535d633586690a951d263cb874888df117407a870b1aa211ba39dc54b068e18cc32b46f38e761bca6b9c4fd1ac135be31c865e9adb0a140d98c28843b143c1b0821c9ad711742374d63815205726b0c509031214626abc4f70a4703d42914d4f8b6a1e12697c7490f2e1b5238cc30d02b50a063c68719050134963a986d0968313e45a0478389721e0a1d6c4f70759348e263865a9a43197c2c0849e972f18d432d46c187360f22005c00b0eda1b025cac55f0a9511e623084ff08f12e4e03a812c8687141c1a18d24843f143410f4b8f8232355a5c5c507067e34925bcc2f70da51b6639d86d896e31c9c36a47538f421d4a159c34105652d9e27e87938a12060c3c94b5f8e4e1cda3c1c4610f052d56054843301b11e2e3c6878a9697123c24e865a8f0718a43c1475f894e1d7a159c1b305652d263c687188dc713e405486e31a9e05625a2c50f023e05340bf4b4181520562161c0fb00510b06160849d05852cfe32085ae95b7046425d8138860f135c26c830686bb143c1ae4ad98a121e4a56bc41b017d2b5628686670c820d5c34e479588ba0e6c236471f8f421c7a3c9c4c10a311e1631d863f0a9511e625d84788eaf1e343ab477380ee04b23b2c0a900ee2d023afc0f502551d7628482ba8e8f143c1af8d2e8e87160c2d4473f8c72196a390c3190e411cbe03b81288e57143c1a88d2e8d7f118435f46fd8e761bf2394c7730e4f1e5c37147238c6e18cc2a547218cda1a1237ac50d06b205ec274869c8b5b16b437a471d88ca19bc30b471584ee3362389c46108f111d623084748e170514187815a8e070bdc37042a7828604341538164811734f409540898112003404546eb8cce1b9e27e86848d8b15f4361c55f0b511aee07a83ad88ba0eb2306c6350b5f1434333869c8b5b1e843b7457b8a1e0d5408f817a8697131c1a54523894e11742914579818a05621aec35b023e34ba10fc35d043d11ce28484728a9b0edc1f54545815201dc59f452b8eba1e7c3a34373898e0dca294c7970ebd148e238812b0a431d743cf86e0893719cc31a850d06a61a72242c75d0f3e1bda239c4bf05750eb6238875f0f2e1bb40ad43738302045409c434d8afa1a6a1a5c11902710d1e31186270a950bde3cf86ea857713f428c42a782b6097e37a87a10dd1093e25c865a849712b428941a7807a069a122c58d0b16127a111c5c10bc5087e339821d8c821a720dac5410a8a03b415340938a8a14e403181c8811b157c2d3400396f200cc5af800316e20794046820f043e16b44c7408d843a0eb438287870f261bfc3cd871300062dc45bc819f00662d7c0c8808d17160ad41258579048a093c1158b4916da024c0da8221172a14842958589039a006415486110d850236019800316e2067c04682ab04462d140638b49049f) (q (ReplayFast.packedGroup 6 0xc742d7863b0cce1a7c30687850b6a3236343831109fe18b2644c0ad04b131b667285fb19cd27660f68c88907331ac1758c608ef333b41758cb28db333a46368c8d19e232bc13681d705d6264a13fc31d0b5e2b5413f863f038d0f660eb81dd18c905b60b6809d01710bbe00d801d0f090a5620d85e4850712846ee414b8c1a0f6427e814b10721abc41a414b863a052c13fc2910711052e0a5831d0b5e18fc3068e89052a09fc14182ef05d232f2141cd0505da330a13fc60d0b5e18fc18e8e8902960f6427e84ff09da18ec24c848d04fe297452c89b314a220ec2508597088634c452583110c5a15b42b783e904b2094c03880a70506144c06e86d90ef109fe1ec84fd04fd0a56306831d052a0f6418384fd13b12d260c0817a82970c740a5838882131284084427f8b2a086635789b08297086418e829507b20c1c27e84ff09aa199c34f85af0c7e18ec24c849d091a183414882330bd219dc7448311002e003c011809f0c5a15b40a584250856116c1f4807104fd268e5148595134509fe306831d15aa0a0c14a83d9060e13f4333869f0ba209fc7418a2884ff276413f8e7b12b127667408a3484ff376473f86fb0dae2d2413f88e713b22f2e05480dc84ff02bc13f43d9863a199c34383d904663a321ecc295063a0c0c2d786670d3e1a1c2da848d0c1a371c0608e7d092614341ec8d4f19c6008c1cb84eb02a606041c543d98b5e199c34f831d0d0e16d4246860d1b8e03046f886850c7e2b54010819907b220e473687c3015a20ac12880a9052202343fb88070b2a0ccc5e54e8d863a0e22745c1870eb93a2671785a69143228447d8a33146228bc743c0f50a013a1635789de9a9f0c742d7848d0cce1a7c3068dc70d0e03046a74e399c721bda73fc335066624e2671c48d0cce13fc0608ce2982703d460940c189fe18ac060847499c739fc0118ce29a97352c0ae4e7f89fe199c3c2862b1cfe1a0262cc1e318b13a0e3578a269d031abc5194e7b8d5e255a679c01f020d338631685a719c1338e2468df11cfa1e1400e8e7a99c3338c679864b19c1338e327864919c539fe2468e6708ea15a473ec025004e1e126f8c013002a1e120afc5891be1055e0ab84cb02bd39ee07f8029072611da73cc40f0992144a73bc04b1ceb02540564e73809a014423b4e718a7a150c2f24e6f8a661792736c19f033a0c0c40f4e6788ea399c3894e6b9a621a1a30ac2a30c2a184c34e4e69829a062a733c04f01fd399626b84d90611112e023804b08ed092e225824a8f3f19640dd411b8292046c0bd47458e8a0e72280c4a109ee111405485130a021dc4266874d1aaa10143cf84709cc7106c22b4e61807e02b272fc3ef081d3976351890a9cb7053c1524e3d821e04344a44e17821e38f26e3c5af0cce18ec3428e170d0d2e860548ba0811703d42538143011514666e38519091a123c37a4dc789b2135c1ac8dc71cb30d6434e452389ee043c2914da5896601dc6d24e5787ee13aa5c9cb9302d51d8627a839b0ec1022e088808b1b411ca61d887289cab04340458d78849701dc1254e538d462312394c0770e5139461ee83d1093d16062c0857f093d393e086808a9c9b1a8c4584e4b8d46256a724ce471c8b39143548a609c5f15847174e4794be1a8c52e4315946a1a8c51b4225834a089418a4e458d5e1a8c52f4e438a1e14341b54e41821e04aa71fc39b1ad538f608689629c7708a42a54b8f81022e3a718c3191c6138e617b815c821316b47144103821200440814e37888a02a42804e358b0607323b1c00f01091bce25f873e8af304340a184a701ea13dc29084710eb61d8c6b286f30af2058a3cfc6190f3d389627e84bf1c4938ce21286769c630d3c1c44e2f8abe0c4206dc28b01b538b62d1845a972736d4208471f85b22e4a36fc71f0dbd38ae1cb84ea9c5313bc2894e278c321c82712c6670c6a183434d8383172e197c3438e238c4e188c2be8e129c430a2c05780da9c3f12740bf4e1d8d3a1a845cb865f0ce219bc2be85610a95386e19f80af02d107e603a81f89c330ce40b34e178ace18b270ac5671c2716d42a54e118b46197a707c4cd0809383605881629b97051c6e547458e8a1c22705c5df0bba152a704c71308ea1a0407e8e078ad20ea2700c69b0d3a174418f8e0108210d0e0a183429c0b050c0b24e038782127a3b0c46d0ec2101a700c7590dfa059a6ffc6e91aca1d4c6edcddb02c517c65aa85f1080937f62b683a49bf7050c0ad4df987de1d9a6fbc04b074d37d6025856d075537ce05881669be301a40e64def8b5a144a6f6c6671bd718d434d4de9853e185a6f3c5a10a95379624e813c9bc71d5c3ba4de1822a04f26eecddd08e1377e6b58ddd9aaa1dc42894ddb890610326ecc335028e36826ebc3b708ad375603182109ba713f46e24dd18cda1a1a6e7c10f05aa1d7a6e6c36102f5372e19e8d788e53043405881290e4e1ca26e4cd5508e1371e24e817a8a4314842384dc5897a14626e1c39901e211da6e0c1c10c86163a6dfc05f010936f61af8db89b77021400c80fe9b7319cc34e4db78d3a1a6c18f85d102d2103c6dac7570df536ce3c083e89b6313342004daf829a05fa6d6c01f01fd1d561e6852b8a5611b2394c6f90eaa1ca26d5cd5b083e0fda6d4c3b70849369e6ba86849b4b043c16a812c9b3f01141d34d8d8ace) (ReplayFast.packedGroup 6 0x70e1dd81c2899306640ce8250880f067c14e81208807100c26484069cdb394422d44998b2a12623cbc3d50f2d39961198e649c7f02bc14580d89c5315ac0d74c4580be020a08ec2c10592047438d456d8ada3112712c10d1c19122624484ea9c3b0a2c4ef4e1b8166397a6fdc227061137ce2b781ae95332a6419e834513e52a6654c83391439375e33386869bab085c6ea808487cf0fa46eb83e6884f109c21483b708b537c622d84229bcf02bc0b34ddf8bae397a6eec00d001e02e2206c3ef0162058c6da840c96e32dc406e4dd9872a118c24f40ef822603ba6e6c19f03360b1a6e3c3eb07ca158c6c447d988ba13d436d47c98fb21f6c014452b8f921f1c01443c98a560f226d5c6410c760a926b1c4f51c7d2d8e27c8d628e3f12cc38f465189aa1942317c4b30c5d25e64bc8b62850713bc1414d8d8222386a22fc4f31bf5038e22f80e2998714346614d4f8afa02325a4c11516910af603682bc9a9712fc5cb4cf1823e37320d3c191034d33b625084ef1bbd339608a8ce498e312d46384ceb89823a2a28cc1850a3133a627e8d7699cf38942394ce583021caa0e1c4610385338e2758651814236aa1ffc3ef07fd18be31782d50ca133860a6817899bf01dc06d4cc388c60e542638635093d32ce25a84fb08e9317e31a89d896e7178c2144b6989d21a1a40cc5d70537174c40c427f84fe2dcc14d8c5f03ce2da217fc2ff09d532be1758252903b190440e4c878cda13aa633c33d1be521fe63386b30d5a21fa633c8670d4a21a25b9c27f16e6319c0ea8c86991b13bc6a58b0289db323435a854b09da20a2419c4c708c60e5431c881d8232127a276c39708c6009c0118caf0a1a052c333835306b2054c27587c509fe13b456a814b06b20d4c18f88210fca2074419882d028a36842508cb1888637ba657c6a9107d32b61ac814a821304240b24cab87261fe2653c11f059132962618e109923131c5cb4c8f85e61c6a646c8370a95322e14881ae98ff1abc41b4c7189f611da637c59d1bcd1aee25386ba98db15f42de854a98d712fc31a8e1c98d3130415d4c618096316e2b48d8893f727ec35486a314352ab62ec8aac98b313743434c4580963622550c36d1541310e2c181c6986b051c6bc41cb840a072a615c6c90e0d307e26e8684981f0f846ca4a8387c2021a2d8c2d30115072e2c18063039506562d8819492f3143c1938979068a0cec4b349798a1a143c4bc833915052fce2c481c693f7287c3578a1c865f01a40e24327865e0c9a4a3c0b113f50c9e286850f064e27dc198893c864f14342878325064e251a5f8c06303912ec603181c496b3018c57bc5830391196632c8b5895432ec457b44a989522a825f6c55b0c1e187a5d8c509175f143c0c648e591c21ab44724b638a1a143c4f7893f067a280a599c059166525be2c481c8865f1434287832f065a0c8c4b74b5b80b206f25acc05b04fa2cce2bb81ba965f142c28685e6964f027c2f44b03894238a257ec5891b212bee01a81a29347268c5998b2703d22bf24ecc4c70cbd268e4d18b2f03da2bea4d1c1e503e62c0a48ac02f1a390a562da8589052921be01a8d1c907321c44378028857b127434d869d0b120af40e6480b8c220a92402c03f1ce91fee07582b705491fe625c84ff0c5211d21edc3db0ac601141d547f588e235445a0476189461d8236cc55f1b191856073809d005116b623d84830a2616b40b242eb8456026412d4219808a158c1ed83a88297183433385af0c760c7417582190a6e323430685af0c7e1854175821909fe052c18e863b15aa0e240138537052208cc73282a919c220ea30ac6d90a1a0bac10c83970b5e124c33384eb004e008c00e814b063a18fc31d860d15aa0a947468291046609040e5808d0606054c0c08c431856185461a826d0fe91b6618e860d1b8e0bac10c85af0a86338a365c4ff1b110bae18e85af0c7e183417586cb1d110bae17586cb833a06640098021063a0a44056825085d70c740a582eb033a067c181819903361b643658c6118d231ac62d826d1072202a36cc19d063a067c1818ad50ff21fec36c860d100a067c0a5864f19bd1b6619987f28d970bac0cd819f03ae2762175c19d033e0c0c0cd8c8f19ca33ac65882eb04da202a10cc31d04320e2224cc593135109fe13f81e903ba07d45ac427f84fe07bc0eb8b6284ff31645ad421984fe052c18e85af0c7e18ec333860d15aa32bc71784991a620a44343831109fa15b436c86cb122a0862365cc8f193a2ebc6538ca51a3e0ff43658c0e922b13f448a89e1036628a248ace8303663a12450c6af12291de635788f28db30c74333868709fa183456a8219134616544848a5113c202a40d985fb1761086610c89b28c2b307c61581d71889126633385af091a32bc060831d1c5e14cc13f814b0c7e1a7c56a85cf0d0e0c442b7829104621794732861518da126420d86d90ef232b45f68ceb1916075c137898e8ef32b5418e86670d0e399430a814b0ef232c46478bf105d609e44ea477995aa0c7433386871cca18540a587790bf632ca3bccad50c2a052c2fd8c9117e6075c35e46d998e217ec6374499863a052c56a86670d0e399430a8c6d09fa136426a85af0932127430684250db20254644800d017205ec0c08c7f11421de417585fd19d531fe6558cad18fe32c415889a2995f)))) (q (q (ReplayFast.packedGroup 6 0xc6c3424f3f96f2055a79ec4bd1e6f06143ae46bf99661afc02784fb096a3cdc28b4d4989f202a46a44f3b89fe13aa79cc4c109fa145c31487f90f0603f479bc797006d3cd631b86331a613cce1818309029e202a798c18318d137fe0a180a9086637fa658ccb10999379e1968de687ef16fc1fb4f2f8986197a662c5630cad0fae26183ea8d9b106c2f34009833e066c16040058012001415782990a4b149c0de41939b0a1b346b4852503252db665e8c9d04de2ffa4f7ccc5078e2db24f3c35f0c192796195832514d12576232871a927b028405e493b93ca24f44ae8323127524f6190832912792076286881c80cb045c03249e5864a279248ac55b12290cd64f7893f066a279a796c119022a0d8a795cd5b08260fda2d3c4fd0a2d05d62d485a70c7205d2794c1df16a13c9e0f581df18b93a2e2be85b509d937ee64d81d318ed347e3338e8a8eab03a468f834f0e3503e601480f91bf51106220839b0ea935fe4ec856119212b662638635022a143c0c18ad909a6135c26c849f1bd635fc0bc451d83061472792c4c71c213c8e0b980be9e43155c4374f1f8c720b1278ec353029504e609c817c9e3706142394f19820e04ea671c35f1b721a7c24e849319c636ba78bc06f03910d2e232849e860b0c141a58119098e18d43338b971bd635bc3118627035215f42a582c7040a024a2bfc685006e196c2bf8d748257043c16a812a9e2b19b418d86869cf713ec3b68e7a9e27157c01b46a18c6a1a821d5c56307553c461fc83c507392ace1ea83a48a3b130428e4ab195661ac435786a31561196632c8d1c9e1f005c00780869e1b242c48486a5120d3c2e00b800f01053c262a88d1c9e0f074c68e4e779cee20141f24f0586620a9a720c2cf1c811dce25887729e07061c56c4ddb8ea635940a18dda9e03199c671869a9dff2b341f3845a959b130c25f845a95672acc35586b515992ace5598aae9dfb1a8c4da492f93121a8c4c540e781ce054a278c4ef09e213cc4974efb8332066c1074ef98bca1a6a77bc09f04553bd630a89cf0d522742779c2170422018c0e646f59c52095a30ac9b50d4a26c209ec181022a18d437a4139898e04f409c805f00821852778c0431ddf15940d74eed836626c2775c46708c2041a774c61105453b9e0a38111066a05aa772c0d116a13b8e02f8085001e02f270fcce31c3d11f623e8483079504962588483024a0f2a76ac1991daa322a692c04319152d561228e0285a30db41688d26881f0fbc21980b3081e34945aa4ee181ce03fa66fc44d19bd17c61f78433016213e4054814302c60a1437b86fb0e9a1b5c2f84edf8ce61a6a016c02d0a9e0ff41e3839c9547113c2268aa29dbb13fc31487209cab03d472a4ecf81ea0a9a73cc1190c7237326efc16902ce11f47674d638df639e43ab847b082125e600d8021017119462188dde89cf139c32840ef829e03ba236c4a108d9170e2518d62864f0c9c4bc43bb8b860eea3fac4f70fe9382627f8e088eab128c3aa4521894e1482349c59b0cad120624086929db712e4314873e8f03122c3c047598b12088a142c0b10eb2103a140c0af050a06cc14086fa9db3080c14944cb816a132a76bc6370cbd3b5600a854a9da731bc10b4beb8b36197a203c29f080d2e765ce80d117d53b46233846505493aae3548a4495671aa455942b385a60aca096c07505a604b2715c01d00460e5405c84249c333aac4514d598672298a297c4631c550a76099821481df0a74077407f80fe3562236c4ef08d90fc61f8852e9bc702bc66f44cd828e3862265c69b0d3a174418f8e7902ce132c26685131bc6103a767c4cb0a253b3632083570d41376e1f780b11bb539e637d8d650eae1dbc73c4e19815e3862765c3bd093d368619f81431b4137962468de49d9303d42384ec78026009407f44498892110c54e4ec5805e3b0e2ab8d1c809b013408341bb9b0a06ea6a6c34d1d4234dc34049e586562792389c4771a9a1c4a1d1c4c501fa0e8a165c19f03360b2a760c2bb091a16ba6f4c6251bd13afe0cf819d06053af60268df29727011c08047598eb21bf40b14435886a0ec405a83390bae2e4a69fc10d1a7e058a6fbc05f005131560548ba4975316ac62b8c4f181605542358ba91bee315206cc0d902cd279619689e498cf051c6334ebb80d202e2225c44b01590e8e1d1876d089639cc0294eb9882e127a754c3991d5137fe05883ef1bfe0572168c2d105ae227a0e1c11703853ade3218d9a9d6b1db409d4eb38ad20e92758c66706c61a72756c0b51c011b0621f86c09d4712f475143a98f1e3ab41d44eaf8b860fda6a4c4331a911afe25a86be9d5b15a41294eab85aa288a754c0f118e13a766ba8e9c9d4b164c51c40d99ace0362283c5071d493a9e320869a9d4b0fbc0588433081a058c23f86db0ded3a8e22885169d43157c2d24e9f8c561c4a6dac431016a05ac6da8dde9d3b1a1c34286251a613a6e0248df28c8b14f42a386451bb13a6629b853d0b490176107805d042d2dce29e83950a860e5c5b94e97812a3a5602f80b89d270b24160863d0e353a46148838e9d1f0f5c1ea877f042d3a361d383a50f1e01142b182169d170d347444e8587c216aa741c09501713a06074871a9cff190c31e8d309cfb07140e3806d048939ee25a86bf1a9a31c273ac3d70eda0ea21ddc0a50455) (q (ReplayFast.packedGroup 6 0x1912295c463072a12ec40e4435828e10d2178c073105e14ac36d872910ce1ecc333850d05ce13f4710821d10860b54013854705521f441cb846309d6050428180150046218405683ef01522eec56f82f1174a05bc5df42f189f20bc417488ec8e530b9c28684fd0cce2d9c71046db80e631fc433452b80e6219c283c6a310d10d96058866508760d92267c1471c4910be65182af19fd01ce0398a06882337bc70240bb8cce18d42a1853d1df101ce05d882f00e610442178f590fcd10be284883310860b9c281839302c2051c0588ee70dfa1fe427e87d11c42218c331845d09ee133c1f78860882333ac039c4bf017601cc4148f5b08223cdc3f64411905e01cc05d8829082210bc1f780151eb6009c080850905ce140c011845d09ea11cc0c287bd015a051407a843301522d045d186e90a2a1d9c3318e20885f12fc79b87a8882301cc05d8829097e3cdc3f44073905e01cc27e83930ff2051c0b0850905ce38843318667082210bc7b184f907e510be0a384f507e510461f781470a061edc7b487ba87e70434283407399d210ac27e83930ff2051c0b085090c8e0b9c4178503002a009c011801d0f6a20e4086845d094e383471087d70dee1be433184f70af203d46aa87270db635ac394812907e600c403943658dfa1e8c37d87570ba60cf42408410817710bc3d680bb198614247ae87ef105e0e4c00a80270046007441987f90a56211c18784f71bfe211205dcf5d0fde330c155850906da0b9c27e8e210cce0d9428482e709fa3884333801d004602ec0138153064a20bc1cb84630a7a178405888191809330e7ae87ef0d6a10bc41787b91ece3dac661887c9ed721e433283ef028e140c7b4c7d90dee319a7b3c6b510e53d7635a842f1eba1ee43558e550f753d762a185470a9214f429b84ed1eb3060c23947ef8d6a0b9c3f7850909fa388433386ab0fe1330e1ca8463098e207431a836d05ce3ac265bc115198510be2a385490a6e150c29e842f09da048c7ad8cb71eba14443558e550fc23d847ac4f5d8d5621ec72ac6351eba395265bc5110216043c72a86350d563d62217ccb705ce10bc503850909fa38843338f65086e1f82217c82f196e0e4c3f886670ff214343f682e70f7a388438584fd05ee1fbc3f48771085d32de091836d0d5a32dc67887ee996f048c1b68cf10d5a1f7465b88789ecb0e4c3fc887a90f30e4c43c4f5990fa212408f8f589ebf3d7c35d48798ff221e27b1c393002a009c011801d0ff21f227b0c2cf0e053d7e30c8d4a9ebb18340b884729eb70e4c00a802701fe31c27acc6391ca914be336850f029a14ba7abc5191e7b199c7104e558a1212fc6ec4dd39956005472a4b6984163bc2504c6390a1e047c6ec4a078a8e152429b854313ef14f4276499789c2137424f44d189a2134c2c048f189b22da2183c66d060e1a1a09fc6111dd235c408e8027027d22761c4838f02e63a52071c359113a061447889de80e701cc07148f18d52278a44ec89d06b2278a44ec6a913be374c478889d06b21a8c50448f1913a11cc79e8a0691db1d9c3748b62913b0d644cb88f111da283c675889d0c6223da4cbc8ed11e211cc67586a31136283431888f491e3354c1ac8a190d4611cc50b48ed86a20d644fb875d097e1a8c4fa48eb91d623b41cd88f08c630514258839b015203d43184897912e223c03b8996912f01d403c88969e0b37cc01b4e55804e041a71ccb5d03b6317271ac20f1c6a085a3b0c0a90ec13536314868499bf199c6a646bf8e961012282c10d0be111fe31486be881b13e40a1850507de10cc2068e0d050a11fc37b868f0db51cbe258872e996f13dc07a83311e0a0de472a416b821a02bc66f816a992f18642bc4bf9992e2fe41378cb69a5313e405481431c7234a27aace5506f236ca62bc5b50bc92d561bd8b548793128c1cd842d07620f22618c2cf0a451dce0a180af0ee5117e0a1845f04be059260ec3e108b52f6661881ed1839125e0578bd88567043c159424f89fe11843fc86290f0600dc12783930ac6013c76384970c6e18cc770854b1aea315a7a9c53b0c861c6c1624dbb808236ea66fcd6719bd3d4618c834f07153d3e6f686231c152e2e27981431bde2e2a7a6c2cf021e1c0e38587030ebd10c66da8431090638023b9c28b015203623a0c7410ee53d2e7938b649e9332145f4826f195139560a184a71ca904b6087812c9d9f071c5f9863f0f113886011802702a614ba708c6190dd5110627a84409b6713dc767478789f237fa217c42f0f0d35ce14485d9081d33c625f8d7298af16dc34045e189d6199c2f0491585ce0aa21cfc4bb08e900ee01d839e8e871b1c03d461f84061d0a2adc55b078e07bc48a87050e120e843b4861f0a4e1662625c50d156106d617c81b496bf193445746498c92312c3278c568c93192c3248c488e832d7c1bf473d898636ca35bc4c30c723842307c717006d14b603480bc89d333c4274821c81170cac167808a886f13dc07a8325061e0a9a0b4c44d1c4202bc36886d51aca1d2423e8168873b0ec421b841081c70e442ac839d0e7a1d041d0861f0a5a183c07186b696472c9459182af160d35ae07a8d6a9d9318a425c8b969b7318d46dc47f589ee3b22395c0f5094e1fd2247c1850e56123c79b4f47807e02147a2c0170159056627b80f502b13d0e2618b969e83) (ReplayFast.packedGroup 6 0x111c3b941a982e60e140d4441d8a16124420e84ea8353058c0c640e983520c6c07444cf9212133c52889e10ee625623ddc019003e02e2074c38502e60d8c1b3818d01d2121c3e440e982e63c8c1c28ddd0e2e0a4c10687bb031a1ebc1b383630a16062479684c1058e127c6c380e900d635040b6810709f613aa3ddc173070a0d9c1b18f2309ca107c75342a18bc6088c15047b98ac218b2180cd47082a145a0d4c3850526083479181730312063426081a902761254033816d017202843dc41a9870a05cc6ee8f23035202740508eeb0f7106a61c28173031204bc0d4818d09820c04791476b805e068c615807a860302e403580191bba142c0838eeb16c213ec2c083010a2e142c20a845105fe02b43b541a9870a05cc0c4818d09820a4c104820d0e2e3c8c1b183671e5a361c32082c70352352c3dd87c989a613847538ad70a2d1eee320850b103a363c2c0806b1d4202e404a809f04b11ee60c6850b09fa13ac336866706cd1ede1b18ea706cd1ece17f849f0f5f34ec1b147a9834e3b0c68643018c7218d41b442ff86020bfa17cc20105f11e9e5fe8cbb19361af463b43a5874a37f466247759c1637b23b3c59316ad1d5e2e38dd68e8b0a3c145880e85bb0b7418982ab122914b604a841b0a590cd649d83348a0f00f4283412b896604aa394cf1d0ecd0f2627a83c88e3312d473d45558aaa3c4233ac6351afd156625387f48077156401d4645872e191231ec6750c791b6e5b9807289cf137c27340a5814a3aba090c00902411b4625d8e088d1f3a3c74646459c5601ca31ec63d1bd104f6675813d13bd097e12f8b62827b18d43c4814b06ae274c09e89390222201c404831f0c6a35fc2638b970c4618a470589dd11ce276c250843908210dee72181cd00da0dea2f8c6370b062762208c4f30821151636886d71aca1dd46ef445f8222117a29ac8b101ea242a297c12700f5141e2ae8745034d0be6031896e81db0be40768d70836b06d46ad44cf888e29420bdc50f09d612540bd440d823e3a4a134c2691866098c613426984d2097461c42f191b206cc47c42d78a6a365a0bfc4c7030237820b1c4fd0a36169c260818881771aac3f0407380e61ac405d407382c61f4c03980bb105e141c3e8821f108604442f8886082c702ec35787d31e3a0c64336807302c621f427e8ceb0fc21a147ad87bb0c3215e443d41638d4602ea039c0730fca058c0bf82f110ae0b5c426818509fa371400a87af0046151442742d782fe01cc178816310ae02ec3f2840d0f9a1ebc28c884d05ae143c1cb846309fa3d6c333821d10a613ac42084f701ea05046e785230dc2186417b87190dd51036353885885e3058c41b87a90fc90a6e16a8d56850b12746de417f8fca143c05d8647022a05fc142829b098235f4322429b850a1f940bf8ce502c602ec3948864850b1f940bf8115004600741af80bd1b5d05fe3f2816300e6215c2608183057601cc42c80bb02fe1a9c426417f8a1e13040c186470db6136478141638fca02ec3238073004600743598163109a21fc0a6835f1b7a127405e817e82c702ec352807302c632b442c416381761a946728cad0fc21eec297831910ee13fc743887a818733ac7ad40bb85361f940618163050a02ec434428582c6133c503883b09361f8467584fd0e423d9464b87ba82c7281c27e80c3050a281c41d84bf0a2e10ac2068863099e142414d882f01620bc467881411066210c088816310c11036655883a850b281c4178f031eb60a143db810d0fb6103443842859076281c25f851708563c0c41787b30f4e1f5c2e9882f07de043450384cf050a0504178416387de140c0b186f70df61f643ab868f1cbd1ece27b8a0710763c0c25f85170856133c41787b307de376c054874b080a1ed62e38f148f671ed47138578899f030c5038509053601cc417884d0f9a050c67587af1eb6214c27b84fd1c42198c1f9884e818720ec50380c305361424419836d19e10bc6284839708c613f464340c3818602ec35588488187202441780b506da007429e80230536030c4178543017617ac1b482f1107d02ee05d883a8537133c41d882f05361ecc3e487b9196e21f43ee88731ae6204a3e4c4cf0f660a6c1b6883b0246063c3ee8123002a009c011887908d203d40808873015a2e823d9c83b053601cc72a86ab10b21ea627e852e853720ec50384bf1e6e01cc42687a90f921ecc00a8027004600743e88f5b10c6040407a80bd05351ea6417843b00e6213400a80270046060c3d98f5b02021f4443180f5015a218405487a917451f4e03988208f930454011801d017a338214dc82f17aa279c73880b3053630323dec31f1c091eb607a8e408f5314542974545815a1512178c5d906823012039c07305e220ea3b3c50d0ecd133e2888a0685e30bc4039882f18fe33ac17386a3099e1eb43f044cf9eb61a8c1738015004e040427e87ad0f7621ec07a84cf1b8a3a6443685931815133e07a84b305ce13f428481850f5215e4267864b1c9d1eb627e85091ead1ea679e87f08ecf32b479e46db8db60d645a446db8af61b6a2a2c015003a02141c980270046354c08085450fa61f241cd807716a515163b3854510d51d9e07a8ba08b2b164c2ca88008e531a9c43e42f185e21ac403985430a8e14f429b8d2c88ef0e4c00a802709fe03fc23b46db822a))) (q (ReplayFast.packedGroup 6 0x15b2016c001160a001c58f82f9159e00bc0f581a30e0e1b243308b1d078e00b42aa8add163214b457180570371072e0058b1306f200045828007163e0be456785890336119423184910926121c0e585b50a96157c2b3856916362c8432e8b1707d219341e38aa48397002c0d841b9852e1daa0d8c4e109a61a1a0bdc2ab05b6048c0938264800f17440008b0509be124400384290e2e05ea003c007036217440008b0509c2124c243869b03722fc42c18b1b0cbe07b432789d08373174427084930d362b3c0f589cb0bae26820d8c001160a080c0bdc5f31635001e0bd81b100162c4c0008b0506f2001c0dc858304062fc456781eb132a17644de41b98926121c58d865f0c9e2ab450040078ba2137c2488007085106c63488b15070a2bd20bdc691162900e658a836f0926125458782c505d20ab4531402b80022c142fa80cb163e2bf4571400b80022c142308493090e00ac576817b159e002c0d88b0d03ca00e458d81b9164219743268a5901ea24220dcc02b15da002c0d88b0d03ca0004582817b159e00e40dc8b1a8073118410289af01ea2362005c17b159e00ac576803900022c14232846103622c340f28221040a0f6c0e589af162e0aac2ae846b1a3a2c8438285610e4a002c3164221805606c458681e515da00e458d8f090e0a1c945868b1b037b193c1be82e4837319f42ff8b1c836305ec5678001160a0be41008b1f03222c6c0f681b10cfa17b458e41b19636124c2438b210cba19344d9419184022d620bdc02b15da00045828461092a121c03881eb024e04ec44888ab02f62c842358b170322080c58681b101a22b720d8c04b0f2e06c20c8cb210926121c58d865d16bd05ee243802b092a01c409d8aed024e07ac448803900022c140d0867d163a3b14383866102f62b740c88ae3019606e20c8cb1d00e2066c27084df08c6119c248848700d20254014804b162e155458c852d0b8a064438b8b1b07d20f1c452419188ca118c23082171da61ee20bdc67d163a000458281a1014e031457182550e2e17ec58d402b88c2119c0028add020e01040278acf018a2b8c0bd867d00562c820bdcb170aba2b7401a81eb1a3a1c1c3308001160a068458e802d16361c5c12a402b88c2040c0918467020e010456781eb009e2c5c2ae800515ba00d468e87050e4a0e8432582e117da0aac1104005808e3baa000c00108c200142ae85570aa22c5c58e8b1b18c20f6c1d38adc800f01f457a40058056000400282af161e1194155846705520bcc58982e70e0a1b741894005800a2b7401586ff0d06361400081d302f62c4c0038acf00b22d6c0db8577163e06445718267037106460c881b984862c320c8c1b903222b5a0dccacf0363035c58c400784862c340d881b9036e149c003805b05322b8c587819f06d106c61338ae31d2e06460b98af482f72bd40028add00561c1439286ff1b0a00040e9837905b6048c15f8aed05ea049c567836915c6016c6d181b71636099c5868385041a0a4a002c1d3000200ac37f8d850d061c1c0bd8b17007a06f40c88005032e2bb40aa83790449065e0208eea81c3055447c40059626001457a400b8c8e0b82002c3910706040457683ab0362124c24a82c7161e0abc00280e1032e002c173805b0b962b8a1d5c46508ce323a080c46108ce010408041bd874e00020bdc17b15ba11840de83ab159e10561eb8d9e87570e1c00043a7959e0e1e06280d115c62bd403e8b0c837b05ec58c8add037a181458d41bd88c20f6c0698ace82f71c243b487070d92074c230804b037a2c640bd8b1b07b60eac56783c3005e016403d82978a5e048c132c2bf15d906f602584610f2e2c6c2b683a70aea2c841e1864d0b3105ee2308c610bfa2c72015c02b03a611840de400183a61184000870d0e0205ec0dec55d0aae2c5c58e8c6115f62b720bdc0010e1a1c04015cf07005600bc01c8acf15da0c0457a4001962a0ac40e9846102f61a0c37f80011b4606f458d851f1e0e00f40178b1707b62b3a000c1d308c2000402c8f071e122b3c2ae8b1b07b62c5a110ced1161d05ee58a82b103a605ec0dc8265161a088457a417b852e2c4c58a82b1092612540d882c903a6138c27084df09a6149c20a8b0f05321e4400381b704ca0cec1918339161a288c1c3869d02f6259220ac493092a06c41648ed084430a5c5898387162a0ac4249849503620b240e9846508ce06e40de800704420a945874221962a0ac4249849503620b24270822106760c8c34e8a6e852f2c541588493092a06c416481d309c613842328467061a0c241548b0f05d2088414b80070a490da601f846308ce02546fb431386f20c4a180c46108ce0406099810085eb124c24a819f033637345878b05055e206a15fc46108ce2e4a0d6c487091106a629885330bc503a600e8023017101f60b983850f6e1ebc33687b702e60e140d480e903123c8c0c68293035a0da415f87af0926145420a850b09d605b417a807d0426090434341ad82e60e14791850b0832063428a84930312130420a849d0f660a4c56b80e906021a540b6801b003a01a403e8213048206b42e287848f6f05cc0d48ad7070a1edc1b48edf06c51ede0b9838501d2062479181a9031a0a4c260851508322b5c28581191b82265c6e68dd9093e1edc2328d311e291e5625187948f93111c2278ab68ee7) (q (ReplayFast.packedGroup 6 0x4341968e048baf1ad451f457b918a3c7445b4149823e0d5431c82c91e3e15ec0a4817d071a35c43074285850a1d1a2e5c14d0a1e338a182c21f0609124622680af1bc610766b38d5e85ff029417f406b80d61244275841d1279170e009801b098e130c0424569808638a22b1c0491ddd158647e88a31476290451c8a3f01ea10622aec3470621136626c830a887b26c44d4843d135509ae660826b17c9156e336830a8ab314f40e645578e46197a1e4c90f121a24441e489128aab0c646e84533821a15643ad83891aca1ef2297c4f50f2900f601e855d0cb1149e27f86690c4a1a1224ec49d1532250c19d898a8a4b2a4c48e85591171147e1338c80820f118479d402580260094083413d827a225228ac019001a041a24eca9912d51256391865a880710fc1cd84028927295c244c6a914b511d64ee88e701ea22520dfc63916960b22048c5b5037d00b6048802d1e4104ce0078cf281ff04cc02080fe81db029c076446b8d5223ca231c6a511e510661cd843d19d903b607684ea87af1e3427d84b508c214243b680851d460f5c63881a51dc2395a1edc44f074d0f3e31a8f2e878f0f1c5ec8c2c878f0f1c62481d318490f1e0eb81e118410eae6238b5103ee313a1d3c10d095a10421d0c5d7081d045e04485ab022d0e46059865086ef04446da41e583ca0dbc1c88353052226d435489b083cb0a441b7831f06ee0e446a98ceb09fa1c8430c81e5126e23643b989aa87230ddc148898f134a24dc46c819713550e1e75e8b69006d0dde1b78359052226d41bb89b10d4611cc4d9437d8a7636621bbc6a913690dbe18e838a866f0cd44c88993066e26821b4c6a913410cd619a833b066626e219ac9b7068226ea189c24706210c0618089cf0d52052c4e843018296185208bc9c900ee1d9a03fc11700fd0bd6333834c84bf097c1a141398302045409c8d9c85d310e405a8d6285cb0a8c77486131a450b8607a86e30ebd037e06f8137022a063216ec0a90de21d446d88b6285b702bc0598952858b24241878a34857f27944b1832112d90ab649d8335055a0ccc19f8966855b35644af42a98926387a14cc4ff1d3d0a5e637803684cb35442e14249813e02f2112c55103de3472110c6230c2d06f60de89ff0d62286a0e5c1cb102105de2be85b50bc61a6434b8b2f0ac608840bb80671bba027436584ea8443158c1e7849f0b4a12e475941e5911e24d446b85791335072e35a880c80cf019c34541bd8d5e1ad450041b989860f92070c0e116c906c60e082c8834b003c6d64127824e1cfa0d1c66f0d42317c33a8c6c8343158c2b08474832f0ce43b9416980f205a20cac24506f505ee31a84bf1a96049e2b0865e81c3038464e410584de09dc650410196de078c66a40e183de3172053c46712b90136263873e8077124c24a82c48073158c5594035833a119423185bb172900b635c819480570ad43d0400b8706172a000c00115f2002c5b4800115f211942308493090e00ac590856f0cbe18b2015c02b162e002c57a810115da11ac30c8b1b08c2124c2438b110cba193452c402b88c200043bf8af880172b3c0158add00160344586402b80022be4124800115f21184233804d1626119c23284e109c600ac18582a506120d3c0168add00162c34588837715da055447e402d80162c340008af9049a2c7401c800115f201240058b0d16220ddc2308467159e00b40828aed024e228a016c46108ce12542438f1880571194233871b005a00d456e800b00022be42498495058e00ac567804303fa1bd201ac00115f2124c24a8049058e00d40ff8eee805b00b456e800115f209340d8403580162c340008af9049a00d458e403996d200d62ff8b1a805b1194233871b161e002c0008af9014e00ac56780430dea07f45828b11055e2c4c0cb80e115d900ae0388b1300022be424a8487162200ac23084670099002e0008af908ca119c0058acf047e08f456e8b13005a0a4458880350e360e1c01c403580162b3c0008af9047e2b7411e84e309c20e1c184402d80022be4120823d09c2134c3448b1100162b3c0008af9047e2b7411e8b13092a121c75e802b95da04ec0aa81271105002e0008af90086081c11e82411be613842698688800f15f401d400196220004582800b000e2c340f2802b005a1c14392803480771194231855f1c2500d6586803b15c601a45898377006900ee06380cb019e2b745678b19007e018c1028a82806b160c0e481cd040a0aac56782db01a2048c093826515b900b60038b0d03ca068c0d2802d0aae2c72015c00700160684129802b15e900b6230803d006a2c5c6308adc805700ac5678461005a011462d402d80562b3c003800b1636068458b825100022c140318007161a07942a881a50e0a1c9401f830115da00b41e18085024606f2016c007161a07942a881a50e0e19840008b050336119423185f500762c7c59085891c2900ae58d8007161a068403882170055001e0008b05033611942318007163e162417c8acf005a16d42a5855f0ace15a458d8b21162e19342ad402d83960db40008b05000e2c7c17c8acf03d600bc00581a103461c143928259005a080c0bd8c42805b06840058001160a001c58f82f9159e00bc0f581cb1626068c12c870507421b74392836d08ca119c58d802d162e06e4590864d17da0b7458741b988c2) (ReplayFast.packedGroup 6 0x3d340bd44b18d6a29da191c323064227b2219c64106c2329a1c8c69f0ce23bda1afc6b5152d0c163c485cd0f090bd65f4871519510b361af8d4484ab2014107415d89ee05720bdc6b5118d05760ab815d01ea22e2099c937135626b42198390824b00640898e02804b094c74d8256800b11a409280250266131c31a850d06da199c306869b02f633a427e822f1c420d8c7968e791ade013417a8623068e1dd42e085b50b7e375c07682c71db2090c23385ff040a07fc09d800504a90b2e3008cd2848739445aa417b898e05ec674842b09fa050c10f86350cce1a6c2e8865f0b22090c6f38d3313a5090e14786fb0f161ed4305417b826605ec1478d4b0c4618d4333869b0ba21f8c3f289390eea08f64a9840f12a108be36c84fd0c4e1a020cac53b0a0904ce26386350a1a045456c851d0f26134c24f8e510f01009635a802481bf382c05f4025824a14341b68025031a037c73c88330609037e01289df005b289c4ab8117149d00966c98a270c6a279c08a82cb1bda183465b828f06da131c28684690cb6197c3118627026619f433f8195052608f411782431db208340e78f2501be3784012816f02e631bc3ba8d5b08b22ad45758b0100022c2c5708b3d04de00b20cac11513ce131c31a865b08d20db4286828f0c1a37b416581330cfe19f432f857d0c4e0b940ca8ecf059a16a45918ccf1ca218046654195898e18d432d86270c46197c65b828f1e4a37b42be860d0a1a20d45248c6f0eea11342df845918822cb40b785e08267131c32d86270c460b9432f81950526083410480df026600942f48e8b1a3609620caccc716523324157819519090b3616689b082f3138c0bc44ab993a17ec64f43ad9b060eb21ceceed144d0b2e1878a32824b049425f836d073a0b2c1478e551bda352c31186270ba222543d58e0b1152103c45342cb897e0db4165839d83120aea165c2cb13ce12fc31a86671bda33a427e85d1085612ac1ce830f14410e761ce82cb13ce2882255c0f5094e0b3c72085230dca18643c5828f1af50e760a28f5e859712fc31a811f06c228241658c6a824b12c4255836d031e18d46de84e901ea129c27b86b5051e18346f6831f073a177c2ee85410e16051418786ed05ee1aec3a487270e6a1864720837f172e00dc261859114e21cbc22681248a83215c42a8a67068e0b3c72086e10e4e0bdc3a6873706fe0c3418885c7150e02a45a084471c1d0e766f685d101ea129c2a0870b028a0c3c37486ed0d761d4c39386191c8227ac53980b3172e0e742618a708a8327cc547840f150d146626186568a0b15042f2448387de02d470084831b6d12c635a88ac8957183418f8f550d6a255a218c0b50861124e0c7828489231dcc526415d828a0c3c0ae448186fe1cd417b8480891306246e2448196c6293223ec66d09fa172a23aca590d6211d21d0c28b074111d606e8a3e883b074463b40dd81ba2412174c01f0159037606e82e91e3a122209cc8330271037606e8ceb14ad0ba606e82e919d61aa452b42e985d203746758cad09122b22174c2e901ba10746758474883b0ba434680dd08fa33ac20e447d949a0ba406e86a9032e33ac50a44758d522a4220ec5f513050ba606e8ceb05d2293420e898708ea18d430744758c96260a20ec44719d6048c0cb8a1514322b540a589e9063e044420884ab027a285a174cceb12d22a544f88a9115aa0ba453240dd81ba24121f9c3b90bd50dde0068f4481bb037423a848f01ba0b9c5268377111615ec44c83cb868a1dca1c8c0a909f20fbc6ed86be86ef29344aa844701522774057841d1c7d045e19f877281bb11d41bb818508e6146406e86951529037623a83770a32061423984fd1b8a0fcc3528d2b0856293403b80dd063a3a442d5808916ae1a8c2cb89cc81bb0fcc3528077015205145658a190b260a2c06e86d30daa0bdc3a4872716c611f438f830d1d22045a1bbc47509fa0ddc1c888b712d22a347518a85092227c21c8ca4d0722222c0cb889887230ddc23a84fd149a0e442498a551d462554674842b0d12199419e8dcb0df21bec37e87490dae1e8c52384b100ee2f2c30385f909020f2a249c4fd0a0a3a8c24986908a0b1a2c5624493949a065c50c86a30cb10fce55d86a315710e4652680a909fa2b540a586e3063e1b7c7518447072226144bd8961128201dc6d2828b16e10e4661a8d3d0ee619645028da513d10dde5268377116e14144b44377892629341c8888b06ee0d944624391892611d427e8a4d09f20e4436e866507e625521c8c43301520fbc27c83910dd21d2c5b18405061a1d5a1c8c4330ea6376c1c8894086ef2b540a588b3063e0ddc44c46e389fa1ca44188ce68dbf26043b98a108dbb14144c34493828605144b4447588ea3c7424946b9884e115a23ac905146222ac52b8475195a122223aca57095a051452684f91c6e11d46588954856713542728684825b04b436f82b28d231a444c246a59ca6230a34ac6a315250d961b28c668d231a8c4c3468b8d462b1a344cabb09222862341c355071119860ab8b7901b9196655c8491142d193631a8eb08c971abc4c2460f8cce183a309c3590315183e72c895485d336843548a9505d21abc54942e9992219d442988511bda188c2e88e0b05d22a322ffc1c917e2003478c45fd885201ca2fac6a9130d17b610f8ab08bb3))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2e04f80668d13347c558403396860354019467f8cfe2d0c0638b468cff032c0688b9a8b1f03445c44087868e1c8c32f848b0b1d01960438089098e01920fac1f503b632720ecc1d916ed07c60f88c9284d7032c5a841f383e62e140f88cf683e707d40f98b7684c709ac13182611805079e0f38b5d03ea31e20f3c1e903ce2e12339ce3903ce07445b2466582e63aea32cc69b0ca3162c0e6464b81ae032c5fe463d8c0617e468c460f95ae17ac36685851b79182e13681b7856206da2ffc5890b8232bc0e6821f0bc517f61ea878e8a0f00fc54143f987f2141a2fac88100ee23722f5c41b0ced172e03a85ca8bc313f46eb45d985160a3c47445d78bae02bc4a345d792ea02cc49f45cb80ee271a058c0af016223ba2bdc5bb07760b7e16f822a8a6b00fc6ea452594760e6c51c45178f0628fa273c28b1339022e230808a89c73b945d343ed828a1caa187c3ed061d124607a8264890b17542e989da82730094188400986aa002428781388363190c0d8446998a609c461b444b831a2b6a21bccbd1a0a09b464e443196de03145f443c19c0e096a1b6ce510b490d7627b8524800b1ac4002432d8dee05546e4432b8ea61942187ce3b06110b766dd871881f7137c07d414986ba0522093c639024d08960178224844318cc11042db81ba248a025c04b0f2d0b1626d84e6853311a45d442898a1a3c020c1cefb1da5057604f889c8277157c74540fb89aa3caa045c09708950016002808b08ea0a241878d5301f6060c0458299058a0b6c52840fb8276022c1b68d2705320b1418784b505121e3421584fb02ba0c8414780fb14a105760ae8289811604ec514415d811604ec14c815d061e1e3421584fb096a22e454489f5059e0a2407d42db9a52256214cc08b05320b6a07dc0a909f203ec1bf42db8d56298214cc30f06da0a6415f813b011610dc24842998ce6354c27d85cb031106860d085a481f71cd439c82f705ba370c0ab40ef81f603ba09dc08b000a11d4187813b053212d418784fd06da358214cc08b0d56364c53041538782005c0a9413b861e0b6c27e84b5053231c408c85171cea04ea16dc6ab05b6022c162821f14c10b6e355853501160cac16d831f065a2cfc4c642db811614d4355832b01e20b6a195c817128a287c40a8a0d06561e1c50942db81160b6c10f84e313190b6e18784b509fa145c2158461011612142bd86670c82207475383af082e0b6c218897f1c022af22bdc98d1586065c54d453596ce0c3a282c50b0c863b2a248c08b12b10cc61ca83970bf90cae3338ea70c82046425d80c108c2363c70583258c4a1b42187c6b501162972121ccfb196a09dc5fa40ed8c520132045c50501163ce4127808b8a0a0c3c002832508e6022c195836d051e03b412186ab09222862121c32d06622862076c04d0c46189c6b78509106639e408c863909fa33a425f821f1bda199c1a6877515ae0d1c2df85b51bae03b41638ed904862b9405789dc865711cc045828f0656013431186270a1220cc73c8ded0eea25042e8857a864b141418780050bae14d4192849113b9175e195828f0fd61fb425f86351bda199c11785d11282352c3118e0b0af726042078a4c86571aac4c34325863e0c941958db914c9150625c84ff0c5218e432e81a11cf21fe41c987830c7a0c6c6a1877d0b3634c2291c075169d12061818e5b06110c3e002850508fe0c3c6c98534861f15045b3830f0c1a0c7c29188ab146228941478145090115064f385358d56296a187c6ab14ea231454a828f06420c3a282c6ab0a09149627c8a4c8a0b001435a85051d92297a187c145061e120616784808a470c3c518451d8c5213fc3368f408a0b0db42eb8a568a07109403944e38ee62b0a002c6ab000901ae2818df8800b01ac0028a60890b050c0a2896c84cb02a4132444583663252132c26502ad01ae002806b0d56278c4ad832d075b1dcc529408b86da0622035c485000a1aac5b384bf00d6022c2228535116228dc51584a7028a18e41d6408b888a022a035cb670a6a11a408184fd097e142433684e31456053431c811f06b62d14035849f15e20dd457744e3916219b427e8c310c323d02258cb251cfa320a251c6ab09450d7e1af82c689471ad450e4485800a11be35586b514bd022e29a88b101160b3c08786e10e060bdc0ab80a9151511161878a3682b304a40698158879b111c25180790b2e0e6c5e58d2f07990d7e24f82451e2d022e25387ac800b00142228a3506be022c7988959064a133a222c08b06be0afc0028959043e10de514832b099d10c60548f3f1a690d7e00286b514b90ca634e831f08610c8e617826f186d0afe0c18d8082f711140548c8c82bb0c8c534832913e9022e00288af094e0574045800506da13dc0bd835f09fa2cfc244831f057e36cc4b6897d08de0e6c4bf42bf81160014234830d061e1bac4b68619057e1214292435f843e057215fc4370bb227d20bdcd9302bb0014457800505a2022c0ae8e1702f6355c30c831b0dd505760028a29000a0b4407a808b094e043c72087030dc20bdc23e82c502ba02a4544417b800a385c15f835f1b6605ea1afc005061a0c3c53482cf1c22148a0bdc9631ec225b2045c35f000a05ec045831f1eaa138a045cb3f06be0014258817b0116138e35a898886bf364c002835f06da124a1afc35f0962) (q (ReplayFast.packedGroup 6 0x283c3548a0a88d711ac47b45d9870a118e6178f29188d078e1ea81e3070a118c2298e6304e5118e23180a9141a1a8c50741e38eb61b540f143d5975a2ef40ef8b4285430a4c1f2845b00360f541f083df0ea2075c15086e506010f5614983e508b60c4400d85d903aa0c043118627159a0f543a8865f0c6e0a821eac259033a0f542cd865309da08a408e833704c226aa3bccc9f0c02326a2dfcb51174e034c62643e585260c443bc856f0a9e179c2b885510daa16fc6ca8655084234941f247798036153c150857d0aa11d366118c2f03a6311a0f1c1e309551c6650186a913fd1bf60028a3a8ac731343008c508aa72eb45b280d31935078e62781e316a1026e0218df2807f00144eb401b84621bf4402829300360c040f283850c1a1aca00dc6fd007e0a4c11f801b029602b435287790e99006e37e823f0aa6075c18886270db6158c3a6809b0036141a2b1cc0f0b7d154e2b181a90aa6075a37ec23f05261c642ec814b03aa0c043c586fd0d9a15423c5c293062208fc2ec814b03aa0c0431387190caa1bf436685e71b2a108473b47198bb2052c0ea81e5070a1ace1398368813700fc05683110c4e026c787859b0aba35d42e2454d8d6600144df86af13810fce38c8005137e1aa44e143eb89860fac2a683f28eff01b40ba477d88b6394426f86b88ef30f8478746fb8e9a3a140ea45638ac61d42180c6fb06011d5e2c48bf30eae07223b6c5f10ecf197c26180888ebf0be47668bb08eaf005c10f85e88ea31d443ab475b98a217bc62947579a2a17bc68b45638a9e3a142b147518be617ec68c474d8e8e180463d8c9f03a633e23a3cdfb19e91bf60f2838505221bf439bc6a106d30da44ce45bf8afa179c2f181a90b7e36a46ca472f88b6166c77f46fd88a6158c37dc38503c917661c285d88d4b0e140eb81e48bb307540f245bd93b236fc10945a5889a1f220eac1d51e96324a0eac5a503aa3c9c63945a596ba074c5bb45638ac617bc63d8c9f03aa2e1a2b1cca118fa07545c445518aa234442fd8d0e8aa318043028d148a9f153c68985ef1a21153e2fb86011a310926034824888d32dac1368b7e83af158c0eb8cf703a631e221ec9c500ee224a177cb83168603245a3427b9a32327c13d8d0684e709cc177433581922f12191c54f0aa231ea160c32317b500060008ae704de2c22139c27317c209b45f2427384f209cc640413f8582067c09f42c185820cd421e8d0285df2fec64c826f1971075e0eb856283d707ac63c8b5d03ee31ca0f5c2ef03d607b45c242ef99ee07bc5bb41e19a2e32f413b8bfe83af07840eb8c72846b114c03e8468838b08d40e281c704523b7c29882ee81c31694070427d9a2e09f45ff43919a8a0e422d2c5a503ae078c5ae45a598f22e140ea8c9c88d311a461744538b4a114c650826d1981169665c8d0904e232622b1cc9d18ba07b4649445384f609d464043fd99362d940668be0820b04146508c8104ee2f82082c3fd020a09c460143fd998209f45f243fb8b7a1afc1fe84fd0d0e0c442b1856f0e16335c334873518da008c3eb845307f62ee22b1c6bf07fa13f4343866d0df9114e00a80ac87fb16f466b87350ac60ff42de8cd70e161afc2be83110c4e188c37d81390b46114c2ee84ec88a7114c16545638b7a335c39a86bf07fa15f411182530ac61afc2be822304a6095c2de83fd0b460c443148df519a21cbc47543fd8b7a335c35f87370b4a0ff418887370b7a335c6eb8ad509fe33f466385d90e6a347c0ff8cc9055e32122ecc8a1122d169623185fb0c023354669857d0daa1b34111874687fb2ac418885bd19ae1afc2fd8cd51a3e1cdc352860119a615bc2be85a507aa33441fe8bb9046e1cbc2ec47378d7e16f43a6825319ae1bf478e873704451d3618886bf04a617042de8b2919ae2cac3858ab10bf618043338cd519a615f468f8e2f1a6e13b41f0863b06da0af4107474783fe3d2239cc1d516dd1cde2be87358bf63352218c43117711cbe02481ff015a02547a4472b819a2fa22dec5bd0a3d1c6647288da8d5b23cc47b86ad11d11c56040818a8e1b0d440c54131826a04c424f470b8332067412946fb8622188c717857d033a1b862e084ec8ac715f42b18eef04ae005438146b391c6236c35988e08bb323d447486b311e516f635f857d062217642de8f1d0dfa1b84744870100491b862ec85bd1bae13f435f8f1d0dfa07fc10586e10dfa1c2c12b86fb0ef223d2385cb27046e19fa2dec6bf165e38bc2be831111e20df42f182230b7e16f41298257020e1a1c02484fd1be61b843164703833a17042ae446391ea118c47b470189361704115800f1ddd1bf612982ff8b8232ba16fc0a505fe0b7a37dc049046e02b404a80d68067034401946f5913a08520f4c1e903a2077463c41e998ba07a464e46f18afa1b962c2865e8dc7010c7788f048dc3180c304851f1c5a344236fc21f164d1b7630186091a211b562b285528a3f180c3038d1484c3340468383fd1781097605f8dbd164d035e06b8be504ba2f8206bc2610a3d034606b80d11785192e3258b83019e2d1a369c2110b123bca135c26b17b514d629a82168d7f18f466b85ef19b10fee1fe83fb19a217f466946bb8162232a352c933123e1acc498469f81c605cc1314665813e199234ac1c106d51a4604f8eba80c301840418131071d) (ReplayFast.packedGroup 6 0x2bdc0068eee805f00c400d823f18f601240e7820304020a4468a8b87044a00bc38386c90ea215442968c0104c2015c03d8123031e3142024c01b026a1d4411f80490035016e3208ece8063006c02d858900620a4406540318062006c02d81390a5a154209cc01b00b60be40188293039e07ec2a885fb18f22e145ff802f1d8a015c38386c90596313a09ac58901970ddc0e4405b80621d4202ccd6f0be20732025cb6b171209d40d3404995ee003400b8c888063006c101837715ed006e00d8c9f00b6076a00dc05b0062096c12b801b0d7e077409c857d041617ac023c67f086100c6018805b045a006a018c05b00360854023805b0036073c09a8049071e0e2411b8267009602b422d80950786035c071818b024600c43018b8701963002018cb6f00b232a46688be90062064c3a1426780b604e2023c04705c6016c12b870b00361afc0ee85c10afa168413342e380b60ac61fd8005148209f600282798d5e290a133c4ed0a8e1572023c04700b6006c0ee8e2d0271011e02d801b008e08b6730809904a6082c0ee404780b6077402d8ab10cce0c441a68d370786011c0248237015a025406b81bc808f006c02d83fb1562199c34384ff08ea0c442b681cf04a602640568047045a09e431e86031cc6300413381bc84f331945b78c1500b203d43b5422d80b6006c0e786dd045909be0638bda84d713140c741df841600ce01981de845b335c6328b6f19a633441e283f883771cac66941358036016c107408f84d630fa02dc08f0956006c14881bb011e006c2a8875100b6183c593405b845a08c42a881cf00b604d468a8bc718f615d4191886f0e121da467c864f04c2166209ac2310bf604d202dc751101206f4381857304de34545e38c0118f60c8c02d879f10dd09be2fd8bff178a31e402d879f1e4104d659a8b3717fe2f1413e8335189e031413c8d0f031e06345c28d050102045409a8459082e127c2c28699044506ee047826f03750a86103826d1766034c65d42079a06034c5e041bb803606ec12c8207011e02dc12c820704f717ec13d8bff018a2f120ddc08f037609be2a88e630ea106de0db84368377023c00d81bb18020a4411f81cf197e34542ba8d690e1e1da413783230aa2116c1e185990c8e06f20ddc23f037509ee2fd8b848377023c00d85fb039e32f45ff86bd18f106de03e8c4e834f0c3c5bf416187560bba05bcc01170e03145e3408f811e058405b81a71cc61de20d3c08f193e17bc65041618522006a05bc01b011e08345b2820918ba00bc64f81cf1d861c1c3648b6517c2015c1fe82cb185d023e00d820d0412023c5c380b704b22f1c0d381bb036e05820ddc01b011e08345c38cf9041202dc12c8bc70522069c628807d04f60e4468386ad06ea02a44fc41a7818a30020b0c0d31a2102de00d820d011e2e1c02c820918f600bc67c81cf052208c465f80b718020584688804b1cc61ea468c86ff0aee09c40dd416198a201f4683837504da113c4ff40b798f6073c35e408f8036083410481cf052218042f781a704b2023c02c80b702c206dc63e81b719f60a440e78ec50e0a1c94629807d031e0e44684812315620dd4158864705c506de2be85ea82c3073c10482910c0209642a78bc319ea31dc2be8223164e3c842b1868d05ce1bfc03e818d0e5a0dc4681816105620d2205bc3ab07a6063c05b8bdd018a2eaa05bc1230036073c0178ec50e0e1b24150408f95a22b4c5ae8b4317062e24790857d044619dc37f85eb08121b3c5a3805b011e2d440c7818d022a058405b827916fe1a6473641a78bde180400d8291041a08240e78231034e0f5402c83e51cc631f467d8ec518a61bfc03e8d8508a606dc68443e580b2180410481cf197633d463b8ec50dfe36142b1807d0c16340a1eacb831cc62e220d3c6010036073c0d3805907ca012c1ea83f518ea2f74631803103261b1c16543f580b200bc76287070d920b2a1eac1cf186e2f6c1ea8c2287cb32ec5fe8c7707ab064c37f8ec4834f2d745a38b6b1706064c02586ff034e2e021e9cba7018a2f6a1d5c3ab178603145fe43ab81a603345cd430f80fa2d42165c18f02460a8603d82618786116a0f8cbfd04de32ea09cc6dd0596335a06bc0d71e91006e00d813903bb147c39a8cd683b7180c64241398036076c35f857d0e160c4431186270dc204e20edc01b0d7e15f474440658ca6195403241d183a23192032c3d300c9040608081dd03b62e120f1cc8503e22d920efcb6f19a6034c5dc41d983be076c0ec41df96de077c66441d183a6074466441a38ce61ce4632401b83c60a4c00d826105420c3c31a81a304b206640f283ab070a1594350869d0afa19c433784ec834718d424d819d03ca0e14350869d0bd2008c0d18f0a861f0a8418082928543078c187826105422da41d5c63518be1d9a150c1e3061e0a4c150874c861f09841878043066f37cc188430f8df6075a130c26103c60a4c0f28385029509860f1829304c2118c150c3850c1909860f182930296347c1c283aa83c70a8414983110ade34941f2829308ae0a841888571045a15bc0cc88f10036078c18081e50c463bfc3978385035e194c76a80150cd60fd418785c5023a398c19b827304c226620f1c3e50526115c15083110ae208b42b7801b07aa078c311872f1daa19ac1fa85c51cc61764139846b0152))) (q (ReplayFast.packedGroup 6 0x4400a821b1c160d1c38e41e9808a18d4652845a83af18d428c404583d2075c022801b006a16d404885e30b0a082410a82110cbe276402184c31b7d082600d803503d201140eb85b50bc61614652820908b6021a104c035003602440f48209008908962a587230c46348c0c5422383ce3d1c2638e610042082e1a384948413093410841f380fa16fa0f4c045052200d400d85b50bc6161404881d70cbe2764261845b031e169462641d7803607cc0f481d7006907a60f9801b03d227ec11c80d683d307a40f98211008907ce55882910089078e150846880af326c65d826d1a05011602b8045006a006c0ebc0910d9a033a0d6ce63019f033c304860519a904fe6ba86171a61033e66986071a1d015e022801b00ae09342b4804680af07a402280cf003600d42da81db01c206b42e78457159a142c209813f0992094402b81bb0b0a17a432b89d90cda19ec1b4828b165230fc73484ea8377078c32b862309d904fe0f4804503b604fc00d41ad808a006c043813f8476035c1b440e18036011c0188eff0eee318205ec55f183a035421284d509be13940dd8685002601840324045806a006c2da80bd0bc616142f3841f077a1b340d481e9019e0a4c12089d90d4a011407083eb03ca00dc32f86790cf606b4734813f131d01160448c45098601141f140bd803607a405e824103ae08cc35286b2817b07a400d80bd07e507a600d80910069033e00d80351a9e3bd4067810183b615ac08040cf9dea353c05ec24103ad021e06780bd010d04060ed8101008606ba06ac395072e140a067c0cf173500f619881c4806b00d400d803d0b76067406a8d391dbe18ec31f81d98b9e13b206ac035003600f4198819d038903262dd819d0f0a3b7c69c408797d203246694035806a021c0fa40cf9772033c5e140d1802e1d8a063c26f187d015e01180571e1500d601e801b047200d205ec0d5018e2ff201ac035003600f41198c1d03f500d60688087017a006c01e823b00a2006c11d855f0b760674023845b08ae2b342cd83d10a1600d40f1849f0d160e22082c54709d9034604381a3041e0fca05ec0870346083c77a4087803608cc01e405180a2021c66980d11705021e06980d516dd01465dc80d1168500f601e801b03d215ac0cc8087007a2da40ec81e9003600f42b58199020a082412680370f0208546458623001a003c00a805103e61cf42dc845b084602f40b04209820a07a42d1803d0412088a082c1e9007a006c12681050ae2090477f8032820b041400d803d03d2173400d824d0ad6066401985fd159a1cbc0f1865b1c5200541a341e38c6613b20ecc1e9003600f42b5819903b2021e01b86230b9a27dc04341018202078c64241d983d2041401e81d90416168c111c2230035076601e8b6903b1088e126845b0065076608281e91bda07641f94219979217dc5e141e983d200f400d87890c7e18ec2b5819903df173427641e9820a07a40f7821883d307a45b4803c83d307a408281f583de33642f98cd483df17e43038d1683c704040f141e983de089434681f5039e04141168c85195233640f48b6f0aee2ccc2d982230e1e334c39884570812176a112c03d03ee0894116c5f90b1e2f22112c105043307a44fd41f7849a006a0fac1051a3e076430a899f051607a20f1c1f516c907660ec81e283df006c126803c820b00f402fc241003500f6082825100be073c0f7820f04220e240fb80e31d2e086460e8223007907ee0fd82238bee182466c41fb99a617e468941ef80be0414128825503dd07de06b845303d209a434f8e97041d041602f8291020907ce14b8c6f010d00f664d8c771a262ff401e8d0a80f718142fb8d1680bf017c03d81d503d20a2c0ea41e78ace3c4a0eac99d0d5e1aa44cf8ded1341017e03d805f060207941c284530e6d01ee0eb81d500f630742fb874683a72c2457f81d31661017e02f83f31bda153202fc10504a2068c0f3805f03df035c09c41e783b6068c28381e70c1207460e88c8483d33214654827119b1079e669841d1935076e0f48c8507b233520d1c1a30ce63212082c105046a04e20e2c5cf060906ee1a38da6820b041409cc1bd1bda04d6251871880f7328463e81d319f500be1f08088803700bc00d813504ae096c0e2807b03761d5c09c407b838a076c31a802f026a096c00d807b03fe07f44ec81dd831e138c61f407b805e071409a825700361d5c03d41db805e0ac20e2c02f026a095c00d87590d7d06ee0fe838f071219940234135805e04d400d81bb00f600bc00d825306ee17fa0ddc1ff03b9069e13182f48327160c2c585f1194a14d209ac01b026a01ea0c8c06902e63a0a0bac1f319aa33240fb8b6e82733b340e240b783ce31945b781ef19a901ee01786be80af1c8c4ec40318c9606ec5b7402f803600bc018820100ae08c42c48223019601ec05b40cb8dbe057a03dc031003600bc1188201040609ea037c3d316a1015e00d803104061d42018c01b005e015c018406d8b062bdc037877e806300c459c8b3b00361d442c18af7188601bc036807a8063006c017803100af16243ab822280631d4400d819100ae00c203dce2f02e9015e00d802f18862bdc036871704620eac02486390efa136c35c40498b063a22018c5ef171100be00d8031005e09640fd85890392003419b40318ea2006c017825903f6) (q (ReplayFast.packedGroup 6 0x190433382bd0d3a00ac01e85b5008a173c0ec813f08ca19ec04b8e60807b08140fe86d30b6a16242f18ad5010e025404f40318002001c031801b00622fc40498af70a7a00d2018c001000e018c102805903fa00c40c985350d6e0732018c0070002006c00a833103ce07f40cd8251010e16ec22d872319490056031820500b200dc0fe819b0b6a162436983470d6e005404240078086000400d8007009200c4123801b0086001c0008049006201bc04e8bf31dea2b542a64031808e0a4c05b8300800f006c01e8247003600f4000819b00de16d42c485e5165e001c2f18667057a023c018845b082e0232037c01b0476010c000819b0662069c0e289fa800f006c01e8043000216d42c485e30296199c15e8007049a085a003c5b50b12178c34c8b2f03363a840038e51006100f602180010336006c05e8ab10cce0af40b0806f007a025622b845b076e2ac428685cd03361624046c1d908ca18ec135849e80c313140c540438002006c030808d0526025436d81350086011c11d81a6812b066c30680571d9e199c2da85890bca0ad40e481e7044200743ba408d80360254123808d006102560b0808d812a00040cd80c70035018600d80cf048e006c000808d00c20382046c0cf003609340468291042d023600d81e7047600040cd85830406168c1c4838f08b6035406b808d0b6a089206bc35901c602440d340cf82c2006c00080bd00c2066c063c5cf0b9a3bfc56683930aad01862af8af7003a173403040bd8522011a05bc24103d5027e0638ba6806b066c0f380350e461db204ec047049a02da04ac001040a080c2d1845b0061023619880010036157c2c1819b0b9a0892033c1eb1de9016e02d8c7c80c3066c2c185a90986082a02dcbdd04ee318a02bc05b0f1101460ba8ef4808b14dc0824043833616d42c481a906fa152a01ac347006d000600080430036014412680350d12153412381da806b006c0008051049a010c01a8247008a076c0d68060808b006c022804300020144123860d0c6a093401a85b50afa1b1426185e5011a02540338d8f000e074c02b408d849a018414681d080c308ec06b899d0d6a2652028c00100860a4c02840578ffa1ad440140518002010c00d80510d1204042a640518002011401a801b0c1a015c1628e630992033c31a85b50afa1b1400385e5098610846c7817703721a2c0284057803600d4022863500ae14c42b585670db20944159848b159a38ca02bc4c900ae021c022801b006a16d422b8acd0bbe06ea02bc0350036000426485b50afa1b1402b80d5068e0acc6d485e480af307402340518dc60942000c01b00a2091c0288043008a00d400d800100c208cc12085cf1cc6027404f808d008606f401a801b1cc608cc03e81b70c0a015a04fc6351b1600dc1e789d90b86188c2de8ee3002a1dd204ec09d0c1a01f4046cc4d0c0a313a030c00100a2073c0218045006a006c11982410b9e027c04680bd037a2db43028060817b03546c58037079e170c3118e0b156a1e9a04fc01b00a2010c1198001008a116c0468081079e06f40c782c0811b006c0288241042600060288043006a006c106857d18ae0004119841b011a02760de855303e6078a046c01b00a200d42be8c570002106c106804503e61832000c051003600d4106855f008a010c0b082330afa143422d85a3037a0004139806f0d321dec1b64051806a023405e808d019e006c028824d04aa006c028823b006a16d40218045049a023406a80d7037a18d42d1820f1e8e348c0e58346811b011401a808d0bbe115a046c01b00a2010c02280350b6a398c22d823b01ae06f44048635159a168c36c81cb0e7501460228035011a027412880510bbe161412e808680a30274128819d006a02340988b27013e011400d80350b6a0764028863b1b7a3a52098c08d010d02f62be80ce813b027404680ce813b077c046c035011a398c0238c1d042102360cc8043008a006c01a85b50472115c731845b0bbe035c0de88090b460d1c0eb40438086011400d814b070a09043a681e480c307c464d40438086006c0308035011a353c067408d808a00d456a808d0da6006c01a857d00c23a840468045195a0e3c38a820e811b011401a814b0d32010c656864515aa3c7400d81990ad609340468087017e1eec705821b08ca1c7433d8289013a1bd2046c01b049a010c0ef40618086011401a801b00c2033c31a850d0b6a15f436285e5195a191426183b70abe0e3c32d82250c52004c4bc80bd1b8d018602286350086006c01a85b5194a079c1c4838f06b219140308211041e15f411184c904490186021804507120d64322801b006a16d40f3838f0332093411285df1e46021a021c03508ae105c20980450bbe398c22d81af003604ec0468389071e0d6434c83530086076c10481a301ae17a4007802301461a5c34c850d0b9e34c408384651b12062c262813107cd010e01a8457082e01142ef8e6308b606bc286801b0332093411c80d71012011c698804300c20f7c1a541af803600d4022813b011a116c1c4838f042a0d6438a41a3933e1abc4ce408d8b6a15f40468ea10bca0f8420d820f049a011a09dc0450276317c1c48613071d04ee022849b003600d42da855f0afa179420d81e90d860f841ee8ad5035e068c1048b970c4604ea104c19d01ae1fca0d7c199035e) (ReplayFast.packedGroup 6 0x17404580c1000a20a44128a3b015201ac2288cdf007a1b4433e862517a2382c2f78bd280bb10ac002847500ce050c03886fd1046209c5b1806b0dda1bbc22887490a521d3c02e8a3880b7001451d894d145a065c4eb403d9d4a290a005c047000a015c186800b0312354c7608475063e00f46d988a28017011c27e80570cce0014284830d043a00cc00584b50116016c16e80051476228c3b28a3880b713f47518005147628f402d89d700920caa005c04700ae199c10e831b061a11d437e800b000a290c03088a28017011c23a806302060d7402b8667043a0014019831b09fa0c347518dc500f2002c5eb8049809228f203cc0630cce087400284fd0a1216bc3ce82a90282056c37687271446290c09588a280e3050c0028aa90152111c5b186ef0dae38fc500403d800a25cc0c48889092200f425e82ba80d300145164067800a2532030c005092229ec5358145021e0b54170405f828e05aa023c31d00ae018418d830d008e017c155864d1211017e186805700c20c6c023890102c610ac4848473031218d433384bf045e142427e8e210f8623e40268f4f00bd011e03489011b262d9c27e8667121223f447d88831bd6019c223828f06421744473804706fe23fc3998ea30ea6386c48140699b2623e2030c31d0d6223f202fc667119a240c47388fb028e120a02cc39b09ea018202bc31d00d20014522805700be11cc0c48f3900be01a402b80710dfa11cc0c48005061a0164026831b0c3228fc0028a2d147205142978d5116c501660028a2300b22532038c05700d2001427e8ea3063601c4186806a80e325cc53e8365154d01ae0028a3d0f0e253202bc05f00d22d9c035824f16ce001418686fd147e018c002805680d72d9c02f824f00f201a402f835d000a28fc27e8ea300e62d9c674842b000a12fc1868063063628f405481570dde1d3c37685290dd21d4c22e800507de352420283990b8e174c301840b0cc20ebc23d807107d211c42cf859b0c321a043318d7500d6051442540798dfa01a2037c005147d019e033888280d3242c35588fc80cf0b3c47c4063800a03d4451406187620ffa02fc31d009501762c984af015213e41cd82650d8214bc201840101ee03cc1d983b50c3a186c2e483f080b702a4374874b02ae3aa46a440598286097a025c04b1486012c3518a4480af099451c404b800a2424002804a80a3051c48c404b8d4e242a024c0b313ad011e167810f06421d02022c4a701ea04a2021c85f000a1f5201ec971000a234201ac447089a2a72019ce191a4d00c60a18966803701d403c88be802b00545cf80d3180d005606680c5179d001e0038bb5019a2e62003c0c501a62f9a000c001002a00c410082930002001c00a8031040200ac3af8bf10b1a2ec417c801b04661c5c4fd8035007a0d5403d80331a0500f605f8ebb0142108a01ac001000e0054018820100561d7c00d8ef500d22ec401e8bf104821c5c22b845b07be00d4282403d823e04646ee8082806b2cd457f81ed166100c60188015052600c4003801b002a000401a803d1562199c75386410d3a0a5403e82470b7d00f6000803503820054003801b0e2e066c01b81e70c4607ba01ac001002a00c4003801b0e2e01a40af81cd0b161e24558865f156204e41198247159a07cc025820700f600ce6898275197500c60188007002a000438b803315fa015c0338001002a001c0198d910b162bf41978031003608cc38b8d6f0cbe07ac26181d5048e116c025843d0bea02a410c403385220052018c05f002b000400a800715fa015c00d80310066364429e809300d22bdc01a8ab0806715a401e4031800200540038afd00ae01a457b8031002a05d41f940318002001c00a8afd00d2006c6c8832f15ee015c2c58051006e1a0c32f86790cf6357405c40158002001c00d8015006207f401e80691562199c0198251008a3a5a019cd3900861a42018c0150002001c03480331d0600c45588667008b087402240318066000400380691d0600c4341805c808b057c32c404381960b32019c007003600c41288d390002005403485cf00662ac42f680cb0ab20322019c0070002006c01882511a7201a47188e34806307dc00a8001000e01a400d80311562199c0198295008900c600d8001000e07fc2b5806903360e3c1c48f2302da05cc018850b1bba02e40748043014200cc023868f0d96118429381070b6e152c3368694808f00cc22d806107cd01163c48ea70ca1010e1ab86510f1100c62da85890bc60d5c0af4015800200c4102801b002a07d201ec38902ba0e3c0c882508063001c018805d0d6e085c00d80430c1a00f2021c00700620174000801b056a010c6f6866706c216d411080e90305010e003803100ba1adc10b801b007b024422d81fa80630004003806903fe016400d8031049a0772018c06907120e3c332819102e609440ff8059031500ae5f8858b00c62bdc02c8766800f0004003802b04020be402b833100c62bdc049801b048208cc01a8ef513f6016c0f081ed048500ae000800700c600ac5f88af70b1207d2015c0310002066c00d802b066200f40e28ab0807b00ac003800103fa081401e87891d9a162c779403d800e0e3c1c4802b0062006c4fd81a70476021c35c845b07760204386402b800e00040fe82050062018c0cd801b0b6a16243698b2f0bc6)))) (q (q (ReplayFast.packedGroup 6 0x2de27f8e9c814f392418e8389063e32b478e80b680cb0c7405384fd0e42019c675815705220c5400b8159030a354c6e280dd020601920acc1590d4625644f083cb14a105664ad8a53032e278a0abc31d014e019c1c78389030a0c7c00b84cf02ab1a8c07240a7814e0c741488e49195a39240a58d1f063e0e1432484ce814f029c6568f0d008e391a053c0a7063a0e2418f80b7899e1abc4ef89071466293c0cb8956814f3c7439080571c6227ec78684ff000224bc05b86a307962afa047c037037e1cfc717808e80b7067c15b80a700b604b209fc95b116215e4485413b897e13f418e838906d637b40338dd70e52362c0098e22827338bc30f413789c213742c08d74826304c4485413594660fb45274131808e297a08ec667063a1a1c3948d3082270a2c49c40b794f22b0408b8a1c80db131c336831d07123afc05b8f330c4e08a4119872304161554183865f09a2044c405403b87120474148806d014e00ea096cd751cd504ae06e8103182504a614684e6824b12ec2b88e731be60e7a08dc895022e229a082c38904661202080c5f1038d03a6044810081bf25e407480de82030b6429140fb80ea148206dc0af089e151406d40f9839e0b4c14381b319962b3425840f793be363437c8711093628cc0a386351c3a05ac5248ca5079e26c41ce859105a607e202ac2a31dd2015202fc8cd110623ec473805f11fd03ce2ce8ed681cb256c1d689e281b7113c06d4057862e015a06ac5d501a9020e169808281c318dc2618bea808b133408680450df1027603a8a6105b20272022c7270089035e04488970b562dea06ac34105020d0a040c4c7010200dc32d8b691bc9034e0f2838e819f173469887230d250336086871f1a7a0592049ca27115a16c44ab404f88c212e427f86290ff21e0c29384770d0a0c447338ec7009e34c426e8e0701ca024a010c6a9120d004e0108013015a1322065c94b13aa1dcc51740c985ae1ee2063c66d1e6608e4183407b809e01ea062c5cf046618b414f8302816f0c5c3908e65062102861dc83bd08a9027e253812c813b278c53080af096634fa032c0950531005e72e8908801f008c00b800f003e019204dc0e90db5025624c89b30b2e292a032cebf01f10006357809502960c7c56a8f1d000203740328a35089e128458184110ede04446b280c480cb0004032409580020272024cd231e6a0c42000c0950092000478e80dd094201fc04f844f0d522e2c4f1409580021444023818b1ea2012478e80dd013e1aa445889e3067e0252000c0dd0092050c000860d063e025409e80af02ce35943b7844f160502560a184a1021a02546bc40018092050c06e84a1000238dc04d84c7063a028430c8d23006e0c4431b8e2f0b9a20b4415820a8143113c141409b8092011c288818b063a02dc35483db1161025604d83a6800301240a1851101420c7400081550d52278c22780af06720a2c06c404981ba025406381230091031e04a8ded0ba2011c4438c910cea188c09e87e50fc61dd4145823c812b011c04a40c5899a27b205bc31f0715026e07a86f70df20bdc393815880ff131c1a786391c6204646b7812705220b242c18af70b52145403f40958d52256a040cebd013604da032c6af008e2562024c047110e03d44a8844308320a0c4a786191e85011e023806504f9011e02389e70129011e023806500d1011e04a8065008e3b2413e4047812a019400282790cce08740328081022a0014263860d0c6a011c7928ecf0526288c4eb89a7051606cc6b68b0702e6363c0248bde808f0514002804709e6144455185130ee2355417b8635147e275c145845b0a4a28ec1d2846d01522d8c5e68cdb0c320c341894095810e0196656806481070ccc222406580ca0a4404081810189019604e8083010233940c081150a1e131c1b9817f008202dc071809505fa3bac1c3805b00c9031618e838e80cb1aa414580c50702079441f883d078e01ac69880650621031661e8c2918760abc04f40bd80ca0f1a05bc08103020dba04ac50f065e05e473e40938c6e366a041c355010233940c0811b081a04547a9817d071a0a446c840818a220014040818f0a1e13cc45180950cce0a142748a2d1446051408780830066092c51c809309fe12dc51d808b18a9024e0028103147e018c6044083895a00140418092812b001404088a30a222ac404180950a3a28fc51d831b0a0102560408005114614445588083095a28b40a280939c6e28ea040ccad01260c64040809d1dba025406e4093813a0204256824f01ba03d405081451c6e024a050c6a9146d027e3548a2a813b1444722409581ea1404049c6a914a5023e261861e810332b4040408d888628ea043c0051d55020e00280f101ea145a040c6a9116101f62ea8341085e33ba03dc78f078101e673a841480b310b402c403385a200ca038c4db01f501ae334822080cf002c3754061851a0f3202ec4670249016e31b8d2080af0d441c44047894212a201ec1430211002e18e804700ae002c01e8b67063618341b18057008e002c01e8b67043e016a01ec473097e199c31a822f19d237ac30684fd000a14240c48e5502de3b2408186fd007a114420983a500de13ac031846515e61dd41cd885a807b1bf43338deb0ba200144eb8a3d0516103a005c00b0982011c28484fd00ae199c1868b670b4e) (q (ReplayFast.packedGroup 6 0x47c04782c91e3e188c313802b002200ec38d865f0032130c4b780210262011c45689df1466172c2ea833b171900460068639001e0d5408f82c902920a4478d831d0cda05345a280170d0e0c246c88afd09aa0924070858d1be1001e0018291001e32b4006831d000e013c06e80210262011c45689df1362027c5134007863a000c148800f195a143c0068181022a0dcc0bf810101a602046e980411dd602f401280488007003c656800d063a0e3c1c480570d0606140c0817301c6013c06e80030c320e3c0c081850042011c09a88ac80071b6c01b8311056638bc04885cd0d72109c00987230cb6130c2d2802d0436006400f8011045602b40428003000e005413b8b9c805b01ac63780210262011c242812919b9009641e86a91069003e0128ceb063a003402780dd08e613f425f8509008a026c017800f005a18e437981270cbe1864311859100760c7c1c2805b00aa03840798583058e042c02984f7007222544438169114900b6007802f004a011404d8ceb063a003402780dd097e13f41b5813b052200b430c805f112215e449b405f827e017c44f889501aa221a02fc4f71c7a00e607a80fa805b00dc5a586851c5e310c09b881b0f56201c40f80830fed003e0128045013633ac18e800d009e040c27e8d77097e11cc33687210aaa188c31385cd001e009427e8555001a1c8431186190cda00bc022809b19d60c7402780dd1aee10ac23984bf0a1204141c28013005a00e4029c8910a6624da01cc039110e24e407c8948807314cc08d402f804a011404d8ceb063a003425f84fd0a1200bc01c86390de6049c32f862300760c7c0294055802604b2029c7c300be03840964039805e0094022809b19d60c7400684bf09fa0dac09d8055052201ac01c862700a618dc070865f0272220c47d88f911ce020c46c4053838e04b43d287c70f961f0404187be807300dc188865b1c5e17343e18722805f0094022809b19d60c74006804f020613f46bb84bf08e619b439085550c46189c2e6806d001f18e4718834f0cbe0a441238241002e003c01c802f00a6053c090406d804a13f42aa85cd001a1c8431386230c3219b4022809b19d60c7402780dd1aee10ac25f84730a1204141c28013025a00b439180e10cbe1644038888311f203e44734045801a11cc78e8ad502960e1409d4025801a0c74012804f03160374069838b063e01b41a78079000222b44ef8a3312ae01d4022406d863e037403c800101250096012800d00da022403e8edb000212740ae407d81360c74006836b05ca0e24148810100fe0004314803706220124048883d103601f4403407f94be255c51389b101aa277a036c00d004a026c76e807f00da0254044402d8c4619b4016409580020c7c4ef80e512ae0f2c5274089804a0082016c0f31a620d1c47882290616095c129880b03560ba2010c021121500960a5831f15aa003418e8ec9004a0e14069802d00f20004456895701ee289a03cc883120e2334473807501b500b60a5800d1d9200b4000815e805b003456a802505223b3c0a583851e3a0b946f6867500d6037c091813d119a0bc424b4025801a2b5476486351bda199c0a58f1d063a0e3c009818b0246131c17286751922317c03580df0c3216441a6811d09a619ec1bd80250b46116c2d286451c1601e4000802d027901e61e480790d7602c405988d480f32fdc5f782af17c500960068ded1e3a0c74012870105fd01c646f85f508822372032ccc90c9e335200dc14309ee02bc266832d01b1005e11983850611003618e8065014e33ac27e8071052202a400b8079013a00340c280d31aa6371406e81030192022400d80f5012a2d32006c0a9001a005c0ac8314813b01e418e8065014e01c414880a9002e13f4675809d030a034c6a98dc505b2037408180c901ea126460d409d80f201c414880a9001a005c18a8e4b0d46051404e89b480f3029c67588af0152029c6758e4c801b02a4053848f001a133c5308959068a2782006c079019601c405384fd0aaa08cc2e685cf0b8e02a4247809b0cda0a446758065063a033475f800f06063ccc1848e7f0c22101c06281411a6200346ee878d07ae02845b082b91c96035c16c8efc81af039c75185ab012a2fe406b40e78bce04cc03a809d090a2df2066c079014e01c414884fd19d60c741c280d31b8a03a203cc0cb014e02a42478ceb1c9a01e2065c017015301c414880a709fa0c7456a814b1bae347c767838504820f1c06940799192226c46083cb111901c6038831d07120c7c053838f030a133a038c065014e039c038831d07120c7c1c7818502a901c630c831d071e061427e8ceb0a122b543338071110e2524089895105aa04ac05484b501162eda038c31d071e06141c4831f020e032c0a28ceb0cce004c27e87291bae071403885cf0b8e2b5408d8579019a037425a878d0a4e31c46988e0b00f20d342c482150265046e08d889e820f0c741c4831f071e061478e815481cf005c18e8389063e029c1c7818509fa33ac78e86670e52375c00985cf0b9a1e1447d88cd11ce240402f814706523a8c48140718a12040c0d280e70f1a01c408340a79c92055c0538291063a32b40a58d1f02b6057e18f815d93be255c3b98a4e82b70c740a5838501a60a4456a8ecf000213fc6eb8241078d055e7868cad02960c7c48386af099d) (ReplayFast.packedGroup 6 0x76017803a8033007400c802f0d5e00ee0018a428047000c520401d8006007200cc003005e2904017806f1d92006400185608033000c017844900de37b4263804d00f61bc46f681950046087c31a8c570cee006401d805080f7000c31a80131a4501be0018024809b0034026406980063b24521403b807601a2000c03b0001018601d855a80a700ec29340518076375a027c03b183100c601d8ae6803f00ec5c140138076009433386350c1a0c7c0068deb0c46189c01c801309e201b40028047003e00c4024894d009716b47564049800a28f201bc037124900ae312862b005500c602481450061012602888ce80333b44286800d00720a9400c80eb1c0500de3578926804b11bc755800b1249005601d83108017002c04380051481002e03d804b000a0094006806f147200543138a3b00c2002c4d34015801a014a005c4fd097e002c07980490029009627e800b009600dc2cf859b001a0094024c623009100de02580e109fa12fc005800d0cbe00dc31986270091009625f800b004a013c188407b88fe012a03cc43b089a2a7a03ac5b5005901060398667001a12fc31a865f0db237ac1a685b5008101ce00585e080e3175c00280b080db00bc47e406b8006007a017c0050d6a241c0358667001a00ec00286b1121213f40338ded097e1a1c2da86f1005d01ae00286ab1215004e27f8012800f0c6c003406989ae1362032ca9f00ee22f202fcaa5000a24a202ec927008e2aba022c4c30089016e2858eb88023110c21c8011088610e4553404d9bda17742ef802f172d00ee005803b063a007201dc31b063a1ad413c86b5063a013451f805b00ba00ec522833d061a23f4279878301e20a9c22f88a301da288a026c05b00ba1ad418e88fd028e1ad4186817b147500ee35a831d00ca228c02e805b028e3b2451f805f09de1284306831f001a042428981110ede288c6b2804d02ce275c3138623016a00ec51e4065863a1ad44eb805b063a017435a833900be0e9c47e405f863a1ad4046405b80b6011c35a831d11f9017635a831d1459016e0058957063a1ad44a6405780d223ea02aca7f000a246a029c00b0029013e3348679008b173c0224001800202da024c0010259011600080ce80830004105403f8002071201dc0010ee900e60008e0a805f00041a3402d80021e12015c0010a9500a60008028804f25cc00288d2804b002c373400d80060032011c5311cdd007e01f88e6803b29040028906802b000418881e709fa12fc2bf4001800220ec503802507260054659853d000212d427d80730f1a11440d08d5318e2002c2858397004e0e54011801d08ee03fc3c9812f16c2007c333852b1b561a1c71087450172073421486990606031c119821104fe01942ca87ff06f23332012c0c30029008618f879b0559005e27e8ea2802b00542a185470a9214f429b84ed00421a8c00b84fd0e5221da010c00110e9007e35186b110d1005e00088750d62218200ac5370a7a00042a485470a8613b403984fd1d46002c0018015000a219c42e86a3087e21a423a866700ce1a1c30c85c70ec1005600087df0d621f42000c5430a8e152429e853709da000c00a87d1000211cc0c48e55017500060008473140d000600b818707261fe441b80010f89005e3e28015800a20a2009c6671a99002632081191b9a0022008c0051259002629580090cce13fc23084bb103a1904286821f043a1e240088d5b0bba004c02e81528027199c27f86410f1214ac23084bb103a002406080110a1a00540da811906be190429584bb00122b54333821d002606345c740118bca0edc008401589fe1a1c2938e128027199c27f800b0d0e149c0608e130f11004625d80c1064a152a007ca81000a2472006c825000a1f0a004c00f0012118425d81191d6e000c00685090bd9003e001800908c212ec08c8eb70a0a14342878367017e0c9c5748aa10bad00360048643097618a43494009801a00240018292801b0024321853b023207040d882c7001a0e143aa8ada801b0464007853b0c860704163800d08963a042a085ec801f14ec08c81b10c860704163800d08660d6c74087831561003608c84bb08c2141425d84550b4d00260048643023212ec27f8461001a09140e08583024a268c007865d0a1a002c77a400f8a1a002c3148ef4801b002400581190c8614ec16482c705e63a0456d8383175e00243218119059214ec16382f31d020042004c00d09fe3164004846109760464321849f077e003429f853d0a72003c12d8253013200a407782ea801f118425d81190c86091429d84ff024a0b1c00780131d0219b404540138232004623084bb1d6e002427f8712801f12ec08c8461048a190c16381b1001a14ec29c825705f602aa006c0030976118408c86430a76002427f800d024a09340e08011058e18a40098eb70b021c4c14e8e811aa617b2006c009023212ec27f8461001a08ec00a839f001e0ea200ac00d0012046425d84ff08c218a433c8013012e3adc68d87128027000c009400d8006002427f8251002218a433c800d002714246254011823212ec27f846108f20e7c03d800f983e3ada006c4bb08c2046428280a50c8614fc29e8eb7093e13ac38983bf01460b0a004c11909fe12ec07e8eb4800f0544113855a8007000c148800d001e3c6c656850f063a001c31c800906aa))) (q (ReplayFast.packedGroup 5 0x17342e38067001a000c2ef802b08ea00bc00cc619087e1d82009c0010016087c01e400f8002364c00540038006001600883a108120004002803b09fa002c10f80471b26007c01380b5000e008c01b810d086a0052003c6670002190434d807318ae161c03386191b26087c0108041003a142408c84c118d2002424f85a71e4611d42158031094a0a2c00d4001801e00442848019001613f403380730cce159c2e6803308c212d43c68053001a011c000803f005a00e4009858705be127c3fd800700c2053c22a803703860e8c01440338016010423a804900ce01cc00a85c70c32001401a87610065012600b802f022e0e84012402f800a00ca007c01100320014005800f16ce005c024804b00460e84017404980e6019c2b384bd0eba11840068047000205c41dc80488097043c03380410c32007414d84748033001400c40498a1a18fc24f4025804a001446a404780e6019c2b385af00ea1e72011c885000a008a001c0030091002e001800a808b000c0384043800601b2013c003004d00f600180568043000c0104035800600d201dc003008500de00184888067000c51d402f800622f2012c00312e9008e00188ba803f000c53e40198006288a009c00306c5003e008802f00822d9c00c8475001e00540128023000601e403985c7008213f466f8b6700ce199c173850d002a37f422a85a70a36121c246857b0b5e1e240b785d109d6004c1fb80d116ea2e4400f82ed13dd009600187b10f9e18c4021402396ce364c001804108ea019c039856709fa199c173850d007e00e423286110af6040c019802300c6304402782ed182d008e00188fc8033019c03985670f1a014c0068018801f00bc00a800f00460afc0084023800611f4249400f800624640238055008213f46c98067001e298c30c8793116a369431085930f3218ba00ac003004a017c0118015000a24ac0208010804b1ac400a40238d56005200cc03f0072115200ac0031471004e001807700ca016445d4011805e000c520800d0006009400c8011006e130c0268003004a004401b891f088623a401e8019032a248401189e70026011400a402380063b2416d84a10c6a110c33384cb119d00460018025008e008c028860d063e18d42798667002200ec553802713f2050c02540518032130c026403b888600ec0018047129900ee00180250046183418f801909863b2431a84f3007a17443338143007627f4025804d155500ee279860d063e050c2d68b030ede1d4c20580030032130c02680488047008c01d403d8006008c01286670f3a37ac753831f006e2aa402e8a6d088601a44bb8111007a11d2011c6af0045) (q (ReplayFast.packedGroup 1 0x169c23a8005002e016c00a8465001900160018001167e004c0078005004a0114003400d8072006401d40038082003c27e8037002a0004320878900e6) (ReplayFast.packedGroup 0 0x10c035801100160004320804100ce01cc2e385cf0f12000c08c84c10012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23323 : (runProg 6 (evenMask 217) (s23323,get4 s23323 0) p23323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h26 h56 h64 h72 h78 h86 h87 h90 h92 h102 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23323 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4280,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1021,(R Z5548 u87 87),Z1021,Z1021⟩,⟨Z1965,Z7141,Z1965,Z1965⟩,(R u64 (R u56 Z2854 56) 64)⟩,⟨⟨Z187,(R Z4905 u78 78),Z187,Z187⟩,⟨Z1173,Z5714,Z1173,Z1173⟩,⟨(R u43 Z2222 43),Z7492,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨(R Z507 u78 78),(R (R (R (R Z5119 u26 26) u78 78) u90 90) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1507,Z6326,Z1507,Z1507⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7769,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3489⟩,⟨⟨Z809,Z5292,Z809,Z809⟩,⟨Z1653,Z6849,Z1653,Z1653⟩,(R u113 Z2604 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4428 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1065 u22 22),(R (R Z5587 u26 26) u90 90),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2041,(R (R Z7297 u16 16) u92 92),Z2041,Z2041⟩,(R (R Z2972 u26 26) u62 62)⟩,⟨⟨(R u65 Z233 65),(R (R Z4980 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1301 u90 90),Z5755,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2243 43),Z7536,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u107 Z558 107),(R Z5150 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1573,Z6442,Z1573,Z1573⟩,(R u49 Z2491 49),Z3581⟩,⟨⟨Z883,(R Z5339 u87 87),Z883,Z883⟩,⟨Z1756,(R Z6901 u16 16),Z1756,Z1756⟩,Z2669,Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4472,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1134 86),(R (R Z5612 u26 26) u90 90),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u8 Z2062 8),(R Z7337 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z5033 u102 102),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R Z1407 u92 92),(R Z5831 u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2275 107),Z7602,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3325⟩,⟨⟨Z618,(R Z5229 u87 87),Z618,Z618⟩,⟨Z1590,(R Z6721 u92 92),Z1590,Z1590⟩,(R u113 Z2515 113),Z3637⟩,⟨⟨Z971,Z5379,Z971,Z971⟩,⟨Z1833,Z7001,Z1833,Z1833⟩,(R u113 Z2720 113),(R (R Z4134 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4560 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1151,(R (R Z5651 u26 26) u90 90),Z1151,Z1151⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7412,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u1 Z414 1),(R Z5083 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1437 u26 26),Z6078,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2323 109),(R Z7692 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3433⟩,⟨⟨Z724,Z5252,Z724,Z724⟩,⟨Z1617,Z6788,Z1617,Z1617⟩,(R u113 Z2550 113),Z3712⟩,⟨⟨Z998,(R (R (R Z5518 u26 26) u87 87) u90 90),Z998,Z998⟩,⟨Z1882,Z7086,Z1882,Z1882⟩,(R Z2834 u120 120),(R Z4188 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4372 u26 26) u87 87) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1028,(R Z5558 u87 87),Z1028,Z1028⟩,⟨Z1996,(R (R Z7178 u16 16) u92 92),Z1996,Z1996⟩,(R u64 (R u56 Z2860 56) 64)⟩,⟨⟨(R Z192 u72 72),Z4927,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u8 Z1209 8),(R Z5729 u102 102),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u107 Z2227 107),(R Z7512 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R (R Z5124 u26 26) u78 78) u90 90),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1516,Z6366,Z1516,Z1516⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7773,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3496⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z5304,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R (R Z1673 u92 92) u128 128),Z6853,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,(R u113 Z2614 113),Z3825⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4432 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1077 86),(R (R Z5595 u26 26) u90 90),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z2048,(R Z7308 u16 16),Z2048,Z2048⟩,(R u126 Z2984 126)⟩,⟨⟨(R u8 Z262 8),(R (R Z4984 u26 26) u90 90),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1306,(R Z5765 u102 102),Z1306,Z1306⟩,⟨(R u43 Z2247 43),Z7569,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨(R Z587 u16 16),(R Z5162 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1577,Z6458,Z1577,Z1577⟩,(R u49 Z2497 49),Z3601⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z5343 u26 26) u90 90),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R Z1780 u102 102),(R Z6927 u16 16),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R Z2677 u120 120),Z4056⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4512,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1138 86),(R (R Z5620 u26 26) u90 90),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u56 Z2066 56),(R (R Z7357 u16 16) u92 92),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u64 Z3063 64)⟩,⟨⟨(R u8 Z357 8),Z5055,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1411 u92 92),Z5856,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2299 45),(R Z7643 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3357⟩,⟨⟨(R u109 Z657 109),(R (R Z5235 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1595,Z6742,Z1595,Z1595⟩,(R u113 Z2520 113),Z3654⟩,⟨⟨(R Z985 u87 87),Z5389,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1858,Z7006,Z1858,Z1858⟩,(R u56 Z2737 56),(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4588,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1155,Z5660,Z1155,Z1155⟩,⟨Z2155,Z7435,Z2155,Z2155⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u65 Z440 65),(R (R Z5105 u78 78) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1467,Z6140,Z1467,Z1467⟩,⟨(R u109 Z2327 109),Z7706,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3451⟩,⟨⟨(R Z749 u16 16),Z5262,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1623 u87 87),Z6801,(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2554 113),Z3735⟩,⟨⟨Z1002,(R Z5526 u87 87),Z1002,Z1002⟩,⟨Z1887,Z7109,Z1887,Z1887⟩,(R (R Z2838 u87 87) u120 120),(R Z4224 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4402 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1037 u92 92),(R Z5566 u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2021,(R Z7217 u92 92),Z2021,Z2021⟩,(R u113 Z2928 113)⟩,⟨⟨(R u1 Z200 1),(R (R Z4939 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1238 86),Z5738,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u107 Z2232 107),Z7518,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u43 Z531 43),(R Z5131 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1540 u22 22) u26 26),(R Z6410 u92 92),(R (R Z1540 u22 22) u26 26),(R (R Z1540 u22 22) u26 26)⟩,⟨Z2435,Z7783,Z2435,Z2435⟩,Z3510⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5328 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6869,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2628,Z3845⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4446 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1124 86),(R (R Z5602 u26 26) u90 90),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u56 Z2052 56),(R Z7315 u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u8 Z309 8),(R (R Z4990 u26 26) u90 90),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1365,Z5782,Z1365,Z1365⟩,⟨(R u43 Z2251 43),Z7583,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨Z596,(R (R Z5167 u78 78) u102 102),Z596,Z596⟩,⟨Z1582,(R Z6534 u92 92),Z1582,Z1582⟩,(R u113 Z2506 113),Z3613⟩,⟨⟨Z936,(R (R Z5347 u26 26) u90 90),Z936,Z936⟩,⟨(R u43 Z1789 43),Z6955,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2688 49),Z4082⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4530,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1142 86),(R (R (R Z5629 u26 26) u90 90) u102 102),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2080,(R Z7366 u16 16),Z2080,Z2080⟩,Z3076⟩,⟨⟨(R u8 Z365 8),(R Z5064 u78 78),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1420,Z5994,Z1420,Z1420⟩,⟨(R u109 Z2313 109),Z7653,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3392⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5239 u26 26) u90 90) u102 102),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1601,(R Z6770 u16 16),Z1601,Z1601⟩,(R u49 Z2526 49),Z3677⟩,⟨⟨Z990,Z5416,Z990,Z990⟩,⟨Z1869,Z7027,Z1869,Z1869⟩,Z2787,(R Z4152 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4628 u102 102),Z141,Z141⟩,⟨Z1161,Z5675,Z1161,Z1161⟩,⟨Z2178,Z7440,Z2178,Z2178⟩,(R u109 Z3145 109)⟩,⟨⟨Z459,(R (R Z5109 u78 78) u87 87),Z459,Z459⟩,⟨Z1479,Z6202,Z1479,Z1479⟩,⟨(R u45 Z2331 45),Z7718,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3456⟩,⟨⟨Z756,Z5268,Z756,Z756⟩,⟨(R u64 Z1629 64),Z6823,(R u64 Z1629 64),(R u64 Z1629 64)⟩,(R u113 Z2558 113),Z3759⟩,⟨⟨Z1006,(R Z5536 u87 87),Z1006,Z1006⟩,⟨(R u45 Z1899 45),Z7123,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u56 Z2844 56),Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4420 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,(R Z5576 u87 87),Z1042,Z1042⟩,⟨Z2029,(R Z7248 u92 92),Z2029,Z2029⟩,Z2946⟩,⟨⟨(R u65 Z226 65),(R Z4973 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1276 u26 26),Z5746,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2238 107),Z7531,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3255⟩,⟨⟨(R u107 Z548 107),(R Z5138 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u126 Z1549 126),Z6426,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R Z2484 u128 128),Z7791,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3540⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5332 u87 87) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1731,Z6888,Z1731,Z1731⟩,Z2652,Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4458 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1128 86),(R (R Z5608 u26 26) u90 90),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u56 Z2057 56),(R Z7329 u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z5009,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1400,Z5804,Z1400,Z1400⟩,⟨(R u107 Z2271 107),Z7597,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3318⟩,⟨⟨(R Z614 u92 92),(R (R (R Z5222 u26 26) u87 87) u90 90),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1586,Z6586,Z1586,Z1586⟩,(R u113 Z2511 113),Z3618⟩,⟨⟨Z958,Z5362,Z958,Z958⟩,⟨(R u107 Z1818 107),Z6973,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2713 113),Z4104⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4552,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1146 86),(R (R Z5640 u26 26) u90 90),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R (R Z2100 u72 72) u120 120),Z7399,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R (R Z5075 u26 26) u78 78) u90 90),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1433,Z6007,Z1433,Z1433⟩,⟨(R u109 Z2317 109),Z7657,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3399⟩,⟨⟨(R Z693 u16 16),(R (R Z5244 u26 26) u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1608,Z6779,Z1608,Z1608⟩,(R u49 Z2530 49),Z3688⟩,⟨⟨Z994,(R (R (R (R Z5513 u26 26) u87 87) u90 90) u102 102),Z994,Z994⟩,⟨Z1877,(R Z7054 u16 16),Z1877,Z1877⟩,Z2807,(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4676,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1165,Z5701,Z1165,Z1165⟩,⟨Z2204,Z7456,Z2204,Z2204⟩,(R u126 Z3189 126)⟩,⟨⟨(R Z484 u26 26),(R (R (R Z5115 u26 26) u78 78) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1498,Z6298,Z1498,Z1498⟩,⟨(R u45 Z2338 45),(R Z7737 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3463⟩,⟨⟨Z772,Z5276,Z772,Z772⟩,⟨(R u64 Z1638 64),(R Z6842 u92 92),(R u64 Z1638 64),(R u64 Z1638 64)⟩,(R u49 Z2590 49),Z3764⟩,⟨⟨Z1014,(R (R Z5543 u87 87) u102 102),Z1014,Z1014⟩,⟨Z1955,(R Z7132 u92 92),Z1955,Z1955⟩,(R u64 (R u56 Z2849 56) 64),Z4266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4294,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1022,(R Z5550 u87 87),Z1022,Z1022⟩,⟨Z1966,Z7142,Z1966,Z1966⟩,(R u64 (R u56 Z2855 56) 64)⟩,⟨⟨(R Z188 u72 72),(R (R (R Z4908 u26 26) u78 78) u90 90),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1201,Z5716,Z1201,Z1201⟩,⟨(R u43 Z2223 43),(R Z7502 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R u126 Z3206 126) u128 128)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R (R Z5120 u26 26) u78 78) u90 90),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1513,Z6332,Z1513,Z1513⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7770,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3491⟩,⟨⟨Z810,Z5298,Z810,Z810⟩,⟨Z1654,Z6850,Z1654,Z1654⟩,(R u113 Z2605 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4429 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1067 u22 22),(R (R Z5588 u26 26) u90 90),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2043,(R Z7298 u16 16),Z2043,Z2043⟩,(R u126 Z2973 126)⟩,⟨⟨(R u65 Z237 65),(R (R Z4981 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1302 u90 90),Z5756,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2244 43),Z7543,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨Z565,(R Z5151 u78 78),Z565,Z565⟩,⟨Z1574,Z6450,Z1574,Z1574⟩,(R u49 Z2492 49),Z3582⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z5340 u26 26) u90 90),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1772,Z6911,Z1772,Z1772⟩,Z2674,Z3886⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4476,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1135 86),(R (R Z5614 u26 26) u90 90),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u56 Z2063 56),(R Z7345 u16 16),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z352 u87 87),Z5044,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1408 u92 92),(R Z5836 u102 102),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2276 107),Z7607,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3333⟩,⟨⟨(R u45 Z622 45),(R Z5230 u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1591,Z6722,Z1591,Z1591⟩,(R u113 Z2516 113),Z3639⟩,⟨⟨Z982,Z5381,Z982,Z982⟩,⟨Z1837,Z7003,Z1837,Z1837⟩,(R u113 Z2726 113),(R (R (R Z4138 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4568,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1152,Z5653,Z1152,Z1152⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7414,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3105⟩,⟨⟨Z429,(R Z5085 u78 78),Z429,Z429⟩,⟨Z1438,Z6118,Z1438,Z1438⟩,⟨(R u109 Z2324 109),(R Z7695 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3434⟩,⟨⟨(R Z746 u16 16),Z5255,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1619 u87 87),Z6794,(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u113 Z2551 113),Z3715⟩,⟨⟨Z999,(R (R (R Z5520 u26 26) u87 87) u90 90),Z999,Z999⟩,⟨Z1884,Z7089,Z1884,Z1884⟩,(R (R Z2835 u87 87) u120 120),(R (R Z4202 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4378 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1031,(R (R Z5561 u87 87) u102 102),Z1031,Z1031⟩,⟨Z2017,(R Z7183 u16 16),Z2017,Z2017⟩,(R u56 Z2863 56)⟩,⟨⟨(R Z193 u72 72),Z4931,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5731 u102 102),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u107 Z2228 107),Z7514,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z512,(R (R (R Z5126 u26 26) u78 78) u90 90),Z512,Z512⟩,⟨Z1517,Z6378,Z1517,Z1517⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7776,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3498⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z5306,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R (R Z1674 u92 92) u128 128),Z6857,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,(R u113 Z2616 113),Z3829⟩⟩,⟨⟨⟨Z35,(R (R (R Z4438 u26 26) u90 90) u102 102),Z35,Z35⟩,⟨(R Z1094 u87 87),(R (R Z5597 u26 26) u90 90),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2049,(R Z7309 u16 16),Z2049,Z2049⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z272 u22 22),(R (R Z4985 u26 26) u90 90),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1360,Z5768,Z1360,Z1360⟩,⟨(R u43 Z2248 43),(R Z7578 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨(R Z588 u16 16),(R Z5164 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1578,Z6460,Z1578,Z1578⟩,(R u49 Z2499 49),Z3602⟩,⟨⟨(R u86 Z921 86),(R (R (R Z5344 u26 26) u90 90) u102 102),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1781,Z6937,Z1781,Z1781⟩,(R Z2679 u120 120),(R (R Z4070 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4514,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1139 86),(R (R Z5622 u26 26) u90 90),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u8 Z2067 8),(R (R Z7360 u16 16) u92 92),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u64 Z3065 64)⟩,⟨⟨(R u8 Z359 8),(R (R Z5059 u78 78) u87 87),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1412,Z5861,Z1412,Z1412⟩,⟨(R u45 Z2301 45),(R Z7646 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3372⟩,⟨⟨(R u109 Z659 109),(R (R Z5236 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1597,Z6758,Z1597,Z1597⟩,(R u113 Z2521 113),Z3671⟩,⟨⟨Z986,Z5402,Z986,Z986⟩,⟨Z1862,Z7011,Z1862,Z1862⟩,(R (R Z2759 u22 22) u62 62),(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4600,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1158,Z5663,Z1158,Z1158⟩,⟨Z2175,Z7436,Z2175,Z2175⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u65 Z446 65),(R (R Z5106 u78 78) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1468,Z6146,Z1468,Z1468⟩,⟨(R u109 Z2328 109),Z7707,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3452⟩,⟨⟨Z750,Z5263,Z750,Z750⟩,⟨(R Z1624 u87 87),Z6809,(R Z1624 u87 87),(R Z1624 u87 87)⟩,(R u113 Z2555 113),Z3741⟩,⟨⟨Z1003,(R Z5527 u87 87),Z1003,Z1003⟩,⟨Z1888,Z7112,Z1888,Z1888⟩,(R Z2839 u87 87),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4404 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1039 u92 92),(R Z5569 u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2025,(R Z7228 u92 92),Z2025,Z2025⟩,(R u113 Z2934 113)⟩,⟨⟨(R u1 Z206 1),(R Z4944 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u120 120),Z5740,(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R (R Z1252 u72 72) u87 87) u120 120)⟩,⟨(R u107 Z2233 107),(R Z7522 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3237⟩,⟨⟨(R u107 Z542 107),(R Z5132 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u62 62),Z6414,(R (R (R Z1541 u22 22) u26 26) u62 62),(R (R (R Z1541 u22 22) u26 26) u62 62)⟩,⟨(R Z2457 u16 16),Z7784,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5329 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6870,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u56 Z2645 56),Z3847⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4448 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1125 86),(R (R Z5603 u26 26) u90 90),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u8 Z2053 8),(R Z7317 u16 16),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u8 Z310 8),Z4996,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1385,Z5787,Z1385,Z1385⟩,⟨(R u43 Z2252 43),Z7584,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u64 Z3283 64)⟩,⟨⟨Z602,(R (R Z5169 u78 78) u102 102),Z602,Z602⟩,⟨Z1583,(R Z6552 u92 92),Z1583,Z1583⟩,(R u113 Z2507 113),Z3614⟩,⟨⟨Z941,(R (R Z5349 u26 26) u90 90),Z941,Z941⟩,⟨(R u43 Z1792 43),Z6962,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u49 Z2694 49),Z4084⟩⟩,⟨⟨⟨Z87,Z4532,Z87,Z87⟩,⟨(R u86 Z1143 86),(R (R (R Z5631 u26 26) u90 90) u102 102),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨(R (R Z2096 u102 102) u120 120),(R Z7367 u16 16),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,Z3080⟩,⟨⟨(R u8 Z366 8),(R (R Z5065 u78 78) u102 102),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1421,Z5996,Z1421,Z1421⟩,⟨(R u109 Z2314 109),Z7654,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3393⟩,⟨⟨(R Z665 u78 78),(R (R Z5240 u26 26) u90 90),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1602,(R Z6772 u16 16),Z1602,Z1602⟩,(R u49 Z2527 49),Z3680⟩,⟨⟨Z991,(R (R (R Z5509 u26 26) u87 87) u90 90),Z991,Z991⟩,⟨Z1873,Z7028,Z1873,Z1873⟩,(R u56 Z2795 56),(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4632 u102 102),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1162,Z5688,Z1162,Z1162⟩,⟨Z2201,(R Z7444 u92 92),Z2201,Z2201⟩,(R u109 Z3147 109)⟩,⟨⟨Z466,(R (R Z5110 u78 78) u87 87),Z466,Z466⟩,⟨Z1493,Z6206,Z1493,Z1493⟩,⟨(R u45 Z2333 45),Z7725,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3458⟩,⟨⟨Z758,(R Z5269 u102 102),Z758,Z758⟩,⟨Z1630,Z6824,Z1630,Z1630⟩,Z2575,Z3760⟩,⟨⟨Z1007,(R Z5537 u87 87),Z1007,Z1007⟩,⟨(R u45 Z1905 45),Z7124,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u64 (R u56 Z2845 56) 64),(R Z4258 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4422 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1062,(R Z5578 u87 87),Z1062,Z1062⟩,⟨Z2032,(R Z7252 u92 92),Z2032,Z2032⟩,Z2949⟩,⟨⟨(R u65 Z227 65),(R Z4976 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1278 u26 26),Z5751,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2239 107),Z7533,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u107 Z551 107),(R Z5143 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u126 (R u86 Z1554 86) 126),Z6430,(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,(R Z2485 u128 128),Z3553⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5334 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1742,Z6892,Z1742,Z1742⟩,Z2662,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4460 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1131 86),(R (R (R Z5609 u26 26) u90 90) u102 102),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨(R u56 (R u8 Z2059 8) 56),(R Z7332 u16 16),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z348 u72 72),(R Z5013 u102 102),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1401,Z5806,Z1401,Z1401⟩,⟨(R u107 Z2272 107),Z7599,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3320⟩,⟨⟨(R Z615 u92 92),(R Z5223 u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1587,Z6588,Z1587,Z1587⟩,(R u113 Z2512 113),Z3620⟩,⟨⟨Z959,Z5372,Z959,Z959⟩,⟨(R u107 Z1819 107),(R Z6982 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2714 113),Z4120⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4554,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1147 86),(R (R Z5642 u26 26) u90 90),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R (R (R Z2101 u72 72) u102 102) u120 120),Z7400,(R (R (R Z2101 u72 72) u102 102) u120 120),(R (R (R Z2101 u72 72) u102 102) u120 120)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z5078 u78 78),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1434 u26 26),Z6008,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 Z2319 109),Z7667,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3403⟩,⟨⟨(R Z694 u16 16),(R (R Z5246 u26 26) u90 90),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1610,Z6781,Z1610,Z1610⟩,(R u49 Z2531 49),Z3707⟩,⟨⟨Z995,(R (R (R Z5514 u26 26) u87 87) u90 90),Z995,Z995⟩,⟨Z1879,(R Z7059 u16 16),Z1879,Z1879⟩,Z2813,(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z165,Z4692,Z165,Z165⟩,⟨Z1166,Z5708,Z1166,Z1166⟩,⟨(R u43 Z2212 43),Z7457,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u126 Z3201 126)⟩,⟨⟨Z489,(R (R (R Z5116 u26 26) u78 78) u90 90),Z489,Z489⟩,⟨Z1503,Z6304,Z1503,Z1503⟩,⟨(R u109 Z2356 109),(R Z7738 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3464⟩,⟨⟨Z773,Z5279,Z773,Z773⟩,⟨(R u64 Z1640 64),(R Z6843 u92 92),(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R u49 Z2591 49),Z3765⟩,⟨⟨Z1016,(R Z5544 u87 87),Z1016,Z1016⟩,⟨Z1959,Z7137,Z1959,Z1959⟩,(R u64 (R u56 Z2851 56) 64),Z4270⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4302,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1025,(R Z5553 u87 87),Z1025,Z1025⟩,⟨Z1967,Z7149,Z1967,Z1967⟩,(R u64 (R u56 Z2857 56) 64)⟩,⟨⟨(R Z189 u72 72),(R (R Z4913 u78 78) u102 102),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u8 Z1207 8),Z5719,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u43 Z2225 43),Z7503,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨(R Z509 u90 90),(R (R (R Z5121 u26 26) u78 78) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1514,Z6350,Z1514,Z1514⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7771,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3493⟩,⟨⟨Z813,Z5300,Z813,Z813⟩,⟨Z1659,Z6851,Z1659,Z1659⟩,(R u113 Z2612 113),Z3813⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4430 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1068,(R (R Z5592 u26 26) u90 90),Z1068,Z1068⟩,⟨Z2044,(R Z7302 u16 16),Z2044,Z2044⟩,(R u126 Z2978 126)⟩,⟨⟨(R u65 Z239 65),(R (R Z4982 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1304 u90 90),Z5758,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2245 43),Z7547,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u64 Z3270 64)⟩,⟨⟨Z573,(R Z5152 u78 78),Z573,Z573⟩,⟨Z1575,(R Z6454 u92 92),Z1575,Z1575⟩,(R u49 Z2495 49),Z3585⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z5341 u26 26) u90 90),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R Z1778 u102 102),(R (R Z6922 u16 16) u92 92),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R Z2675 u120 120),(R Z4050 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4484 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1136 86),(R (R Z5616 u26 26) u90 90),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u8 Z2064 8),(R Z7348 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z3047⟩,⟨⟨(R u8 Z354 8),Z5046,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1409 u92 92),Z5840,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2277 107),Z7612,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3339⟩,⟨⟨(R u45 Z628 45),(R Z5232 u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1592,Z6725,Z1592,Z1592⟩,(R u113 Z2517 113),Z3641⟩,⟨⟨(R Z983 u87 87),(R Z5382 u102 102),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1850,Z7004,Z1850,Z1850⟩,Z2731,(R (R (R Z4140 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4572,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1153,Z5657,Z1153,Z1153⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7425,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u65 Z434 65),(R Z5087 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1439 u26 26),Z6122,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u109 Z2325 109),Z7700,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3436⟩,⟨⟨(R Z747 u16 16),Z5257,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1621,Z6797,Z1621,Z1621⟩,(R u113 Z2552 113),Z3719⟩,⟨⟨Z1000,(R Z5521 u87 87),Z1000,Z1000⟩,⟨Z1885,Z7098,Z1885,Z1885⟩,(R (R Z2836 u87 87) u120 120),(R (R Z4204 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4382 u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1034,(R (R Z5563 u87 87) u102 102),Z1034,Z1034⟩,⟨Z2018,(R Z7185 u16 16),Z2018,Z2018⟩,Z2893⟩,⟨⟨Z194,Z4934,Z194,Z194⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5732,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u107 Z2229 107),Z7516,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3211⟩,⟨⟨(R u43 Z519 43),(R Z5129 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1519,Z6402,Z1519,Z1519⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7778,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3500⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z5311,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R (R Z1676 u92 92) u128 128),Z6860,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,(R u113 Z2617 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4440 u26 26) u90 90) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1122 86),(R (R Z5598 u26 26) u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2050,(R (R Z7310 u16 16) u92 92),Z2050,Z2050⟩,(R Z2996 u90 90)⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z4986 u26 26) u90 90),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1361,Z5771,Z1361,Z1361⟩,⟨(R u43 Z2249 43),Z7580,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z590 u16 16),(R (R Z5165 u78 78) u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1580,Z6470,Z1580,Z1580⟩,(R u49 Z2503 49),Z3606⟩,⟨⟨(R u86 Z922 86),(R (R Z5345 u26 26) u90 90),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R Z1782 u102 102),Z6950,(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R Z2680 u120 120),(R (R Z4072 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4516,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1140 86),(R (R (R Z5626 u26 26) u90 90) u102 102),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u56 (R u8 Z2068 8) 56),(R Z7364 u16 16),(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,Z3067⟩,⟨⟨(R u8 Z360 8),(R (R (R Z5060 u26 26) u78 78) u90 90),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1418,Z5867,Z1418,Z1418⟩,⟨(R u45 Z2310 45),(R Z7647 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3375⟩,⟨⟨(R u109 Z660 109),(R (R Z5237 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1598,Z6759,Z1598,Z1598⟩,Z2522,Z3672⟩,⟨⟨(R Z988 u87 87),Z5405,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1863,Z7016,Z1863,Z1863⟩,(R u126 (R u86 Z2769 86) 126),(R Z4148 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1159,Z5669,Z1159,Z1159⟩,⟨Z2176,Z7438,Z2176,Z2176⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5107 u78 78) u87 87) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,Z6182,Z1471,Z1471⟩,⟨Z2329,Z7708,Z2329,Z2329⟩,Z3454⟩,⟨⟨Z752,Z5265,Z752,Z752⟩,⟨Z1625,Z6812,Z1625,Z1625⟩,(R u113 Z2556 113),Z3756⟩,⟨⟨Z1004,(R Z5529 u87 87),Z1004,Z1004⟩,⟨Z1889,Z7120,Z1889,Z1889⟩,(R u56 Z2841 56),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4410 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1040 u92 92),(R Z5572 u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2026,Z7229,Z2026,Z2026⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4966 u26 26) u87 87) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,Z5742,Z1254,Z1254⟩,⟨(R u107 Z2234 107),(R Z7523 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3250⟩,⟨⟨(R u107 Z545 107),(R Z5133 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R Z1545 u22 22) u26 26) u62 62),Z6418,(R (R (R Z1545 u22 22) u26 26) u62 62),(R (R (R Z1545 u22 22) u26 26) u62 62)⟩,⟨Z2476,Z7787,Z2476,Z2476⟩,Z3519⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5330 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6871,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u56 Z2646 56),Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4450 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1126 86),(R (R Z5605 u26 26) u90 90),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u56 Z2055 56),(R Z7321 u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u107 Z3031 107)⟩,⟨⟨Z320,Z5002,Z320,Z320⟩,⟨Z1397,(R Z5789 u102 102),Z1397,Z1397⟩,⟨(R u107 Z2269 107),(R Z7588 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨Z609,(R Z5194 u87 87),Z609,Z609⟩,⟨Z1584,Z6582,Z1584,Z1584⟩,(R u113 Z2508 113),Z3615⟩,⟨⟨Z956,(R (R Z5351 u26 26) u90 90),Z956,Z956⟩,⟨(R u43 Z1793 43),Z6965,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2708 113),(R Z4092 u102 102)⟩⟩,⟨⟨⟨Z88,Z4534,Z88,Z88⟩,⟨(R u86 Z1144 86),(R (R Z5632 u26 26) u90 90),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨(R (R (R Z2098 u72 72) u102 102) u120 120),(R Z7378 u16 16),(R (R (R Z2098 u72 72) u102 102) u120 120),(R (R (R Z2098 u72 72) u102 102) u120 120)⟩,Z3092⟩,⟨⟨(R u8 Z369 8),(R Z5066 u78 78),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1423,Z6005,Z1423,Z1423⟩,⟨(R u109 Z2315 109),Z7655,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3394⟩,⟨⟨Z688,(R (R Z5241 u26 26) u90 90),Z688,Z688⟩,⟨Z1604,(R Z6773 u16 16),Z1604,Z1604⟩,(R u49 Z2528 49),Z3683⟩,⟨⟨Z992,(R (R (R Z5510 u26 26) u87 87) u90 90),Z992,Z992⟩,⟨Z1875,(R Z7037 u16 16),Z1875,Z1875⟩,(R u56 Z2796 56),(R (R Z4158 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4640 u102 102),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1163,Z5697,Z1163,Z1163⟩,⟨Z2202,Z7454,Z2202,Z2202⟩,(R u109 Z3150 109)⟩,⟨⟨Z472,(R (R Z5112 u78 78) u87 87),Z472,Z472⟩,⟨Z1495,(R Z6242 u16 16),Z1495,Z1495⟩,⟨(R u45 Z2334 45),(R Z7735 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3460⟩,⟨⟨Z764,Z5270,Z764,Z764⟩,⟨(R u64 Z1632 64),Z6833,(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R u49 Z2579 49),Z3761⟩,⟨⟨Z1008,(R Z5539 u87 87),Z1008,Z1008⟩,⟨(R u109 Z1930 109),(R Z7128 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u56 Z2847 56),(R Z4260 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4424 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1063 u22 22),(R Z5580 u87 87),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z2035,(R Z7293 u16 16),Z2035,Z2035⟩,Z2960⟩,⟨⟨(R u65 Z231 65),(R Z4978 u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1292,(R Z5753 u102 102),Z1292,Z1292⟩,⟨(R u107 Z2240 107),Z7534,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u107 Z554 107),(R Z5145 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u126 (R u86 Z1560 86) 126),Z6434,(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,(R Z2486 u128 128),Z3557⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5335 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1754,Z6895,Z1754,Z1754⟩,Z2663,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4466 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1132 86),(R (R Z5610 u26 26) u90 90),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z2060,(R (R Z7333 u16 16) u92 92),Z2060,Z2060⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5014,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1403,(R Z5820 u102 102),Z1403,Z1403⟩,⟨(R u107 Z2273 107),Z7600,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3321⟩,⟨⟨(R Z616 u92 92),(R Z5224 u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1588,Z6658,Z1588,Z1588⟩,(R u113 Z2513 113),Z3632⟩,⟨⟨Z960,Z5375,Z960,Z960⟩,⟨(R u107 Z1827 107),(R Z6992 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2718 113),(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4556,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1149,(R (R Z5644 u26 26) u90 90),Z1149,Z1149⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7402,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3102 u92 92)⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z5079 u78 78),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R Z1435 u26 26),Z6050,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u109 Z2320 109),Z7675,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3412⟩,⟨⟨(R Z695 u16 16),Z5247,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1611,Z6784,Z1611,Z1611⟩,(R u49 Z2532 49),Z3708⟩,⟨⟨Z996,(R (R (R Z5515 u26 26) u87 87) u90 90),Z996,Z996⟩,⟨Z1880,Z7073,Z1880,Z1880⟩,Z2827,(R Z4172 u78 78)⟩⟩,⟨⟨⟨Z175,Z4708,Z175,Z175⟩,⟨Z1167,(R Z5709 u102 102),Z1167,Z1167⟩,⟨(R u43 Z2214 43),Z7458,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u126 Z3202 126)⟩,⟨⟨Z500,(R (R (R Z5117 u26 26) u78 78) u90 90),Z500,Z500⟩,⟨Z1504,(R Z6312 u92 92),Z1504,Z1504⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7742 u92 92),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3467⟩,⟨⟨Z775,Z5282,Z775,Z775⟩,⟨(R u64 Z1643 64),(R Z6845 u92 92),(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u113 Z2602 113),Z3773⟩,⟨⟨Z1018,(R Z5545 u87 87),Z1018,Z1018⟩,⟨Z1962,Z7139,Z1962,Z1962⟩,(R u56 Z2852 56),Z4274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4370 u26 26) u87 87) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1027,(R Z5556 u87 87),Z1027,Z1027⟩,⟨Z1969,Z7160,Z1969,Z1969⟩,(R u64 (R u56 Z2858 56) 64)⟩,⟨⟨(R Z190 u72 72),(R (R Z4924 u26 26) u90 90),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u56 Z1208 56),(R Z5727 u102 102),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u107 Z2226 107),Z7507,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R u126 Z3208 126) u128 128)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (R Z5122 u26 26) u78 78) u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1515,Z6354,Z1515,Z1515⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7772,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3495⟩,⟨⟨Z822,Z5302,Z822,Z822⟩,⟨Z1665,Z6852,Z1665,Z1665⟩,(R u113 Z2613 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4431 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1076 86),(R (R Z5593 u26 26) u90 90),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z2046,(R Z7307 u16 16),Z2046,Z2046⟩,(R u126 Z2983 126)⟩,⟨⟨Z247,(R (R (R Z4983 u26 26) u90 90) u102 102),Z247,Z247⟩,⟨(R Z1305 u90 90),(R Z5761 u102 102),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2246 43),Z7557,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u64 Z3271 64)⟩,⟨⟨Z579,(R Z5154 u78 78),Z579,Z579⟩,⟨Z1576,(R Z6456 u92 92),Z1576,Z1576⟩,(R u49 Z2496 49),Z3598⟩,⟨⟨(R Z906 u22 22),(R (R Z5342 u26 26) u90 90),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1779 u102 102),(R Z6923 u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R Z2676 u120 120),(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4492,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1137 86),(R (R Z5619 u26 26) u90 90),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u56 (R u8 Z2065 8) 56),(R (R Z7353 u16 16) u92 92),(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,Z3052⟩,⟨⟨(R u8 Z356 8),Z5048,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1410 u92 92),Z5842,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2278 107),Z7634,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3351⟩,⟨⟨(R u45 Z634 45),(R Z5234 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1594,Z6739,Z1594,Z1594⟩,(R u113 Z2518 113),Z3653⟩,⟨⟨(R Z984 u87 87),Z5385,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1853,Z7005,Z1853,Z1853⟩,Z2734,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4580,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1154,Z5658,Z1154,Z1154⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7429,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5102 u26 26) u78 78) u87 87) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1466,Z6134,Z1466,Z1466⟩,⟨(R u109 Z2326 109),Z7701,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3439⟩,⟨⟨(R Z748 u16 16),Z5258,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1622 u87 87),Z6800,(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u113 Z2553 113),Z3733⟩,⟨⟨Z1001,(R Z5522 u87 87),Z1001,Z1001⟩,⟨Z1886,Z7101,Z1886,Z1886⟩,(R (R Z2837 u87 87) u120 120),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4384 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1036 u92 92),(R (R Z5565 u87 87) u102 102),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2020,Z7210,Z2020,Z2020⟩,(R u49 Z2902 49)⟩,⟨⟨(R u1 Z195 1),(R Z4938 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5733,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u107 Z2230 107),Z7517,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u64 Z3213 64)⟩,⟨⟨(R u43 Z522 43),(R (R Z5130 u78 78) u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1522,Z6406,Z1522,Z1522⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7782,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3506⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R (R Z5327 u26 26) u87 87) u90 90),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R (R Z1677 u92 92) u128 128),Z6863,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,Z2626,Z3843⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4444 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1123 86),(R (R (R Z5600 u26 26) u90 90) u102 102),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2051,(R Z7311 u16 16),Z2051,Z2051⟩,(R u43 Z3009 43)⟩,⟨⟨(R u8 Z308 8),(R (R Z4988 u26 26) u90 90),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1362,Z5780,Z1362,Z1362⟩,⟨(R u43 Z2250 43),Z7582,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨Z592,(R (R Z5166 u78 78) u102 102),Z592,Z592⟩,⟨Z1581,Z6476,Z1581,Z1581⟩,(R u49 Z2505 49),Z3608⟩,⟨⟨(R Z933 u90 90),(R (R Z5346 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1784,Z6954,Z1784,Z1784⟩,Z2681,Z4080⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4524 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1141 86),(R (R (R Z5627 u26 26) u90 90) u102 102),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u56 (R u8 Z2069 8) 56),(R Z7365 u16 16),(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u8 Z363 8),(R Z5063 u78 78),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1419,Z5978,Z1419,Z1419⟩,⟨(R u45 Z2312 45),(R Z7648 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3382⟩,⟨⟨(R u109 Z663 109),(R (R Z5238 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1599,(R (R Z6769 u16 16) u92 92),Z1599,Z1599⟩,(R u49 Z2523 49),Z3675⟩,⟨⟨Z989,Z5409,Z989,Z989⟩,⟨Z1866,Z7024,Z1866,Z1866⟩,(R u126 (R u86 Z2778 86) 126),(R Z4150 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4626 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,Z5671,Z1160,Z1160⟩,⟨Z2177,Z7439,Z2177,Z2177⟩,(R u109 Z3143 109)⟩,⟨⟨Z455,(R (R Z5108 u78 78) u87 87),Z455,Z455⟩,⟨Z1477,(R Z6194 u92 92),Z1477,Z1477⟩,⟨(R u45 Z2330 45),Z7709,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3455⟩,⟨⟨Z753,Z5267,Z753,Z753⟩,⟨Z1626,Z6820,Z1626,Z1626⟩,(R u113 Z2557 113),Z3758⟩,⟨⟨Z1005,(R Z5532 u87 87),Z1005,Z1005⟩,⟨(R u45 Z1892 45),Z7122,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u64 (R u56 Z2842 56) 64),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4412 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1041 u92 92),(R Z5574 u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2028,(R Z7238 u92 92),Z2028,Z2028⟩,Z2942⟩,⟨⟨(R u65 Z225 65),(R Z4970 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1275 u26 26),Z5744,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2236 107),(R Z7526 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3252⟩,⟨⟨(R u107 Z547 107),(R Z5135 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u86 Z1547 86),Z6422,(R u86 Z1547 86),(R u86 Z1547 86)⟩,⟨(R Z2482 u128 128),Z7788,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5331 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6872,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u56 Z2647 56),Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4452 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1127 86),(R (R Z5607 u26 26) u90 90),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u8 Z2056 8),(R Z7323 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u107 Z3033 107)⟩,⟨⟨Z326,Z5006,Z326,Z326⟩,⟨Z1398,(R Z5791 u102 102),Z1398,Z1398⟩,⟨(R u107 Z2270 107),(R Z7592 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3317⟩,⟨⟨(R Z612 u92 92),(R (R Z5195 u26 26) u90 90),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1585,Z6584,Z1585,Z1585⟩,(R u113 Z2509 113),Z3616⟩,⟨⟨Z957,Z5352,Z957,Z957⟩,⟨(R u107 Z1815 107),(R Z6972 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2712 113),Z4100⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4536,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1145 86),(R (R Z5638 u26 26) u90 90),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨(R (R (R Z2099 u72 72) u102 102) u120 120),(R Z7390 u16 16),(R (R (R Z2099 u72 72) u102 102) u120 120),(R (R (R Z2099 u72 72) u102 102) u120 120)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u8 Z372 8),(R (R Z5074 u78 78) u87 87),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1432,Z6006,Z1432,Z1432⟩,⟨(R u109 Z2316 109),Z7656,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3395⟩,⟨⟨(R Z692 u16 16),(R (R Z5242 u26 26) u90 90),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1605,(R Z6774 u16 16),Z1605,Z1605⟩,(R u49 Z2529 49),Z3684⟩,⟨⟨Z993,(R (R (R Z5511 u26 26) u87 87) u90 90),Z993,Z993⟩,⟨Z1876,(R Z7043 u92 92),Z1876,Z1876⟩,(R u56 Z2797 56),(R (R Z4160 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4648 u102 102),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1164,Z5699,Z1164,Z1164⟩,⟨Z2203,Z7455,Z2203,Z2203⟩,(R u109 Z3151 109)⟩,⟨⟨Z477,(R (R Z5114 u78 78) u87 87),Z477,Z477⟩,⟨Z1497,(R Z6264 u16 16),Z1497,Z1497⟩,⟨(R u45 Z2336 45),(R Z7736 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3462⟩,⟨⟨Z767,Z5274,Z767,Z767⟩,⟨Z1636,(R Z6839 u92 92),Z1636,Z1636⟩,(R u49 Z2588 49),Z3763⟩,⟨⟨Z1009,(R Z5541 u87 87),Z1009,Z1009⟩,⟨(R Z1939 u102 102),(R Z7131 u92 92),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R u64 (R u56 Z2848 56) 64),(R (R Z4262 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4426 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1064 u22 22),(R Z5585 u87 87),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z2038,(R Z7296 u16 16),Z2038,Z2038⟩,(R (R Z2968 u26 26) u62 62)⟩,⟨⟨(R u65 Z232 65),(R (R Z4979 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1293,Z5754,Z1293,Z1293⟩,⟨(R u107 Z2241 107),Z7535,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u107 Z557 107),(R (R Z5149 u78 78) u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1572,Z6438,Z1572,Z1572⟩,(R u49 Z2490 49),Z3572⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5337 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,Z6898,Z1755,Z1755⟩,Z2668,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4468 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1133 86),(R (R Z5611 u26 26) u90 90),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u56 Z2061 56),(R Z7334 u16 16),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z5026,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1404,(R Z5829 u102 102),Z1404,Z1404⟩,⟨(R u107 Z2274 107),Z7601,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3322⟩,⟨⟨(R Z617 u92 92),(R Z5225 u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1589,(R Z6715 u16 16),Z1589,Z1589⟩,(R u113 Z2514 113),Z3635⟩,⟨⟨Z962,Z5377,Z962,Z962⟩,⟨(R u107 Z1830 107),(R Z6993 u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2719 113),(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4558 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1150,(R (R Z5646 u26 26) u90 90),Z1150,Z1150⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7406,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z406,(R (R Z5080 u78 78) u102 102),Z406,Z406⟩,⟨(R Z1436 u26 26),(R Z6061 u92 92),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u109 Z2322 109),(R Z7689 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3432⟩,⟨⟨(R Z697 u16 16),Z5248,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1614,Z6787,Z1614,Z1614⟩,(R u113 Z2549 113),Z3710⟩,⟨⟨Z997,(R (R (R Z5516 u26 26) u87 87) u90 90),Z997,Z997⟩,⟨Z1881,Z7083,Z1881,Z1881⟩,Z2830,(R Z4180 u78 78)⟩⟩,⟨⟨⟨Z176,Z4728,Z176,Z176⟩,⟨Z1172,Z5712,Z1172,Z1172⟩,⟨(R u43 Z2216 43),Z7490,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u126 Z3203 126)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R (R Z5118 u26 26) u78 78) u90 90),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1506,Z6314,Z1506,Z1506⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7745 u92 92),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3488⟩,⟨⟨Z776,(R Z5289 u102 102),Z776,Z776⟩,⟨(R Z1646 u16 16),Z6848,(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u113 Z2603 113),Z3794⟩,⟨⟨Z1019,(R Z5546 u87 87),Z1019,Z1019⟩,⟨Z1964,Z7140,Z1964,Z1964⟩,(R u56 Z2853 56),Z4276⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23323 ok23323)
