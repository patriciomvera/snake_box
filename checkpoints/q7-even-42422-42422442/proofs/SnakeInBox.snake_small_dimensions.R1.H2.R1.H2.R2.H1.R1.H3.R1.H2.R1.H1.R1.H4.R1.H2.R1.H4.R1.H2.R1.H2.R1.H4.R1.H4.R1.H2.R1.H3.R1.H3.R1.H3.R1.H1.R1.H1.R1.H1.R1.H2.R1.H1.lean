import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s29239 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10603749406) (lf 90117) (lf 90117)) (node (lf 1053937981793255562) (lf 783713204634501150) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130306155323589) (lf 114358739402766) (lf 130306155323589) (lf 130306155323589)) (lf 140203773485263)) (node (node (lf 1006739467) (lf 86871082516496) (lf 1006739467) (lf 1006739467)) (node (lf 12148170901) (lf 95669055127598) (lf 12148170901) (lf 12148170901)) (node (lf 1990867) (lf 104465013653546) (lf 1990867) (lf 1990867)) (lf 2056315)) (node (node (lf 1140957193) (lf 113260301500446) (lf 1140957193) (lf 1140957193)) (node (lf 138551351550132) (lf 9298059838636526469184) (lf 138551351550132) (lf 138551351550132)) (node (lf 104576584825608356753915930) (lf 8560226103384309628990) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3187075)) (node (node (lf 86441664369572064459407374) (lf 138550679928886) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670170696942895236) (lf 14966882372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676901) (lf 3359055))) (node (node (node (lf 7158066364012550996100) (lf 13691543628) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 864777994169171998) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 8560136008302017871892) (lf 61028197523471) (lf 61028197523471)) (lf 202317522370640)) (node (node (lf 1207006482650996740) (lf 9371657637358869921808) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 11437260579116744491030) (lf 1144009971319914542) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002017000365523092) (lf 129754989428796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14020088513050675216444)) (node (node (lf 12013723795) (lf 786472) (lf 12013723795) (lf 12013723795)) (node (lf 34638576082975) (lf 1135023662652391508) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321749) (lf 1153055660998295662) (lf 6510321749) (lf 6510321749)) (lf 3473695)) (node (node (lf 6510092313) (lf 12885884992) (lf 6510092313) (lf 6510092313)) (node (lf 57729259970569) (lf 950373882530496562) (lf 57729259970569) (lf 57729259970569)) (lf 1908841) (lf 3408225))) (node (node (node (lf 13221666949) (lf 112163272884264) (lf 13221666949) (lf 13221666949)) (node (lf 131404458745999) (lf 954849990474891294) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125265038) (lf 17181212708) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 66528306045013)) (node (node (lf 43433863667727) (lf 95667712540696) (lf 43433863667727) (lf 43433863667727)) (node (lf 12953510069) (lf 954862083492184116) (lf 12953510069) (lf 12953510069)) (node (lf 2023635) (lf 17181573200) (lf 2023635) (lf 2023635)) (lf 9445872513900345131228)) (node (node (lf 954862087250813074) (lf 17047060606) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 140200551768223) (lf 14966489108) (lf 140200551768223) (lf 140200551768223)) (lf 1826975) (lf 3391797)) (node (node (lf 1026915284114751620) (lf 116562057658446) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 140753059340392) (lf 128106595131529) (lf 128106595131529)) (lf 16040960235) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 109964249792584) (lf 22541666230281) (lf 22541666230281)) (node (lf 1089971177395601554) (lf 105557411708968) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5436448785) (lf 103365233573926) (lf 5436448785) (lf 5436448785)) (lf 2023543)) (node (node (lf 113810124955783) (lf 7822284261949826400280) (lf 113810124955783) (lf 113810124955783)) (node (lf 94905178124558541550665754) (lf 9371900852629469298742) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 8707800049377184710706) (lf 8120901705) (lf 8120901705)) (lf 141304358887615)) (node (node (lf 1253401) (lf 109963242962996) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 1044951123033391140) (lf 1630403) (lf 1630403)) (lf 1925315) (lf 3350935)) (node (node (lf 57727112241189) (lf 810734797835272222) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 17180983304) (lf 13758980235) (lf 13758980235)) (lf 139104127639757) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 1409187) (lf 1204357) (lf 1204357)) (node (lf 103915460059277) (lf 7822230222052832739358) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323533) (lf 6567779561946705330196) (lf 130306155323533) (lf 130306155323533)) (lf 131407143362735)) (node (node (lf 11476770955) (lf 98965710602256) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573461) (lf 1144013272942362676) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 8560145027595900534826) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114833147)) (node (node (lf 114908697059465) (lf 138549069316126) (lf 114908697059465) (lf 114908697059465)) (node (lf 35738356244527) (lf 954868682172563520) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056413) (lf 1153055657777070142) (lf 2056413) (lf 2056413)) (lf 3178765)) (node (node (lf 999903581552459926) (lf 13690830906) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 6912811079) (lf 15839420524) (lf 6912811079) (lf 6912811079)) (lf 9003074085041038983332) (lf 3391829))) (node (node (node (lf 2483134469) (lf 14228676692) (lf 2483134469) (lf 2483134469)) (node (lf 61026049810447) (lf 86869472133150) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929432590) (lf 1153035863748902932) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7852679219)) (node (node (lf 95117487743109) (lf 864770299735310352) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819292339) (lf 1135002771931463726) (lf 12819292339) (lf 12819292339)) (node (lf 729111) (lf 114361960628286) (lf 729111) (lf 729111)) (lf 141304224768189)) (node (node (lf 46730922074117) (lf 11678351406) (lf 46730922074117) (lf 46730922074117)) (node (lf 69823216672815) (lf 14966390792) (lf 69823216672815) (lf 69823216672815)) (lf 8389369941) (lf 3260709)) (node (node (lf 352291) (lf 113263120072776) (lf 352291) (lf 352291)) (node (lf 99135754527527676485861384) (lf 140752455090226) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 8121032777) (lf 3514795))) (node (node (node (lf 2617368583) (lf 13087637562) (lf 2617368583) (lf 2617368583)) (node (lf 1071961176664260750) (lf 1144001175227203614) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412365) (lf 8560136017098110894116) (lf 53331750412365) (lf 53331750412365)) (lf 139104664576213)) (node (node (lf 96216999387275) (lf 105563317338136) (lf 96216999387275) (lf 96216999387275)) (node (lf 105565331554456) (lf 1144013269855109172) (lf 105565331554456) (lf 105565331554456)) (node (lf 1826967) (lf 17181769832) (lf 1826967) (lf 1826967)) (lf 9335178535360133824700)) (node (node (lf 2080579607) (lf 105564793733166) (lf 2080579607) (lf 2080579607)) (node (lf 1144019871287591070) (lf 1044951121959649300) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 942187) (lf 3359031)) (node (node (lf 30239724216359) (lf 139651802185806) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906121) (lf 140753864745076) (lf 128107668906121) (lf 128107668906121)) (lf 16846282987) (lf 3408249))) (node (node (node (lf 84122371432583) (lf 954875282128011340) (lf 84122371432583) (lf 84122371432583)) (node (lf 64325524299827) (lf 954868679756480552) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510223377) (lf 134151559610406) (lf 6510223377) (lf 6510223377)) (lf 17114783987)) (node (node (lf 7600770206283894702214) (lf 954846690329395224) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35738222026805) (lf 9372080996614564446262) (lf 35738222026805) (lf 35738222026805)) (node (lf 14564368537) (lf 1153055656971763762) (lf 14564368537) (lf 14564368537)) (lf 140204310388927)) (node (node (lf 10268893321) (lf 12080382004) (lf 10268893321) (lf 10268893321)) (node (lf 97926681079912863791333380) (lf 14161330214) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8929278100447367282850) (lf 3506497)) (node (node (lf 1333122667058085896) (lf 900806791724859422) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1679437) (lf 1153025967338799112) (lf 1679437) (lf 1679437)) (lf 139104127590573) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 12215148598) (lf 1204359) (lf 1204359)) (node (lf 130304812884133) (lf 819741997492781086) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 1153011674492731412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1076488969238724782)) (node (node (lf 13624270987) (lf 109960827043856) (lf 13624270987) (lf 13624270987)) (node (lf 12148056213) (lf 139649520484472) (lf 12148056213) (lf 12148056213)) (node (lf 119311307415701) (lf 127555295051826) (lf 119311307415701) (lf 119311307415701)) (lf 17114816747)) (node (node (lf 936828446616682632) (lf 12080021544) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35738356211743) (lf 7822347338732888768584) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728715) (lf 1153049061109858372) (lf 1728715) (lf 1728715)) (lf 3162383)) (node (node (lf 2080579601) (lf 983098) (lf 2080579601) (lf 2080579601)) (node (lf 15503794375) (lf 16376291444) (lf 15503794375) (lf 15503794375)) (lf 15638257863) (lf 3359063))) (node (node (node (lf 9463472261) (lf 1597536) (lf 9463472261) (lf 9463472261)) (node (lf 105015105904807) (lf 900806794946347038) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405666967695) (lf 1153055654958497812) (lf 131405666967695) (lf 131405666967695)) (lf 16577880243)) (node (node (lf 774698310208405636) (lf 7527172381168909221904) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819292327) (lf 9371765743541136310324) (lf 12819292327) (lf 12819292327)) (node (lf 974871) (lf 134153170223166) (lf 974871) (lf 974871)) (lf 141304224719085)) (node (node (lf 99516071190675) (lf 12886310976) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115691372703) (lf 14966423564) (lf 106115691372703) (lf 106115691372703)) (lf 16980353229) (lf 3424553)) (node (node (lf 1400995) (lf 138551887888456) (lf 1400995) (lf 1400995)) (node (lf 128107132035271) (lf 1099000917242314812) (lf 128107132035271) (lf 128107132035271)) (lf 128108541542600) (lf 3244397))) (node (node (node (lf 13355786375) (lf 918841538044854318) (lf 13355786375) (lf 13355786375)) (node (lf 63225878470707) (lf 810743593928343592) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535523123217) (lf 7674728330355460833316) (lf 44535523123217) (lf 44535523123217)) (lf 139104664461493)) (node (node (lf 113809185431687) (lf 116558433779736) (lf 113809185431687) (lf 113809185431687)) (node (lf 12886392984) (lf 1135007169977466934) (lf 12886392984) (lf 12886392984)) (node (lf 9076798002143725928598) (lf 17181868148) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 14093884496544902398014)) (node (node (lf 10671562903) (lf 116559910174766) (lf 10671562903) (lf 10671562903)) (node (lf 4362592317) (lf 14161313828) (lf 4362592317) (lf 4362592317)) (lf 1990885) (lf 3522871)) (node (node (lf 127005875364007) (lf 139652204838996) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560262138234951729288) (lf 6567779555349635563528) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15772246187) (lf 3506553))) (node (node (node (lf 110510650499205) (lf 1144026468625399884) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538661720085) (lf 954875276826345512) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912724066449) (lf 1153019372282200102) (lf 114912724066449) (lf 114912724066449)) (lf 16577781943)) (node (node (lf 7600842271574514024582) (lf 11544018974) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1423172670715281460) (lf 116554675683386) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 761931) (lf 1153025970828460092) (lf 761931) (lf 761931)) (lf 9445881518900173848766)) (node (node (lf 972861642219094152) (lf 12214288438) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 112713432342661) (lf 14966669354) (lf 112713432342661) (lf 112713432342661)) (lf 7852564517) (lf 3293509)) (node (node (lf 10994736881380318601250) (lf 86867861372958) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 100344237589254090412032012) (lf 114358605185036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1135037413930598572) (lf 13087408144)))) (node (node (node (node (lf 1335435) (lf 12886237248) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674276) (lf 819742000042917918) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898083468) (lf 17181081620) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7449976913)) (node (node (lf 1155085) (lf 9664462864) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 819750797746552878) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 104466221613116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727329235005)) (node (node (lf 3422724115) (lf 13422362664) (lf 3422724115) (lf 3422724115)) (node (lf 69823350956063) (lf 954876378753957966) (lf 69823350956063) (lf 69823350956063)) (node (lf 1663131) (lf 1153055658985029712) (lf 1663131) (lf 1663131)) (lf 3277077)) (node (node (lf 6509813777) (lf 112163071557696) (lf 6509813777) (lf 6509813777)) (node (lf 15503777927) (lf 950362887414054962) (lf 15503777927) (lf 15503777927)) (lf 16040911015) (lf 3359067))) (node (node (node (lf 10000375941) (lf 16913031292) (lf 10000375941) (lf 10000375941)) (node (lf 131404458746027) (lf 9298077834343338311710) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405532684431) (lf 104464611000356) (lf 131405532684431) (lf 131405532684431)) (lf 66528306159701)) (node (node (lf 918828891648401540) (lf 927820694518611984) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16577388711) (lf 864790092555223092) (lf 16577388711) (lf 16577388711)) (node (lf 1777863) (lf 17181474884) (lf 1777863) (lf 1777863)) (lf 139104664527069)) (node (node (lf 117108257235077) (lf 14228488276) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200686117023) (lf 140751649472524) (lf 140200686117023) (lf 140200686117023)) (lf 1040479) (lf 3195179)) (node (node (lf 10773348927598900822020) (lf 13690994764) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107132035269) (lf 1099000917376532542) (lf 128107132035269) (lf 128107132035269)) (lf 15638249672) (lf 3285391))) (node (node (node (lf 11208417415) (lf 900827140743299136) (lf 11208417415) (lf 11208417415)) (node (lf 819754100241744018) (lf 864790088797028392) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53331750395977) (lf 1153049058962374692) (lf 53331750395977) (lf 53331750395977)) (lf 1135041812513980596)) (node (node (lf 96217938911371) (lf 139648178307096) (lf 96217938911371) (lf 96217938911371)) (node (lf 33539064487979) (lf 918834385984782390) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385241) (lf 9002857882564526833714) (lf 5973385241) (lf 5973385241)) (lf 141304358985967)) (node (node (lf 12282159251) (lf 139649654702126) (lf 12282159251) (lf 12282159251)) (node (lf 17248559293) (lf 950362886474530852) (lf 17248559293) (lf 17248559293)) (lf 1990887) (lf 3178813)) (node (node (lf 1035923583015338118) (lf 16912449656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302231115) (lf 103363220307976) (lf 5302231115) (lf 5302231115)) (lf 8389501029) (lf 3391869))) (node (node (node (lf 900799099506311300) (lf 13087211616) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11363464594523139899412) (lf 8053850152) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 114912656949392) (lf 1153025969352065062) (lf 114912656949392) (lf 114912656949392)) (lf 1693419988264583256)) (node (node (lf 44531361898509) (lf 10603675678) (lf 44531361898509) (lf 44531361898509)) (node (lf 139101174472885) (lf 7527172407557188288576) (lf 139101174472885) (lf 139101174472885)) (node (lf 1007699) (lf 1153049060572987452) (lf 1007699) (lf 1007699)) (lf 141304291885248)) (node (node (lf 10671579275) (lf 113261912113206) (lf 10671579275) (lf 10671579275)) (node (lf 117111747289221) (lf 14966816828) (lf 117111747289221) (lf 117111747289221)) (lf 15638241477) (lf 3490121)) (node (node (lf 129204361732267) (lf 6715398556030482104350) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082829) (lf 1153052355886694412) (lf 114912724082829) (lf 114912724082829)) (lf 8523735087) (lf 918823944382414872))))) (node (node (node (node (node (lf 155653) (lf 13087522846) (lf 155653) (lf 155653)) (node (lf 103915460059301) (lf 9371729702649489375262) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 17181032462) (lf 114912724033677) (lf 114912724033677)) (lf 140203773485231)) (node (node (lf 2885787659) (lf 9664004112) (lf 2885787659) (lf 2885787659)) (node (lf 16443154611) (lf 95669055324206) (lf 16443154611) (lf 16443154611)) (node (lf 1728659) (lf 17181261866) (lf 1728659) (lf 1728659)) (lf 8523849851)) (node (node (lf 44531361882121) (lf 116558836432926) (lf 44531361882121) (lf 44531361882121)) (node (lf 138551150149804) (lf 9371846814931498893376) (lf 138551150149804) (lf 138551150149804)) (node (lf 1827037) (lf 1153035866567475262) (lf 1827037) (lf 1827037)) (lf 3350935)) (node (node (lf 87421577519247) (lf 139650191573046) (lf 87421577519247) (lf 87421577519247)) (node (lf 8412670172895966150788) (lf 14161674320) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16443547845) (lf 3440975))) (node (node (node (lf 872488965) (lf 13691805772) (lf 872488965) (lf 872488965)) (node (lf 34637770743847) (lf 918821190502924318) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465414) (lf 9002857866071852417044) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 202317522337872)) (node (node (lf 95117487743115) (lf 1143993478645350416) (lf 95117487743115) (lf 95117487743115)) (node (lf 11437512784544503578662) (lf 864786792409727022) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 729171) (lf 130854501072956) (lf 729171) (lf 729171)) (lf 14020088513050138345532)) (node (node (lf 12013756563) (lf 983080) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705583) (lf 138546787582048) (lf 69823216705583) (lf 69823216705583)) (lf 6510321741) (lf 3490079)) (node (node (lf 6510092305) (lf 138551351017536) (lf 6510092305) (lf 6510092305)) (node (lf 99135754527527676485877828) (lf 1062965522482430002) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8121032807) (lf 3440993))) (node (node (node (lf 13221798021) (lf 95669055676462) (lf 13221798021) (lf 13221798021)) (node (lf 855780147877691534) (lf 9298113863140357341214) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8781650092016033906830) (lf 6936777502612443775012) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 66528305913909)) (node (node (lf 81604190059559036492267526) (lf 98966247473176) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12282405017) (lf 9298113875234985246772) (lf 12282405017) (lf 12282405017)) (node (lf 1728663) (lf 129757942218856) (lf 1728663) (lf 1728663)) (lf 9445872513900345131196)) (node (node (lf 954862087049461892) (lf 98967723868206) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 864796144030826654) (lf 950357387842568212) (lf 864796144030826654) (lf 864796144030826654)) (lf 6510321745) (lf 3424565)) (node (node (lf 1026919682161262724) (lf 13825212494) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107668971721) (lf 1099008065611399276) (lf 128107668971721) (lf 128107668971721)) (lf 16846266603) (lf 3506545))) (node (node (node (lf 40134926016521) (lf 109964249989192) (lf 40134926016521) (lf 40134926016521)) (node (lf 1482805) (lf 6442926120) (lf 1482805) (lf 1482805)) (node (lf 6510223433) (lf 104464745218086) (lf 6510223433) (lf 6510223433)) (lf 8523817079)) (node (node (lf 113811198697607) (lf 864774699392434200) (lf 113811198697607) (lf 113811198697607)) (node (lf 94905178124558541550600218) (lf 100063611977782) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973286937) (lf 1153035865762168882) (lf 5973286937) (lf 5973286937)) (lf 140204578889967)) (node (node (lf 1677893641) (lf 112162266251316) (lf 1677893641) (lf 1677893641)) (node (lf 1663171) (lf 1099000915631702052) (lf 1663171) (lf 1663171)) (lf 1925283) (lf 3375425)) (node (node (lf 57727112241161) (lf 819741997224230942) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197963) (lf 6936777487219280986120) (lf 13893197963) (lf 13893197963)) (lf 139104127639725) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 1597612) (lf 1335429) (lf 1335429)) (node (lf 130304812884139) (lf 810734800788160542) (lf 130304812884139) (lf 130304812884139)) (node (lf 130305886822541) (lf 6936714443421567451156) (lf 130305886822541) (lf 130305886822541)) (lf 140203773255855)) (node (node (lf 13624254603) (lf 100065222246416) (lf 13624254603) (lf 13624254603)) (node (lf 12685058213) (lf 113261241024570) (lf 12685058213) (lf 12685058213)) (node (lf 102762089264516544363790356) (lf 103366038880306) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16980599027)) (node (node (lf 114908697043081) (lf 139648580960286) (lf 114908697043081) (lf 114908697043081)) (node (lf 35738356244511) (lf 9298113881832055013440) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810587) (lf 8560226106682844512324) (lf 1810587) (lf 1810587)) (lf 3244301)) (node (node (lf 999903581552459918) (lf 13825065018) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 6912860231) (lf 15839518828) (lf 6912860231) (lf 6912860231)) (lf 7449927719) (lf 3424597))) (node (node (node (lf 4630618117) (lf 786467) (lf 4630618117) (lf 4630618117)) (node (lf 61027123585063) (lf 1134993975837933598) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912858300559) (lf 9003056024455457079316) (lf 114912858300559) (lf 114912858300559)) (lf 16577896691)) (node (node (lf 112709673787525) (lf 864770301345923088) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282388647) (lf 7822239241346715402292) (lf 12282388647) (lf 12282388647)) (node (lf 680007) (lf 127556100358206) (lf 680007) (lf 680007)) (lf 139105067245805)) (node (node (lf 46732801155093) (lf 12081004596) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823216672799) (lf 140751649439752) (lf 69823216672799) (lf 69823216672799)) (lf 8389369933) (lf 3309861)) (node (node (lf 417827) (lf 116561655005256) (lf 417827) (lf 417827)) (node (lf 114912455614661) (lf 855787288863948860) (lf 114912455614661) (lf 114912455614661)) (lf 8121032745) (lf 3539297))) (node (node (node (lf 9597689991) (lf 11544060024) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664227982) (lf 1134993975838441502) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465229) (lf 9002857874867945439268) (lf 5436465229) (lf 5436465229)) (lf 139104664576181)) (node (node (lf 113809185431691) (lf 109961363914776) (lf 113809185431691) (lf 113809185431691)) (node (lf 12886393012) (lf 864791188308705334) (lf 12886393012) (lf 12886393012)) (node (lf 2023623) (lf 130857722298476) (lf 2023623) (lf 2023623)) (lf 9445872510601273245884)) (node (node (lf 3691192343) (lf 109962840309806) (lf 3691192343) (lf 3691192343)) (node (lf 9371810785588483047582) (lf 1062965520469164052) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 106994141370981130044981282) (lf 3408183)) (node (node (lf 56628540153895) (lf 14227865684) (lf 56628540153895) (lf 56628540153895)) (node (lf 8560262142083443769540) (lf 76974940848136) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040943819) (lf 3424633))) (node (node (node (lf 110510650499207) (lf 954875284275494988) (lf 110510650499207) (lf 110510650499207)) (node (lf 29140480991253) (lf 105559559241768) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858317001) (lf 17181229094) (lf 114912858317001) (lf 114912858317001)) (lf 16577880247)) (node (node (lf 7600842263877932630150) (lf 954846691940007960) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723839311931) (lf 1144019866924613690) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564270233) (lf 7674701321951836094524) (lf 14564270233) (lf 14564270233)) (lf 9445881521099734106334)) (node (node (lf 10268876937) (lf 12080578612) (lf 10268876937) (lf 10268876937)) (node (lf 97926681115941660810297348) (lf 14966636582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7047258149) (lf 3522881)) (node (node (lf 1333122667058069512) (lf 918821190502776862) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 59928551710789) (lf 78074720927756) (lf 59928551710789) (lf 59928551710789)) (lf 130307497500845) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 13087719478) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 7084369466302363254814) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 97866467393556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1144045712696787118)) (node (node (lf 11476885643) (lf 112159850332176) (lf 11476885643) (lf 11476885643)) (node (lf 16443154597) (lf 810743596881182766) (lf 16443154597) (lf 16443154597)) (node (lf 134704738771093) (lf 130853829984306) (lf 134704738771093) (lf 134704738771093)) (lf 1144052860663513322)) (node (node (lf 114358941237388) (lf 12214255656) (lf 114358941237388) (lf 114358941237388)) (node (lf 69823350956087) (lf 954873078608461896) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056403) (lf 1153049061915164752) (lf 2056403) (lf 2056403)) (lf 3211535)) (node (node (lf 4362330137) (lf 16912449594) (lf 4362330137) (lf 4362330137)) (node (lf 13490512007) (lf 16376389748) (lf 13490512007) (lf 13490512007)) (lf 15638257831) (lf 3408215))) (node (node (node (lf 10000343173) (lf 1335416) (lf 10000343173) (lf 10000343173)) (node (lf 96218744414351) (lf 7600977379558972555294) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717255) (lf 91270471270436) (lf 131405532717255) (lf 131405532717255)) (lf 16846315699)) (node (node (lf 918813498284261508) (lf 900799096754339856) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819292311) (lf 98962489425972) (lf 12819292311) (lf 12819292311)) (node (lf 103367511432038938879508502) (lf 17181425726) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141304224719037)) (node (node (lf 117108257235091) (lf 13423181896) (lf 117108257235091) (lf 117108257235091)) (node (lf 140200686117047) (lf 950357387305697292) (lf 140200686117047) (lf 140200686117047)) (lf 138553297895628) (lf 3457321)) (node (node (lf 1466531) (lf 139651399532616) (lf 1466531) (lf 1466531)) (node (lf 114912455614601) (lf 140752455172156) (lf 114912455614601) (lf 114912455614601)) (lf 15638249700) (lf 3309933))) (node (node (node (lf 10134610055) (lf 954870335063883822) (lf 10134610055) (lf 10134610055)) (node (lf 92487031319405306755432466) (lf 819750793317302312) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510223439) (lf 8707800041680603316260) (lf 6510223439) (lf 6510223439)) (lf 139104664330421)) (node (node (lf 96217938927759) (lf 10201333784) (lf 96217938927759) (lf 96217938927759)) (node (lf 12886376600) (lf 1144014369366425654) (lf 12886376600) (lf 12886376600)) (node (lf 6510288981) (lf 7010609522600271380530) (lf 6510288981) (lf 6510288981)) (lf 14093884496544365527102)) (node (node (lf 10268893319) (lf 11677728814) (lf 10268893319) (lf 10268893319)) (node (lf 175926223028284) (lf 14966620196) (lf 175926223028284) (lf 175926223028284)) (lf 1876163) (lf 3359035)) (node (node (lf 127005338427527) (lf 983136) (lf 127005338427527) (lf 127005338427527)) (node (lf 8560262142083443769480) (lf 6936714436824497684488) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9224444023324234301610) (lf 3539321))) (node (node (node (lf 110511187370117) (lf 113262784675918) (lf 110511187370117) (lf 110511187370117)) (node (lf 64325524299813) (lf 112156629106728) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912791199944) (lf 7010609516003201613862) (lf 114912791199944) (lf 114912791199944)) (lf 1144050111280365750)) (node (node (lf 1187857) (lf 95668115193886) (lf 1187857) (lf 1187857)) (node (lf 11658900736126696767540) (lf 8053850170) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1007709) (lf 8560226102284798001212) (lf 1007709) (lf 1007709)) (lf 9408965512754617893054)) (node (node (lf 1269787) (lf 105565330604086) (lf 1269787) (lf 1269787)) (node (lf 125908377215173) (lf 14161428530) (lf 125908377215173) (lf 125908377215173)) (lf 6778560549) (lf 3342661)) (node (node (lf 10994736874783047434250) (lf 86869471985694) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100344827939109294114947084) (lf 17181016076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1067481769849749676) (lf 10939990040)))) (node (node (node (node (lf 1597579) (lf 13087801408) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 819742001653530654) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695823) (lf 6936777493816350752788) (lf 1695823) (lf 1695823)) (lf 7449944145)) (node (node (lf 1206973497100812292) (lf 9664659472) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9002857884217955877012) (lf 9371765740242601426990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8117540287063797563540) (lf 107764756545596) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68726792364093)) (node (node (lf 10134659219) (lf 13690830888) (lf 10134659219) (lf 10134659219)) (node (lf 34638576148527) (lf 113257751511118) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056347) (lf 1153051262549065832) (lf 2056347) (lf 2056347)) (lf 3490073)) (node (node (lf 6510092319) (lf 113262583201856) (lf 6510092319) (lf 6510092319)) (node (lf 8486430125394151096454) (lf 1004406082942500914) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16577781927) (lf 3391835))) (node (node (node (lf 11074117765) (lf 17046986878) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971407) (lf 927828392710619166) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125297862) (lf 114360215797796) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 66528306159669)) (node (node (lf 1171471) (lf 86871619387416) (lf 1171471) (lf 1171471)) (node (lf 105015642841255) (lf 9298023803242437673012) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023641) (lf 127557308317776) (lf 2023641) (lf 2023641)) (lf 139104664527037)) (node (node (lf 117110136316053) (lf 1409120) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642808479) (lf 14966439950) (lf 105015642808479) (lf 105015642808479)) (lf 778271) (lf 3162419)) (node (node (lf 99517413499013) (lf 13691191372) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455598217) (lf 1098994320709419076) (lf 114912455598217) (lf 114912455598217)) (lf 15638233288) (lf 3375473))) (node (node (node (lf 13356032135) (lf 918844288233209928) (lf 13356032135) (lf 13356032135)) (node (lf 1089971177462849698) (lf 98962489376808) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 5436448841) (lf 1153055656032239652) (lf 5436448841) (lf 5436448841)) (lf 1135041812513849524)) (node (node (lf 113810124955787) (lf 819738698957897752) (lf 113810124955787) (lf 113810124955787)) (node (lf 33539064487963) (lf 927841585239539766) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510288969) (lf 1153024870645727282) (lf 6510288969) (lf 6510288969)) (lf 141304358985919)) (node (node (lf 10671546503) (lf 100067638165556) (lf 10671546503) (lf 10671546503)) (node (lf 140750441922748) (lf 1004406082002976804) (lf 140750441922748) (lf 140750441922748)) (lf 1892547) (lf 3244349)) (node (node (lf 1035927981061849222) (lf 17046683768) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7181295691) (lf 104462731952136) (lf 7181295691) (lf 7181295691)) (lf 7315693645) (lf 3416479))) (node (node (node (lf 900803497552822404) (lf 138551552344160) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11363716799950764785684) (lf 138546787385384) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 696403) (lf 1153035864956862502) (lf 696403) (lf 696403)) (lf 13872496543863466164312)) (node (node (lf 1140973577) (lf 105563719991326) (lf 1140973577) (lf 1140973577)) (node (lf 139101174472877) (lf 7822320312737077985344) (lf 139101174472877) (lf 139101174472877)) (node (lf 1007691) (lf 1153052359107919932) (lf 1007691) (lf 1007691)) (lf 141304291885248)) (node (node (lf 86871821664394) (lf 116560447045686) (lf 86871821664394) (lf 86871821664394)) (node (lf 8412670172896167502018) (lf 14161526846) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638241445) (lf 3375437)) (node (node (lf 783720904639398026) (lf 783713200473751582) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 1153055654421626892) (lf 112713566560397) (lf 112713566560397)) (lf 7449731119) (lf 89620398997528))))) (node (node (node (node (node (lf 1106053) (lf 1335336) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 7527082316872943042590) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960662733) (lf 1153024868229808142) (lf 130306960662733) (lf 130306960662733)) (lf 140203773452495)) (node (node (lf 9597722763) (lf 11543904272) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460787) (lf 900818893063913524) (lf 134702859460787) (lf 134702859460787)) (node (lf 1744981) (lf 8560136020396645777450) (lf 1744981) (lf 1744981)) (lf 8389615675)) (node (node (lf 79724190736521) (lf 10603986974) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564735) (lf 927847082797678656) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 1153049060707205182) (lf 1810643) (lf 1810643)) (lf 3514795)) (node (node (lf 105014032031887) (lf 12885426234) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 15570985064) (lf 1630279) (lf 1630279)) (lf 16443547813) (lf 3457359))) (node (node (node (lf 2483101701) (lf 13826023502) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810471) (lf 927828389891883038) (lf 61026049810471) (lf 61026049810471)) (node (lf 100948774286038799349235726) (lf 1153024868632461332) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 202317388120144)) (node (node (lf 112709673787531) (lf 7379562399781945344016) (lf 112709673787531) (lf 112709673787531)) (node (lf 11437512784544503578646) (lf 9371810776238875213870) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 729159) (lf 134153036005436) (lf 729159) (lf 729159)) (lf 14020088509751603462204)) (node (node (lf 7748434236364146507923) (lf 16912449576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705567) (lf 139646433427552) (lf 69823216705567) (lf 69823216705567)) (lf 8389402717) (lf 3522847)) (node (node (lf 303139) (lf 139650862661696) (lf 303139) (lf 303139)) (node (lf 99135754527523827993837576) (lf 1099000916571226162) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 8121032805) (lf 3473761))) (node (node (node (lf 7231862348606289805445) (lf 107214464712756) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1071961176664260774) (lf 86869472444446) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 9002812838871671652388) (lf 1712209) (lf 1712209)) (lf 68727329300565)) (node (node (lf 81605370723245044590043146) (lf 100065759117336) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 12953510041) (lf 98964100350004) (lf 12953510041) (lf 12953510041)) (node (lf 1827015) (lf 130857453863016) (lf 1827015) (lf 1827015)) (lf 9445872513900345000124)) (node (node (lf 954862087250813060) (lf 100067235512366) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1144019871287656622) (lf 950362885400789012) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 12986944728738600517712) (lf 3506485)) (node (node (lf 8412526040113556504708) (lf 13825409102) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013001) (lf 140753461993582) (lf 119311039013001) (lf 119311039013001)) (lf 15906726091) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 1144024269602144328) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538661834789) (lf 139646432919592) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750363153) (lf 114360350015526) (lf 53331750363153) (lf 53331750363153)) (lf 8121147447)) (node (node (lf 113811198828687) (lf 9298023787849274884120) (lf 113811198828687) (lf 113811198828687)) (node (lf 94905178124557991190806554) (lf 1135007169977778230) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120901657) (lf 1153049059901898802) (lf 8120901657) (lf 8120901657)) (lf 140204578889919)) (node (node (lf 10330573011789929414664) (lf 113261777895476) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1613893) (lf 140751649669156) (lf 1613893) (lf 1613893)) (lf 1990851) (lf 3408193)) (node (node (lf 57727112224777) (lf 86865311236126) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772246155) (lf 9002812823478508863496) (lf 15772246155) (lf 15772246155)) (lf 130307900154029) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 12080930868) (lf 1597573) (lf 1597573)) (node (lf 130303739125901) (lf 810734802398773278) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629901) (lf 8560027921910960783380) (lf 130306960629901) (lf 130306960629901)) (lf 1144045712696983758)) (node (node (lf 10403045515) (lf 9664151568) (lf 10403045515) (lf 10403045515)) (node (lf 12685058197) (lf 11543707706) (lf 12685058197) (lf 12685058197)) (node (lf 102762974726248130400632852) (lf 104465550524466) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980599019)) (node (node (lf 79724123619464) (lf 1409064) (lf 79724123619464) (lf 79724123619464)) (node (lf 69823350956091) (lf 1135012667536113728) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056415) (lf 8707800059272789360708) (lf 2056415) (lf 2056415)) (lf 3293453)) (node (node (lf 999903581552427150) (lf 14227767354) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 5302181895) (lf 15973638254) (lf 5302181895) (lf 5302181895)) (lf 16040927463) (lf 3473749))) (node (node (node (lf 2483200005) (lf 1335392) (lf 2483200005) (lf 2483200005)) (node (lf 61026049777679) (lf 1144001175226892318) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967751) (lf 1153049057888632852) (lf 131405666967751) (lf 131405666967751)) (lf 16846332147)) (node (node (lf 112711552868493) (lf 9298023783451228373008) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388631) (lf 819754094670823476) (lf 12282388631) (lf 12282388631)) (node (lf 974919) (lf 129755123646526) (lf 974919) (lf 974919)) (lf 139105067245757)) (node (node (lf 10182836929063844724740) (lf 12215222326) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823216607263) (lf 950340894631034892) (lf 69823216607263) (lf 69823216607263)) (lf 14832804045) (lf 3326245)) (node (node (lf 1351843) (lf 13422559304) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 950367286131720252) (lf 128106595147973) (lf 128106595147973)) (lf 7047028777) (lf 3195235))) (node (node (node (lf 10134560903) (lf 13087637624) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 9372080983420424912926) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 1153024869706203172) (lf 53331750412361) (lf 53331750412361)) (lf 134706483601589)) (node (node (lf 87420906365063) (lf 112160387203096) (lf 87420906365063) (lf 87420906365063)) (node (lf 105565331554456) (lf 100062001053750) (lf 105565331554456) (lf 105565331554456)) (node (lf 1630359) (lf 17181802604) (lf 1630359) (lf 1630359)) (lf 2089087)) (node (node (lf 3691241495) (lf 112161863598126) (lf 3691241495) (lf 3691241495)) (node (lf 1144019320927797406) (lf 140751649538068) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1892581) (lf 3424567)) (node (node (lf 88859811084653856798556166) (lf 14228062292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7969930299079227113608) (lf 78074452492296) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040943787) (lf 3449251))) (node (node (node (lf 110511187370119) (lf 112163273048140) (lf 110511187370119) (lf 110511187370119)) (node (lf 64324987412517) (lf 1144019866924613672) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858316945) (lf 7010564480006927826982) (lf 114912858316945) (lf 114912858316945)) (lf 17114783975)) (node (node (lf 7600842271574581174410) (lf 83570937561112) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 68723570860085) (lf 112156629106746) (lf 68723570860085) (lf 68723570860085)) (node (lf 119311240331416) (lf 8560145037491505184828) (lf 119311240331416) (lf 119311240331416)) (lf 9445881521099733975230)) (node (node (lf 14563877013) (lf 138550545711156) (lf 14563877013) (lf 14563877013)) (node (lf 97926681115943859833552900) (lf 140751649685542) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315693637) (lf 3547567)) (node (node (lf 1400875) (lf 927828389891735582) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 1153002877862707212) (lf 59928551661581) (lf 59928551661581)) (lf 139104127393965) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 1335354) (lf 1597575) (lf 1597575)) (node (lf 130304812884109) (lf 7527091324072197799966) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 127553281785876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1144045712428351662)) (node (node (lf 13624500363) (lf 113259361976336) (lf 13624500363) (lf 13624500363)) (node (lf 16443154581) (lf 819750793585803310) (lf 16443154581) (lf 16443154581)) (node (lf 121510330671253) (lf 134152364916786) (lf 121510330671253) (lf 121510330671253)) (lf 2072701)) (node (node (lf 114358941237384) (lf 475176) (lf 114358941237384) (lf 114358941237384)) (node (lf 35738356146207) (lf 927853679867445324) (lf 35738356146207) (lf 35738356146207)) (node (lf 1728667) (lf 1153051260938453072) (lf 1728667) (lf 1728667)) (lf 3178773)) (node (node (lf 6509813785) (lf 17046683706) (lf 6509813785) (lf 6509813785)) (node (lf 15503843527) (lf 2097363) (lf 15503843527) (lf 15503843527)) (lf 16577847527) (lf 3424599))) (node (node (node (lf 11074084997) (lf 1597560) (lf 11074084997) (lf 11074084997)) (node (lf 131403384971431) (lf 918821191845249054) (lf 131403384971431) (lf 131403384971431)) (node (lf 113813078204559) (lf 97867541135396) (lf 113813078204559) (lf 113813078204559)) (lf 9224480056519836713138)) (node (node (lf 918828891648401546) (lf 7600977371862391160848) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16577454263) (lf 7379562419573154644020) (lf 16577454263) (lf 16577454263)) (node (lf 1777875) (lf 114362363281476) (lf 1777875) (lf 1777875)) (lf 141304224653501)) (node (node (lf 117110136283283) (lf 13691617356) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115691307167) (lf 950362884863918092) (lf 106115691307167) (lf 106115691307167)) (lf 794719) (lf 3522857)) (node (node (lf 1351717) (lf 113263388508236) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 1071979319612260414) (lf 128106595147913) (lf 128106595147913)) (lf 128108541542600) (lf 3342701))) (node (node (node (lf 11208351879) (lf 918841538581725238) (lf 11208351879) (lf 11208351879)) (node (lf 100617462112403) (lf 927837185984806952) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750412305) (lf 1153035864822644772) (lf 53331750412305) (lf 53331750412305)) (lf 134705544077493)) (node (node (lf 113810124972175) (lf 10201530392) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638710399027) (lf 864791190456238134) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385289) (lf 7674692309255023198258) (lf 5973385289) (lf 5973385289)) (lf 14093884494345342271550)) (node (node (lf 12282175639) (lf 11677925422) (lf 12282175639) (lf 12282175639)) (node (lf 12953575613) (lf 950357388916310052) (lf 12953575613) (lf 12953575613)) (lf 1876131) (lf 3391803)) (node (node (lf 819750800901554310) (lf 16912449632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8560262142083443753096) (lf 9002749773083725561864) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1941613) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 116561319559252) (lf 110511187435657) (lf 110511187435657)) (node (lf 64325524299797) (lf 1144027563506122792) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912791199888) (lf 1153024869840420902) (lf 114912791199888) (lf 114912791199888)) (lf 13872496543863466164312)) (node (node (lf 9346855575561) (lf 98966650126366) (lf 9346855575561) (lf 9346855575561)) (node (lf 1423205656265465908) (lf 139646433230906) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 761883) (lf 1153035866433257532) (lf 761883) (lf 761883)) (lf 141304359002305)) (node (node (lf 3959676955) (lf 109963377180726) (lf 3959676955) (lf 3959676955)) (node (lf 117111478853765) (lf 14966734898) (lf 117111478853765) (lf 117111478853765)) (lf 15906709733) (lf 3424585)) (node (node (lf 10994736881380117200906) (lf 1134993975837786142) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100344827939109294114897932) (lf 1153019370537369612) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1957999) (lf 13087473688)))) (node (node (node (node (lf 1335443) (lf 13423108168) (lf 1335443) (lf 1335443)) (node (lf 1062952877763674252) (lf 9297978755151535980574) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523106831) (lf 9002812830075578630164) (lf 44535523106831) (lf 44535523106831)) (lf 7315726417)) (node (node (lf 1207006482650996746) (lf 138548129792016) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 1499191) (lf 864786790262194222) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 114361826410556) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 14020088513050675347548)) (node (node (lf 10403094675) (lf 13825065000) (lf 10403094675) (lf 10403094675)) (node (lf 34638576148511) (lf 116556286394452) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224371956932425629850) (lf 1153055660595642472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359007)) (node (node (lf 4362280977) (lf 116561118134336) (lf 4362280977) (lf 4362280977)) (node (lf 1646665) (lf 855781791305809970) (lf 1646665) (lf 1646665)) (lf 15503777959) (lf 3318163))) (node (node (node (lf 13221601413) (lf 17047249022) (lf 13221601413) (lf 13221601413)) (node (lf 105015105872015) (lf 9298086841542593069086) (lf 105015105872015) (lf 105015105872015)) (node (lf 8191291231262545068174) (lf 127554355527716) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727597867093)) (node (node (lf 25840603766799) (lf 10200875032) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802505322663) (lf 918833286473154612) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777815) (lf 129756331606096) (lf 1777815) (lf 1777815)) (lf 139104664395965)) (node (node (lf 117110136283269) (lf 1409144) (lf 117110136283269) (lf 117110136283269)) (node (lf 140200551833775) (lf 950349691261059092) (lf 140200551833775) (lf 140200551833775)) (lf 1827023) (lf 3227955)) (node (node (lf 125905692565637) (lf 138552156323916) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906181) (lf 1098994321514725456) (lf 128107668906181) (lf 128107668906181)) (lf 7315742763) (lf 3441009))) (node (node (node (lf 7305658333200028598407) (lf 927851487487967304) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 100062001020968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 7010528451209908797478) (lf 6510223437) (lf 6510223437)) (lf 1103514964915290292)) (node (node (lf 113811198697611) (lf 7379562404179991855128) (lf 113811198697611) (lf 113811198697611)) (node (lf 67624059232307) (lf 954863183003811894) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120967257) (lf 8781505960878864318514) (lf 8120967257) (lf 8120967257)) (lf 141304358953199)) (node (node (lf 12282224791) (lf 12080070708) (lf 12282224791) (lf 12282224791)) (node (lf 565315) (lf 950373881590972452) (lf 565315) (lf 565315)) (lf 1892515) (lf 3277117)) (node (node (lf 8486322024707295297670) (lf 139654889193596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893214411) (lf 114358336749576) (lf 13893214411) (lf 13893214411)) (lf 8389501005) (lf 3441021))) (node (node (node (lf 900803498022609030) (lf 138551552344184) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12685058227) (lf 810743601981456430) (lf 12685058227) (lf 12685058227)) (node (lf 1745107) (lf 1153049059096592422) (lf 1745107) (lf 1745107)) (lf 1693419988264484952)) (node (node (lf 44531361898505) (lf 109961766567966) (lf 44531361898505) (lf 44531361898505)) (node (lf 139100905971885) (lf 900825485033406528) (lf 139100905971885) (lf 139100905971885)) (node (lf 614427) (lf 1153055657642852412) (lf 614427) (lf 614427)) (lf 17249059008)) (node (node (lf 1302559) (lf 12214599734) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 14966833214) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16443613413) (lf 3391821)) (node (node (lf 1053937981860438178) (lf 7084333437505344225310) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 130305886871693) (lf 103363622961166) (lf 130305886871693) (lf 130305886871693)) (lf 69826438094895) (lf 10603487262))))) (node (node (node (node (node (lf 1138821) (lf 1597480) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 7600869293167915466782) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510062301325) (lf 90169885884436) (lf 121510062301325) (lf 121510062301325)) (lf 140203773452463)) (node (node (lf 10403029131) (lf 95667175669776) (lf 10403029131) (lf 10403029131)) (node (lf 134702322573477) (lf 98967590207540) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 1153024870108856362) (lf 64327135043605) (lf 64327135043605)) (lf 8523833403)) (node (node (lf 114908697059469) (lf 10604183582) (lf 114908697059469) (lf 114908697059469)) (node (lf 35738356244535) (lf 954868680561950784) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810635) (lf 1153052359242137662) (lf 1810635) (lf 1810635)) (lf 3293449)) (node (node (lf 999886538786652302) (lf 13422362682) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5302198343) (lf 15571083368) (lf 5302198343) (lf 5302198343)) (lf 15369543845) (lf 3490127))) (node (node (node (lf 1409392645) (lf 14228414548) (lf 1409392645) (lf 1409392645)) (node (lf 34637770743823) (lf 86867861520414) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465358) (lf 1153025968144105492) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1990771)) (node (node (lf 112711552835723) (lf 7527136352371890192400) (lf 112711552835723) (lf 112711552835723)) (node (lf 11437512784544503480342) (lf 95665565466670) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 974937) (lf 17181409340) (lf 974937) (lf 974937)) (lf 141304224768245)) (node (node (lf 1220629) (lf 17046683688) (lf 1220629) (lf 1220629)) (node (lf 34638307647519) (lf 14161084424) (lf 34638307647519) (lf 34638307647519)) (lf 6241820749) (lf 3227941)) (node (node (lf 319523) (lf 112163608428616) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877768) (lf 140751649783858) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7047258153) (lf 3490145))) (node (node (node (lf 2617319431) (lf 11544059962) (lf 2617319431) (lf 2617319431)) (node (lf 1071952929991475342) (lf 1134993975838244894) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523156041) (lf 1153019372147982372) (lf 44535523156041) (lf 44535523156041)) (lf 68727329169461)) (node (node (lf 87420906365067) (lf 10201022488) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953493657) (lf 1135006070466150452) (lf 12953493657) (lf 12953493657)) (node (lf 2023647) (lf 134155988795496) (lf 2023647) (lf 2023647)) (lf 9445872513899808129212)) (node (node (lf 1237015) (lf 11677417518) (lf 1237015) (lf 1237015)) (node (lf 1144019871287656606) (lf 950367283447365652) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 876645) (lf 3522869)) (node (node (lf 1368103) (lf 138552290541646) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 140753864646772) (lf 128107132035209) (lf 128107132035209)) (lf 15906726059) (lf 3375481))) (node (node (node (lf 79790579942186610048679940) (lf 927853686511222860) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 33538661834773) (lf 900825483422728232) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436416017) (lf 127554489745446) (lf 5436416017) (lf 5436416017)) (lf 8523800631)) (node (node (lf 6420178585566483398790) (lf 9371810764144247308312) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548349) (lf 1144014369366736950) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 1153052358436831282) (lf 14564368585) (lf 14564368585)) (lf 140204578824383)) (node (node (lf 10268893333) (lf 116560312827956) (lf 10268893333) (lf 10268893333)) (node (lf 46734412161093) (lf 140752454975524) (lf 46734412161093) (lf 46734412161093)) (lf 1990819) (lf 3440961)) (node (node (lf 10920940888539839889416) (lf 864777994169024542) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8634004080183119200394) (lf 9002857859474782650376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104127590605) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 13087703092) (lf 1138823) (lf 1138823)) (node (lf 103915460010125) (lf 9297969747952281223198) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 9002749779680795328532) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1144045712696983726)) (node (node (lf 11476787339) (lf 105562780467216) (lf 11476787339) (lf 11476787339)) (node (lf 16443220149) (lf 109962706485320) (lf 16443220149) (lf 16443220149)) (node (lf 134704738771141) (lf 114361155321906) (lf 134704738771141) (lf 134704738771141)) (lf 17114816755)) (node (node (lf 936828446616682632) (lf 11677319208) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35738356211759) (lf 918844281589432392) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826971) (lf 1153035866970128452) (lf 1826971) (lf 1826971)) (lf 3326221)) (node (node (lf 8191210140077751713934) (lf 786490) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893181639) (lf 15973736558) (lf 13893181639) (lf 13893181639)) (lf 16577798375) (lf 3490133))) (node (node (node (lf 4630814725) (lf 786499) (lf 4630814725) (lf 4630814725)) (node (lf 61027123585039) (lf 9371810767442782191646) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912858267791) (lf 1153052356423565332) (lf 114912858267791) (lf 114912858267791)) (lf 16443662515)) (node (node (lf 112711552835717) (lf 9371810759746200797200) (lf 112711552835717) (lf 112711552835717)) (node (lf 16577388723) (lf 9297978767246163886132) (lf 16577388723) (lf 16577388723)) (node (lf 581655) (lf 130854635290686) (lf 581655) (lf 581655)) (lf 139105067180221)) (node (node (lf 10182981059645083369476) (lf 1409082) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115691372719) (lf 14161117196) (lf 106115691372719) (lf 106115691372719)) (lf 16980353237) (lf 3211559)) (node (node (lf 1368227) (lf 13422755912) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 1044951124644003900) (lf 110514274869385) (lf 110514274869385)) (lf 66527500509225) (lf 3309923))) (node (node (node (lf 11208302727) (lf 139649520787582) (lf 11208302727) (lf 11208302727)) (node (lf 32439284441139) (lf 11543707688) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465225) (lf 1153025969217847332) (lf 5436465225) (lf 5436465225)) (lf 139104664461525)) (node (node (lf 96216999387271) (lf 113259898847256) (lf 96216999387271) (lf 96216999387271)) (node (lf 12215287960) (lf 100063611666486) (lf 12215287960) (lf 12215287960)) (node (lf 2023575) (lf 17181818990) (lf 2023575) (lf 2023575)) (lf 14093884496544902529118)) (node (node (lf 10268893331) (lf 113261375242286) (lf 10268893331) (lf 10268893331)) (node (lf 1581121) (lf 140752454844436) (lf 1581121) (lf 1581121)) (lf 1925349) (lf 3506487)) (node (node (lf 100617059360903) (lf 138552693194836) (lf 100617059360903) (lf 100617059360903)) (node (lf 8560226109437932765320) (lf 90169080578056) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846250155) (lf 3473785))) (node (node (node (lf 84122371432581) (lf 112163273244748) (lf 84122371432581) (lf 84122371432581)) (node (lf 64324987412501) (lf 109957605818408) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858284177) (lf 8560090982201348735014) (lf 114912858284177) (lf 114912858284177)) (lf 17114783927)) (node (node (lf 7600842271574581174406) (lf 10603528222) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 68723839311925) (lf 113256140750906) (lf 68723839311925) (lf 68723839311925)) (node (lf 761939) (lf 9002866895261339729980) (lf 761939) (lf 761939)) (lf 9445881521099197104318)) (node (node (lf 14563877001) (lf 139650057355316) (lf 14563877001) (lf 14563877001)) (node (lf 117111747322053) (lf 14161362986) (lf 117111747322053) (lf 117111747322053)) (lf 7315693605) (lf 3227973)) (node (node (lf 10994520702000933650442) (lf 954849988058611742) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 100344827939109294114947140) (lf 103363488743436) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1135037413930598604) (lf 10939924496)))) (node (node (node (node (lf 1204363) (lf 1597498) (lf 1204363) (lf 1204363)) (node (lf 846771849111306380) (lf 7600878300367170224158) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 134150351650836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449976937)) (node (node (lf 7453250302387237781643) (lf 116557896908816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859460757) (lf 819750796135940142) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470204565) (lf 17181327410) (lf 134704470204565) (lf 134704470204565)) (lf 68727329366077)) (node (node (lf 114358941221000) (lf 12885426216) (lf 114358941221000) (lf 114358941221000)) (node (lf 69823350956079) (lf 954875279242330188) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056395) (lf 1153052360450097232) (lf 2056395) (lf 2056395)) (lf 3227925)) (node (node (lf 4362330129) (lf 109964048269376) (lf 4362330129) (lf 4362330129)) (node (lf 13893165191) (lf 2097375) (lf 13893165191) (lf 13893165191)) (lf 16040911047) (lf 3490135))) (node (node (node (lf 13221568645) (lf 16912769148) (lf 13221568645) (lf 13221568645)) (node (lf 105015105904783) (lf 918821193455861790) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532717199) (lf 103365099356196) (lf 131405532717199) (lf 131405532717199)) (lf 2007157)) (node (node (lf 918828891447050372) (lf 918813495263854608) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282290327) (lf 7822284277342989189172) (lf 12282290327) (lf 12282290327)) (node (lf 1827033) (lf 127556503011396) (lf 1827033) (lf 1827033)) (lf 141304224522429)) (node (node (lf 99516071190661) (lf 13825835086) (lf 99516071190661) (lf 99516071190661)) (node (lf 140200686117039) (lf 1098994316951322636) (lf 140200686117039) (lf 140200686117039)) (lf 778319) (lf 3162411)) (node (node (lf 10773348921001831055364) (lf 116561923440716) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 119311039013061) (lf 1098994320306765886) (lf 119311039013061) (lf 119311039013061)) (lf 128108541542600) (lf 3211631))) (node (node (node (lf 13355835527) (lf 954870335600754742) (lf 13355835527) (lf 13355835527)) (node (lf 133602945163411) (lf 1144009971319816232) (lf 133602945163411) (lf 133602945163411)) (node (lf 5436465169) (lf 9003056033251550101540) (lf 5436465169) (lf 5436465169)) (lf 1135041812513980628)) (node (node (lf 113811198713999) (lf 138548666662936) (lf 113811198713999) (lf 113811198713999)) (node (lf 34638710399019) (lf 9371810780636921724982) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901717) (lf 8781496953679609561138) (lf 8120901717) (lf 8120901717)) (lf 141304358985975)) (node (node (lf 10671546515) (lf 138550143057966) (lf 10671546515) (lf 10671546515)) (node (lf 17248559295) (lf 1004400584444756004) (lf 17248559295) (lf 17248559295)) (lf 1925351) (lf 3506491)) (node (node (lf 1035927981531652258) (lf 17046683744) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 91268592222216) (lf 1663051) (lf 1663051)) (lf 7315742797) (lf 3219847))) (node (node (node (lf 684626317392527492) (lf 1144030866671910996) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 64324987297813) (lf 116554675683368) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912791167120) (lf 8560145025396877279270) (lf 114912791167120) (lf 114912791167120)) (lf 1693419988264583272)) (node (node (lf 1140973581) (lf 100066161770526) (lf 1140973581) (lf 1140973581)) (node (lf 106115557138605) (lf 1144052852273938490) (lf 106115557138605) (lf 106115557138605)) (node (lf 680011) (lf 9003056046445689634876) (lf 680011) (lf 680011)) (lf 17249059068)) (node (node (lf 10671579283) (lf 112162400469046) (lf 10671579283) (lf 10671579283)) (node (lf 125908377247941) (lf 14161510460) (lf 125908377247941) (lf 125908377247941)) (lf 16443580645) (lf 3457353)) (node (node (lf 96218878664843) (lf 1144001175226744862) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912724082885) (lf 1153029266142167052) (lf 114912724082885) (lf 114912724082885)) (lf 8523735119) (lf 94568939978776)))) (node (node (node (node (lf 1597587) (lf 13423370312) (lf 1597587) (lf 1597587)) (node (lf 1062952877763625100) (lf 9371765731446508404766) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 43435743043599) (lf 1153019371074240532) (lf 43435743043599) (lf 43435743043599)) (lf 1657385143260479568)) (node (node (lf 1207006482449645572) (lf 139647641436176) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 34638307680295) (lf 95665565155374) (lf 34638307680295) (lf 34638307680295)) (node (lf 9002984002601856041108) (lf 127555966140476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14020088513050675347516)) (node (node (lf 12013707411) (lf 14227767336) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705591) (lf 1135023662652194900) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810525) (lf 1153055660864077932) (lf 1810525) (lf 1810525)) (lf 3408159)) (node (node (lf 6509764625) (lf 12885688384) (lf 6509764625) (lf 6509764625)) (node (lf 57729796874309) (lf 950367285460631602) (lf 57729796874309) (lf 57729796874309)) (lf 9076870068535266164902) (lf 3375457))) (node (node (node (lf 11074183301) (lf 109964249595944) (lf 11074183301) (lf 11074183301)) (node (lf 131403384938639) (lf 954849988864278558) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297806) (lf 134151425392676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 68727597867061)) (node (node (lf 43433863553039) (lf 11543969816) (lf 43433863553039) (lf 43433863553039)) (node (lf 9076653868811560468630) (lf 927840485727911988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 130855843250256) (lf 1728711) (lf 1728711)) (lf 139104127525053)) (node (node (lf 810731505810817156) (lf 16912842876) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 140200551833759) (lf 14161182740) (lf 140200551833759) (lf 140200551833759)) (lf 2089183) (lf 3309875)) (node (node (lf 810742502000967812) (lf 139651667968076) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 119310502109321) (lf 140751650029648) (lf 119310502109321) (lf 119310502109321)) (lf 7449960491) (lf 3457393))) (node (node (node (lf 1122313) (lf 954873085252239432) (lf 1122313) (lf 1122313)) (node (lf 1089970077883973778) (lf 1144014369366392872) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53331750395921) (lf 1153014974235623462) (lf 53331750395921) (lf 53331750395921)) (lf 1135041811574325428)) (node (node (lf 96217938911367) (lf 7527136356769936703512) (lf 96217938911367) (lf 96217938911367)) (node (lf 34638576115755) (lf 9298113876334496874550) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 1153025970157371442) (lf 6510288921) (lf 6510288921)) (lf 141304358953151)) (node (node (lf 12282159239) (lf 105565196386356) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 1004417077119418404) (lf 1614019) (lf 1614019)) (lf 1990891) (lf 3309885)) (node (node (lf 22542605918217) (lf 783713199668396062) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 127552476479496) (lf 15772262603) (lf 15772262603)) (lf 13429788191944845590604) (lf 3506557))) (node (node (node (lf 900803498022609028) (lf 83572547584016) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12148170917) (lf 95669054816302) (lf 12148170917) (lf 12148170917)) (node (lf 1728707) (lf 103365502009386) (lf 1728707) (lf 1728707)) (lf 1693419988130267224)) (node (node (lf 5435957263) (lf 112160789856286) (lf 5435957263) (lf 5435957263)) (node (lf 105565801316524) (lf 900825486644019264) (lf 105565801316524) (lf 105565801316524)) (node (lf 1007643) (lf 1153029269497610302) (lf 1007643) (lf 1007643)) (lf 17249042624)) (node (node (lf 4228112399) (lf 12214796342) (lf 4228112399) (lf 4228112399)) (node (lf 8412634141899923931268) (lf 14161576004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906676933) (lf 3457357)) (node (node (lf 1053936882281627786) (lf 783713203023888414) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121510062301381) (lf 104463134605326) (lf 121510062301381) (lf 121510062301381)) (lf 110621361574202983892762670) (lf 10940039198))))))
set_option maxRecDepth 524288 in
private def p29239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3e3c787de8b6b15ec2da4e73818e03340104e71879e0f342bb85910b6539b626e8e6c9cdf199433c4e6d9c321a82735c7c90ce927a64f483529cd3118c3114e678ed60d4a732cda706a5398e27085af0cf93986346868b0ad1397e285851b0d9139763e687749cb7054403a81708fc319f43e387c58fc614e43f086d08e7b1f1439e4e599b5219f272bc6870a720c7c33386d09ba715041c7846f1ba53956332867c9beb13a46fa4d9b8a820cfc6cd4e5381560082245c47b091539462d58cc89c9f0e1c1d34e4d8c4a392e3e58e498f9a1ef2723c367074537d63298df4893b11f4297849c9c8b05c40aa82ca9c870f34720c4cd02e138fe33e85f71c6b38d43e7478f8f521e3a3c0c7e30f0138ee29c86631c7538f61948e2c9c7717e431186d51b721eea71cc2a70e921d8a71bc4a9094e0a9a6e5c47d1b95368623e8da088a316bc2708063070e11441d34e358c461efe3e087be9c6714c4360449986e612626b4c47d0a5e194c6b44e318392318a6fac47d0a5e37d2717c5310d8d38b60e482a69c5711f46fa4e198cf21f6670c87d89c5336c43b24e279c1a19e2712c13d026a0082711c52f0d9138861ee851c9c3f146420b4e1d8266008270dc2ab053538663ed87c89c2f1a1431f8e1585da1a82709c66f1bf714fc37a8dfa9c2311ec31e848c9c1f0a341694e0d8f121f22705c06f00d20082704c6430cf136b63318dac9c0f0b843a587558fb61d52702c6831b691d263f187488c07180c6ff4e038cf235c66b887489c0336e43e347918fc61e442594dff8cd219b42b4449d89d212723b5c76d0ed537f63f487858f821e126fdc6890dd937e6329852f0d8937de31f86789a5f19946974df5827612726f9c4e11be316a433e4def89b6118c2a24ded81aa34e26f5c08b004137a634586c49bcf12b41d34de58a820cc46f2804b031937962a083311b7e368c0bb80209bc7035c69c47258eda1c926f0c51b0d89377e1398c469bbb0a943a6c7cd0e99369e6d387e09bb714fc19c86ed0a3606226ecc6910d1e15a26ebc4810d1e18d26eac2291945374e06a843c9b9f11f46e74dd1870a13426e7c52d0939373623e849c9b970dbc24c4dc988fa12623d3c7a90f4d01fe08f825880fb01f4002807e9b8f180c30385689b870a7418e8dc29b8b1a1417586a09b87098c12d82ed1b83093c6694dbf8a820cc40ae81889b7b05e406381868ea31db43a84dbb8f3e36e63f187e09b6f14e433383130da136d629c866706561b426d9c1d1057d36c63ed87d88f171e2c35087cd0fb909ee127827a9b5f093c1704dad8a721a0c6d286d10fb21f6c3f24dab8b1a1baa69fcd3f0fb11c8e3d487229b531e9c3d487d09b4f1f8c3b14da58d061a826d1c179031106de01781b69b4314b41b7849a9b3f16742cd84d09b3b17343074d9b8cde1bb26b9c1af0b3a35ca6c6c1af05960ae4268859d1b19097e2af85630246097a6c9c1b11b251c6e3d4871a9b33164c6ba4d978af235242db4d958aee16ca6c9c5c7011208340ff4d7f8126147205cc1b31afd02d605a80070171363e0d98d8e9b23160c32c405380a613423aec7b90eb9363e08f82891841363602d81d89b170d741f6836c8ee31e743b84d898aae16ca1fec3fd081a14726c3c5bd0bbd36162c785689b070e4c0104d818366155c2af81dd002209826bfc00f002e07742ac82609afb047c6bdc1b304bd35e61ab86e10df135de27384d09aeb15d42d94d7380b6076a6a1c0411a8535c63f187c69adf157c3074d6d869e0b326b5c5cf0a391ec63e287b087070d7c20583828e2f1c5c3e2870a9ad3139c24e473b8faa1cea6b3c2a905951b2e28b84148d871b0c28486ca9acb164c2d94d6386be0e0a6aac05b09a1083e6aa82f2837f06b401d820f037d358602a81d88f6b07540eb800f0aae0802397c54b0e5e1f5c3d647038e061ed26afc1ad0086161c0e14d5d8b1a16ca6adc36100ae10e42cb839a9ab3170c2e2851c9aaf170430741f18b7a07c239cc72f0fae1ce20f7c08305e207bc6aac4190eb1354e1af80430b0e0dfa3d9c6e10df91cde1af80430b0e0e0220cc7d50e6d104e20c850708251c562ef809f0f661c363ce870c8e03009c1af808303520b6408c81f50e6e1c043848715013e04bc1f48485070535463858d218f8a1dba624c1ad0086161c0e047278f8a1c9a610c62f04bd1c763f1871c81df15fc36040ed81da003c07742878c5e0a1c32e4c0d9a423472547ca8f181a09d46244a8f84e609dc6104a4f949e16b45474d219a3e185c6904d4f812a1472518c08f0b8e08024f4c7cb0f9a1d9a2ddc5bb13d216ac5184d4d8f9e1dde3e087768b7716b42d489f28b7316ec2a685b89a6f14f469b4d4b846a351a6a4c3bd075a13426a3c5cd0c2135162e4860c9a6b34d40c783d582f200821e7c3d509720f3a6a1c35f092e160c1c145cb8dbe1bf22e4c5cb0b9214726a0c7a10f131f6c3c44d3f8fb61e8269ec5dd15c934ee1ec83f08f0f14fc26886d70a391b9629f84d10dca1472382c7050f0d34e629e838f07ba11ac21e4d37871e110230ac5cd0401184e30a85570c2534d60ab8177031d179e11f81dc8bc317842f385689a67178c2f485689a630c1c697c24f054934b612782e904f534ae27286789a5306240bb813e8117021c045851c9a4f047c12e4d25834a06da691c0390165) (ReplayFast.packedGroup 6 0xc8c50849f993f20c9454a4f4b9e960c7c19589fa9e970c9c18d8329145923a626e88e89e931c7408680bb03013d1e0208d629e8b035c08a4f439c0219f27a0c74d0fce395a79fc6d51b761512474c4d709ca23a279ec3c30762134279dc5910b1e134279ccf3908792c76290848c91d723ac26f8b1c9e73090421d4f298d16161432e4f119c1a12326efc5771e2131367948c4d1bbe336a626c26904da3132794cc5b1e5233f279bc667028b05142a24f358b02084c0e24f3381aa061a798c5410a7e0d32797c14b1a5d3cb626b86430a4e3b3a795c4d70a4e190c3328ece9cff18fc5d8c6831cfe1b42570c6630cca2b825d2c7a70a892e6e33c8b639b5215125adc6630cca2b9a5abcb5717622d6c1368b9a96af2d8c5d2827316ad2d8e134826516c52ece5b38bb304ca2ea2794c26519d11d463a887ec9e4f135c31e85291d9d1d1e3a387d284f70bb413d4f259a563c8e7008e569e43386470b4f1f9cae0c7c0a5824f1e3b199c6ee4f1b8cca395c18f824f1bbb37743f347c59cfe395a0a2c7c50f3d05060a2800902813c6676e84289e2f18f433c4f158bf21b52789c08f00413c462ba86c29e1f0d8c28e4f0d8c8e3852785c4cf031d3c261918ec09e0f16ac03081e89e0b198c33c4f038b8215a270ac6851c29152e2a5877106d13c0634186630d3a19d430b86ce8ec306e4396c7610e59180630286010ad13bfe6e68dc90d8204e477ec57f06fd3bee0bc80db030d1dfe1cd84d087eb12243bf83f49df31e5c3e84ef78ab2196277ac62d0cb13bce04280b09de311bc777c38f08753bb62d5867e9dd712ec26781709dd30e1c3ea4ea78a42134c22c83671d4d3b9e06c80df0041073602a81cc9dcb16bc72a4ee39d8e1b2274fc6671d3d3b861ee84429dbf161c6b14edd8f0a1e9276dc4490fa93b661c784749daf0f341b2848a9dab0d9431b8dc89da7132c2214ed1867e0622767ce2709193b3601e837e8f1f1e3c34e4eb79d6e1fa2765c4231bfa1b3a764c4cf03113b1e28b84169d8b19bc19f86f29d7b198c75e47218f0a1c82761ce610a393b062fc86d29d7f12c433c4ebd8bee1b3a75dc3df081d3ae627d86ce9d6f1e142134eb58cc61b3a3c9c47b07a60f3c1c283650f261e242444255802e04fa0acc15904a917662ec869c9d671a1c758c6630da110de2e4843707cd3abe1f084109d5b00dc1be47ad895a19d22f8c57d0be1057e0af87ac9a8335042444eab8d5e14723c6c7950cf91dfe3bf878c9d2b14843218e949d5310a46fe86d29d4f122c3c487a10a893a96211861f0e0b1c143e14ea382ae0082750c6631d3f1a0c3684e9d8a32110a12ac25502493a6e2c1837e9d333834244465f8bf610a232dc65f0aa2196a74bc5210c7a3a562a28d4109193a4e0ab81249d23172430842dd85ba1402747c66f0dd939b62bc837e9c7b16343794de589ce37326c5c5dd0c3d34d62e681fe9a53010c2c381c48fc71a2437647db8b5219fa3ebc6890dd51f561ec84228f9b37243e5c04106fd1f061ee843c8f7300cc01b849a8f6b057c3d7c05109a11eb60ac80208e03099c38047a98a4a39b20f7c15d1bc906a60d481ee8f3b150469a479b8a8234a23b6c6671c7906de2b981b68bcf06c43da42538ada362a0f8c1a903e107360d785e6835706ac12941a7834e07320f9c1a903e507d60d481f486d30d741b4436b86ba0daa1b6c35d06d906e60d281b8884b14dc212448d88f61232244c47b0911151629a85448da314e436841818a760602369c5390da51b3e29c86ce885314dc21444238a6e108a213c537084d1cd63b687348e8f1db43a347978f521e5a3bcc7a90ef11e663eb87988eff1f043bf47338f821cca259c7cd09651cc63e687308f2b1f343e547438f9a1d0a3bec7db0f291dce3ed877c8e831f6c3a045018fc614023a9c7e30ea51d863b087728e0f1e7438347198f721c62388c7d50e21152e3d7854a8f331eb42a545018f3214023cac79b0a0112ce3ca84b28f2f1e5c25947938f2612ca6f7c5351bdd3a36141862f02420ab412e4dcb89ce14b46e54e8b82a2062236ac5390da934ae3328d2a893314bc24c4dab8a7e36aa72dc4eb1cb5368e2a08da280ff06cc03f4d61835e3582518c1b114610a1e2c28286984306cc6104d4b8b32352a30ac1b10c2907160d681c4838706b40e1437b86be0dea1c0c35f070118d62408634824b120c09241c1835a07020edc1af03b507760d781dc83f706c40fd41d9835e07620ebc1af03ad07560d781d4894311f4250449b88fa126a24fc47d093d0f9e1b183e686fb0d7c1be437f86be0dfa21ec53d08790e6e1b0839a840306c410041fd836207f20ffc1b103fd10fe29e843e887714f421d44418a7a1102221c53d08851bce29f86f28dd714fc37546ef8a7e1bba130c1b304c109760d9825c84b306cc12c425b8366096a693c1b31a4d06362a0818c830f15040c341898a820622376c53f0dd91bc629f86f09c270ccc7094dd78cd2375a744c14f02e13a1e0ae833b031f15040c74e858722134268ac45d0bba3452741c38f08de0f4a1f7c3d907dd3a061ee8414831715040c54e7f9c0219e273ec5770cae39ee2ac85b29cf3149434186631cd939de0a582a6893311f432784989b5719b46d54e758a7a0e3c2684dbd8a8236f23d8c48717211dbe3d8876e9c93188c3bace490ee9)) (q (ReplayFast.packedGroup 6 0x4154831c9a5064a2612822d045145d2b2e1928acaa09b09f415f504785ee0bf482050438b262bae02781da94eb1504530c8d7121206544ea4029805206e2115c22b0a7e1bf45cb49f98a7e15045308aeb2086411a115c22b0a7a14fc3098b8e845f16640eb422b858208bc8268b6b172e0d5c5be822b13f108be5cb835716fa08bc53a506196fa417e1ab8b968ebf0bd404d870d0ebd4176098815894cb1a545328b96a0b701540ea504d9676015416081d4a08314fc817c6fb172d2bae5758a61a0822982575c53f0a82411c510832d865a2baa644cb6b16522a6e0ef8b5294c314fc2a08a6115420c644fd4a618a7e1504185830d140527e629f854113f2280c5308a9a94eb15046444a57918206544794a558b264132529c04f03a927de5a98b8703c22daa4f1c53d0a7e278c52b853d0a7e278c2fd8a7493c717e42fb8a5493bf15044fb89e313be0cac52949f78a7e15044fb8a57064e297a4f1c32d0652278a4f2d02f13c941661ce8472a0af0aa41a342dd86a22de216dc2db05b941562a088faa09f24140d18880a053065c0cd889893cb2794814904ea0a7150453688ee93cb27945be505186320c4c1868a10a09f14fc2a08346a09b0764825c0150ad129b60cd892093cb14fc2a089e50a7e150482589e7064a29b2825c53f0a820c2c18689f6a0930cac18f8a20a08f14fc2a08a9d13fa0c945525025846640922c5c0470b15411618e8aeaa0870c841918a2ea08314fc2a08317062a0c24516503f8a7e1bf2818c53d0a820214818503d8b32183281dc0ad08ed40c60829030a07303cc0594a658a7e1bda1a5c2b10695298618e8aa093cb29844f2831914c940de2c6853d0a7e1704306458b8b16069a81ac53d0a7e184a4fcc53f0a8227e2819c5e50ad140a61619028a063012c0745029a06240a449050318a8223ba817c541124223bc0ca902d858e22f2815c92111de40a60ca88bca04f16646b050258a7a1504047805501e1408e4789021917e0a8e0ca893a85430a8c25882a09a4b00946924f69866a3da280fc5fd0da540761c3844d084921ae2fd8453084d21a643588690041406e317825c9f8300c40828fc0a03317042f74ec38a623b0a80bc3c10af200dc1c05015899a0ed40b843f589aa0fd2809c4db089a1512808c11d011a0082807c4db201b14942a24f098d0e3c22805c15d06620632804c4530bee401c36784a7095a151476e8422a00f1fa43f587850f4e108c802c4a50a89400e274806f027205c2800c4db08c605120fec1fd0402022410f4fff806e15e41e0837e8be7171c2c082070be529be2d585a914dd3ff62d4881e9fc7274c7f189069ff716bc4864ff98f7e1e927fbc52f0a62358a7fac39d0b613fce2bf85830d8530ce2d5891897af16a448c4bcf979e07940f08bd6979f30cc5e74ff18b0a0a4c32e4fef801202ca527c90d0b56293a644c17f11e532162d58c668e7b137422e8b9a8a93078461b45478392243220cc8790b522182179c581038107d60f08c3880070b6417980030eb61d643938419037200040fa40038a92151c16c82f30eb61c9c39e81b9000606aa439c87308c6117442d487390c2113c4394b63833223c216fcb6305be0b546424b6399da0b64644467b89ba2d8c33d4fed9bbe16ca7ebcfd70dea0d6a7f5ca87049e2a327f4c00b016103be297864f01de3722618c26d18613f9e5b1867c9fcb22340cc88f89faf0bec4978fd705f60be47098fe5125930ce0f18c329fcb093c4954fe3832a23527f0c97f1322093c4b54a29941a28a450d4fdf958a2bcc1278ae29fbb005c0a14fdb807e05c27eccdc902853f5e37a8e1305f23ebc64b4fd585f6202a7e9c039028507362cc81cc9fa3163c3394fcf8dde1bc43368dd89f9b15541bf4fcb8a4615127e4c33907a93f1e291845d0a893f1629184590a89036e07080db00413f0e01e8fc1810a02ca7dfc08901653ef601f84a09f7716847c84fb9807e010c24d4fb78a9e18427dac45312c913de27b84229f6713ec2114fb18afa19627d6cdc91f5a37327abc0e51ead3ebe12d86330c621bb27d6c041027d3eae34186791c021b3a7d4ce611de93e9e1f180209f4b14640c74da189ce36827d1c4e707a53e862ab85b09ce700e401e849a87ab3dfc739815b9efe06340c5815b07a93e7e6ff86f09f3b032406780209e6b00ec79a4f9b8d0a1a827ccc08501d5180e37686030ddd3e5e34381449f2b145c2074f93811e18527c8c4bd099a0f427c7c471079d3e361cb80d108793e2e0ca88f49f1328142248a069f0f3dfc12c4f85833221fa7c1c55f0cb93e060a68f1a9eff05dc0ab81889453093c514472d8e5a0da2749c1771d253df60ba82ed0d0a3d9a7bdc31d029a3d540ba874f0e4606027bcc0d314613dde2988f758bda1b1a7b9c5ed082d3dc60bb851c9edf11247b6c3d9084d3dae28b86ee9d47056c7514f6981a6062a7b3c24f063a381c7aa47c58cca1f126fdc6891bf53d96332866313053d8e19a8f6181a6063277ccef90cf93d7e10f8a31042d3d7619a818c9eb70f643be4dfb8d8a0d546fd4f598d0a17743514f55829a3d527abc3e70a390fd6293836707e93d5618e8d2e9ea714947904f518cca3c9a68ccd1919c609b462a4f218c7e3c827a7c63f05da39e27a6c63f0c7a2b027a5c5590cb907162c281c493f33d2c4fc8a95865a) (ReplayFast.packedGroup 6 0x1e6255dc3d9070e18a255bcabb0c7e18f455b4abb9576190c585502f86c211fc2684c338fe2068c4184bd7986616bc5eb50258a7e11f4297868901154066401819b1061405605180a900413a2627481331d114026416819b0ffd37ee26b8dfa9fab40a48274fbb896a130c0b84fab829e04927d3c15300b93e1627580751c892fa65f48d0503ca313a720c4b91c813d9e1c9805c8ebb01d443b875c943f0c2c50f4f5987a60f342bc8d629e47012c01880789ddb135c70448b988c2117422588b89da32cec34382e9049e3b2e3f2875505c13a6623d85270ef93a5e413882900413a564098811004138fe3318e3e8cef19dc253867e9c6b1f1c6dc8b3a9c4f198c6fec5f70daa37f47b64e038a4e135c7014e198c86135c2d58e351dd9380e2d483671bf73a6433f4a758cca380c7aa479189ae18f4244867f06ca3eea1c1c4d707051cbe0a9806d02e119e6270852706ce190c53a416388b6058a314c6630d0e17dc76541638a4e0d9c2728df30b521f243e787890eee122c0b183a88c4319bc334825c8b4b0c3418389828a73057419d818c8717035c3058440834f0f642fb86d50fce1fa43ca874d0f0a1efc21186230c4212bc252838b071a16ac2d285d7054a0a9c33c86290e5e069a27cc5391b721e4427c8eb09be315740d781b10ac618341224a1f860e0c3450f4dbb833a068444c4a55835e29526dac6631f5535de2958f58974b05d47b34b938dea37ea5c7c4db1be12e2e26e8e948fb7136c3ed4b87835e41b25c0c31320912de62bb8d5c96eb055c0c34b7189724052475c8e911d515c6290857085eb160c17a4b6b8d0636da5a9c58d1ae906de0ae8ed0834b06940db42538056094a5a0c6310abe156430886330de51266273849896771a1c1868eb0966317dc7d986d29653110421f83971f4d2bde6f784630f4a1efc3124ae988fa35da54dc63d14eb389c2444a65889a0e1c21144378a3a024421b4a4d8cc638646d24a1180a20ebc1cd49e58d0e402246dc2eb1eb121de2ad85530b651e2e323878a90e32e943ef486789a614a431e878b8f161232432c7e51b621a7242ec63d1a391c9e238872690b70d7c2b2855309d2126c6e4813b0cb10e0e31e83828f1f080410b475f8cc63e5a3adc60f08851d6628d86c68b6f20c43ad87590ebe01d42db86f5106a207c41e866308c613746f987c70fa236e43d3854509e636d416288128b6f15942ad87591faa0b143af816908fe05bc1b0875b100e154c03a85b7001a0b1c0e1801503b627dc268867306c60d6c00d801f02fa05ec372852f0f1e15942a9865d106a203c41486431a391cf6291873c8f1f3ff441a475f900e1d64006855b0aa600542d982c503b60b1c0e187188ebb0d7c1b084eb07a11d6e41881990fe11d6641881950fe91cee0fe82188e0f19bc38347298e52112422c885c8e53219c226885a8e4f0d7c1b0807509d60f3238ccbcf17be30f40ef8c668e0f055426846a59ae23d5234fc87110ca0d9c43b464181960f8c21e4627a03217bc2e186ea8ae3134c2a243838a521e3c24642f5892e0e02179c69f09e61a92178c4dd1d2d0b5e2a28dbb0da50a062728f231ca908ae5b88b8f04522cea107c03d0afe0e0a0f8c1951f0906e601d82f28357150447881a9833624ea096c6290355019e395870700cd00b60c988f0804706644cf400380460a54264850f050604941498003025a0b041a79047045627941318b2916a641ac5ba8b4103be15dc5b5905f0b26076c02a8005035e04645bc8b7d05aa00b4014862703561cec3ac82f0805b086481b82488047000c09682c1208e08ac1a7822113ca098c0118b79172600b40dc81f116fa081c0d48b708373417c096402d96522d4c83581df16d6417c5bc8d9903e100a60fc81f720da412c0ed4023800604b4823822b13ca143428186c50d920d5c011820d04260b5c8354023800627941319047025a0d3c34a850d0a061b245bc8b291662008c080875f0102020c59d8b71204a081c54d8b6a800704b416382c10a1a411c11589e504c6140c0168a65000629d436286c90bc60d5c0dc8029166106e629e853f206208340dc903d048500a65c98b790a1a0d3c29f85410a0629d47f186c50d920bd41ab875b0b562df43938b870e52410c38c864100522d4a001ca65005a2e4c8238b79025a0d3c11589e504c6140c25b8dc91b9a0d7c148828116a62dd42b8800316e206c40fb8e25009e083c4fb472992f6263418f89d08ad716640ed41b9a0620834124402da08e2de414a8283052604b416382c1069e098c5ba8b4120c2150416a802d20862dac14f88db14220654566402d96a600b45c3856b03721ca43ae82f09457065443f41f196fa2e4c0f88b8a8e33081c81b824483e31a5c0f842dd878e01e216bd0371b320912107c3c10b7107c629f854103e22b4457b832b145507c629f854103e22ba418e8a4c83e30c9418f8a1c83530b5c0d48b3104262e2c34b820f03e104b616e904713ca14fc2a08b7916fa0d1c15882a916d62dd48208293052a27dc5a98b4103be0464594902f005a098c2a086950ca6405c5c0857303721ca438c875d025a0bd40d08193120941068339040a0df267c0ca88c8a0db156c0e98020a0d72d4c59481e5170d41a62c981daa0ab013c025824685bb411c16e9054a0cf143429f850320cb1bf436250558a7e))) (q (q (ReplayFast.packedGroup 6 0x15143d08db11c2a26128a6d1090c9a410c464899909ba1494161914b88ba245c4b985451cb316ac3328e58a29305341938e2ca28b15fc2be8dc8a2873b6c4cd513f8182445e2fd9116a21f02b44985109832a410a87bc4e50cca3be285acda1052a372a821c64d133d1f0623687c0954b0c845524e4381ae10f267ec5af122d2c46231845316212b76275852509ba3c9c54d8b9b024e0d942228e429597385c2d790428cbf0e1c32f412b8a5204aa32ac47106de1042029c05700a5122e884848a8c7316ac49245d78b5641dc32a838721ca18e42eb479180960082326d10f034f40a432690f70fca1e240c9819b19fa05f480c900911a6069c09d8adc834f43dc3f3874d0f2a1f943c4831912420b0c4be814d0eda3b944d684eb00ea1cbc0b8814f034e26e46d089cb0a521e420d3c82f1056198c49d8acb088a11bc0d389c28cab138485a464da24a44fc0cd897d13ae19344e584d70a5218f473787c91b6237144c7464d833645144dc814d062219940be9009203233f4274813b1b4224846e789ad0caa193477287c70e920a9c0e489531b8e263c175868522854516188819b228a0d4c8a3c2eb131d45160cd852b0eca36c446d898e9dcb1384772514382ea053438e87490ea6060415382e30176071c0f68246a28316a4465513fa24a0b0c67e513d80d240540894add824e2b744e5513b8c7a371289cc553004144de337833d21d544d61ee846d082937ee1b28dfaa267198c78bc4d71e2d44c673980b2a25f0dd43dc8e731f720112774c4471dd144b66e390f295bb14a456e51118b5e19da7c7c36f00ea3e3a67ed111033633f44ea512b889e188a894c36f09ce360c03583cca24f3df44be512389c216a41c3847b1df1444e4f4867699fb0bbc31f834f0dfe444c32d8cfca227444c1a7912305de066c892902909d2449c738cdcb06de01d42388e70a24f1bfc2dc8a6f060233e2892c1930336234a891c19b137143f687e87dc99fb0c0467e5121815a045a88fc085022d447628b85091b960dbc77a857d081d446e2928b9b89ba2e6a88cc6430ced445e311870508513afe2548ebea22b10b42685113a222066c4c789d50d0a14ac31f90410fba1e5487d8a6c9b23126c6c88dcca223066c4b4510f83362752886cd5b09a1442e2d484e10f2a19fc2568df2a2130d941e74acb80ea405408b47b786562b2a2ffc2e906a5175e2eb85db0f6e17fa7a6c15321592c7e58f8f4d158d3a163388e84a20f120433584d0a20b27a472a4e299c520d4a7acc38f08de3d6258fc2631e9a190c58f51038ca2192c2b44dab9b5616c2880c719121943fe22d8e46a1eb354c87a837ea1fb1e5487dc5ab0ced43e62e883e6a1ef0c647504d8386c2360a87ac57f04313b562fa87d48f1b39843c6467f8f2a397433f8ed5074543ce337833d0de543c633786ea825704ac3c550ef8cda1bca876c6510c96371a875c6ff0dd943a63278dcca1cf193c2f486c8a1cb16a422d86229d4b112c060903c8e43112c06081810e4240f23c6c6c70d8a1924699461f8c3e3a943de84ad0f19438e33b8e4b0c3d14061ec87810a0212ac3ea50e18aaa437e2b38658a1bb00ec8404ef78a9a3bda86dc5530aca196286ccd9f03b542862a690a0a05f156c2b28673205d435e2aa855d0b6143562a9855b0b61434e79d85b08eb7156c1b0856106c61d6a05ec0bd1ef543462aa855d0b65433e2a68f46a19b035c23950cb89ae3b3a1f5c53b02ea1a141f54b4f96ce2d3c1358ba89dbf010c76f50c98b56430a863c5c7040143162d790c286f73fcc1bd50c38cc61a1c19287e09fdb36ac7f64d898a9e3622860c291217f00fc0e150bd8b5640da85dc3c70b713d162378f44946308dc51850b984d2326285bc6710cd634ca85ac45b206d3d0e3318f431d6142ce79d8d749e8716ac7a150b183aa075c02c8d9e82ff05fc21241658dee0d6a0a4c4e502920592857c095040142b61c98ae8a15706b40d88216a15342a4192831d15cd42a657a832b1599429e37a907c9cdb0ee47364add89ae38421c1c38315b91dc62c081c28d3b14742e4869c86d700bc2b9836b0e571dc439581a4a14b171c2f750a38aee3bdc2d950a18aae17ba68dc6971a353ec68498fb0a13f012c03b48658d06219284ec3331d1d297e332866314bd36d62fe8db4a13700f46b150998cde1bc2432c8651d41425e25b851ca12b15f42bf84a0a12715442af85ee9627135c2708b12a1233df4531508f87b211242fe908da00e1b52845c7a7211311247e5508781a20452842c0d70225420e6af83cea10316140e14e7f8cc639fa83fc397088541f634486c6a0f7086434681fca0f314f41c78ae8a0ef16bc29383671bf50fd62ea83f481c7038c01050758a3210f269dc4491a75350626e85230c863502555c63d0c7e2aaa839c323028941c60dd821ea0db0c947595067867203540c54ed987a23b641e75061841e0f3a82fc57f1e8d19061c7864087d736c43c4852b09ae18f424483eb1d31350622c83671a821512828c5850cb1413e1558244a09710fc221838f08f11a7630583e687d70fac34e4f838a9e3e0a246c6430919412619b8fd6a08f1ee40b850438fb219da701c6431c052b4e188830b15a5287e8288a1f14594106177863f0d4140f62fd8f6ca06f393433e4b0b9af60afa3ccc63f0bba0bca2edc5db0bae) (ReplayFast.packedGroup 6 0x1e0e060899f14d60b2c33f8aa308da111453587270c9a14c480c80c10f061f6e3ed895f133a190c2b88da922211f6e53487db14b11e0e2d484e91336442c1c387830f4644fc6f7894909e229942fa85f70f262692551c0c1154619fa3edc6430fb615c2551d10f022d29ae39384e1203219fc060864d0a7637d48b98cfd15aa2c1c535814d0cca11ec2d78e551df21f1c1c283870e922c148a4846d07ba390c5514cfda2e6193480c8df50e4e03044ce85211bde1e8c3ca8cfc956b16a457b47938d1243ca393cdfb0e4e19fc55a8471203201d473880c10f2537ee060899f20322ad403a84eb02aa05c409387271ce203044af8ae9933a2be448b4727a0322ad403a84eb0586193433f84711ce2030429d916112e6267c290814d0e4e049c33284d708f6245c8a991691df21f241c287891dad1c9e26b8819133e01d427582c312e6459c23887270e5e390448b83cd22d20dc43e880210f4e2ba42b8845313351e4e275853b12be25cc4ce899f0c86053433284d70a423b3c3c981270b4237ea738d0190cfe13a47388ab48cff19fc060899e9bd7130c0a98dea94cf0e54268467f81822664847867f14ce03046a0899c8cff03044cc84dd0a46299c22c8545018219fc3d1879512e62e3e3328b8ea11f03048b1895e99fb45b44b9467f8182266429180c12032299c326867f134a198c22c84dd0a8a1e8c3ca8cfd0cf919fe29784e902aa11f429f866f09a20e142d4899909ba116429185450f4613a433f4a678182267c533908ea25f01041e6508f81822664060852309ba26948a9866308ba3f9a708c523211d2ad6060899694cf03044cf80c12032299c03a899694cf299c55a4af989ba14843218e10956b03044cc4a6794ce030429184dd2295299e8b18523018244bc533916308ba40642758e45024e030455a8b8b12bd2ad6060899c94cf137455a8a6715f62be432191758a8a36a487d512fa0320554274853f0cde11f426883850c9a1a2406089971cea148c26e899b08ba15143cf8781225e3a944a45173858640628b8c5af22df1a1c258516d9dca245a8b5c2c312e545a62d58e54a2cf053c0988170a2cb17dc4cd51638182193480c916109ae26644cf845d1f961e8c3ca91530182406416189730cca135c33e51619bea26728afcdcd0942139c6a9515d86f212828acc3dd1f192be6231845d15f1450e2bf8d62a25f43cc2fa860b22854066060906e90db0d9c4364f8fa02a0432734cd711be50bd602082f494db25ec1b38976905f3e044eb47e18b5239a22ebc49b1d363732060c0c114d90e261858319132903061c480c10b5e13840cd89d72186263a258c6630fc10e2e3328e551ae245221c4c19b224a193429f80c10b5e13840be90192012263c0ba830b071225a41748f8f22260d4c31b86430ec61d9c4e5871d0e921e5472e847d09d23d546f98dc91b9a442c4be8661096212b41b2804102661114227815509a206041d289c3072e02ec02f8021204a043a1c4c64d105e20ac36685af09c214ec6fa89cb08f60b0c4be814d0cca395477c87c70f9e0e141c383890e921efc4e191490bae254c4dc846d071541de29880ad0bda44d27c7c52f0a62272c4dc864320ed3d2617e893a9d33043408b846f01e12ba67ac80cb1a7112ce2758139225d107e0d981af057d0306892864d0a76456403a84eb0336263c0ba830b0182275c331868716761f943f387eb0fda1e54391876b15d225f40a68ed1030225a46fa89cb08f6135c259867d070a168474183d3138611c420f8e9913712ba616185ff12d1030689291590336263c03a817d201203044be8ae9139629d44b48f4913723c4449d4f4982fa40648048ae91396135c060897d029a263c185817500ea14ec7c7893b22ba054c0a7901514da05342d58e551e921f1a8aec9cb0a4e0fa426b847b0cca13ac03a8171026e24847ac89c307b216ac72a87c70e920b6c1524f8f82fa402457489cb09ae03044be8665131e0c2c1a987670f2a19f42d58a6c95d303043268df505950306326898f06160554161892112d20ba406089b915d214fc275847d09323e3c76acf3b0b650306161896912420304574c9cb0c86444a060c66f02aa1a2429f84eb00ea11f4744900315d239d41c28d83138640941ec83530ec61e04060844b0849030605d80c1021e254c2228ed521e5456e0868117017611142124a7589ae190c53a4ad386322b4a8acc19b1359455e7fc8622a22716ac8895155817634e28a7c5ab0c4544761c7838aa2133fcc6b150438c9244b2788c471224137962978de49c47194c7114e15931611244c44e118b563c4433b4e0d8eee1e9256ecd4d1be5193632689a32212385431e85290c9a410c56e89971bde1f6e3d187950fb52b7631e80751c1a2b744b94e0d89d6135c31e852902aa05c448b812721f6383470850dfa29e1bca70ac64d2212267470a90df0c9a410c26e8525223a1e8c3ca915512e619945c78996a1bf11c486f51558586257c48b863f21f544762a28def088a265c86fcda1027204ec6e58f8f223a15dc86f511d89d214b423e8da106de01d488e8133079a13146c1808b07c219526fdce411bf60f328a8d15121f5454e2d58916a2a31f246d88798a29f17d48714add8cca2b72884d1090c9a232270ace152085453602a81da9c2b453432684dd0a4a26644af863f08ba)) (q (ReplayFast.packedGroup 6 0xb1416388ef12262444491891f14ea24521f9c1c300ea3c44275817f1eb21d7400e821f1df216cc2e383d107ce15a42f784cb098a1a2c31a86b90a3900760bf80751e2213ac2aa855d001600746b182c704ba050c0b8425d80ea16cc7c8422b8cca3c8a0bfc17f035a06bc2ae855500ea16cc38c880482ff1d7403a8e8908fa3c442758a290152028c80a8d830e5e054c09d82c5231605fc17d84990a5e45ec6a183f30cf6083412e872300aa08aa391c153058a01d423e84eb1ece42cc08383d31aea2d4c79d89e313be3cc45da425d84ba42cc487425da162075c2ac859304ba41ac5ab8a508cf70864364868d040108ae858822f04550fce17d8075202a1c8c05480a31b063e747d38b871cc21b2436285e3041a1bd41ab860d049105fe03a8e8914524054162872f02763c440bf83f30cf628044be89d512d23df44c74a0189ba27d42918a971302244c4ad863f22e927fe26e8fe693eb26f44b1897713e718fc332911a8cf70fcc0bf80751d1228a480a872309d61cbc09d80a90146360c1628f11088a04541e980bb1f3a168433d84dd13da199433e87c70e9227cc224894d215a246a4f9c94f215a24724f6c979089225da3bdc9bd0892271a33dd18112f90fce0bf80751d1228a480a872309d61cbc09d80a90146360c0a982c5013211f4788867b14020fcc222811507a60f3402a85a11a861dec50c8a0b13fe291c4f881c90c7e31a23bdcf890ef6149431f86770f9236c470b8a250892288a3bdca3d089228e21f9c07507e61c8e23790868cf70b1403a8f631e8a3e7408a844507e724141f985230a4a26f21f9c3f3140a27ac50a867b14710fce39183f307b2285c50389ed0cf7199431f85ab0cf51c8e26e8a1d1cb227d21f9c4dd1f961e843b985dd07e505fe27580751d1228a480a872f027602a40518d8302a6462c1628f110e463d8c7a28f9d022a3e9c22281c7120e274c04c897f138a26ec4ec85dd0a560f641f9877b0ee61d243c087a10a8a12940bf8e368e470b1423e807509d628044f987232162075c2c9906b12451c8e0a9809900ea13ac7b380bb020e03441e68365124625fc6448ad512aa053419391490e961d3c3b98723030213d44e289d31a7626ea500c541019a42c47d349f382a60b1423e807509d627cc50d8a371402072454c90b103ae164c8354a999ece041c0688a3b148a11246324a2980ea3a2478884eb021a045c222846f22fe0b1c16291851f3a4634173835506b209641ea919120b62a644f98a1b145228040e48c7095330b141638a9f15322b3c1908cb2953f01d408b846f021a02ec788814d153d464616382c50c3d463e859821aa31b3be40478d832316087c2e385ef06e642846ba83d0a317357c0e1857b07a1187e30f8a972315454631f9150a317254c4ea8969138626e48c58920952f137454b89bd124a396672c8fca952f137433285252236151431f87a312221e548b4461f952e13744bc8913128a25dc4c085fb0b560f642ee861e952f2b9454b8adb155a2b6452e918b8c7e17ec2ee85ab21c546260478200a30b01d42758375200604e424f90a31f212aa631f911a953f2a7c54c8acf0642461254fd189153e2aa48c3c31d230d462619389d91322461e3428175217e1c7c3aa8fe105c146164bc894512ee25c48c1c1750e4146064b48f7b131d45fe03a810d1d12126429784b31f3a37d417d81c31ebd45f6493832b123a37f448d50b3991242cc38c517b80ea13ac1e683d1020e16cc2c98fa6a2f3135c26e8ac09563198c3328ab09b5325ac16283391fae25b44b4895b0a4a244426e91690fa21e9c2a2846908a6222406a89648ceb13742d48def1b5219d28bbc7df0f4e15c28b9c7dd0f2a3c5a89cc1ad2272070a8b6c57b0385458e241847d02853aae35f8eaaa2c3332430d8cc0a08f13a409c9046a2a718bc12d514b82a236f40c3811502ee382a85fc175029a0c740c04299853242fa89fd13f043e28c410b513f807e1dc40e1821d0a9e023c11b82009d73001c0754e2b89d238aa21fc7811b723ae2073c43b087e0e5c073511d85264202887c11d027d3c5618b8f14a15f0d3c06050ad8cca4522847c66f0de53ae62148427095a3ae281ec15103193d4e12c825b002215640ee4afd81e622942338afc9e4713747a94d819bb244b2569c44b2079287e5698a1e963b134c58e448989a61222589c4dd16252dd60828f228e5f13ac39745d182ee2dd215dc5d1215d02e615d8231017236041004029835e00a277fc52f1dfd236e29588da9da73b4c378501987be174a787c5ad15ed3be610e8771042d1e2e29284d30f153b5e1b1835f082d3b3e34186a29ce3182c5514b318daa12b45984e43872a10f2710c3dd20fd2c8629285211641123626e848c9bf711bc88e464188de190267ec5251c2d2c1623f8f0e95bf19bc6e78377097a107c6ec4ad58cc242b2452c46308d22292557c5970c212aae20b841307ba11da551c0d714d711b4534c3dd087d29662f686c88fb7190c737448d8a4212323c1caab15be190c55744898a421222393c53d1c410de61bc849a81c701f42dc871881bb0374071467f80c62f7a326c063074d0ea61ee846b1ddd0306060899f075229ac39380c108c61f6a1d4d0190f0605ac32690190cfe1c9c3c184e900be13842988dcf093618dc1b285a90cee1f3c3bb84630751) (ReplayFast.packedGroup 6 0x3e447ed46b985f61ae436183570f0e28645138a49063e1c8a30fc075021a396c0a88f630c3d1e1e8548723991a42e465841bd96363f7c59285f719b9047e03a811708de043405d875d058a0b1c078801d02fe3c44275865b023e396c3978e4102e23eec77585330992053c12c86e50e46357c8c581bd1f22001c12e85a102f63a642ab85590b1a0f9c28e8693066e1bc41ac8787148a2c8c5718ac51b862bca3c3cb1f0cee1f1c38e8c17120a1e1c3c5caad217e2aca3c3cca504ce3252391c7230e32076c0ea82332142086a391c3b9079e0114789821a8dcb27c43918a78823f01d4086875d058a0b1c078801d02fe3c44275812702ce047c0668f63018e0e0c30f835506b20f54745803f0a2a1b948c78a7714ba29cc53c8f2b14b51b9632d820b040218542a785570b661c6453c8b1f1819187e063913f07aa00fc281c217218e087a08fc0f113a6047c078890502fe01d408b82c701e22c7c086865b08de111405d82c51e2213ac30f8723019e0e0c372850307621dee2d58cc68dcb1c641e7821e8a0700fc8c5438383b6433c178411f80ea045c2378445021a02ec16282c701e23c44173811f0c3e03c416382c500ea043405d8117024e0b9c08f8f110a061c8c0bf8b1f06b20d540b3865b08de13ac06780c90e4a1b941c1803f23160ec472846e59ae6076c2cd85990dc90e0e05d872307061c62392c11d02f51c8e52e8a5b1ef6298a1c1cb1f0a66196c05d83b1079e086c0fc823b07ce1b9426084c70a3a1a048c083828dcb1bc48548bb717721342281ca35141627c48a88a46879f42846ba438395ca2b6469e8382823f29145918ae3230e2bca078c01d02fe01d4788875d01e2051c0a8814f02a6055480a810d022e111423783cf023e241c4dd89c50e4a276c7eb833713220c148c18954879f137403a8f1102fe00743ae80f102a6053c80a8421022e11bc222810d02aa05441e785450f3e1e8c38e87810f2a137428188ef22d223da281c0bb0a0625e44bb8ea51eda25142fb90491305140e26e90bf22d22452251c91f22d225ea210c5210a4626da1e7c4dd022e11142a284dd0f461e541e7879f0f021084489897912ee25ec2d583d90c7a1eb48ad44218f461e5433291691e2e247a1e7c92522d2260208fc9d9164202ec0aa8151132225fc48386850a6a05d485f871f0e3a1e7c2a2857109462c5c7ad8b1881e305fc03a8f1109d605c416280f1000a001c054803f0082045c22282f1023e087c10d82fb06aa0d6403a82c5058e0f3c100854f0aae16cc38c8722879f0b141638f63079e277c4fa8a970f4223dc4c0897b07d625c21e7c2c512fe241c4c8831d1965047e2758075058a03c4002817100820bc4054811708de111408680bb007e049c0bf8f11023d0bc66b981db0b260f4208fc2c7058a047c38c90b3179e15d46ba85050982120428985152142197417d8b930d8a0d5c74589ec823f248c4898911123e3cac48d40f1858a0b1c0bf80751e2213ac08f80f105e217a48a18771079e0f4422284bf1ae642cc39142f181e2047c2a7854d00ea3c44275817f1eb205c409382c5058e1d7400e81430022005c241811d0a06076c1f38f1105e21b3439284f90dca10844ad891315f225ea372c90311fe149c37244f988ba2812210c421136e2e2c4b144218656053433184dd0d9a148c7e58a010f3e16ac6dc84f9123a45f421086d48e4b25fc4dd89c5120e0cac333852307b211742fb908c85e31c9434a85330f0e14fc28e86810ef60bc44b3890312f63df44c642f18d2a0bc44f188668ef725ac4e6899105da1e2a392c77b13b61c944ec477b8f0e1c943bd8a9713011c9635c911d05f63f5c10c833703f9140e08e83d5030e140c1aa913f020e4182372c6e50e32357c1e784450b562802372ca5f13de27ac79689e08a07047400b83d51ec6061c1aa913f0402041c841821881e30b1c162807509d605c408f85511a4e153c788817f1eb2049c3ae801d0b4215d42bb85790286004400b8483023a0f9c28186e50762045405d80f105f61b0c35c83571efe1c944f64a0193fe2ac44ff8b8b15c127b64f68903120e23d457c88ee93db1e1c50084dd13da430c4ae4a0192fe26ec4e2832b0cce37f24f6c4dd1716430c4c64787924e27444ed8af912dd1c963c389ed1c2a42fc39287ed1cae114c4e4478788a6117451940f1822a0f9c299851d0d021a4c7e4878701e20cdc50083590ef63454502c453136928064f1877b13da38547da8dc30f16240a4f1c77b1c2a0bb47da47878f0e2a5c4ad8b8b12f51e1e4dd89d91fc2177467046e589d605c408e84830b42049c16282c7079a111426886611fa21ae4299851d0dca1e1c340835b05ce278c4b589d90f1627324f1c9f50a4627fa35cc2fb0dea1b0a281c53f0a061bdc5cb45038a1a140c17d86c8823f0b14163807509d605c40bf8f111e8e070c08f839107a20f342d08593088a278c79d853f1912248c35c85210a4629c24f1c48302851ae652f89fe823f0b1c0e1807509d605c40bf81430022047c17d80751e2205fc16281db09d605c47a382c70b661c641e784450e450fce262851c823f0b1c03a8f1109d605c40bf8f470286005c241811d023e0fcc162801103b6070c35c49df89ba3f2c4fa46b980ea3c44275817102fe3d1c2d98719079e041c0c386b88e47244c54b89228d73)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee63da87b900ed34361c3844f0bee3ecc75a4ce18c26333a66ec33f02ba062428d913699b304ec24f4cad86821c16069903c888f0e1c22385fb21ca1c143ea4b319b721e042fb84571661321e1898ed0838b3ee40e24c7389063dc20bfc62f02fd31b60a5876c98bb067c4424c53810a348a628c1991109312e334825a988b11c420a4c4383920c6c62e82d918e530260e48c08981707246054c23834222fa60ec2b1045d306e2008efc951b05ac6a183d0950f2a343428a871fd60bb470382a0981f075c117866d0fad30360eb905b03aa156c002815a9817093c604c31b18d92c1600d801f02f62c125e7c3071b812ee613e825a976f100c7364bb189d23722096c11902592e4e01b8efc9717222431f889c970f3b9c3ce4b1b870e2c6a5adc0431f792d5e5a08d7a964b06dc28d8ec49647034c29c4b219d46134258dc5fd1d51285650a857096331a1c79b4b179cce1eaa586c4dd089a2c2480e87810f0a1e7c3f4854509e63ac2584c4dd0cc613ec278814495eb18f43318bb095e72e24578cb770d2e2e42577c0d307aa39cc3dc810c95db3dac7694ae78a5e1472572c1511eb91bbe30586ee95c30c5c7084adb95b2146428584711b421954259811d221e02948948e2495b31464285847106e202ac2084ad58a6217b47714acf88063f0a566c57b1da90a662c282989593243c49283231fae249a563c1d7045e43ba562c52d06de103a560ccfb190e089463a4abf8682039437985170a36110c266818e956f198c55b4abd8a5218f46d641a78d2a069a55ccee7046e3dfa55bc6432195290623a8dcb08ed02ce22b8e3e810f021c0594a0994822822525c4811af5290e6a68450941f05440c340bf817e445a506ca41141928265048a0e9483290c52586471481290e31f864314852ace6558caf0c2e32b2558c0fb01ee2f2a504c63d14111c1e29f8706955f07d46314aad8dbe134254fcab7161a2c243238ab8953306bc0d88246952f2f340808bea952713442e48aae8db3053c6f5469d8a7e1b6434e4a778cc63bb2539c4670b5232ea538c58f1a9216e2531c0d5201529460bc81869493346c68e4761805e1d841b44a478d123fb251fc06900ea05a43bf4a3da1620adc6c64a399472314c2b68c50947315cc2b78d0c946f17f405f8eb70d9d28d63c08db90faa12b43674a338cc619d2514cd3f1f95289e343831f049e3b2c72b4a2586aa0d646594a238d063b0250ecd9b1437146c0db4a1980b6076250bc1c90ec61d241504a15887e1e7a505cda71cad281e78586f2940b1ee42eb4a01814e02bc01049f582ba06224f7c32322dd152e847866f204e0afa1aec35d0a9527b684a84a11b9a102c2738ecc93d708cc2c98d60812f0f942e9851b012d278e25e82b70f5927862bc909a90cf164c3d6cd7303b6016426840238f5a40a4011888e8f5b3f5447d478b90ce1e2c3d6827304ca30724efc88912d2066447a486790ce277c625826f1885277e13382751889219e6048c0b04d2303a3d6c78b183609b4611478b84ee09c41358cd88f0f003c00380768e4718ac318829a8e430f0c2dc471f8a36063a372c3391fad1ae60258f988c3f0cfc16545f381ca14e2293c153019a061a259c07509d614b41b78da108e212cc1e681331b0602947574383889637f2178c2a904b10a260ef8c6a84bb3b6423c417f8512349a078c011002e03aa022c0050022050c397401d8eba0b1416380f1003a05fc03a8f1109d60114054892105e2049c0b381430022120c1c1825d0be62ab45628abd1582199429386b914160f54182861e8d730b1c12e80f100ea3c440bf801d008a02a4490875d05e2049c2f98ab3157a2b0429382c5155a2b1433284eb028600441c1848302ce0c7430fcac51e4e432c6598ac70c6e0d543618f35216517ce3ae82c5058e0d5c1ea8aad14162b145608ab322f219947938ac70dea4324564425d81e201d478889b9008a05fc00e875d05e2049c07882c504b90bc603a84eb0e5e05c40a7901484bb09744e98b5b1e5a272a12ec0a91f92274c12e8acd1e562bc212ec97d120a29d44e541bd849e25f208fc2ed132101163ae82c5058e03c400e8075021a02ec08f82fb0c3e1b9403a8f1102fe03c416382c5021a02ec08b846f023e00743ae82fb0c3e0bc427581cd037a01141ad86b1043e44747f88d5f0b0a00fc2ac825d02e1011603a82c7058a043408f85f31e2205fc07880bb022e11bc00e875d05f6187c178913f069a011411b821c8be70bec27586891fae1bd47f68337227e416c720872285e32ab45058abf157a2b04559814d0a761e2c1ec847b0a4e05d418e871f0e421df4549868720922b220e6c25900fe04840b841bd803a0b1c3ae811f05f6187c03a811708de111408680bb058a03c40bf8f110d7207340228127227e3f5c17890a9037a17cc56d8ad91c4e2b9a2f9cf7b0f5a2bd2178ca19148a28d451f8a490cce3cb2022c11f05f601d408682c5058e13ac397804503aa0bc41198d5f042d011603a84eb02e2053c0a38e410e5e0b1c162810d039a00743ae811f05f6187c08b80f11e221c8c1dc85f3042e011478945f3822e11bc222810d01761dc42f980071d32091418283370f0e275c4be87ad8cce1eb45768dfd15dd1eb67bd89d28f0f28645228a271e362922391c3d11abe1c620e6c4eb16a6073438c8d5f0ee2) (ReplayFast.packedGroup 6 0x13946fb47db89ae1f6a32ac52d0ca91ede18c87b686db00bc1b648798c463fe42b841dd9e62077402c8d548e5b054480183d4834b15cc39681a490eb0d14423834c90e700f4107840b1f463bf211fc23f204d0a16142886f8246308212fc25f0b9121b64b488c3033e2222434c26b04de316a1bcc52d06f107866328c3b03c232ea431cc31182121867bf8d7a83ff001c0ff456f8ade349242fc4eb00e605c242ec883117a067c4904371882a11dc1b8841690b708ec7c9485784ee334242ac9110392256a429c853224a41ba429c8fb11760684482484d8aa239ea420c317144520963058abe901f0d0430580e515da2afc36b8a068d9f132c74e46298c6e18f454388968b6f0d7c31b863f0c7a203c5438828894f0304011400d801a205a058c5210c862e6a00fc4490a46129c25685451dba1f5200dc52307b2401c51a86cf0f3e129c2a240158b5a393a006c8351062209405885b71072114c26e85250a8a1e8c3ca800d003e006c00a86291d2a45a440346299062209405885b71072114c26e85250a8a1e846d88cfd0582203a2dbc45309ba214c3cf85450ae2147c27984f10b6e20a44268803107a15042fb8ebd0c521fa41c38785103e109c42084e7017605440c68331205d214e6dc8851107a1b942db8802909b14fc42648518d0e3af2426c6e516092106273852f06be003400f849b19b237223aec6630eb920fe0a88f628ebb137434390728e530ce4745469fa2e644ea2b0c2eb0a52135c342863d18dd02c605885530ac21d743fa45619516206a2a9cc33103510662758706816320d440d8419016214bc1af855309d237d424d8dc9024e18dc2b08ffd0ced1586006801f003600543e387c91b721d0459d883d101e31e46968e948aa7206c41881a10fe902c6058887308e6106441a8b1321aa20942a986890ac217d42fd881f06be16a4685869f0e523f1c1b387a310a61e548798b8f10ad1ca6006801f0036005443488510ae243cc3d188550f2a2e3a2b0c87308e62c4c86a882506be003400f801b002a15842d48d0b0d3e1ca443485710f4a1efc8a788408e533f1c76e8ee88d3f21b443a456190e6218442f85710f4a1efc8a7883e8aa721cc239882506be15842ad860d0dfa345c68785f70d3d02c6414881f083220d44188521016214c41af83630b52154c20b80ad1015154e2ea8af6816314c41af800d06c6006c23b80b0883320d42b2855310361bfc394865721aa213420c887b10ba21d2426c839104a206c37f872908a62c4c006801f0036005429285450f4236c46e2863d1d2d1ca6412835f06c61ca443c886310fa114c807868505d614943d08db111b61a8c43785d5109a14b476b903b081d1ca686a885b0a5a20c47fe872908e6344a42dca8b10b61fd268dc14b21ed3366329813e99470c3455e4c9381a6283a63cc47f06c213a43834c7189d214bc24d4b058d122c12637c6a11b6239aa058c411081e17b40584c5f867e05740c6471f867e366c0ae871e989b328c16c8c929887146c3604a91861a2a4260ec1a3112d2a4634385f70da52a2e0d08830951313a424d4a8789d23362542c5130a1a1342541c0ab00e2045a3acc50b0eb12a062978dc894ff19bc37e48498a4a45dc7864847908e0cd419c83051092254a53ec19f112d21ae0a180051d71213e460819f110d212e3238b1c909313744a38959121e1a1c7a14847866a25523fbc4d70fdb395c70087da816f02dc3f6833512511fb605b829d125215040698f691ec61fb428a8179097a133c3d685570b3207fc12447ed81a63da4121824b02f234d205bc0b7121a0a7411081c90fda30343fb8c62908716ac53f47f7863624ba3f6c339085102de05b890d0fee052c4258665108a210c0e487ed060a0ce4153884f1e82211a3f6c845108624340d881af0366211c60487ed06b2310a422c1b1035e034c19a82428fdb072418d8c7118be31e416c835518e902de16387ed02a23d8c486829d10d6072405b8015003e21243ae884521aa21340ea82590b56093c63740b7921a05447b187ed10d6072434a8dbd03f60a7405b8a7d1cb601fc5408c7118be0c0c63a82d9125d2a060a88f6310d636f40fd835706b224bc6218c0894ff114c4ff4a7d8b72293c63340b7921a05447b187ed10d6072434a8dbd053a06bc6068c1d1ae6075c82d81d514a63d4c182833906ae0d548a5854d1dee061c002810d152207040b98519016e3134543844308e22a245458a8490d72a0453f8a83045629f23f6c93f0dca10a23b6c0d50c2517fe29887268a8f404c1c38f18885325042ff8931127610a42a387ed064624ba2a3c31f125d10a6404880b0852088406983351ed23d8c3f68ae502b624bc28584bd0cce395c45f868715de1fac26f89390f4e3f1c29089352002346a214c929125e17e478487e90fd61e143d38547125a402c53180bb126e114c435842909e240122a3c76d117e3c243f3874d058e24ac1278547054134f623185708edb3c243f3874d02961db448645ff8bfe0c4c18b87ed925a2c8c49445ff927634f45918929125e3c243f6876b034222fc16185ff125534f6496892f1a77395c3f38795127a1374693d169121934762fb8a34942b114c2fb8a149a372b644994d0d830e14646e94a8b89c237cc2d487c709621e046dc86871a1a2a2a68ac5a909612a4633386651521)) (q (ReplayFast.packedGroup 6 0x146428580ab08da03542088037021d30c622e8d8a89130d94244476f86263cda2efc5a908ce188a1b4c56d06d21dbc2ef4c1192d60ba44c84c05834622125d2c52f21d10da62b6802b06d12e7622e88d2958b23042fd88ce945326644dc81a11199286e0028d6283e7020c0ef81f291db17b458748eb8a621052474c2b309a1136647588e909a61364476471b8466043236bcfad02811a4634786911b8e3e7a095c4d902551a061db84ec8be302dc4964255835e06c4122422d88ba28a46bb41a7800e09520a4c22d0292069c2f8895d118e263c36b868112e11b5e2f881a702920b144634681932218fc29286650cea2e6c4c38469125e007444645f18a36069c38d87290dae17c4116868105da2b142928a1b049e08ac4838175063a0664170889b0eae1e9c6f789af003a24f250dca1b158b274c8938904943725fc48987998c7e1d3e87e8cfc8e870664445471b8dae08b42f8814911a6231411588d48daf052436b88d30be208b446a863f19fa1f743ca90fb11791b5e16281a68be325a4116896b09ba14940a488c3034e244436b89430e3625846f787a30f2a45a42f8471b8b5625a411685250a36069c0a488c30e520b144ad866513fe277c2298dfb12c91b5e4b589110b5625a426e851b034e0524461872911ea0b141c5895a8d4335c485645f1858a256a0d3c1a70a3608b44c2895f1342267c1158973036e0d7e25388fa866743ec48b42e5832a23da13dc19f111905260a4827b12d10526172827b045a1a3c34489d3131e0bb40a486590b0615f449085ab0c7e241428b85090cee1f246d88799127626e420b80ad0643064444c41498d4217c413d822d13a624141908127131e0bb4490863f21f645443e889b90e36372c0a4806513590c86116898f13a63df44be83330cde0bb431f868f0d1214246c884a10972139c4d685a90cee1f246d8879913720d7c36b832112a6074430385b90b3d1b5e684835919dd1a8613d822d131e274c17684e50d0204ac4e545f184f6069c4cf427b82c208b40d3851b04f626844c2895f045625cc0db885284f709ec7c582e594360584167427b85ca137c0b0827b033e0654167822d0c7e149434886890a36145c0db88f9110233f43ef87dd0f4e1e542a28677088a16a47e388fd0be223fa13dc27b0a3606dc0b08fe284f708b44c882ed05ca149434786890a361a04284897f032a241c19c86d70c6e062425e8d91024e09ec3a187dd0d411b5e0b0851b0a1206247bf84bd1f590b960b082cf0a360b940ca81b711e90b96116851b05ca065460842e589be146c34082ed025606540db8902845b1a2411688d70dae0b923a5c19512111b5e4ea86890a3606540db89088743067c44e42e5859e08b63448993034e268c116868f0a361a04394890907420c1419986e7066e096c4c0895713b2093c0ba8f7b1eaa2e943a582e70eaa0b941148c4c8743069c34489a30742146c3948909045a1a0416289d9132626045d282e706b50e86344851b034e268c3948909045a1a3c28985090a7e1b5c4ec89d509ba0b144ec853b1326096c4c0814d063a093c53a86651eaa2e744e7874f09d20e840b38dd10f2d19562bc85771b9117c632a8ac51b9602b42f8422d8d1225b20d3c689045a069c4b6430b861625a20d3c689069e0c041168581034e1b6c65341a7834e08b44b48c050617066c47a41a79ada146c0db822d12d6069c47a41dd9b3e0772116c34f045a146c0db82ca845b08b41858c3111f10c2e185822d18de274c66cc1a7120931be177819b120e38a467e4c5b91f2066c4c743119c1605c2185c51b062206dc185834f10a530ce2cb839a86d724bc1848928861708b4185836b1863069c4c84c11836e23e21d0c4e91b210c2e185836b8a360c440db822d05de0d3c1b5863f120d0dae3448301194a1a24180868f0a12196c32c90510b0615dc24284e91b2205ac64f8bd9186e326c1d081e506d50c46182822d05de1a241a783010d1e146c12d831118222f3c6b68e8b11ed3046608831111f13046182834f0a3606240a882cc980b146c745431186220c2c4b8422d8d12292c1a783010d1e264c116825b13020c1c1278cd30db6336a116c6891822292c344899312ae0c241a78301045a1b6c4ab830919312b060d1889c845b1a4467882b10dce31d467d8ac1045a08040478c0498230cf4344851b182222740cb89f5121130464c98a4b069e0c040c78909061632620c7c15d01a6063a525c2e913251606175895c83ff120c52541c18b8e081c2c081ff03812ee61ce85b88e7f24b44a0832b11e11c36288847d0a0a3b7c39b83b9082907662cc82350c2a003c0ec428b8e1a1cfa0dfc28b037d2c4e8048818961f00dc8a1407d873a01f223fc58d08fd2c161468ace95ef120423e865c88ff120423f85751e052b7e2e08610959f00e48b14791806211fc24180850f212afe25a90968c1f15342a7860e8e731ce4230845d11651ce64588469161d162e29e84bf086a1472112c5770cb907ce2df82250b161ce40f94abb8cd63612541c99f140f36ec46981a310fd278e26789e2834b14a4503402f805e06922b9c47115050db62b9836c825b09bc0964a9b85522ee2545c107159d1d6e3ad800c946b00d488e41b9842606e204ac09521f10d7e1af8ade8a0314dc2804a2388962aea503c4d7153521f62748efe90f7) (ReplayFast.packedGroup 6 0x18c0f446558caa16ca150c1c9054110fe2fb843e9f2304f4296915c87eb18dc1fa4f89a27a04527bdc9e922d13dd64f48ee4965327a473740bf88ae16a405f4a0d87ba299c761401b8892006a34fc5290d3d28265048a0c887710ec5944f4b8a9a3d2a2c0c2ef0b013db6294913a95eb135c57a49e38986278a0c7c33b031d3dae251899c86f313a41bc4bb7807a2eda564c30515913d9e18d8e64951b05b454646d989921b62606c1af18192ae60d88ab89ebb0a3c7154f5b9b060f4a7acc08b22610a5e6d082971b953d167dc8216874b16a427083a48a03112c2804f378682180a577c0d31db22bba796c6550b613cae6ad818c9cb3055419d8e589e4f3a4c1884f1989d204ec715831105063a4a78ac5931911299e29e867114cd3c362b4864f06ee2ec2188c1511b7a0c42785ca3d057d1a46344852f174a410c6e646038d22180a774cee90a711f362e990190a0e1f346e6437982720de277fc5fb22551ee623e87b89ddb375c6e34ee9826604e47734ee386ea127a570c5fd003e2b8276ec43d00193b660d781b104851e3e2f2878e9daf00347ce4ed38a16146c8324e4788b2391a768c5050a22105a765c173030d28662688d9f1431282e505835293eb0cec4fa4ec182a236f40c381771c16043275ec2fd1eed3ae62f590329d6f0d047588f7f001a34b2758c341104a0394267818c9d5f1ad437f4ea98cde0cfc37848298b1a3edc6ae46f18de220a43794ea58fae178c6ff4dd597fa375463f4e9d86820922694c61510b634a274cc3f9080e147274bc219149608723bfc011029e1dfa74ac21921ba0872727c5591c9d371e305800d1b8d3a0e28a81869c9f157c3084e338bda38ca535c0d514d51f0606a87c09c9716b43114e3b81aa063200ac44f0029385e2fd8a649c2b11743114e119df603840104e078cc63c52700c33f031937ae066805c90531a2437f44f781ca34e226cc5370cca16a42278df3070e1f1c68d878109ed02fe1c380be8947272c41489b708ba148c4e684dd0a8a1e8c3ca84d90945370e2d58e3a9b773efc10c4dada23e045226cc2c509b136462d48d5589c212c258dc5ab1ae11bbe19b86ee94fb412c23a49d18292427226cc98d139636b426c8829136e273c4e68fc70f3e36e46aa8a7d13a2240c34386631cae3acc7848ebd1d6a25ec1828951138217d458d815d1b2135563728d549b5b136441489b7139626346d6896705da08b26d6c9cb058225ec4e68665105226dc295845d13fe16ac48f4b1b905226dc5318b23138225441918e1096231a0c2584a7d93a241b44e6482987d2150e4e589b7131a29f4588897b105236b44ce8307139a137433281a3112e066c4818cad12a21a8c4e78dbb1636150c49c90771382247c2fd91691c96453a58dcdef163615126ddce150f451a8e26e85250d0a0bac1a987650ece1da46d887950f4e1a8c33e861d0a8936b653e8dad139e389c49c4dad90522c446f5482991a235546dd8b1112f629f441388290dca0ce44e78525139a19940cf88971f9236b44ff846308a626ac4e08ad920cd36b641388290b52370c4d54b11962226746fe8e011b5a2c4453e8e6b1c9e24e2700c8971622068c4ce4dad96223a0a58dc4531b5a26aa588c2c51aaa29f470989cf104e20a40ae8b1b1f9206dc7b1900b14c62b644a880bb13822c444d585fb070e3c648074b1b912e067c58d4a7d93a2381c4e8868714fa267418689cd09ba3d0c48f4a7d94fa2c6e16288d094fb29f470b8dbb1c0205744e88687104e20a41988f632016298c1ea818912a202ec4e08ad90646114c58d89aa9c2f137c4e8897b139a385c72b4e0192063a546aa82c51c013a564e88e0792f6273472b87e70f2a13747034e83933a39ee0d088d09bd725ec4e6822b1bd5393e2f686891d8a0cfc0a8866f083e14c40568dbd195a3b5c0db861507aa14647274e6b836e146c37f8d9a9c9f105c56c8e4e9ccf07e480c4e599efe3b9c0c64e538a12145c2084e4f8e6e086a713c53105f617b48534e178fce38563ca8e07a2d2247a700c19b133937f60cd89029bd70b1c4b34dd1815e41c26e4c47100ea448221fc453087d37162f281f9043902960528e529b8715cc1ea4dc18806087a6ddc1a1133936b66f689c09b4f13cc75e4d9181ca3e948254c4d80ea313256ec44f15ba0052395c21f042e451485244e386620f5200ac4e300ca00521b6c72b06d9363640a883705d620626c5c58112bd361610b890c949700ec8b642ef85de292a2c0c58112d935ce08a8031022535c633289fe940b13a40b58a04947f05bc51f4d6f84ee325225cc4b90976167a21dc36106c610ec0064d6d832a23ba6b0c52f0d1619243624ae788fa2b9a69fc5670cd634fc0104d5591a2240c0ca89ca9a93095c15f4d3f84ae18d2585c5590ce22c2a69ac90b032a2362696cee702b5071627481c49a53024c0c34d2589ba15120e2c52f1a52071454044a18a5e1282689c12302f5343e23489fe9a17001c7ee47878af616ca11fcb25047e0632075c04b01da03ac0bc8e8b0f0d33be00b8fee98df146c2858f749633134c58c4a7b8ab235ba52cc53114b121c667e846910e127c64778921124605f434a819b032a27c4816891694bb24840cd891693e327c452dc911122a244c115892493e3296c52e8a7b212227c2626c4eb1d0521ae078886a8157))) (q (q (ReplayFast.packedGroup 6 0x2b640c582e712a625f4490900703920d4c3b187670e921e5471b916883272b640c5827d0e6a1f4c46981931f4624123e9c2e712a6234c4be8921200e052c3328353039238e239acad904fa267a2dbc7350fa507a677285af00c61f3c39981e884fb062c173827d0b6e264c4ab8309033606840d1890911ae2274161828d130226c47ba89248b6f09f456c89a2851f118c2d489fe851b0a3472d427d83162b6429f828f04fa214c2538df711e623e418482e7053a19941a187d9120611f427489f1216238c213ec28f09ba062c56c81a1034631ec821827d16060b9c16188131022401c1888e291d9d09f60a8868509ba0b9c33283070f521a7c31b85b71f9a1fbc314889709d204ec7158dcf02e2142c13e8893006e061c0928e1106a6225484587689f9b1a1417386650f5216dc31b869f150e40cc4a84a8782a213a409d8311150e400c6e78e5b1f99410e56c818b09ba0a3c0d081a318f623048198fa3118940ce33283090d4531ee17388c7102e20544468311058626344b890070c7a2ca2147cad906be2b640c58985206645ac1738665208a410c447829d02a2252429f847d09d204ec7ae81710a1614b41478a530312061c4cc8917150e012c22f81c9006e01e41dd83af155a31ea822c665103620641738311208540ce56c818b206625cc7d1c33f02ba08fc7d15033919226144a484dd0636245c7ccc1c919b32fac2b0c7490f8e45a2188c4e902763e64188418b8316336456c84a71211062e82289d515b240cc822898f0316034c1a0882d140e3adc0a88e8b026e217c285851b124226b47ae90eb0b5e272c3308560a08b40cc56c90450346062c069889ca08b40cc1a08ad905ce068c0c580d3140e3a2c446850b0a363d7487588970cc21f62819cad913462b641a082e720663a2c285851b1eba43ac330898520871f647b5503395b2062c0698d2b816a223a0c5c3410316063428d84cf21d533668218d2b2066336426e82e711f20b0c47b83071ef627c2821d03303363362819cad906bd3e6e4d089d30efb066c483447b88f614a43be4f9199b2267a695c85315b30b1c15147dd8ae2114c4e242a385ee24fc49e88bf05ee24ec29284df125e202c40482e7045a24d415188f1206622147e48f911f361f7c3ee87a70f2a37bc6958933125a2b640db4f918c6e18f47c884a2a0670bdc817c19f12750a8e17b82a29dc704f42738ee29893312447f4e7191fe39c44804227844e320a576c3410c1603945764fa18c16410a78bcf831e96184276cc6431ed52b465f98ad119993b3e4b88f6d12f52b461f68cb8943f36e442089548c070cf430147d98c7a14a478b87d91f351ede50f87b68dcf1b9c4d046d58da61b5434186870cce2b4273bc983157a25ea373c9a50dce3daa724c5a912e937de16188f695af16b472480149563276c4c88325120d2a5e5588a9693fb0c9419189fc9427153c7d047b78f6e411456b47b78f6e284a696c31f1e85237e29b912291bb237c14b88dc97033dfc6964a139702284a651c34101a62bfc76c80a902b5312614b88fc97d7199473b4b038586222a580c5dd1d9d2bfe069810c91d30ad447448e78d06198c8198df691cb234465188c68207040c5f548ada05e22b2470c8e711ca2af44704afb92aa276c2fe89c4949b2bec5818aff16021b9e294863d09ae2932103c20718910ae615b82b8803334cc00c468f89021a3c37386ec8d73041435c50638c1600340d890628dcf14fc37387ae816b281c05a88c8a0e3398431a8d32a0df00d40e14edd86c20d8c76e4a83836228c47e7442b8856025205ac19f1505006600c85e10169412e8258c609d4b17a47524dd5a0b608bc6ea4d9d8b3208d46ce4c37986e2f640f28c9e98e344740218c708f5f1474049861481f72f6407d8bfc8adf1a247bb4067873a11e2012c02500ce15ba026c04d0f5d419601a9080a097412c61b4ec78dc61b1a365c5090d951b8e2848ec68b9317242ca86e30c191ce62338738a0c708e43015061924a255c0e48980a0a3268c826c1a111ad412e0ef8bd89a8f17346a3864104012c862a08b20814327c4492409d8076010c20b4001813a00040505043867a4262638c29905263fc463882d29acb15ec6b25041873a0dfa81ec083013d16d61e385b48e2f0e7403c412f8e2e04ba81dc1a311050ae615c84d085bb00c408582dc916311a445845b58b1a16d2458c45d08c622c2766c57f1d9940ce3ec9040a05f2af444b50278062427a80ed1651349406680c85a5132a0c4c4b85019930a269418f89729d93142c28483411d91401e80c9007128e0c1c4a25019930a252418d89729fbb3f7480c8309062e265280cc947061a2562803c309061e25c2764cec90dd940167f485f70bf2253a2e7c5cf23113ff622d88b69fdf03044d04fed92462bd44924feba28223527f4c9590bf627227f3c97d22d224826bfc5c7057635fc10043898712418a7eec949130a0c8c4d24fdb920a3f5625389d29d9f14ac7674fc395ea226a7dfc8c10bf223626b5c2bb1ad53ef64ea85dd137131fe2d68cc8844731841118c7e894f05f42534f459e8a3be27acc47d1eb13ed63a88c6c9f67358412d8cda9f4b193c8214fa382ba0cfc337904c9f3f325c1358c409f3b16bc258475b801a03543ad4e679cce440a00cc0191fd13bf677e821e9f3309f47494f938b5e) (ReplayFast.packedGroup 6 0x10ac28e4d538082354a7d1c95b12860c9c47a4fa18522457a7c9c6c3223a087a70dce1b113d38164838e0512fd0a265f08289188137062008dc09ef7220c440888b064e221a7bacfed124d386e70d888a8f0713743c191749ee7196c0e48199141231a270dce1b110d3c7646a819f113521ee331887a9c0b05341958f1d1c093a7e0ca88c48ea331b419487511d3d3a8663683290e9a1f9c7504a9589ba39fa39ac73509ba2af44fe8ad9152a39fa571cf7313a52a561948a94954f11744dd4a7992fe241c1938954948b2b1c7b98a79148a2b8c1938aa69ee7226c0cc890687430e8446b4f5d894614847a4cbd713fd3cfe4be8905215a254a39ac8f503322222190c45308d222520f8c73503e20c844694e318e8625f2350c6a122d11cd639a8904864f0c9c718472ba2621caa798c46322153c060e48f928c8b18f478045d98c8a176277ec6fd1a2d3bce2fc8f3e9ba3062c6e84ee780ea396c27581511b7a04dc09882c31c3e3b9a374c39709a21ba42214ebd86021bfc6534e678cda19a4699868903163af452c86dd1ccd36ee6dd821e9dcf00846c18dea9dbb37bc23185ad22ad1db60c6876d1a0d343606a8d0c93e711a44f94e119ff21f82075cecf031a38440754ecf866a2e02766c5b909d62b32741c0352271149e0a881d503ae387c293854d0ab213a432e8de09c7320fc0a88e8b1efe0634606850b0a32033406a8e390e3139de08391609c7306b46af9015022e3dcc2394e378c2e32fa711d04709451cee38c8f3b1aea16cc2a7873a9c3f150482d8e83216128fe14c8d5f007e3f62339c06f107e1d6c0a885411d1606341ea851501aa15742b38673147d354e6a98efc9bc3142c6f04e1b83920ca46314879866a3d8c43c8f689bab179c6ea4d1d8896347226ac4d521fd1ce60798738816b03cc05a423f867e08fa6fec18b1c3537e60829026838b37d40e249e38316388a264c4c913c51c8e0c587229bef062c6fc429b83160a6a181c18b06050bfe0c582fe8603062c1804d3f88163b323e6c54f0f99077679881dc94170c34505477f89061dfa12fc1ff04bd15962b28d3e86d30fb41b44bcf85d22f3a6f1c0e5001a3b9a6d2cedd1ae60f526bbc18b0bda41ec75e4d3d8d0e16ac26e84b08dab17e436a428d8316059211fc15d047d062e0c5828d1e9131261ee846d1f1a1c9c0bc81770156008217ec3dd08d634e47408c49081d0be626984df11a10a360c582fd05f2066c14688f09847399459d428d85f2308c0d1828c9a4f3fec4ff428d83160bf4442818b1bea0bf414682c3127a24b449c8d27126534ee290828e9a4f148462ec665051d308e0c582fd18460be60c582f905fa24c2624c03d1de52c060cd88f09583317445f4abd9216066444f4a879cae3acc4bf49fd91e6066444348dd91b2067c44f4297a112404c4df8573136508b618689fc831708b44ea8297031608b44eb42f79b7241b47f14297845a263c17b8297045a0b9c4cf830d13a63a8455e87e5139636c47ae8b010a5a26e2188c50b1c3d0a5e116898f05ee08b44cf88d30d060b9c18689d309ca2af459d8d1513961f944d68db1052e2c044dc42f785ee24ec116c31111ba08b4484819b13450c460c5822d13ba0c441168992862323741168a871346276459d87eb0f4e2b0441c883706220a344e78d3d13612a1e116905111bb08b417b893e915b36f43ad8e0a8dcf233446088cb1bc6233a2d2c8dd110d0a8e5918a63129d08b6151822d058623941608984845b169415186e705860b9c341830d0342149446a866309ba400411688ac8dcf0a8c16182a305821b9a46ec0e511291b9e464818b0b4a1a0c151852505ce137c11686e710a6067c4d08999111e198c14b8b23132e3f7480045a58546062c2d281a1058623622d2c18b134a0bdc4a042a38546169446e89710d060b9c6db83131cc929360d088c491cb068446348dd831616944ca46a3834223622d2c2a3031616940c586a3061a14940cd868505ce23dc483866709ba2af4800822d189237f2351c30d05ce068c351897f1022204c4458e7703420c4446246a3861a14940d186850342199c72b90010fca36c446d88ad0d4626bc146889a915b0d3c17388d5119628a414b88e48b4b0b9c2d289db130613747bd8926915709ec46342a3854622ac45642a38546062c45682f711ba24f417b892d09ba238e72b87e711c31e5469348dd91ba0b1c46c48dd82c234d2456c2a310b30d7c4d042a385462164455c2f7125d21664c282a38546062c42c82f71a762502453c4dd22d121666fb86850316149417389a5063e199c72b90010fca1fac6d887a71b4a35dc4558637114e22b41468859150e2932456c18b05ce238c46e88e0915714942a284dd1341229e1738469114a22ac4538297115937de0c582a31bee0bdc05b8c5c9bef26944d0891718f716ac14042a392e60bdc496418b8546062c4e94aef973a2332151c2a303162bbc581c1a311352bbe151818b13b22bbc581877d0a4a0b9c14689af1bde1eac3b5899112aa0c241a94b0383160a8c5778cad0ef92bbe151818b0e97068446a42a385460b1c3a54ad99212066444e49f183623c4c3ce42a385461d2a43cc50b097a2bba3e9c4530bf621e23a5c18b1341180e3018fa100191cd645d819f110109f6463819511f1064e3a588d68317064c161827d0e6a)) (q (ReplayFast.packedGroup 6 0x181c6528d95193d06460a3897d105a263c418889913aa01844e981ef13ae395c18f87e715ea1e542518ee5135a1b5416388d31e4a064431b829f12091b564e989d5131e25f472b87e70f2a25a431f8ebf1e3507be0a3897d13a619944168831113201840f782c711a613942d581f110ee3b3c7588dd11386175422b903683df25f44e98665105a263c4ea873b023e0b3c39481511d6e1f643c1414783de051a1d0c8d91e9e230a0f7c2c505821d3c455886d03de09860cf88d483df067c26e852510e2230a0a3c061028e0b1c1d08061028e098416381ef1156227c3f8889b11161fbc43f831f05023c9436a8af50b5e18dc2518891053f3b8c767426180c2051c16383a1028e0b1c13081ef948a14940f78f1c84c3149444d888b0cca1b5475885ab064227fa0a3c14705ce0d641aa826106aa0b9c167884f053e1ea44ee898112da0664513885512111ea617386ef12b625bc18f8a248ddf1bbc4bf872b9eca3c8a377c22b049e27ca130c1491f5e1bbc37686610e9e213c130872b130225b41278c968e571a143d487990fb218dc4b284a31482115466042619fc2325a0a3c261059e213c14f872b13ba260441c89d912da20dc72b81991e361f9c48481470f2a0cd474587db17021e0e2858e228e57213c14f82230e560cd40cc8abd13be1e0c483472b8e5625ac7f0897f13e7276c7028a2710ab05cc745472b9eca3c8c4ad896f063e3262111c2230e550a7e44f888b063e0a7a427c0e311190986167874f01c60cdc130884f130225b4127819919163e1c484484f866e06643a1879913be36a457247439fc2241c7c38c8a84c3038c3958223107227644b688370cca16ac0cc8469121209844ff8b8102a2147c82342238a4a0bb44b581ef8cca16ac68740e39322264c4b889f312b901860718223058a0b044ea8953131e25a446989d309ca01841ac89d113ae0c8c73f406181c60b04111896913aa274c31f8899058a234c030811f105a20c43a18bd9194a0d5c0f8906503de05740c680311ebd088e162884f10aa088c19881f090ab0b1416082e706b2274442a8aa9144921564c88993132a25743c1c63f1cf1088e16282c1044628ac54a8ac70f062152563cc9915530c8c46e4a95913e0c8c14f4a2b858a22aa111c2c505820524847874f115621b43c18c9903e2057411f8d29044521b61628855833e235a3c1c2ed10d91d3e44e889b111a2e2c3a78888842725f44a98213045307241144743823e329a2f3cdd518e908a663185e7045e416c6408caf04522ffa39ac95704562552395c98112e20bb44ad46d59456220214fc89d113e226c54a888882cb059418d8329132905964a3831f12b1038e0718165144a084e4be89530636263a0b2c35506b2062c5128213053e3dfc12c8c971fc23d940b28c0d18d50a7e39a8ae2842705247d78ac70dda325c63586611fc20596830829f09ba14944b88f2112b5047e4ea898f05da25a2071c11f01c6059431b889912fa254c4e988d3039243ec2db8f0682cb038c08f82c722a63bdc6ca816506ae325c66485ab1fbd059608f82c71dee075c8a980e301d725f44a9898f181625a2071c11f0c6e038c0758165060a21d446e86d50fce1e5487d8f1c81d70b1c8a986f71dee325c6ca8e511fc1038e08f80eb03e20ce460682cf052a0a0c14980e31e3a22ac39585ab1b4239f464f8cab05aa3242075c2c721c2196c86d8ef703ae365410983390e5205442858177208e03ac88e87188427084c1ab8c6b1ff21d0c0e489fc84270b1c3c1411f8426215408f8a78954f0c9c6354a7993ae27544be89530ea2234a42ac213023e21541ab887511ba17e4667822f18d607244458a45833e231242ac21302c9047e16386f706b6329c43a885513b2047c4b5485599a20c9c63590610c7e2152193c5e7045e416c6418ccf0452300a109c21306720d5c19381f1058e1cee48289d512fa263c4b48f7d13a50c9e0f882c719a2329c56c89df05da18fc4c8421384260c9c39d88779372234c44c897d13a63ef423084e50cca42f239dcf1d0e5716ac395819f08d2235c46285251ae11cae26e889d1116224c33285dd08ba40da193c213058e052456383271d16142c0bc872b094621dc745817704b205440c68da904c21cec553472b89d22ec46af872a8e77128c130864308d21cec446432782922b1c522890512fa0c9c4a94a4582922b1c3c1cfa31ef629e416fc46915b20664554866511ed09863c184a28427084c0f882611b960b7c4e9889912fa254c4d68a3f839207a216fc1f104c2372c16f8bd71e390b7e6e585b9059e3034071829104fe373c25d84bd0312146c3798d2911560b7c648426189460984606887793a627544be89530c7a072463442619e3a3dfc25183a10c7a1dec25183a10c7a213413088ab0e7732c465282d51929084e29f82c702922b1c39d8a3f1d163dfc0a8851504b2063443b84a3058e36a45228d5f042611143c189d3163e1dea3c1c5211d9a190c3c14ecd93b221244c842138a32142c2088213081d1e0e5cd86650f05291638c816b0f1521de86885b910ee3b340228a011ebd28fe0a48ac7148a3e8c7bd8f7313aa25f44c78f7d12091cee23e84e90a5a373c0998a3f02d6059c39d4f7393fa06647b988f69ff339444834225909a08927f6c52f14093f667c588c29f9b271450a89da8857) (ReplayFast.packedGroup 6 0x23547e486650b560a3c4ff88cb0ae62bba050c0eb058209f4050811f05820b1c0c981c793a625f44eb8c7b11a5064e160819305ca06960ca890718f6242a0c9c2c1058e04a610988d8823f03ac16080a1058e09f453082c1058e047c4e988d3120a09840c98337058225f418e81750a760b1c46982610296274c33286850b5645a43e387c90fa21c743a48753217e2fac05d81c70396092c12185f50c1607b44e182e3025213bc34c869b0f2e1074871412993a60b1c46982c112fa13644d6814b0cca0c743a482a504a205d441586850252128c85a8501137104a66d881750a7619943428f51034a04a41f5847b0bb20f6c1ae419392fa158479f411f85820b1c0308525023e0984172852500c206544838665032616ac4ff845308ba39c20c9c19511e60c6c7cc411f9176231446a866509ba047c11085ab051e27fc5ce84530dcd047e46285610e9d03ae13e806101d60b3c08f900b16460cc4531815d1b7e3dfc28d812b0326276c4aa8afb06461bdc3b64193832627544b489d711a6254c4e1863f04c236d20c9c4dd032624944ee822312ad064e26e8193122225bc4a182238b5627ba0c9c52509ba00340ae8cfd1e461f7c33086630f4e107c4e4829707a904ae5ab854a823f03ac7f180eb04fa047c09589d512d2275c469890510f60bdc3e3412b83260e847c582ed0c7e39e469a411f81d609f403086d506b2088c49089d512d2047c46986850c7e04ac8a890fb094626e43e487cf015a14b46d8877705e6175489a821f1386357c00a841308e226b2111c0eb032609f41118d6d03e1088e3cc8fd881d709f403082c5003a02f40758327107e088c4be895b12fe1cac4c04223858a07bc05e822313b2274c4b5895505da1bbc0e4835706aa179a111c35b13aa25a411189d686b713741ad89dd22e226c21adc4dd0d0a08ac4b78f9d12c10c9e39d835b09ba3d94193829f1e4626021adc9d91fc238144ed43278cca137414f8f2313ba3e04484429f92de23d4862896081d70b1405e806104fa0a7c41f81510e520ce40c68177181a36a412c80eb064a25fc3cc8980864b093c6048734853f0b1405e8061003a09f439d829f12b625fc4c089750c7e1494565429f84fa0b1439d80bd00c2007414f89d912d63f844d789070a4a1a141768175063a0b843ab87a71bdd0a7e030801d0cca0a7c4b689b112121a94731429f8cca1494115828f12c109f64c9898f122a0a7c16382c1118e09f43038221032a23e4423828c84fb0b1c0c58817102a018419284a304fa0ce443c83d5000e06ec0548502864b0b044b889910cca0b1c0c58525102e2054030863d04fa2e6c19c83d5088a06ec0548d73042e3de410f429f931e264c14f895d122a018416789910c7e231c26f852521f61f443d3854504fa114c80580d513150a7e4ae852500c20b1400e899112e2261c332863f0ce907d666d807f184902ce115889a80c302cc03081f481670a7c0308883117a0b1c0598911122a2484489846912461374332819911de1b94493831f0f8a1a1c0a28d150c6e190c29189190946372c48d429f80c207d40f8427b909e263a0fac16110b907c681680b3017b248c48a892512222484115891281670b1445e4061816602f403041e39322263c7b2852113fd02f616082c703e2078c05e81f50425098626f84e513a5084e34388d311aa231426e8d2c83eb07d40cf89d318f625f20fac89b18f6222a0f8c2c70dca07c206fc88b1e3e21fa05ec8dd13ad02ce06f80bd03ea084c059889b04c2274a059c2cf02ba0cc40c685ab04f6226446989d709ca27bc059895301ca270a13dc5ab0176237426e86870cc627bc33e87c71b7210fc75a85a5033e3efc07288ce8427037c0f841f581be078e463827b131d037e03082c5017a0bec0f1822101be0d6c42381f481bf0b141ab81f502a23dfc7458ae50a1602ec06f80e5001a37c45c3904709460a7c109897d13a625a43fb89d684273f342698f65064a222c4c18469042625e2192c4d3064a0c9c3438d2c864f14844b7864308d22e6a192c8890fda227a14fc9951322263c446898b09ae11a4109c5ab1c7d07d63d489df03ea24144be882f13a507d655e8325150e1f9c3ca81f50332241c45388f683eb226c453888a83c7018416280bd05f6078c1ad8305069a211c1938c6b0f0607244b8897f1a7a25f20f1c2c506ae084c0c8829f03de1a1c5be8b7b03c614bc27490b11c36318c3ec81511efe411c12c8c8d1fc2137425881f517ae12640e147d9833227f411488f683c706440f7829f0d0e084c25184d30fb205447bf8c0d1b4609646318c8d1fc212c40f181f517ae2f6c0228e828fb3148457187db13fa11a43ae40bd80c21bd436a80bd1c4e1a24824853f05f611f429784e91eb2429c6bf8f44817b018437a87d92092384c37282fb0946291c3ed8ff90332277c71889d3017a254a3edc89b1116222453a88808fb31b943d4cfe5131d1e0e4ac81c913051d3e46290ad11811b564e882ce8c0f26444638993132a251c7508970864b0c9418f88f6865f05941918944853f260c0a3895884470c7c78d84a91cfd07be0b289450646260a0c8c94712e2051e0b2822881c7088c0714061828e01844ea8191058225a408f89d30c7e07bc4e989d512d218fc37b85ab19a2428c66441ef93a60cbc160866f13a205241ac86f30b56))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa3487a4297812a17b4338855d0ab609ec0aa84e90a5e11f435886ab172e022c74284d10bae0e6409990151a4502562f68217012a17b400a815509d214bc23e849d1762354c146ce850a1a40fc362409584f614bc35886ab172e13a423e815514ce0254338855d0ab63a14268851d0bae0e640498e1c85031a9c23e86fd14fe3e9450c910084f714bc0aa904684a33c5483541ef9546271a071c0e3002a24fc1628e13002a408c2148ac082570b04198815d0312146c7bf900b1646298c09540e385820054495893d125e1e6448640b38d2a00540f7817d067205441288303016609ec0c680e31b521e643a141ef95c6005434a888505be277a0b2c1ef02ca25c213ecdef1f8e269a128ca5b124508a626f900c844711744c4406580ca0e9a109c78f043d07c606b8ed683db1ce44588ffd1165078e8a98de904b5072e297878c838f144c2868f3b1cc106964a18f0912b906562748d5f1f7242045d841938cc613744ff84f30961064619484691de5051e6b582008253187464f411f8c7a2192059c89911162234059888881d7119480740a196fa2dec50c40619b8e1bca00ec5211735005603080150d2a028400e82c5023e03ac4c789d711a6274c13085ab13de430c4a98b231209047e4038805122a249c45e89230d0e0984331902b20162c8c53184e301762b2448e8d15070624642b9891a81d7018400a80a1003a0b1417d80eb023e15048058b230662298c0ae8dbf019a1d6c7bf86130a2a04a453183311646051c4aa8afb064632ba0a3d00b0176137433185ab0cfa27bc3e3843f054504a6309883b13b627247f490150b56114c65f8f5f198a1c84566411f802a028400e82c51a6a0184075811f04c23f8c33185ab0cfa430c3e387d11b721e9c4288fc7120241dc47f411f9176235426e90c881d72654463899104c2198c2d5867d0f8e1f446dc87a71f8e262483b898b1b4e210a00ec0a1003a0b1c0758921038e263a075c0610142007416380eb122625c44098811130623144bf868704c23d942d589ef0cfa430c25889450fa223dc18280d310f21e9c6d284a3088a15c2075c061002a028400e82c705f603ac48a8927117a248c72b826105023c943f58bd70c6e1e9c7e3891b0bda02b423886cb14b103ae03080150142007416380eb023e04a413081471cae1f9c3a68c6d108e395c3f587a718f63f1c41a883313760f542f68dd0828f018417d883b107a276c8b487d10f4e3f1c4df85ed015a37441ea83571f25047e40a8817023e264419a80d310f216ac6d284a3088a078a075c147034a04a200ec0a101d6263c4be89d7063e0b3c4c780a113ae1a1c030801d13a626b45378d5481d7028403080eb122a249c48989110d0e199c18f824f0da23c7c3f388bd0e9a007415289230952064a075c0a101d6260c0c882cf130625c43438061003a20fc4bf832f09ba064e5eb84b0832323dc74f897100c200744bf84dd17ae430a075c06101d6064441f82ce83230b3c03080a1028e00740c88fe1120e276c558814d0cce3774543419189ba45a414f87c70e9236e47aa8e571215051e03088f9132a0cac3338195118e00744c8898709ba0a3c2798d1481d70284030801501d61d6c0c88875028e0b3a0c8c0a101d6072416780a100c21d6c00a82fb003a16e40a383570a4e31f45eb8192828f00742dc86731c71047e4a3819103920d5c55340eb82ca0d340c880eb12b2250c4798667049e05347a082a481d70d340a340a1802a0bec70986f52092303c050892112fa254c0e489d3148e3212050c0150dea41247098c0f1c4e1b9417d811f01d60b1c52381cb0142295a08fc06111de244c48d8523032a22f400e892318ba2462075c0151c260b3c03080150dca384c37a9049181e03ac7eb830505f60074523811f039739444bf411f823e064e4aa89af039216b4633411f89ba2f5c7fc8e5518fa05343e381c90e9234bc4a140eb92e2251c050c1c918d5005613e80eb058e0b040508015032607bc0e5811f11ae24944c089dd13b2255c7da8eb2839729e4490411f84fa03ac16080150142064c0f78525023e3dd40f88923124e297c48984a304c20a047cb8bd7216a117448d411f84fa1a1407582c1002a02840c981ef058e047c462897f130609847a1411f81d6028400a8193058e047c46a89db0ea225520c9c3350519047e00a80eb0582137413e80a1058e07bc1468847039233640944015814203ac16082c7031609f4030811f002a20dc4928839130227647e48193000e06ec0548521042e087c25185c710f2080208fc18b124220c441689d312fa234c7e48665000e06ec0548217043e171c1008eb11946270c0388add1359005603080eb031602841608525002a201c402892312263f243328007037602a41478d85043e24642e380711946080200ac52500c203ac0c580a106720b04163827d023e00540c9881310223f242d58007037602a410b821f0baa171c1008eb110f23da47b189790946146c26784530c7a437a00ac18b106a20cc7e48007037602a410b821f0b8e0804758887919462714251807108a626bc2b88e0d0029064e03083390cca072c0068193108a21e40698ca31f92369403884451eb9064e03083390cca072c16088430325072e19c80d520ce063428c84cd1ba610f45eb844513fd064e4a7831b0451047e3f987f5118a) (ReplayFast.packedGroup 6 0xb1c19c86e51bb605dc606892b017a188419240ef98a224ea059c091128201e449d8885143a2d8a048c93b012224b40718c051261024649d84dd11c624ba03cc93b012224c4071892d09ba221403c893508be03bc7e54079927630140598933127601e449f893101c624b426e888508d24034077c8e10f4501e649d893101c624b433284dd011a221437a853112820bf40cc86b111e2372c27b8079125214840c840b3927624c4071892d110a1194059893f0dea25042d4892f063e064a059c93101c624b426e900d0f461e54772890c812f0b14496408d910a24ec5b1893b012224c40718885011a24a404b8941209224fc0cf88bf058e02ca04bc885011a24dc49d8091126224a4071892d10162024767892f0bee1154343831f00362cc449a879f033e15c445f8379127102364428221205e22fc49d819911e224f4602808c8123301449d408d910a24dc4948931125e24ec071892d0cca0c6c04889410dca24fc115808c812311543438b09146d0236163892a80f3128c49840578cde05547098057083e0cfc58940579c2602546fa852f08fa13a4383866f02aa015c83c8079067e02440468725059e126a046c079067e384c011847d09d21c1c02b852f18f202540778091012601e4370808d204a025c5d883ab0cde055483c8a11021d024607780790dc20cf43378057093213a463c80950d1209ec23e87070a7e2b9c15d81251b06409404883e5012e0a342b4412582aa04cc154812480f31a24847866f0a7e015c7a6815520f212642748c79012a384c13d852f08fa1c1c03c86911f4a371c7748bb11b96159450883ab204a05ec21b82c082f709ec337853f00ae3d343448c79012a055483c80791f4a12648478dc70aca409423e84e90e0e14bc5d883ab14221a447748e1320220b0203cc689211e02546fa852f0a7e184412f81fa80af03bc2748c79012a1a24709827b1bea14bc23e87070a7e05547968057072e05ec03c86e10c1610b4219851d03f606ac0918256835714fc23e86890a5e14746fa81330e4a40946108d7d176215440d587ca83f7384c6fa866f0a7e0554274847d1e1506ae6fa852f082a0ddc35a81ab126207ec140893b08c624ca140ca4f19e507ee608893b01ce118c2d483511a01039e4c382e912c101e6077805702aa31e423e84e90e0e09ec7098095072e05ec07386890a5e14fc03c8133004210ec81283e30a3a024c04b8bb1183614bc63c809501de015c0aa847d09d21c1c13d8e13072e05ec073807902660084812853f0d120f8c28e8093012e2ec421d81fb0aa21f2c236802283f7384c13d847d09d21c1c02b839718f20254077815502f6039c03c81330042409429f86890a5e0f8c28e8093012e1b2417f87cd176215a42c3821a812f193c32486b1012e15a203cc0ef00ae055463c847d09d21c1c13d8e13012a0e5c0bd80e70a5e3cb46fa853f093a126c2eb86b30d620654534846d080601e410f828081cf09ec23e84e90e0e0e5c34480950a5e31e421c842f086a162c808808d21e6039c24e8ba50bae192435890770ad207ec2e9417b9d520cfc6ad879c80af025423e84e90e0e05541cd80571c0205ea12bcc21093905ee23e84e90e0e02541cd80570cde14fc3da800f0efe03bc63c852f0d12384c12b8fa521e62ec40bd8ae70d3a0fec1fb82c1821e008a12bc47d09d21c1c04a839b001e14fc337877f01de31e4344852f02f62b9c15d8e9104ae0f9c786847d09d21c1c04a839b001e14fc344866f0efe05ec2978e910de61924146c2a90c69095e29f86890cde13a423e8707012a0e6c3da81550a5e3cb463c8e1304f635643e686b3223a095c14040ef8d1214bc33787d718f211f42748707012a384c0778603051a1704360863705820b9c37683051b36216416f890705c7444c47742df83363f52167ca111c890a36308838f05190b0629786c71ac23c0a146c4e901de15a46b0864905fe38cc43e42579bea14bc0ca82c5012a09ec0aa84e908fa0a3415181cb1df2086485b85ed1a661ac40d590711aea40fc2688f5904ae2ec403a83ab01163d6a151c52f21cd0a366fa852f032a0a3410c429f83461fba146c80509d214bc04a86550bda06bc6fa819504f63be44fb8719140a01d47ac41ab8a5e1ac42f6837f17610256274847d02aa299c338855d0ab6153413d8df50a5e0254162819503563a1479d84d10b2e0e64146849d176204cc0b587cb00420f84160829f014a36b40868401011e0a8a160c52f08fa1aa435a808b0a3a024c151c21b05fd0a7e23b8297a2c2333a146c15508fa13a433881ab09a2165c79d80950d661aec128cccf1992185c66641c5833626820d5c09503561acc5cb41ab9bea14bc0ca82c5093a05ac12880a18a82248c82984a713cd0256338815509d211f416280951b3e074415889f90141025604a82c5038a06ac49841c5812a0714338815509d214bc23e8e851e7613441c2828d0c6e243438c805f02d6126c1b2893d126644446a683a4851b071424e816b2201025604a852f051a14343638015207d0a3613d847d09d20554742867109a20e6404a855d0ab614bc146821f0432022401081330bae02b403c8e40851b37d42978194841b083465d8cc30c323312106c20d0c3a186c665420d9c6e32f204acdf50a5e06542f6801504f60554274852f08fa025410682971762)) (q (ReplayFast.packedGroup 6 0x33342b68d86825f062c23d80ad0a761b0c28b85310d56194c20b8c450e6d046608c8531002a180423d80ad04061b0c29d87590a2e1b8c649818f188a1cdc32982cc823314c430080f307d211ec056850904061b0c309853b05761a2c371868d188a0bd41008737002e12143298d7b200a2fe467d8ce7185e000408c802704ce04ba300c0150df917c64d985f7135117b62f689c3089e26b22f6c46308a626a22f5c9d70bee270a2f4c34d030d179e0ac834485f7234c4eb82fb12f90cae2ab83df065517962cf82fc8bc71a8c4eb45e18342232a2ecc015060110460d08952823f26844d1811f134902962a08c73035a008405280430821175e01085d3852209fc74945c797ea2fb41378bfa854723fc4dc819b133100b6151802c8397072c01645a59b9200b2109c2130059162e7af802c885310a401645739ba200b22b7cdbb005915a66e0802c87f70fec01645659aee00b21edc3db005915862b7802c87330e64016438b871600b21b1c36300590d861b0802c8ab73a5c01645539d2a00b22a5ce33005914ee7bb802c8a4f37140164509a0ee00b2281c8ed0059140656a802c89ff19ec01644ef9e2200b2197c32f00590cb6196802c805300a40164003800600b217fc2ff005913962f2802c89c7178c0164211842200b20ddc1bb0059085610a802c840b08140164209841200b2057c0af0059082e105802c8407080c01641f983f200b20fbc1f70059029e053802c8437086c01644d98bd600b2251c5e90059085e10b802c8147028c01640a9815200b224cca59005911ee2f6802c815b02b401643f58eb20fd46f04465867a3a3a22fc51d1ab20f9a21fcec5067e05445918f7f031a03547278d7b0a9510ee1a782ca886b294401041bd837a263a217c88b049e22320e3c5cd05f9003600681c6839700340e540dd801a0372216c00d1e4d10a60068a0081b7003406d441f801a360220ec00d1dcd0fee0068e6687d700344f843e5801a31221f1c00d17010f6e00690708033003400c43d5801a2a0a1d3c00d1f9d0e960068b20874300347d2439b801a3cda1ccc00d1f110e2e0068f8e87070034506437f801a39621bcc00d1dd10dde0068f1886d700347604363801a3ae21b0c00d1d49029600680a486bb0034396435b801a2aea1abc00d15b50d560069102869b00347514339801a2ae219bc00d0db10cd6006912c86630034876432f801a42da196c00d2029057e006815e865700347614329801a3ea2193c00d07a9056e006815a864b00343004323801a398218ec00d1c150c6e0068e24863300346ff4315801a3762181c00d0bc10bfe0068d3285fb00342b44021801a008217dc9691e3e263a17bc0d512f1047e294811e85e715e40c042e597ae16b44d7421f843e00b2170c22d154a28ba16fca071a550b3e0d088bc858f229457e88a8858b297447742c182aa214a146cb7f0f622cfa140cb5d16be147213ec8b904fa114c22b88b684fb22e445a8469162900ce019912e843b005410e881884f7149426e88e6843b20544068833043a20ec12fc30d03f50876804821d04af0054165421d8cde06bc0d9833f02ba0afa10ccc6f005907ee1748c22835721a443141a9a15600b20cfc2190059065e2a68fb6832725a426e8193032e24442d5819f12de198c33e87c71b722cec4ae419f82a20d3c65682cb036e0cfc11f866f02ee063415f80d516ad065e0d088c2832742bc47a4191818223f44818e0311fd06062848f9482f700340d88f1282cb0e5c0688fa6829b363c6be86330d9104ae4bf89911cae276a006c015029a00341b0881b1006154c3e088231062148c095414d906a03043f88197103504ae41a84dd001a0d8c1b081a30fe21f0406a8dd3088609f440f85f51c21049626d8fc4802b0054016410f843a00b2077cc35187e09bc60340b7816e27ec5508319153902de05b8315065902de5168317144102ce17486431651025e0f8810c812313743af408d8cc6382203cc7a30f2a1e846d8879f1b721912016c091117e025c498802d012e24c40468079125a0c1c4974079812e24c4046807916460daa04bc079012e23c449d80e30be1025e8108091811a01e40488097126202cc162873e81670c1438282c502c9025e0488941011a0c344974091812223c404b81a91261025e497809111e2023418e80968123023403c8cad125e24a418d8309125a04ac498408d927624f404680e309ba24b404888f1029a02cc4a0890d0b5645a425881930f8e13fc229845d08c61c740c08937126a455449940b3811a038c49684dd01660cdc49486a1121902ce04680e3125a199426e80791fae24fc292890d0b560a3c421838b126624dc6fd892881230234071892d016e01e2046c93b011a24c4580807908a611742318937126a37b4499408d92620684059893f126202344a08091125622fc0cd88f1125e24f426e80ef125a2c9402b85f51272386448640ef85d2093c1a987630ed21d4c3d3854509ea13cc17040bd942e0d4a059c931011a2504048892b117e01e44058809033623c4497884912721cb419f892d045624f2048c8bf160201e44058809195a0b0c773893d125a24cc3328091127e37d449c85211a4d02462928d26811b24c458086cd085201e649e893b011a221403c8091128202cc49680ef11e22bb4497819f034622fc49881510e52) (ReplayFast.packedGroup 6 0x1ea108ca3d02da0b4a07ec1a3124103e607c8bca81eb03f407a4103820630020fdc015004502de05b82e1045a0c240f78a0281df03bc0fd8c1304da305a0fdc26b1add028613b80151d5e07ec0508211031e0b0614282ac8567062c54d8860850b3a343178285153606220fdc01510a60e5400a81fb004601d401182f90b7216ec664420b85563d4a0fdc1fb04150ab662088571831082e050817109d613a40c7801500460be42f5890511fe23f44818d41120d07ee0c58155029e096413b40a183f6082c05082110316005475788530502063c1808fdd0d7632cc1548240850305246cd41fb8416028400a8eaf05020b140c78a1d12463f7448b892703f62452140c01504163abc0b5821105120aac13bc211002a3abc0c782770481082e00a8eaf002a082c35d830084ef1aec0c585eb1f61082e00a820b060109066208cd104da325a105c24102da059c0508211031608740c7801500fe09dc1058281068a401c659428189c6128c1b0831909a2165c1ed4277831e062c0ff8ba716ca09b45e3425b8a7a4452120c18b042b0054166420b97522d9c1368bc8814317ac05041f39f3e306204bc097004506ae00a88528307062c16541098cde0afa050c0a10bb1037e0d58c47030633a2050c10901be13dc1088215031608740c780150d76128c35a82771a3207cc19783db01421824239847504160d5c086420b802a063c10880df0d761ad40c5821d04ee07cc12082c10bed028600a818f0422037c08486bb0d6a062c10e827703e6128c19783db03a213dc68c820b0142091c2cf8391050107ce3db83471a12313c1368cde8143063c10884f702121aec35a8d190316087413b80df0416085400a80a1109a0bfa050c59304b6091c1a382b305020f1c1e1828901423a145b78b6d178a2ce45b281f316550a06866847884ef128c776836084b716342c982448213037c108818b043a00540ff810904b2096c00b8123212618cc35f86b505920d1c13b410981be13dc10582110316087400a830109461ad427186030d7e1abc15482ab0486091415582a9055a062c0ff8b53050218345858011002e048c0748437014207840848718859314fc1b0860b08bd09de0c5807f22a6063c7d787b71a12313c13b8c268503035c01140df81be17620c2cc55185209ac671418384ee307a06fc4a30316087435a839b09c61afc35786bb030613dc10a8015030a037c069836b0591037e0c58281031e0b9c21780e505f611e42f8889f111a222c06f8a2702a23b2a2f8d019152e0eec1e28a810842068c4b989a5130a2c647b542fb85f6063a217c18b0502063c23a82fb99c610bc0d18973049e2612140c54103fe096400b81771eae17420c2c4a30316087435a839b09c61aec105833b02ba14e42fb8f7f01ca181a0c1c54109ee082c108818b043a176435d84a30d6a138c1cd82fb01a6039406c847507ce0a040c28177030617c42fb86079af61564306904e8bef0cbc2518db307b517c64c7818f031625f412c824f19c50bee2ec84a30316087435a839b002a263c0c7853912fa0bec0a8818702e6274c4cf8c8713ad0bee0c582fa85031afc35786bb031e062c75581ff0a3a0a045d0826d177913e64cd81ef120113de2fb85f109f2111410a846908c6421400a889109ee22040f7888e89ef13dc44945f78be20054180847b137117c627c844508ba118410a9085113113e62f5844b89f226e422589c28bd711ec2ec4395802a3aba1abc07505a50be60f78fee845304cc01041ef833640a485789d2831f062c4b4818f0316064e00a895e831f063c0c5896a831f062c0d18193111104be0d1888881eb300407a8bf082330d346f58020818b43040b8404993aa451c4cf40018092180400a8119000217d45359005203a17ac29280c508e217c46f7879f1b7204bc2fb8301132a0bac653412f81a627245b5853912f1031600085f514d6401405680c480f30a440a140018c02005408c807901a60884079817d07d202b400083010a4d0316069811280f3180403c89d719c211b41ee8dd31366118c66040798092180400a81ad00f203144cf812f0c26266c229818f1a2e136c2388996825f11b406a8a69015a04ba0c7c5250d06114c2a2879f1b723f7436940c58092180400a8119035a063c06284cd0f8233820c7c0790602063c4c782eb015a04bc67d418f8d063f7436987eb0f4e0c0428c85251bde06840f7818f06ae232a0f7cca705d6160420e898680f314b403c89cb133e254c42087e70f2a44cc4e940c5999e3ccc30940798a5a147c28380c505f2063c4648f6b03de01e44d041ef8a3e141c6f78229132e114c6e9899a831f0be473d818f034237bc80688cb08a6374c467418f8f3e01e450f40c58a5a147c285868302a23a2c0c383050176035436986130fca1fac3c487a71bde03144d589c108e2114c68b40c5942a26a472d841d024e212c4b24049802a04644ea89dd13460124285852d139e068446b8151030e02ec06a8a15138d012608c801513ba063c18080490bea17dc0f74049831e02b406982210c0203cc0be83e90a4e00065f98ccf1806000404087090e220314061841b009218342cc8c6a831f02b43008119035a04bc4ee89570bf2333a097c61314f61f0489a839506c5046608c86950c0211ec0978d5f015a0fa45f98c83197203cc000870f0e06))) (q (q (ReplayFast.packedGroup 6 0x223a1a7c35903160b4a194c8d513a606844d0432186b2062c1698359063e09de0c586fd0dfe015c7b5827703de10dc481431f83160d64165429192e607244a44277939630747b5425da0c61baa0a2c0931a9d04ce11b823b0de1025e00a85d90d660a5410e8e0f05960a640b5814506f204cc09c809700460be419688ef039e0a220a2c2950bb2005470782cb02d605b40a286bd0d5a08740938d0b04ba2c1401c8fd306fe047413b8023052a08947c1816b09de313414883e707e509de01182f9015a241448188fd1d4e23fa12ec2990d76086a0a2c6ad0d66119414c86bd0d76087431b820903f20c4c112814504ba350c2c18041070216941bf802284bb08340fb820904ee0f4425f84c5071e0974591810d08e21c94215425d804609744fa837f0a320dc20a2cd9d10b60a24086814484ef083413b8b231556097213bc023021a035c17c80bb04ed0c4e3278649012a0bf2176cb0313a50b660d1888a83833484129403f821a2a5c01f81ef038109ce0af82be828b2a5c0a2426d8a7611ec371426584ca2f4c5ea826917a109961328be504e62f8a132c26504da2f9a148c22515190a2e0d681b1033d050e201814281bb037483f802084eb135c8b44079834601e2137c62d0652025432e41798d4e1a4a06cc17901b2061a133c3190dd501e644e8079113d081e331801c807f00fc45741c1807e22820bac03f113d051601f88a281fb03f448b40e381c605145a1827116a9051613382651679050e29f81491eb104b60fe80f98b9a17040cf40e397322d641358b4481b7223417580a5802a223a04fc2ed13090236025802080f3066c1a782df1102023403c888b16d61f9c3ca831302a21fbc29286830d2a0d3c366809f112e04ec2748171113603e403984dd1cde36843b786370c52224c2228dcd075e1124283850b112a061c7458f390bce036a04fc88b06263f0a046c2c300f3006c13d889a807f2234343803f1132063c17380791102222c3338f1f1cae289c18f887f0fce05cc27a80150e9a223c6988f670952221c0a28a0f01ca0c8203cc88d007e063c1738175144e222a01fc03f1119011671a808c807f00fc0c7888f04be226a01fc0e31131009e01f80a503160a4c022847d004e083c5794027814a0a4c13f8079008a11f401f8edf07d209bc5c88697167e2e245978b73004e081c5b7808305b2027c145812c814b357c01f4079807e010c23e848300f10116241847d008a062c01f804302863b7c0df85110a0a028420a83bb098612d40b880a5007d0116022847d09023fc2022c03f008611f476f851304ea45b4148827f093207045b9804516ed070601f81c116de010c2c381ad0e1a09bc23f8b73167e2cbc5c685bf0e0109d601f847d1dbe144c24c80150dfe276431c8bc0814b11f40528ede838308140e0870c808b08145b782d9132500fe01f8291007e0a4c5c88045007e0a340c58b770a2611f428281b90d922e2434b89ce808b00fc022828d04de11f44c681c116de0b6413f8b7284df062c5bb4045807e01140c585130a0a1b2423e828d136e273c5c4826f07da2eec34b8bac84df2cd434b8b36807f16ec1b4827504062dbc51a803f073a09ba2f5c01505bd09d61b48a35007e09d21b4c015007e3eec169427588fa2cfc5bb828d172209d44b3426f814200540c7848109060c046bd86950bd617c413785bd06d109be5968b3704de2cca2f8cb4b178609bc5d145eb97762d1c1378b9e8b772b3c0df8f3521ba144c28286c908fa2cfc5bb8b8915e20a345c88275158501162888505008a105c23d80150dfe2e52022c1ad08fa120c21480a50e5e0a4402240a5802a145428985110986141416f885308e236f40c380cd014900fe01f916289ef1174234889289170a6c3c5819288f304ec544443f9efe036c0ad443b88760c8413ec457138507b6222827d1a6e07b221dc321113103c626184bf090603c21f7c01b12bd0c2e0ff84d08327006c0c941a588920fba00dc30b003610ea097c4d30a4215c43e987a10b421e2424540ab8f761f0c3c087a71c2e13c46f7401b803622240d189688037006c0ae80ab12de25741868b23031a250c06a85f90c2632ba055c149087e230c0d0896880370cfc19d80ab12c225a44b7834f12ba1a1c4a185f9003604bc4b2861308a63bf2097c33f067602ac4b0896912de250c4ae838f034a258c3e0812e834b148c22e875d12d5006e00d896508de04ba00dc01b12c611c409740ab867e25bc4ae86870676250c182815d12d202ac4b285fd203e1fa43f587850f4e29942789012815725bc055879f1b720692055cefb043a068c092888912c6035423683dd030e17447c680ab0041117e4d689cb1bca275202ac1af00a9113e26d8e468657153c19544378d1210fa217c01518e10f6e00a8e6a83fb07f40cf43c3889e197a1d0c01501810ca610e8328838f06c40e3416580d205921cac1b30c5e0bf21c1c53d07050dae0a888ac86c3113c56b435784721eba17dc6690d1d0b8600a8ed282071a241d040f180ba008202ac0f100a903e644888831136227c44e84e10b5e2c4207ac0f517ba03e45e640f581ea040a047c08f036205ec0af8d48823f047c7b542c988f6104a02ac08500aa008213bc90b1206241447e8a150a4228cc51d41c78b1a071a12dc57721a508b612d8c32844f089c601407b873a) (ReplayFast.packedGroup 6 0x44a129c30b002a05ec01180750b710766185816902de05ac0c58015059605ec0498203003a063c82b8349056a094c5a7826b0472134417383b504b505ee18585d90406028400a818b003a063c0a881d9059605ac0b780ef05ce05ec15481f282f705442a0818d1d163dfc025851504f205ec039825a83b304e41018015003a062c14482cb05620c2c0a880ef031a27ac1734139802a024c0c78923122e249c12f891481270c2c18f809302a203be42d818d047234a2049c1d90126154409c85d9063e1a2429f830b0406005400e818f03160ccc38c82cb02d619bc23287e305762a6c07786bd04d60d5a0ecc1d9063d024e19a818b0bb20c7c00e90630c2a0aec344853f01262b9c68580170406063c17180ee866b176418f801d20c61854344853f040602840c586bd15ee022a199c015058904e609c85d90d12007418f801503160b2c23280230b1a351c2dc4139803a176409c80a104f20c2c18f885b141d04e618f85cd0bb21a240c5821d003a1af42bb831902710c7e0c5801d0bb21a2487882568617062c17dc01505a50b9e050801d04a1094e00e818f0552037a04dc02b04a6354404d42e3803a062c31082f10dd907be0c58a9f03de2822135c01d031e2e9c5b2826b1699027e04f89a2859b15642a8832309310a361ef809c84f3142c62142779e561342117cb89170a185c5c6412982523272114c29b0439088618582be834f12fc24085e482cb1b7488641438dc208bc63b401d803a1762019c98f0612254a00ec359003a00cc42c401d82ca0074354831f02ba0cfc762885b031900761ac8033003a21620a0c2f9004500761ac8033069e069c00e86fd06b22684447899f00ae3dac11084690ae21e8c3ca8332803b00cc1ac81a7111e26144cf834f02821adc359818b031e25cc127822913421994234801d17621274274814300fe323a00ec99f1ed6088400e422992e626144cf818f05ce269480c8a271cae199c0b984f509fa1fa47458a0f0f0a0d1405d80e51336115421284a51f2d069e1a7818b043a050405481a7064d00ce0c5803306b20b4a019c165063e0d640f786b30066062c19a4141828205920dec4df09ba23520b2c3590df905061bc81ef059a1ad410d83590d6600cc0c58141063e059417182fb0519059635a821b059a0de40a081a106e205920a0c1b5031e0b9c4c78141037a25f413c83070e821d941a9414193a61acc0c7818b04ee08a424286430282305a114c8d303de241419f815d13a61adc359818b13962d6c3cd822884ef274c1ac86b300660bec13b4379859a1ad410d834f06b206d437e8359130a267c35b86b3031e0b9c4d084dd071a2ec402b897306f2093c2d48279132e1d141b787a71f8e26621c6c9a1133e2ba40c742cd859a0d3a1b8c6b30066063c46a86430ef622f2114c36906b21bf40f786b3034224140ce8229113105961ac86b702ca23421b4c8e5131d0d7e526897c859b1acc09383590066062c37e831f059a07bc19ac2e306e20bee0c786430ef624840d1818b058a10dc44142e386b209da166c3590d6612744d0803304421dec48b4221831e3b644d041a786b2069a0d2c90303de2672060c0c111f9030e0d1898481630ba46d7408190021ff433282211bf6240422980810162240a040c45309d61374079866504c6087425988ff0a463f1c39e83d91ae21e7c3d086370c76168c3c0877315020d940d283f10c2e176c21184270e260e3404080c2834f1bf437f81a700ae060a12ec2e71e621d9c1a941a7860a063c17381a704ba07bc48389030c860b8a12ec9a106be069e37e818b0c3d059637f86a90d661bf481f847d031623240f788bb04ba37345408fad034e0594020811d05f60b3212ec03311921bf446981a310fe231c0f788bb097a139c7f5833504ba3d84460433583de22ec0c5833f05990bee28e818b043a19bc76289f5074a10cc54942918342263a114c6ff04520cfc5918695090a00cc0d0845f12a616a412ec309195508a624282290bb21a540c783070cca06847978e6908bd08a60d0897c82cf3f4c08e8d230bfe21aa0a2c291122d04e63eb825d038e0aec17d4109827208a2019c03306b2062c37e81490212359c1f3410982123572019c10906b21bf40c5814900660b2c6ae8ec480670d64011835903160b4c084835908fe1bf481f86ff028a059c0b6818b029208742d085b31aba16e416585931e760cd402b8ea90906123401983ec828b062c1ac86fd02921bfc23f8145021208742d0849d0b6616e416585911cb60cd413b84190a220da41f68d5d1de1123617c88fa88ff05141ac8109031608742af8dd70df61aa431a835b059510ae4c789d713a626b43438d54828b0d6435983008117022c0a2821a882b04747e943f386321bca0b2c15702a21b5a09fc90508ba23fa019c641071e11bc10e8033027e059401043ed83de241447984f90fa6240a1f3c6f3211e312a1bfcf7f10a50de60c782e71342267c4c2897309ba1994127867d0e8e09e2190c02b0ada0fb438a41098b420d64190831f069e15e42bb855103161bf437f85b906d207bc084837193a60a3648381a3086e226a084c5a106d207bc0aa818f22321f243c4828d120a0cfc159823f02110a36275818f091a049c5b8828d0e0d0da60c7818b122e26844cf84d715f2446429081270fa21e9c2a284691f0a)) (q (ReplayFast.packedGroup 6 0x9d622e8463134d0526490801502920d044eb827505bd052600a82df02a2263c4cf8899105a3a2c7bf83e3031a03940a489c313ae10944be8427026e248442f89ad13a6290c7724427802a0fbc12c8302884b005416f850b208e272c28d908f058617d41f78921087638644e94149802a142c82389cb02e6267c0a4897d05860fbc4e984d70089052600a899f061a1a1c3668db70fca1d54058801b026e217c0a44275802a267c4c7830d0d0e1094659833b12fa282c6db804905d21f9c00d87951bea272c13a89d2884b005436686fc8833005416843fb802a129a0d8c1ad036205021fac01513410fc61068eef0b710b362ca860c803b007416643ed803a3b1a094c01d02510a2e00e828a81c700740714265803a0992096c01d02590f9e00e910884db00741364395803a122a07cc01d01f10e3600e907c86f700741fa4219803a08621bcc01d0a750dc600e850086db007424c414d803a05320d4c01d035100b600e802c83c700740f141cb803a072a109c01d042507d600e81f486d700747d94359803a162a1abc01d0add0d3e00e8568869300746f04343803a30da07dc01d01f50cd600e85608667007472f42e1803a0b82190c01d0ab50c7e00e855286270074293430b803a2eca181c01d179d043e00e810e8603007427f42f9803a0dea17ac01d148d0bc600e8ff283fb00740fe42e7803a377a171c01d151d0b4e00e8bae8583007436242b3803a33b2157c01d19350ab600e86c885530074361429f803a1b1a142c01d19ad0a0600e8cd484f300745bb426b803a326212ec01d19d5094e00e8cd2848300745d5422d803a322a114c01d19e5089e00e8c9e8443007467b421f803a329210bc01d18c1084600e8c9c841300745f74203803a2f620f7c01d17f9076600e8cf48383007467c41bf803a336a0d9c01d194d069e00e8cf0834b007419183031c5d067e00e821682eb371c0ba419187ba390a0c7c14f0041062e00e82170812067a030c01d0d121264325865107f601820c2c1b30451060e6fa8313059505ee05685ea8117022c446417586321bc20b3c82d053e20620a4c92113a626b42d7842a828311ec012413986460c5437d40fd803a152464f40df803a412a061c91f1246245434f89248143005437c4097873a0bd2049c01d1941020e2bb839481030b0c00d4055802a1bfa023c4c1034d00fe6c58581013d00ae00e821e804b00740cf402389d239cc19b401d802a060c01f81bf004600ac02a830b021a009409380d51cb6045c00e818b05020004239403f804a049c02a801d031e0b040f94025807e0074641830b0102008c02a8b2302c21504050801501e600ac00e818b183233345ca82110b7a00940df8d5f05322fcc0418092804b2f846358047051200946204081802a060a02ac01510a600547cd8055012e1764274852f003a020404a86551ca223ba040c02b012e13a42ec852f004600547cd805511f2063c47d8fdb003a062c47b81cd049e0c1c66f825d068e0d0c04088fc813700547224097802a06ac1808055002a063c7cd8fdb09ba240c47d88f9012e23dc18380b2812f062c02a8015031e3e6c7ed84dd120623ec47c8045121605243218521003a119487885f5012e13e404d82a31e2e152a04dc449003e2e6a04bc0551206005447d8fdb1f36063c26e88f9008a242c00e866f02aa008c28488ff03221174275846f177e39d202ac0150281008e02a8015004600740ba8a1d03050156015801d00aa04045f0405580aa00745f9408b8186263a02ac015037e015400e818f004605ec00a81bf0bd6015401181510142176400e818f031609e406f818905e22a6c67786330a95015600a8023014217640df85eb003a063c0c5805504f2283c629854b0d1635f41204055802a028458280230a82176435681bf0d7a022c0c5809700aa3f4c0b385d080ab00540df802b0046025c0508b050a82176435686bd0116348c1f480390316087400e8485092e026c21f815b00aa0a2407e8fdd189e0db467f40fd802a008c0c5801d01f9026e00a80230316025c00e809b01fb2874165409b802a06fc015801d02ea0d14158828901f900ae00a802b034a04e404d8105030a3a4c0c1818b043a0074140853906d60b4a0c2c18f005606940858139003a06fc04d818510a601d417c890511fa116405688fe813700ac0d281050136062c317828515360b2c155803f0486007417c8cb3044e23ca046c031010a02320d2c02b013606fc09c801d031e008c0bdc28503e5026e015818f003a04e40df82ac805704e4015801d031e062c00a809b006a41bc51a87711abe15445fd85c705a605bc0bd82b3093e09e40f7417b805604e400e8bed0316026c6af8bf7146a2fec243818f0b8e41bc2a88a9b002a05bc745849f034904e60c5816b05f500ae0158099013700fc050821a812700740c78cd119720c84323809a8057028400e8ccd0272020c0c58d5f006a420404c80a1003a063c2de8cd115a232e40158321012640f209cc03f003a320a049c70b0c8e070201fc1390126080c1048015003a05ec0ec8289044227ac01f42218272007410181d90512062c00a82cb056205ec04982e717d208d405b41d98616080c00e818f02d607cc12982e710b60764185816902de062c00a82cb02f604e4101820903fe0aac15789f7004608840268075045a) (ReplayFast.packedGroup 6 0x2ac2d4813d1396138404c8305067e0d04370897d12a639543e387cf0e921ccc3bb87bf1dfe270c07389b914d6226478080b081cf19942d484d5095e38b405840ab827a085c04c868901ce0cfc1a086e1010202ac3d18795045902ae23181a3024a15c444b89b712a229ac05589c0845b020423185a909c239544bd85710f463974040897b0a42118c2d484e1016243ec1478637095a0db453683a281cf005409e82170116020407382e90036118c0d0822d0ae21e8c3d287950f7e0b042d484e11caa231416c8151195a25140c680ab05ed08b60d084630b52209c468822d12f635c40d18421112e11ec2b98326845b10dc60e40e7842e02042d4801501160204120822d0612118c0d082b30ae21e943df80e7128a3aa42fa862281cf005409e8241034214fc07384ed118a27d40ae866f1d52145413b40e79d62020423180e6856704f44a888d11d62039e656847701cd09060458307045b16e4159413d8102022c10b822d027a090417c84630a5e11f4344853f06ba0c241b287e10c4a17d42ea86f3055a12ec267864f21a6089a1b2c4630f7a068488584bd09d2063450380d311810d760408217045a04f412082f90d120acc86b8a13005a0c6471e85b085f314bc182833f05f2118c1a981a10ece2314274910a85f327a45c74241827a08b4040821709c2022c120803305f20cfc882897c85f3022c0408217045a04f4120803304d5090641683411d6205241ae89c31646234c29b838712fa0c1c1208d1a827b08b410b868901160204174801b1bea194c4f1836d0baa0be44dc845b1bea20b434489e30baa194c2708a070c4a40dc3e184ad0cca1de41d1897d06ca0cfc250813d064d0be600a8a290a462ad2116cbd7042d026600a8689011602046cd80990a5e37dc1b483ef03c60be410b82e9038208b41b542f9802a25cc4d0824f0b52339204cc0150d2a02643448d9b17ae0da404084e1066a0be46888a6d1caa1f443d3837b137210846f7437b86ce04944e543698d120b9c6d5422d849e392204cc0991341022e00a808b04b2085c040822d1326263c1b48cad128e0dec1c5c98b015716a40558efe86f710dc4b886650d12205406a8a0f051e142c28a852307ca26221b4c36904b10b9600a899a858b00544644259802a2612116c22d131d07a600a80b1028a07a2116c0150102136c2928985042e37bc2d487a30f4a1e543df8e5512e23aa42fa87e0845711440584229802a1a542318048842f274c58189d3042e32b43a54217810202644aa817d13a6136c4c8830908c6274c58b900c82fb0bac4c840e7816216e417282288133274c04081a10346276446a889b195a255404c89c5018302c405ec5fb089a392c76e87bb09e21e0470b409982a236f4344883301aa283c2e8818d08c6142c28a831d07ca26ec28c8515106614fc1c5810d0dd20e5c04c84e908862734370837a810302044488217034626b2059c309045502064d780150182085c16289b3135a02044a58cad0bc1020604089ad09ba085c216801b103a05f406380cd01aa02f44ba830f0342232c4c380e701662ca44d58637021212720bec2c51366317c10b8081085a006c4ba898701ce174412782590459020600a817d058a085c4d989b1010203544d686ff08fe1c7c4a58987206625d223fc825101e182c367442d935a0b144d98689103a10b42f682750a621f0425f83e4885b26b421688cb1bea0b0c4d589750a4219947a442c5842e0b144d7442d8342085a167c2eb03b10b164d681a3112200544d6819b058a1b3447e81511b7a1bf44c382cf13620bac22b42cf8a8213743668b3b0fd61e9c7e389a70a6200040a083790432144c6498146858b17844d6422b85d638a446d40bd802a26a405e879f045626cc3d287bf0bda26bc160cea90bea09368a780b0817b26b42f6824d017a26c2126c9870ae226ac4d784dd0346068444888cb1646015c4a589b317ae27ba115cdb91522261a05ec17d135e02064d688fd0bc226b405e822b12ea26cc13d8080845702f44d98683135a137429285ed0edd02f64d6881d058226ac27482c512ea068c4488987195a0bac11583071296006c09d842d0162093405e42c5903a0cfc1ae81a311210b064c389ad09ba3db43ef87a70bda40320b2c51502c905ce3cf89d310663f1c4dd81a10336235448384b31a1a1f744e640c38b5a119c32640b1802a0b1449180c30fd61e9c3f487bf0fce1e5449084dd08fe068445e81a3110602c44878485124e20142fc8fc70fc2246c48c841d0966244453b891e818711fc24289270162381c48740b1802a02c4489847f12420b140d18b23110502c623f8921059e005423f8921122a12144938e57033623bc3f387950fca1d54333830d0d0e20140d188831926142c0b9851b124602c426e8e6f003618dc1bb80c30dfa0b02242c47f12420b3c490847f090a243c0cd88ef195a40ea242c015058a005423f89231242121445e8487122619940d18883122a40cc49282cb124220146fa8465123e34ec48c4487890a22f400a847f1242068c50e88830dfe10de1618436890b24840d0847f802a245a232ccad0839117e00a894888af005475e4455806200d40154449802a268a10bc015132d03f607e82168867005422b899a816b005405a442b802a2662212c19b13a50b7e3fd845d0ff106460c88d5714d1)))) (q (q (q (ReplayFast.packedGroup 6 0x6e409580b10483366406f412b83720d0c05841038422089c1cf82ae81b7174421a40a585ca114c05f4079805642940cf4045871e0202013c1030481006e01380a5113201e401380a5113e2264446830d0036224c291812a803700cc01380a501b6006c44f888d0d0e0c3444c84dd008a2cec44b87e70f2a3c1431b8dcb1b22020206dc88d004e029444c80db112e134c44f8687061a00cc25885ab016104ae01984f70121036e0528df5140d009e0fd88990116036c16c84eb00660bb402b8b25112e17d4126843b09ee04ac69c802710b60502126c5710f4a1efc12642ed85b2036c44c82ed1116226401982571bea225c058852116350bb604584eb02a21a2429f843b09ee0ea41c7853101de050401384d10e4e19a436e842f06910b6650380a481b7227406d845685af08ec0cf42d188f602820b3c3fb0065005600a8166830700540c14139802a04e20bac01502e90b2e00a837e823f005408f409f802a027a0a2c01502890a8e00a82a2826700540994049802a012205bc015016d0b1e00a8f908583005480e42b3802a1eda153c01506950a8600a9018850b00541c44281802a1bc213fc0150f6509de00a8a7e84d7005481f4253802a28f2120c015226d08b600a85ca845700544b94217802a0d120fac015068d07a60d781ad03b1056600a90c10012070c13f81591f560b420ecc7190161072e145840b0351071600a9006837f11f40138736834f005440c4185802a23ea0bec015134905ce737803282cb01d4040403f802a00fa0b1c555035a159c32b81848293141c28b829e825719bc0ae8e74806704ac4e2803307ea255441989d30346066c0d0889b120e235406a8151141e34344c8850b0a2a146c040808b07ca276c4dd81250f3e36e47844143802a015c04a86fd039504ae1fa8425025504f62268546825700cc095890708362bec2fa89d3002a022c1fa80331066068c0d08b251136235420e82ca8257241c09e81430256274c01983f512aa20cc0a4847113762b844ed89910612068446a8e5b083a10dc093807f18223f840fa825302971b84142414985da0fd20a1c0150dfe0fd44ec899105d606ca09ec01513a60fd4483841b0066114c0a1813d13b21bfc0be81d8828700543098efc827b274c229812b07ea2c0c1fa874b07ea00cc4198e5b083a10dc03f8c111fc20a02095c9d300660fd44aa80810116113426d89db062e04ac53284fb09e20b5a095c7810f0a1e7c3f4901309e6407a019c991006627641fa82eb027a25fc18381431cca04aa0a1c3f5132204f44bf83070286241c01989d905d60d04135413d87ea274c0a1813d120d050e21283f4827b2c8c5814033802a274c01986fd027a241c00a89a10346068444d8cad11a904f600a81c4806700544d089d30efa20cc019839b09463b241c64033802a00cc4d089d3027a050c0a882c31bea04ac4e68db909a605cc5814143802a0ca209ec015134230440d94033802a26844e980330dfa276c0cd89070286148429189cd137611ec15486530279050e00a89910102118c4d0819b120e0c3434384db0ede25fc19d80b10b7216b46824033802a2684019877c827b00544c889a113b6304418681a70676454c7f081be81cf0f747778080818731fc05840bf802a267a05ec01506be25ca04cc5af0161022e00a80990116020405e82170dfe02fc17580490b0236340618a1d1301030e2d48463034635c444e851f0a4206844e7837711ad02f600a80c312e6020405e845f1d6217b404c8449134219946f987d10f4e403c09e40c3817a117c04c801519b902f605e80bf8132115a05ec015017e026422480810092005423184db201a1e943df87a31cba14940588f0f1c9602f42ee85f505ca10ac5358ee1111e0e1406140bf8102026405f85d508ae00540738448817f005404c8449010202fc04980e78092149455a89a0817f005404c80bf01ce04f6024845681cf026422b80150132112429280810d2e268475486750cca25ca05fc015017e03544478099089202042fa80e7009203ac3d287bf0fc22682073c015017e10c406a82c701321bfc0ec40bf802a02ec04c8449010217b417283c30f021e7c807899e8133005401980e708be02fc0459007013226844b98665010213842d480b1028a16e40f48e550286223c3e387cf0fa21d243bb87bf0f4e2fac15082a71dfe232412784af05ca0fbc5358df50856049426a8b0681cf005401989a1017e25cc332808109c216a475882e5070e02c472a8add0f9e23243bb8cad0186223a05fc015006626840408ea90bea02fc75885ed122e005475882e51646223c8a7877508a102fe00a8ea90bea00cc04080bf1192039c17283610161039e00a8033017e0cfc0ae80b51c76223a05fc0150066117c754833f02ba02044d085a9086e223c16380bf05ca16e465d80ab88620632019c0150116020410b813d0156272c11680e712fa057475485f50292234c21b889908ce177c3e18779029600cc4a980bf138606342188ca882973ac411589c28293005404c80ab0102022c10b813d139608b4073897d1d5205740b084ed0a7e06340b2818881cf199407388d3033a052c44c88df138614240b189b881cf0c1c14e8f7f084e039c4a98cad0291039e2d484e11caa1f3c3df87770f8e1d244168eff01ce270c4dc843f08f615ca116c2170102) (ReplayFast.packedGroup 6 0xbe61ba808085ef11ac04042ed8772020216fc3bb01010b661b78080857b11c404042b388de0202157c3bd010101c6038808084f30ecc0404275875e020212dc3ad0101093e1d58080849b0dcc040424987920202120c3b1010108f61e0808084070f1c04041fb876e02020fac3c5010107c61df808080d701ac040406d80da0202039c073010107b62738080839b0e4c0404191872202020b7c21d05f905b60d88382811f19ac0474157857e0b0c6bd414b8c02333a08cc53108f6046208dc323023504a676f80430b0e3fdc0868d5e82370bfc15640938252024a088c1110035040629f866d09a101d6080820280a309ac5734013806e004c02885871dbe3fdc6fa819480a3004c01b80510b063a6c6b18df5043a01d4271818280a3004c0288b0f02d61272028c013006e014403ac07506ad01460098fed1d59004e17d8013029600dc02883568027052c7ff803709462c3c5c98ff707760ebc17d84191ad2139c001847d057202c4009806b02ae0c6c08d81e082af02c441081e108ba20b2009c7b900ee004c197414b806e161c7fb8edf021a41ba08dc11b0c82112a04dc09b05f504d62009142823b100c6b1411b810209d422d89b8800300044ea408b9dca00ca000c11d12ae00044de845d0a4611240d1801b033624240d088d7106e264c09a808b07b6119408d807509d626040c9803f039a271c12781b3060617ec0a5413593ba04be3ae8032823b00044de845d0a4611240d1801b033624240d088d7164632b44ee899301830a84048c09100650006224819b1212068c00d81a111ae05446de88370002034c2e8831d015a2bfa000c449033624240d088d702a2068c00d88370182271c08d8a6b01aa11b48ac800101de17440c8832d043503064ab811d0182020208ec4530892255c0d1801b033624240d088d7106e01d472d84b308e2049c09789ce823711240458d0d02a2413200cc1f90031041e1408601052d037607981fa80b713ac0404039955e32aa00cc19f004a153c2ab85630abe03e400c803900b60d8c17f80dd1d3a046c0858055020d046e07c80dd048e155c1208aeb0032045406ec54f0aae158c02d819f0032034c012825b0abe0bfc1b1803901ba041e3138eeb035503762b1855f004a155c17f805480b7006406e805b01f2158c0cf832d019e415408a40dd803203e40cf80250812016c01c82410b8a158c19680a901460374239872f0831016e012819f0aae158c2af82ff0032090407c811b081a04740fa82b30492041c06b805a823b0024008815702d9046e2418241004a170c2e2811b03ea15047b8411b804a067c2ab85630abe0bfc00c824101f2092408380d701a60acc0f6805b8142112c68140398ac6157c0128557033e016c17f811d0032004401c811b048203e4050813502db034c06d413583ea0acc12282491a0e41a473b411d804a067c02d811d0b86120c2e2853f0a3a155c2b1855f07fa0bfc299813502de115a02dc19f003202b42ab856301f20094120819f007200640f882470b8a0cb4051905500b603740588d75049a05bc20c816d0276045410783d108e507b6056819e803300942728025033e158c2af85570032015401285c501f208f453e81ed198108f612082790ac603e42a7823d074e0a846594279804a067c07c824704b60a24058425b89ca3f02126c5571aea0d0a120c55f0aae153c2b1841f004a00cc17f80a1016235d4728416f8abe158c2ab82ff007d04fe0fc80248263180404586df1e79014601580ad01520094044828b02163f04098805103560d3406d806b011618046604051805602b47e0828b00a206ac098c241004a00ac04480ad1f82042c1458399006604c424180b1015201a4043814f00ea000c689829b02de0b0c12d90d903c20e8409f4241805602b47e0810b05160e6401980b1015201a4043807520ba16e41d0820d027e15ac0f0421189ba135c4e54209909a18046c4817483df0f44040412b864614c415641198d120ab2080c101041104361498fa080f300ac2be8078820b00ac518819e81ff043407f41038e3608cc07fca97003503ee18c80a0810f054406d408592a623cc0cd845e807716bc0194015820600ec04385eb03f600540a880ff01f602144268d890b72180422b84eb0d1205c401c8d231d6e0db421781fc81f703ec00d40ff82a200c408280db00da03fa082c031010a02343c88b751efe0ed41e4822d0749040e0f780b0807702c40f7803b0b4202c404390d11b1200cc1d081ab0c02115c3448103055a18dc5bc857706320a0418291130309040e1d0890509ba147c298852f11fe04fc4818fcb0f4635c43ca88f72232037e1618192807743442dc803b0062041403a806b0256036a01dd0d101be00ec52587871aca028c2c885d30231037e0588087020612f4300845701be164c11f8d95229a0ccc0c3410382060544095c15d0831040e0588279109a021c01280df13d6040c0c682bd0dbe3f42081c54110ce05745918a18810f04ac04385eb015a040a0f7c227037316ac0194103810e090408582110356014441681a703420b7a028c5d10146042c018832d069a01ac028818720ea17b2043c031010e042c03a8d3f010216e408140ff81161802043c2410372006c0fd8a0f03de021c07f8d9303160842120c1b9016209047e0847b00a9090612083428257)) (q (ReplayFast.packedGroup 6 0x147420a910f0c9e08740a18256824302c401982e70c6e111423d90fb0f9e1efc8a785f502420bdc5dc825082430cd4034819305820ba40d940e388f6038c056802a81c70b9c004844508f6064c0588637016a07cc300803304ae43ec02b87cf1f061efc8a785f50f2607f204ec19322c6038a041c1f9063204ca008c05b09d20c9a006c53108f6050400880cf013a0034004916d032602c401d8051844e331c1348c90804f0ba4034400d828214c400681ed05b20d1c14c8a80801b0034110801188f60044057810e802342040a0400d828211ec1bc8f2905510026298847b001205341a382e7001a07fc00482f70c5e0de4286833508f60864298865d1e9615dc6a28250801b0024006805b016a0af2006c2e70d4e0024008800d04d607fc74c401188f600ac00482e70a6211ec0088027082e0b6414340278022009c1738585001218bc298821d07ee0f7c1f082fd0322180414381011f72126c0af817e804f14c423d8511037e105a008c2e70d4e00241fc800d00a20a1a006c0af014e087428a850f0246406c2148277040d0026173886f00120b9c298847b0022144c346868902f205348a98c210242064c006832b015a0ca4533816d0106161401985a9038230b41388c58801b11ec00882e7184204848a9868d0d1205e4004862f043a160c0d2800d0ce22a142cb8250802311ec0088403002f357c015401180120b9c298801705ce363c0c9837905ce09ac0198f831e960a1c2d4808300222d24169827116c1005e6c7849a80130b9c31784450a6212d400486a7002e1974274817b02462afc2ff83d7006618dc10e86010b5219dc3e3878104de078c013915284df270c46781a105c9078e1c38423158a17ec208845e82f73084173401785ce002435384b7096a1614437801188f63a640154009896e12d4317853108f608640f182ef1842004400b800902f615dc178858506560504056820104a208d41a5417b86f211ec32e826f091e05ec195434b81e60762173c47b05c70aa4110c1190c0105c61718221185609c462b410599922e541738ed4810f034c089406d80da021a06cc15101b2016c082916702e204dc81c8de301fd04160a880d900e601b481c83e301b600842e981048523059414840cf8a0e145c156408b82a6022a064ce89019e03fc0648020857f153450d4291857a0cb213dc401208109664a981c912f90926012840b033d00c60b2806b0492157479d803108310226044903882ab013403d4031806205540af8077014508fe1758068843f0c6c0098080840f057c04540ab82ba0cfc0558b24812b0f7419d4069931e0254034419b81a614e2034c069131d013e02780f280d3231c0cd8068836f11ec154419b834609620cac04d09a203cc13a4127808a0acc220409583420962034c25900d225c4161895d006602544c68643024e00fc32d821e824f263c148825900d225c40cd88f9024e26540abc66f02aa06dc19f823f02ee0afc0ab818d01aa2d02093c25900d225c4019895d012a26343218155131e049c1038a77131211143e480ad05921e24244409584b201a44b8803312ba263c40a84e9033623e41a5899504f600042978095032a050c300865509460bc432785888697015c1ed41278cc6148c55b8679024e088a1a2c0a300410cb6056801a85230a4447c80d304b214e4034897085c305441a5429da2ce0082148c98f0337066c12c4229815a0cb210bc0d501b505ce06380da819f033c07f408b839a1342034c98f03460a44463808b0002263c034898d069a00cc0cd86650c7a23e47a8911b02a2049c11482228117263c4728173131e066c47c8151042e262411181250f461e5404580b08447016c0b28170842f263c0cd88f902a201a44c68521053a14c423d80ad068a18dc10b834b0066251c3328b9b05c2114c740898a842f085c300821882e7263c034898d09a60a7409381a1118e088c0cd88f9068a18dc58e87890f9205ca1a2c47b02320ccc10b422380d226344c78521131e00cc0588223163501a614e898f00d20684463832f9bea095a170c32f07160af203fc52f02a2411c6fa84e908fa12745d8807f00de1a2408c8dd7005a41041a2811a80df0b8410b4069931e0004292834d007e20540d0819b118e23e40a884e9027605c4019806f00d2059405880870b5e03546b8844d13150d3662d898f069a00cc26e8457036618041a98b290ed218dc3d381191f8e262210bc1511d16061c069821686970d041a5434d853a0714182898f0342231c0a881a30697034c0c6434981ca3a1a1a3c1ed05b2126a1a2c19102010cee022843c81e703cc38b406781e6019a194c0f3065101de0798076822f03cc23a40e981e603a203ec0f300f903b607980ec8037045c00d41138226006a08ac11500350af615e801a85670acc00d407180e2006a035c06b003505960b2801a815b02b400d432f88da006a085c10b0035035e06b801a81a7034c00d40cd819a006a067c0cf00350346068801a81ab035400d40c7818e006a051c0a3003502a6054801a80d301a400d406f80de006a065c0cb00350326064801a84df09bc77a412b88f604aa0d2c1b103490cae29883ec82f318b40bc42ef8ac60caa08ec03d0239027e177809e865b11ec4754329873a11da193c39d07010c761ce837c81030f4c040431b87960202181c3cd0101) (ReplayFast.packedGroup 6 0x22426880fb0c563fdc15640899912133c0af84190116063a011c00b000a010405c8d6308fa3ffc05880430aba164c64482890c0229c410480550db643cc0448ff70046106205ccbb9000a01042d9825b047a0abc0e580430492002c05880050082164c14486010412015436d80890a6202e202ec4c30906120401082fd03a6017414482370411002e05880050082010c005803d006e014c0448209051102e619e81f7046e03c40808337083102de050829681370b4414b4089800a010c0158089033d025e74480208113364c11b805080a700f401b819f0466014607a8110808315fc2bc820c802b08e40124005800a02c2006c025041e067a002c01505da0b7c0218719008600541768005037230f2002c01505be0bb400281b917bd0016021801503f6093c16f82ed20d60014020808900320d3c1a1800d03ca305413880b500a6064c2bf85ef1bea047402c4041970a2d440f28b26801b0104002801505da093c16f81fb0086076405a805320d604d423e813b0572095a002c005002a0b7c176804303b1001600a800505f2093423e809b01620acc15e82ed049e0b7c0fd804300a20064835800d057237347fb85ef01b5014604485410a7e40d480280b7054e2ed2006c47d20d60ae420c813b04ad001604d8015057a0bb4002800d20be005a006c09b002a0af400280411e8e417c1f3854d066613240d780b1002a0acc176824f05be07ec021906b068600ac0128a8b0146352c2f4822f09a208b4019800d1565001604d8015057a0bb416f81fb0086014402c8a8b023a031c2a6800503b50166081819e800b06bc00280592286088c04b80d880a302c402881931bfa075415f81d68137005415e82df0086160c04d80b91ac5031e15b82b1044606340d5409b802a0af46a182ed05be07ec021809b016201546208be103ca332205cc007007a067c0158103218d025e01280b901c5022615c90b080a341ac131820b04a6099402881e516a100560198015008616a40638089012e019c820831d1cda160c0b88193053600ac08581d90556036e00b849d083100361fd800c8137194c04d40c7818e010c06d803d033d036e044802481b30a6c10a40c7806e00f40638043069e00ac07f806720b2035c86340c980ce0ca40708e20818f001c0644015818e005402080c98112010c06480a3005503260448052818f01041ff84950639025e021834e802b0104044801500a7010c1a78052802b010404480970086031c2018a8b176e042c18e9041051600940ec854f040208d4118825102b603240e78015065e06aa064c02102120b2a00ac015035638ac01f40c78082022404ec043005502262bf827a810b0a140c240538056009401e80888087357c029809d035a01342c3804320823b7c09d808502a20364111409d810a013476f80530276161c0219041025206b40198001058e0fec0c281a302ca088c74480c902a60d12042c09d009a3b7c0298587008641040f68129000606fc16190b1016200cc1fd808511ee072402a8c6a813b013476f805302a2161c021904103da04a400181bf00aa0272035c08701a6028c2e8811500d60082029c0b5009a3b7c2c38043208207b400181bf021a10642858159035a06ac0ae8189001e061c15a80530041027601980b1159a394200bc055002e115a026c121015a027402181ad0356013426780c7019a044c07f815b080242ec087822d01de0942063c1ad00860484267800f097602b40018587037e036c10b802101a605dc0638401159a046a063c10f01de051c1ff852d0036405c106404d813a06ac09080ad008606fc0d6804d097a031c007c00f02e5031e0df8043013a0484056804d097a06ac0d680c7019a044c07f85e908021a0485d851b021e278c077805504a1031e021809d035606b42eb404d8356000c0d6804d0246031c2eb4123822603fc0aa82bc809b013406680fe81c706ac16580e302b5048604e80b4823706b4272847b063201541668296813b010c08d809d02ca0b6402f85870022000c0df81b5024205440ca8661016200cc10885ab03d616dc33e412182360274058823d02ca0b7c01985ab07f632ec234890482370a4c04e8069035a046c0a98151029e10a409081b3036e000402482eb030a066415e801a8243088402a411b8b0e010c00880c4813b161c0218011013a0c9a071c0cd07d5027688e90c11b9d024e0568112804f11a413e40178162000401985ab149100361a881848013002423d800d002e08341738093004e04b2049c47b0012005c10685970066020c53985311e960b641a384930635009e23d8009002e08340498083001a087400e8585004e0c8c234837904fe32a404e862f191e0b54034409d843a003423d8009002e083400e8033010629cc29882fd013a197200ec531003a0464307811a813b0b6475d402788f6002400b80930326009c05f4017801a11ec1908d89002e029c1004017801211ec00b82c8801b11ec17180830066064c004847b043a02c418f85ab03f201a404e80e3001a0892071c09319760ba4219409d87ba0fc4304823b1b2a29cc04a4083801211ec11480cf015a020c51a802a81070024196400d83060bea004c00d05ce00241028d5f04da14c423d9081051a41942c2821d0c0203fc0419188801311ec01582e701c6048413586a7001214c405783f9013a))) (q (q (ReplayFast.packedGroup 6 0x2bc00681191772192c028804f064a037406480f280330024001800d005602c401184090516012c20380af014e0ca402d8061009e0b8c414884d1b1201446ca8a55003200a434482f50de60cdc1828f3b01e22c9c5b480ed03be031402e406181ba1ae4036405d96a204c461c404b816a0032011c0230096013c5dc80230096013c0048003001a00ac05a8409051602bc20380a700b609041718d8900a2365400c8593223a062c144805d0d4e0cdc268404f801206e4006802b016a102414580af014e001433f805b03de073414e404b8056000400680b50812101c002803300aa16ac01a8cc9007f15dc4268e7d08f2196201ac1b3199a1a5c66840238056008c00084090516003406e8035006642ec3008e50806b00241a08060804700141f48695004600d41018055199206cc65c8c410b4e027c3b04035804600ac057800d00fa013c5dc806900561a542038005088a03f401f82eb058611e40198f6b045616bc2948d71017d008e34a8023005602bc0068205006a013c12382430b6a1a542d68d79199100d634a802f84060102011c02b08120a2c0578407014e003404690311bf21e44025814f01e60b7417b81f504f203a42688177004601542e48250805700bc00284d90dc600ac01a836d00a900d6017802b00a20152015c00504da000401784d9016200ac2bd8585037200d2028c651001100d652481c0805f02c400680dd006a0004017805105ee0164034805500c501ae0a281a304b1018e0358a1d0366416c175814518d50166050807680a300d42d6805101422ee4664405180a216b4017800d016a03740a88efb00c600d40008005088a02ac10981b500b2175431287c30f7a1e9c39880eb04b2079a02cc5ad001a054477d8311021e283c10080e10aae01c47fa867e80a30ca40064035805e001423d8531082e0aec087402f800a003401781b108f600241b8826d06223b44001864b05de18040ba834101b900be0068051005e03fc035820300b21802017c00d005e039406e402f80e60144002800d07d2037401a818b0c020ca41198cb904060a240178c4080e70c4c0d4800d01ba02d401a83411d160b5c28d83f280a3003406e81a9001a00d4028818b00f60ca40398eb7067201d203dceb101ca01d6050806a80e701cc05a4035801a01ec0e18035007e01d203dc1a90002001400681bb1d6e0f8c05a830500d201ec2ea8405014211e40d982eb023d01ee188810f0672283a03bd00519c101c622a80f280d7300c07b8bf28047130401140598652014e75880dc8047131c74c400d801a008c041847b015a00141b882930055014602c81d8808f08fc00040238046003415e8043816216b402a8cc8804700345dc82bc801b003401180c317720032011c0ad00aa11ec012400d80a2010c1248023015a009426c84e503520034023853f0632014c28985cf062a04440c88165047a07c426881ab0b3e05745294053808e02b4012802309b2139423d81a900aa099a028c023015a009426c84e508f606a4729805504ce011e01180e7001a00a6802814a804702b40068023012a011406a81ab006e010c1ac4023801a02b401180b10052010c1648041806601547284029801a02b4011802b033e11ec6a5800103c203f411f80a48047065c727858d038e2b7c01184128023059c0c2400d8126035c05d801100660034014847b00aa00048b082c707f606ac2928901027a0a42008c0ad010d00360148575015a35d45dc8d5d0b22003401b801b035601c4008403780b605941814029815a009604e84128047010c10d40198b1e16ca009c39701a210f2006c005008602c4005800d006e014c38c401181a62a64035400d800a002c10680b10086006401180130b3a00344398058801b010c058800b0046006400981d1004a074c0028041001a07c4008807a804b000c12b400d800a002c02080b100461564021801900260744006859b03a616742ae84d10052067c0128021014605a403b4029805200960a78418801b010c241847d00520032009c55d000a010402189f70e3212e402380130b3e00940aa819080270834009855d00820142009c47b0025014607d8296804b05a425c8005041a0104021859f032a06448208249081611ec089805507aa02da011c0050016083405880410086006401189f70e3200940288419002205ac0b4808908fa011c2818162811313440ca82751422410406b8a6880a3010c00580b100461c64002804100320144240808b033e0224125804b011d0226021800b01621c644fb8005041a010419e809b1ac64104044408b8086002c058871913ee001410680410816083c6c99041048a02260f6827511d1014617e816f03522a641618df8804b010401282b50cd6095417e40258082095c20c816b0e460bf40d48a9903963f02011c005001608340208043003206bc17e8023099619ac8a68aeb10e60142011c043000a002c0118041003206bc17e8481041a0104083829704620154300800d033e19247fb879313da12443d64023898e000c08382b104ad002e05880050082010c00c800b01723ffc6b1904108fa0abc12d8023004a06bc17e8089099206bc23e8d97150a14fc001819305f6095c15586350616060c050408986b618c43158395092a10647158256804b096c1578043003232241448d750516009417e813903ee) (ReplayFast.packedGroup 6 0x6c007405f8bc6003202ec44f001d0166092800e80ab2ca400640539c2a003a026cb9d001d007e00f800e8097111c00740479db6003a022ca23001d010e569800e80831f54007403f9f96003a01ecb3b001900e61b3800e806b0f64007402d8a46003a015c45d001d00a60ce800c804f0684006402585d20032011c30f0019005e186800c80130d4c0064001801a00240004013801e116c8854001803a005c19d85190002044c50780128003059c4828017024e17d402280010355005e0b380d50ffe007400b401382ce008c48280a90146174441680128047003405480a3035606842e887f30027008400985e8803b02c45dc800f08b600ec65d401581a241fa008c009001b004400780bf004600340be833f164a05740c680150bea02ec7b782e508720072011c00f017e1174291822b0066137469287a30f2a012200ec0d50bea10c405a801d0003016c007845d0a4600cc0158d2500021e9402387bf0b42188a00ec00f0a4637bc3d287bf0fc200ca00ac00f017e117429187810f3e0052006c00f0d9a01a405f852308ba00340428090801b003c03480bf08ba148c36680c1001a0b140a88069017e00741728023008a016c29e8003034e441c012845f0692142c28a851b14ce134417f8277053d00960078069017e1174291812e8047003c03480bf003a0b942918def0f3e36e47848e5708be08ac011800f00d202fc2918def0f3e36e48368032804717cc0c2401d801e148c1ec89e4803300ec032400d801a05840d5400d801e02fc22e84df1f961e7c6dc801908be00740068d1d05c900667848068801b17cc006400f804a014c0158001001e00a400c832f0072009c06a80370032010c0118543006a15c2013c0390032010c00780290046283c28c802d0a86009c01ac7a30f2a00cc017c4d3009100b601c80190086003c0148069060e008c017802b000237d40c982e9006601fc26e86371651006601c800f0052008c017802b0002066c034803d061200c40258f090fd61e9c00c8a0f0a32146c013802d0285009e0118543006a15c46f7844500990066017800702a202ec06680d5004e006450a81090a8500c60cd8156801f06840114007800e0544007402b8d2a000e02085a100560004001803300aa00c401280bf0bba14ac22e8d251ae2347c4ff87a5045618fc33187bf032605f461882c30bea2c940d5402b80560102018c001047e115a001c0410aee18dc5dc8e7d0b6602c402c847d1dee164c0018293007e00c402a8288808301040584059800202c401980530b5619dc2ee84611c99014e0048024809b0cec01b40098346008c23080330012275c0268953062e370c058404d801202d406e860113ae00cc011846100d22cec12f87e50fce064c6d8879511b600046fa8211198201342f98fe6809345a4058400980120124029804c809301a4004802308c203741a0805912fa017c024830704b90166004803300461184337833d0502182c02680b500ba000402a82cf00d10026011846112a6037405a80690612002419f805904ba0ba406f400992a6037405a80690612054429f8033004602cc0008061009a002402d80450162387c03585ab020a318c5b48aac80c300cc4be895301ba02d4034830902a2008c23080b5016201ac51f8cc119522e0c632805b0dbe077202fc0dd0066008c2308eb10682013405a805d12fa0c1c654405d8f260b0c02b85f50162064c70c89ca80b302ac02640519bea064a004c00900cd013e0049058809b002408b404b801226fa023c009043d010e0048976807f002403c403d8012253201cc009054500de004844a806b0024210402f80122082015c009079d00a600488cc804f00244da4025801210aa011c009137100763438068801b0034115401b89ba017c0b2812508b202c43d185af1cba379c4ff4017802e06aa009c519002500661118b0d0065005e00480d1019601140b2805b006e006c040803d012e278200ac54509ba00ca006ce5700d1002e4608ae111b10026005800d0012005c05f846900aa3302005c00900aa06cc023800988f60b8c23d80170016083400c8531036200241988015081e18040a4401588f6005c005820d0362002400e83550b2a166400c8331004a029c2b9804d002a0a0c13982a1007202c200ec01908f614c4004801707be008c09f400b83620024005858d003a36241aa401d88f614c40d88017055a0bcc095400b8032005c23d80090ae614c4006800b081e033c1ee911d1772009c004826308f6005c1f48a3918761d8465a4019803a002423d8573003244742ab81fc803b005c23d8025014e14c40048301055a01340c040198032005c23d8025014e14c40d8801d060215ec095401d9b2a006623d85310362002400b820d003200741aa83df01f2008e026840e803311ec00b820d001a008c00c8a730065008e00b847b0a62002400683dd0c0a103c09086010ac900662cb8595002e11ec012800d014e00242b981b1004e03745c180b500b60e9200bc02b0096102420380050032000400b8055007e00d200bc02b001a02c401180190052016429f804b0652016c20480af000a00bc0f784cd099612fc50c8719223a005a017c00d00520ca40588019005d00a600c82f71772010a00cc01905ee2ee401480b100320bdc2d68601199100a600c82f7001200ac204828b0162)) (q (ReplayFast.packedGroup 4 0x3456288d3119e230402688c50066008c00f8035005a14d4692879f0f561d243c0876b008e002425784ab054a0b6c034400d800a234c016804d006606f469287a30f2a003402488c4801b00140b388bb0022066a003c033000a234c02c87a50f7e1e8c3ca84db02ce22ec04c8e55118a001c46c8b250bea014a003c00511a601643cf8db9007a01a2002c16700d20044003800d002600144e18033008a012c4eb82e112a500160098001000a000c0198099177232dc1138039004a01444e5401382a2004400980d51df6283c2e88519005a0044019801b01fe02a4016801101622ee476e81e90bea00540104013809e0072006c003000e241402c87a3001a240c29784e9002600ca006c0590f46397401680b100760174256828f0065001e008800f006e003400389050066000c6fa89030ae21e8c3ca82c3005e23da003c0030022003c01b816500b605441619167044600cc14a80b1026e01bc2d582e11c3e00ac003882d102200b46b84007800e0082015c165039a03347d3400d8006064c01281b30c02003402b8256801f0acc000400d836600cc300800d005600b469287a30f2a003c481864321f602c2007c02b005a34943d5876b002200c417081c5001100361088011120a272c01882e10c86071402a897c80170034005800e8037) (q (ReplayFast.packedGroup 2 0x10640588003000a001c000803304c21a240d585ab00163b12000c445000200da005c5f50c461eec3e187bd0f021e9c3bc8795007e19f425680190082003c4e14009800a06aa003c00502ce004445d88d3009a00b4003800f119e0034460800b001200cc692879f0f02010c05d8c5e801300140088007001e) (ReplayFast.packedGroup 1 0xa000c000803300be02f4034800718f602c2000c007004e01a40048003002200044eb80b1002e066c4a98dc30065000e0038029000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29239 : (runProg 6 (evenMask 217) (s29239,get4 s29239 0) p29239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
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
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h24 h56 h64 h78 h84 h88 h92 h93 h112 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have good : Claims4 f s29239 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4123 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1094 u93 93),(R Z5232 u124 124),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1981,(R (R Z7112 u24 24) u88 88),Z1981,Z1981⟩,Z2827⟩,⟨⟨(R u1 Z195 1),(R (R Z4751 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 Z1336 92),(R (R Z5426 u22 22) u112 112),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7570 u24 24) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3105⟩,⟨⟨(R u16 Z364 16),(R (R Z5066 u14 14) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5759,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2312 45),Z7803,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3318⟩,⟨⟨Z750,(R (R Z5136 u14 14) u78 78),Z750,Z750⟩,⟨Z1781,(R (R Z6468 u24 24) u88 88),Z1781,Z1781⟩,(R u113 Z2555 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4158 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,(R Z5258 u93 93),Z1148,Z1148⟩,⟨Z2015,Z7260,Z2015,Z2015⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z4783,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R Z1381 u28 28),(R Z5541 u93 93),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2206,(R (R Z7656 u24 24) u88 88),Z2206,Z2206⟩,(R Z3181 u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5083 u14 14) u78 78) u84 84) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1586,(R Z5860 u124 124),Z1586,Z1586⟩,⟨(R u45 Z2330 45),(R Z7852 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3464⟩,⟨⟨(R u16 Z796 16),(R (R (R Z5154 u14 14) u78 78) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1853,Z6510,Z1853,Z1853⟩,Z2628,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4284 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1194,(R Z5300 u124 124),Z1194,Z1194⟩,⟨Z2047,(R (R (R Z7433 u24 24) u64 64) u88 88),Z2047,Z2047⟩,Z2960⟩,⟨⟨Z320,(R (R Z4907 u14 14) u78 78),Z320,Z320⟩,⟨(R u92 Z1440 92),(R Z5638 u112 112),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2233 107),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3205⟩,⟨⟨(R Z508 u78 78),(R (R (R Z5101 u14 14) u22 22) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1618,(R (R Z6188 u24 24) u88 88),Z1618,Z1618⟩,(R u109 (R u107 Z2421 107) 109),Z3564⟩,⟨⟨(R Z932 u84 84),(R (R Z5172 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1879,(R Z6686 u64 64),Z1879,Z1879⟩,(R u113 Z2708 113),Z3830⟩⟩,⟨⟨⟨Z158,(R Z4604 u112 112),Z158,Z158⟩,⟨(R Z1306 u93 93),(R (R Z5363 u84 84) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u56 Z2065 56),(R (R Z7503 u24 24) u88 88),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z2999⟩,⟨⟨Z344,Z5015,Z344,Z344⟩,⟨Z1489,Z5697,Z1489,Z1489⟩,⟨(R u43 Z2250 43),Z7719,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3246⟩,⟨⟨Z565,(R (R Z5118 u14 14) u78 78),Z565,Z565⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6330,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2516 113),Z3613⟩,⟨⟨Z993,(R Z5195 u84 84),Z993,Z993⟩,⟨(R u109 Z1925 109),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2768,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4130 u14 14) u22 22) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,Z5241,Z1129,Z1129⟩,⟨Z1985,Z7191,Z1985,Z1985⟩,Z2832⟩,⟨⟨(R u65 Z226 65),(R (R Z4755 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1343,(R Z5442 u22 22),Z1343,Z1343⟩,⟨Z2176,Z7607,Z2176,Z2176⟩,(R u109 Z3134 109)⟩,⟨⟨Z386,(R (R Z5071 u14 14) u78 78),Z386,Z386⟩,⟨Z1574,(R Z5776 u124 124),Z1574,Z1574⟩,⟨(R u109 Z2316 109),(R Z7817 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3372⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5140 u14 14) u78 78) u93 93),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u43 Z1792 43),(R (R Z6478 u24 24) u88 88),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2574,Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4168 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1164,(R (R Z5265 u93 93) u124 124),Z1164,Z1164⟩,⟨Z2021,(R Z7282 u64 64),Z2021,Z2021⟩,(R u49 Z2902 49)⟩,⟨⟨Z285,(R Z4863 u112 112),Z285,Z285⟩,⟨(R u92 Z1387 92),(R Z5584 u124 124),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2214 43),(R (R Z7661 u24 24) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3188⟩,⟨⟨Z474,(R (R (R Z5088 u14 14) u22 22) u78 78),Z474,Z474⟩,⟨Z1590,(R (R Z5984 u24 24) u88 88),Z1590,Z1590⟩,(R u45 Z2335 45),Z3493⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5158 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1863,(R Z6532 u64 64),Z1863,Z1863⟩,(R u56 Z2645 56),Z3763⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4328 u22 22) u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1198 u88 88),(R Z5306 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2051,Z7456,Z2051,Z2051⟩,Z2978⟩,⟨⟨Z329,(R (R Z4911 u14 14) u78 78),Z329,Z329⟩,⟨(R u92 (R Z1460 u84 84) 92),(R Z5646 u112 112),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u107 Z2237 107),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3209⟩,⟨⟨(R u43 Z519 43),(R (R Z5105 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1622 u93 93),Z6214,(R Z1622 u93 93),(R Z1622 u93 93)⟩,(R u49 Z2499 49),Z3572⟩,⟨⟨Z941,(R (R Z5177 u14 14) u78 78),Z941,Z941⟩,⟨Z1883,(R Z6712 u64 64),Z1883,Z1883⟩,(R u113 Z2718 113),Z3859⟩⟩,⟨⟨⟨Z172,Z4626,Z172,Z172⟩,⟨Z1314,(R Z5376 u84 84),Z1314,Z1314⟩,⟨(R u56 Z2069 56),(R (R Z7510 u24 24) u88 88),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u107 Z3037 107)⟩,⟨⟨Z348,(R Z5042 u112 112),Z348,Z348⟩,⟨Z1520,Z5707,Z1520,Z1520⟩,⟨(R u107 Z2272 107),(R Z7732 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3255⟩,⟨⟨(R u92 Z599 92),(R (R (R Z5122 u14 14) u78 78) u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1754,(R (R Z6354 u24 24) u88 88),Z1754,Z1754⟩,(R u113 Z2521 113),Z3618⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z5199 u84 84),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1943,(R Z6862 u64 64),Z1943,Z1943⟩,Z2778,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4142 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1139,(R Z5247 u93 93),Z1139,Z1139⟩,⟨Z1991,(R Z7201 u64 64),Z1991,Z1991⟩,(R Z2836 u120 120)⟩,⟨⟨(R u65 Z233 65),(R (R Z4759 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 Z1347 92),(R (R Z5507 u22 22) u124 124),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2196,(R (R Z7638 u24 24) u88 88),Z2196,Z2196⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z402 u88 88),(R (R (R Z5075 u14 14) u78 78) u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1578,Z5796,Z1578,Z1578⟩,⟨(R u109 Z2322 109),(R Z7826 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3382⟩,⟨⟨(R u16 Z782 16),(R (R (R (R Z5145 u14 14) u78 78) u93 93) u124 124),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u107 Z1818 107),(R (R Z6486 u24 24) u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2604 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4172 u14 14) u78 78) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1185,(R Z5282 u124 124),Z1185,Z1185⟩,⟨Z2032,(R Z7292 u64 64),Z2032,Z2032⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z294 u78 78),Z4868,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 Z1391 92),Z5597,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2224 43),(R (R Z7665 u24 24) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3195⟩,⟨⟨Z488,(R (R (R Z5092 u14 14) u22 22) u78 78),Z488,Z488⟩,⟨Z1604,(R (R Z6056 u24 24) u88 88),Z1604,Z1604⟩,(R u109 Z2363 109),Z3510⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5163 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1869,Z6596,Z1869,Z1869⟩,(R (R Z2675 u120 120) u124 124),Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4392,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1267,(R Z5327 u84 84),Z1267,Z1267⟩,⟨Z2056,Z7468,Z2056,Z2056⟩,Z2990⟩,⟨⟨Z333,(R (R Z4915 u14 14) u78 78),Z333,Z333⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),(R Z5661 u93 93),(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨(R u107 Z2241 107),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u107 Z545 107),(R (R Z5109 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u16 Z1628 16),(R (R Z6302 u24 24) u88 88),(R u16 Z1628 16),(R u16 Z1628 16)⟩,(R u113 Z2508 113),Z3579⟩,⟨⟨Z980,(R (R Z5182 u14 14) u78 78),Z980,Z980⟩,⟨Z1887,Z6782,Z1887,Z1887⟩,(R u113 Z2726 113),Z3863⟩⟩,⟨⟨⟨Z180,Z4648,Z180,Z180⟩,⟨Z1324,(R Z5391 u84 84),Z1324,Z1324⟩,⟨Z2088,(R Z7521 u64 64),Z2088,Z2088⟩,(R u107 Z3045 107)⟩,⟨⟨Z352,(R (R (R Z5058 u14 14) u22 22) u78 78),Z352,Z352⟩,⟨(R (R Z1540 u14 14) u22 22),(R (R Z5738 u93 93) u112 112),(R (R Z1540 u14 14) u22 22),(R (R Z1540 u14 14) u22 22)⟩,⟨(R u45 Z2299 45),(R Z7775 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3262⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5127 u14 14) u78 78) u93 93),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1770,(R (R Z6404 u24 24) u88 88),Z1770,Z1770⟩,(R u49 Z2531 49),Z3639⟩,⟨⟨(R Z1064 u22 22),(R (R Z5203 u84 84) u112 112),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1965,(R (R Z6976 u24 24) u88 88),Z1965,Z1965⟩,(R Z2782 u120 120),(R (R Z3980 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4150 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1143 u88 88),(R Z5253 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1995,(R (R (R Z7237 u24 24) u64 64) u88 88),Z1995,Z1995⟩,(R u56 Z2843 56)⟩,⟨⟨Z247,(R (R (R Z4763 u14 14) u78 78) u112 112),Z247,Z247⟩,⟨Z1353,(R Z5529 u124 124),Z1353,Z1353⟩,⟨Z2202,(R (R Z7652 u24 24) u88 88),Z2202,Z2202⟩,Z3177⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1582,(R Z5840 u124 124),Z1582,Z1582⟩,⟨(R u109 Z2326 109),(R Z7842 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3417⟩,⟨⟨(R u16 Z786 16),(R (R Z5149 u14 14) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u107 Z1830 107),Z6498,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2614 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4184 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1189,Z5290,Z1189,Z1189⟩,⟨Z2041,(R (R Z7426 u24 24) u88 88),Z2041,Z2041⟩,Z2949⟩,⟨⟨(R Z299 u78 78),(R Z4884 u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u92 Z1395 92),(R Z5614 u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2228 107),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3201⟩,⟨⟨Z500,(R (R (R Z5096 u14 14) u22 22) u78 78),Z500,Z500⟩,⟨Z1608,(R Z6098 u64 64),Z1608,Z1608⟩,(R u45 (R u43 Z2394 43) 45),Z3519⟩,⟨⟨(R Z908 u22 22),(R (R (R Z5167 u14 14) u78 78) u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1875,Z6624,Z1875,Z1875⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4556,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1301 u93 93),(R Z5342 u84 84),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2060,(R Z7482 u64 64),Z2060,Z2060⟩,(R Z2994 u124 124)⟩,⟨⟨Z340,(R (R Z4920 u14 14) u78 78),Z340,Z340⟩,⟨Z1471,(R Z5682 u112 112),Z1471,Z1471⟩,⟨(R u43 Z2246 43),Z7703,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3239⟩,⟨⟨(R u107 Z554 107),(R (R Z5114 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1664 92),Z6314,(R u92 Z1664 92),(R u92 Z1664 92)⟩,(R u113 Z2512 113),Z3598⟩,⟨⟨(R Z985 u84 84),(R (R (R Z5190 u14 14) u78 78) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u45 Z1892 45),(R (R Z6820 u24 24) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u56 Z2745 56),Z3874⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4700 u112 112) u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1328 u28 28),(R (R (R Z5409 u84 84) u112 112) u124 124),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R Z2101 u112 112) u120 120),(R Z7545 u64 64),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z357,(R (R (R Z5062 u14 14) u78 78) u93 93),Z357,Z357⟩,⟨Z1558,Z5753,Z1558,Z1558⟩,⟨(R u45 Z2307 45),(R Z7790 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R u109 Z659 109),(R (R Z5131 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1775,(R (R Z6460 u24 24) u88 88),Z1775,Z1775⟩,(R u113 Z2551 113),Z3658⟩,⟨⟨Z1072,Z5223,Z1072,Z1072⟩,⟨Z1973,(R Z7035 u64 64),Z1973,Z1973⟩,(R u56 Z2796 56),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4124 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1126,Z5234,Z1126,Z1126⟩,⟨Z1982,(R (R (R Z7117 u24 24) u64 64) u88 88),Z1982,Z1982⟩,Z2828⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1337 92),(R (R Z5428 u22 22) u124 124),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z366,(R (R Z5067 u14 14) u78 78),Z366,Z366⟩,⟨(R (R Z1570 u78 78) u93 93),Z5760,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 Z2313 109),(R Z7807 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3328⟩,⟨⟨Z761,(R (R Z5137 u14 14) u78 78),Z761,Z761⟩,⟨Z1782,(R (R Z6470 u24 24) u88 88),Z1782,Z1782⟩,(R u113 Z2556 113),Z3683⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4160 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1159,(R Z5260 u93 93),Z1159,Z1159⟩,⟨Z2017,Z7263,Z2017,Z2017⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨Z276,(R Z4798 u84 84),Z276,Z276⟩,⟨(R Z1382 u28 28),(R Z5546 u112 112),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2210 43),(R (R Z7657 u24 24) u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z5085 u14 14) u78 78) u84 84) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1587,(R (R Z5866 u112 112) u124 124),Z1587,Z1587⟩,(R u45 Z2331 45),Z3465⟩,⟨⟨(R u16 Z797 16),(R (R Z5155 u14 14) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1858,Z6518,Z1858,Z1858⟩,(R u56 Z2633 56),Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4314 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1195 u88 88),Z5301,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2048,Z7435,Z2048,Z2048⟩,Z2962⟩,⟨⟨Z321,(R (R Z4908 u14 14) u78 78),Z321,Z321⟩,⟨(R u92 Z1442 92),Z5641,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2234 107),(R (R Z7678 u24 24) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3206⟩,⟨⟨(R Z510 u78 78),(R (R Z5102 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1619 u93 93),Z6190,(R Z1619 u93 93),(R Z1619 u93 93)⟩,(R u16 Z2450 16),Z3566⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5173 u14 14) u78 78) u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1880,Z6694,Z1880,Z1880⟩,(R u113 Z2712 113),Z3831⟩⟩,⟨⟨⟨Z160,(R Z4612 u124 124),Z160,Z160⟩,⟨Z1307,(R (R (R Z5368 u84 84) u93 93) u112 112),Z1307,Z1307⟩,⟨(R u56 Z2066 56),(R (R Z7504 u24 24) u88 88),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u43 Z3005 43)⟩,⟨⟨Z345,(R Z5018 u124 124),Z345,Z345⟩,⟨Z1490,(R (R Z5699 u112 112) u124 124),Z1490,Z1490⟩,⟨(R u43 Z2251 43),(R Z7722 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3248⟩,⟨⟨(R u16 Z576 16),(R (R Z5119 u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6344,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2517 113),Z3614⟩,⟨⟨Z999,(R Z5196 u84 84),Z999,Z999⟩,⟨(R u109 Z1931 109),Z6830,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2769,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4132 u14 14) u22 22) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1130,(R Z5242 u112 112),Z1130,Z1130⟩,⟨Z1988,Z7193,Z1988,Z1988⟩,Z2833⟩,⟨⟨(R u65 Z227 65),(R (R Z4756 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 Z1344 92),(R (R Z5457 u22 22) u93 93),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2177,(R (R Z7634 u24 24) u88 88),Z2177,Z2177⟩,(R u109 Z3137 109)⟩,⟨⟨Z392,(R (R Z5072 u14 14) u78 78),Z392,Z392⟩,⟨Z1575,Z5777,Z1575,Z1575⟩,⟨(R u109 Z2317 109),Z7818,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3375⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5141 u14 14) u78 78) u93 93),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u43 Z1801 43),(R (R Z6480 u24 24) u88 88),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u49 Z2588 49),Z3710⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4169 u14 14) u78 78) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1166,(R Z5266 u93 93),Z1166,Z1166⟩,⟨Z2026,Z7285,Z2026,Z2026⟩,(R u113 Z2921 113)⟩,⟨⟨Z286,(R Z4865 u124 124),Z286,Z286⟩,⟨(R u92 Z1388 92),Z5592,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2216 43),(R (R Z7662 u24 24) u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3189⟩,⟨⟨Z475,(R (R (R Z5089 u14 14) u22 22) u78 78),Z475,Z475⟩,⟨Z1591,(R Z6026 u64 64),Z1591,Z1591⟩,(R u45 Z2337 45),Z3495⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5159 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1864,Z6569,Z1864,Z1864⟩,(R u56 Z2646 56),Z3764⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4358 u22 22) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1199 u88 88),(R Z5310 u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u56 Z2052 56),Z7459,(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z2979⟩,⟨⟨Z330,(R (R Z4912 u14 14) u78 78),Z330,Z330⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R Z5653 u93 93),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨(R u107 Z2238 107),(R (R Z7682 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3210⟩,⟨⟨(R u43 Z522 43),(R (R Z5106 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1623,Z6218,Z1623,Z1623⟩,(R u49 Z2505 49),Z3574⟩,⟨⟨Z945,(R (R (R Z5178 u14 14) u78 78) u112 112),Z945,Z945⟩,⟨Z1884,(R (R Z6719 u24 24) u88 88),Z1884,Z1884⟩,(R u113 Z2719 113),Z3860⟩⟩,⟨⟨⟨Z174,Z4628,Z174,Z174⟩,⟨Z1315,(R (R Z5377 u84 84) u112 112),Z1315,Z1315⟩,⟨Z2076,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2076,Z2076⟩,(R u107 Z3041 107)⟩,⟨⟨Z349,(R Z5044 u124 124),Z349,Z349⟩,⟨Z1523,(R Z5716 u93 93),Z1523,Z1523⟩,⟨(R u107 Z2277 107),Z7770,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3258⟩,⟨⟨(R u92 Z605 92),(R (R (R Z5124 u14 14) u78 78) u124 124),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1755,(R (R Z6356 u24 24) u88 88),Z1755,Z1755⟩,(R u49 Z2526 49),Z3619⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z5200 u84 84),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1949,(R (R Z6889 u24 24) u88 88),Z1949,Z1949⟩,Z2779,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4144 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,Z5248,Z1140,Z1140⟩,⟨Z1992,(R (R Z7227 u24 24) u88 88),Z1992,Z1992⟩,(R Z2837 u120 120)⟩,⟨⟨(R u65 Z237 65),(R (R Z4760 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1348 92),(R Z5516 u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2197,(R (R Z7640 u24 24) u88 88),Z2197,Z2197⟩,(R Z3153 u93 93)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R Z5076 u14 14) u78 78) u84 84),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1579,(R Z5802 u112 112),Z1579,Z1579⟩,⟨(R u109 Z2323 109),(R Z7836 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3384⟩,⟨⟨(R u16 Z783 16),(R (R (R Z5146 u14 14) u78 78) u93 93),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u107 Z1819 107),(R (R Z6488 u24 24) u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2605 113),Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4178 u14 14) u78 78) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1186,Z5285,Z1186,Z1186⟩,⟨Z2034,(R (R Z7399 u24 24) u88 88),Z2034,Z2034⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z295 u78 78),(R Z4871 u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 Z1392 92),(R (R Z5603 u93 93) u112 112),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2225 43),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3197⟩,⟨⟨Z489,(R (R (R Z5093 u14 14) u22 22) u78 78),Z489,Z489⟩,⟨Z1605,Z6058,Z1605,Z1605⟩,(R (R Z2381 u78 78) u112 112),Z3512⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5164 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1870,(R Z6600 u64 64),Z1870,Z1870⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4400,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1279,(R Z5328 u84 84),Z1279,Z1279⟩,⟨(R u56 Z2057 56),Z7475,(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z2991⟩,⟨⟨Z334,(R (R (R Z4916 u14 14) u78 78) u112 112),Z334,Z334⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),(R Z5662 u93 93),(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨(R u43 Z2243 43),Z7697,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5110 u14 14) u78 78) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R Z6304 u24 24) u88 88),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,(R u113 Z2509 113),Z3589⟩,⟨⟨Z981,(R (R (R (R Z5184 u14 14) u78 78) u112 112) u124 124),Z981,Z981⟩,⟨Z1888,Z6784,Z1888,Z1888⟩,Z2731,Z3864⟩⟩,⟨⟨⟨Z182,(R Z4656 u112 112),Z182,Z182⟩,⟨Z1325,(R (R Z5392 u84 84) u112 112),Z1325,Z1325⟩,⟨(R (R Z2096 u112 112) u120 120),Z7531,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,(R Z3047 u124 124)⟩,⟨⟨Z353,(R (R Z5059 u14 14) u78 78),Z353,Z353⟩,⟨(R Z1541 u22 22),(R (R (R Z5744 u93 93) u112 112) u124 124),(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨(R u45 Z2300 45),Z7782,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3263⟩,⟨⟨Z618,(R (R Z5128 u14 14) u78 78),Z618,Z618⟩,⟨Z1771,(R (R Z6450 u24 24) u88 88),Z1771,Z1771⟩,(R u49 Z2532 49),Z3641⟩,⟨⟨(R Z1065 u22 22),(R (R Z5205 u84 84) u124 124),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1967,(R (R (R Z6981 u24 24) u64 64) u88 88),Z1967,Z1967⟩,(R Z2783 u120 120),(R (R Z4050 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4152 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1144 u88 88),(R Z5255 u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1996,Z7239,Z1996,Z1996⟩,(R u56 Z2846 56)⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R (R Z4765 u14 14) u78 78) u124 124),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1358,Z5531,Z1358,Z1358⟩,⟨Z2203,(R (R Z7653 u24 24) u88 88),Z2203,Z2203⟩,Z3178⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5080 u14 14) u78 78) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1583,(R (R Z5844 u112 112) u124 124),Z1583,Z1583⟩,⟨(R u109 Z2327 109),(R Z7845 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3437⟩,⟨⟨(R u16 Z787 16),(R (R Z5150 u14 14) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1833,Z6500,Z1833,Z1833⟩,(R u113 Z2616 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4186 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1190,(R Z5295 u124 124),Z1190,Z1190⟩,⟨Z2043,(R (R Z7428 u24 24) u88 88),Z2043,Z2043⟩,Z2950⟩,⟨⟨Z300,(R (R Z4904 u14 14) u78 78),Z300,Z300⟩,⟨Z1397,Z5615,Z1397,Z1397⟩,⟨(R u107 Z2229 107),(R (R Z7673 u24 24) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3202⟩,⟨⟨Z501,(R (R (R (R Z5097 u14 14) u22 22) u78 78) u112 112),Z501,Z501⟩,⟨Z1615,(R (R Z6124 u24 24) u88 88),Z1615,Z1615⟩,(R u45 (R u43 Z2395 43) 45),Z3553⟩,⟨⟨Z926,(R (R (R Z5169 u14 14) u78 78) u124 124),Z926,Z926⟩,⟨Z1876,Z6646,Z1876,Z1876⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4592,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1302 u93 93),(R (R Z5347 u84 84) u112 112),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u56 Z2061 56),(R Z7488 u64 64),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R Z2995 u124 124)⟩,⟨⟨Z341,(R Z4991 u93 93),Z341,Z341⟩,⟨Z1472,(R Z5688 u112 112),Z1472,Z1472⟩,⟨(R u43 Z2247 43),(R Z7704 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3241⟩,⟨⟨(R u107 Z556 107),(R (R Z5115 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1675 u80 80) u88 88),Z6316,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,(R u113 Z2513 113),Z3601⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5191 u14 14) u78 78) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u45 Z1904 45),(R (R Z6821 u24 24) u88 88),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u56 Z2746 56),Z3875⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4704 u112 112),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1330 u28 28),(R (R Z5410 u84 84) u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7556 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u16 Z358 16),(R (R Z5063 u14 14) u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1560,Z5755,Z1560,Z1560⟩,⟨(R u45 Z2309 45),(R Z7795 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3313 u112 112) u124 124)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5132 u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1778,(R (R Z6462 u24 24) u88 88),Z1778,Z1778⟩,(R u113 Z2552 113),Z3671⟩,⟨⟨(R Z1089 u93 93),(R Z5224 u93 93),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1976,(R Z7036 u64 64),Z1976,Z1976⟩,(R u56 Z2797 56),(R Z4102 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1127,Z5239,Z1127,Z1127⟩,⟨Z1983,(R Z7144 u64 64),Z1983,Z1983⟩,Z2830⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4753 u14 14) u22 22) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1340,(R Z5434 u22 22),Z1340,Z1340⟩,⟨Z2155,Z7600,Z2155,Z2155⟩,(R u45 Z3115 45)⟩,⟨⟨Z380,(R (R (R Z5068 u14 14) u78 78) u112 112),Z380,Z380⟩,⟨Z1572,(R Z5769 u112 112),Z1572,Z1572⟩,⟨(R u109 Z2314 109),(R Z7811 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3337⟩,⟨⟨Z764,(R (R (R Z5138 u14 14) u78 78) u93 93),Z764,Z764⟩,⟨Z1784,(R (R Z6474 u24 24) u88 88),Z1784,Z1784⟩,(R u113 Z2557 113),Z3684⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4164 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1161,(R Z5261 u93 93),Z1161,Z1161⟩,⟨Z2018,(R Z7264 u64 64),Z2018,Z2018⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨Z277,Z4859,Z277,Z277⟩,⟨(R Z1383 u28 28),Z5550,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2212 43),(R (R Z7658 u24 24) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3184 u64 64)⟩,⟨⟨Z455,(R (R (R Z5086 u14 14) u78 78) u84 84),Z455,Z455⟩,⟨Z1588,(R (R Z5867 u112 112) u124 124),Z1588,Z1588⟩,(R u45 Z2332 45),Z3467⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5156 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1861,Z6528,Z1861,Z1861⟩,(R u56 Z2639 56),Z3761⟩⟩,⟨⟨⟨Z87,(R Z4320 u22 22),Z87,Z87⟩,⟨(R Z1196 u88 88),(R (R Z5304 u112 112) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2049,Z7442,Z2049,Z2049⟩,Z2963⟩,⟨⟨Z324,(R (R Z4909 u14 14) u78 78),Z324,Z324⟩,⟨(R u92 Z1445 92),(R (R Z5644 u112 112) u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2235 107),(R (R Z7679 u24 24) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3207⟩,⟨⟨(R Z511 u78 78),(R (R Z5103 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1620 u93 93),Z6198,(R Z1620 u93 93),(R Z1620 u93 93)⟩,(R Z2456 u64 64),Z3569⟩,⟨⟨Z934,(R (R (R Z5175 u14 14) u78 78) u124 124),Z934,Z934⟩,⟨Z1881,(R Z6706 u64 64),Z1881,Z1881⟩,(R u113 Z2713 113),Z3854⟩⟩,⟨⟨⟨Z161,Z4620,Z161,Z161⟩,⟨Z1312,(R (R Z5372 u84 84) u93 93),Z1312,Z1312⟩,⟨Z2067,(R (R Z7506 u24 24) u88 88),Z2067,Z2067⟩,(R u43 Z3009 43)⟩,⟨⟨Z346,Z5019,Z346,Z346⟩,⟨Z1492,(R Z5700 u112 112),Z1492,Z1492⟩,⟨(R u43 Z2252 43),(R Z7726 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3250⟩,⟨⟨(R Z589 u28 28),(R (R Z5120 u14 14) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1731,(R Z6346 u64 64),Z1731,Z1731⟩,(R u113 Z2518 113),Z3615⟩,⟨⟨Z1005,(R (R Z5197 u84 84) u93 93),Z1005,Z1005⟩,⟨(R u109 Z1936 109),Z6837,(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2770,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4138 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1131,(R Z5244 u124 124),Z1131,Z1131⟩,⟨Z1989,Z7197,Z1989,Z1989⟩,(R Z2834 u120 120)⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4757 u14 14) u78 78) u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u92 Z1345 92),(R (R (R Z5461 u22 22) u93 93) u124 124),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2178,(R (R Z7635 u24 24) u88 88),Z2178,Z2178⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R (R Z5073 u14 14) u22 22) u78 78) u84 84),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1576,(R Z5786 u124 124),Z1576,Z1576⟩,⟨(R u109 Z2320 109),Z7819,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3378⟩,⟨⟨(R Z775 u80 80),(R (R (R Z5142 u14 14) u78 78) u93 93),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u43 Z1802 43),(R (R Z6482 u24 24) u88 88),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2602 113),Z3712⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4170 u14 14) u78 78) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1167,(R Z5267 u93 93),Z1167,Z1167⟩,⟨Z2028,(R Z7286 u64 64),Z2028,Z2028⟩,(R u113 Z2924 113)⟩,⟨⟨Z289,Z4866,Z289,Z289⟩,⟨(R u92 Z1389 92),(R Z5593 u112 112),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2222 43),(R (R Z7663 u24 24) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3191⟩,⟨⟨(R Z480 u14 14),(R (R (R Z5090 u14 14) u22 22) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1592,Z6034,Z1592,Z1592⟩,(R u109 Z2360 109),Z3496⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5160 u14 14) u78 78) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1866,Z6574,Z1866,Z1866⟩,(R u56 Z2647 56),Z3767⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4360 u22 22) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,Z5312,Z1254,Z1254⟩,⟨Z2054,(R Z7460 u64 64),Z2054,Z2054⟩,Z2982⟩,⟨⟨Z331,(R (R Z4913 u14 14) u78 78),Z331,Z331⟩,⟨(R (R u92 Z1462 92) u124 124),(R (R Z5658 u93 93) u112 112),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u107 Z2239 107),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3211⟩,⟨⟨(R u43 Z531 43),(R (R Z5107 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1624 u93 93),(R Z6230 u64 64),(R Z1624 u93 93),(R Z1624 u93 93)⟩,(R u113 Z2506 113),Z3575⟩,⟨⟨Z959,(R (R (R Z5180 u14 14) u78 78) u124 124),Z959,Z959⟩,⟨Z1885,(R (R Z6736 u24 24) u88 88),Z1885,Z1885⟩,(R u113 Z2720 113),Z3861⟩⟩,⟨⟨⟨Z176,(R Z4632 u112 112),Z176,Z176⟩,⟨Z1316,(R Z5381 u84 84),Z1316,Z1316⟩,⟨Z2079,Z7514,Z2079,Z2079⟩,(R u107 Z3042 107)⟩,⟨⟨Z350,(R (R Z5048 u112 112) u124 124),Z350,Z350⟩,⟨Z1526,(R (R Z5727 u93 93) u112 112),Z1526,Z1526⟩,⟨(R (R Z2294 u112 112) u124 124),Z7771,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3260⟩,⟨⟨(R u92 Z607 92),(R (R Z5125 u14 14) u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1756,(R Z6398 u64 64),Z1756,Z1756⟩,(R u49 Z2528 49),Z3620⟩,⟨⟨Z1042,(R Z5201 u84 84),Z1042,Z1042⟩,⟨Z1962,(R Z6916 u64 64),Z1962,Z1962⟩,Z2780,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4146 u14 14) u78 78) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1141,Z5250,Z1141,Z1141⟩,⟨Z1993,(R (R Z7233 u24 24) u88 88),Z1993,Z1993⟩,(R Z2838 u120 120)⟩,⟨⟨(R u65 Z239 65),(R (R Z4761 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1349 92),(R Z5521 u93 93),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2199,(R (R Z7641 u24 24) u88 88),Z2199,Z2199⟩,Z3158⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R (R Z5077 u14 14) u78 78) u84 84) u93 93),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1580,(R Z5818 u112 112),Z1580,Z1580⟩,⟨(R u109 Z2324 109),(R Z7839 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3412⟩,⟨⟨(R u16 Z784 16),(R (R (R Z5147 u14 14) u78 78) u93 93),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u107 Z1827 107),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2612 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4180 u14 14) u78 78) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1187,(R Z5287 u112 112),Z1187,Z1187⟩,⟨Z2035,(R (R Z7423 u24 24) u88 88),Z2035,Z2035⟩,Z2942⟩,⟨⟨(R Z297 u78 78),Z4876,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 Z1393 92),Z5608,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2226 107),(R (R Z7667 u24 24) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3199⟩,⟨⟨Z495,(R (R (R Z5094 u14 14) u22 22) u78 78),Z495,Z495⟩,⟨Z1606,Z6066,Z1606,Z1606⟩,(R u45 (R u43 Z2383 43) 45),Z3515⟩,⟨⟨Z883,(R (R Z5165 u14 14) u78 78),Z883,Z883⟩,⟨Z1873,Z6620,Z1873,Z1873⟩,(R (R Z2677 u84 84) u120 120),Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4484,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1283,(R Z5333 u84 84),Z1283,Z1283⟩,⟨Z2058,(R Z7478 u64 64),Z2058,Z2058⟩,Z2992⟩,⟨⟨Z335,(R (R (R Z4918 u14 14) u78 78) u124 124),Z335,Z335⟩,⟨Z1467,(R Z5667 u112 112),Z1467,Z1467⟩,⟨(R u43 Z2244 43),Z7699,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5112 u14 14) u78 78) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1652 92),Z6306,(R u92 Z1652 92),(R u92 Z1652 92)⟩,(R u113 Z2510 113),Z3591⟩,⟨⟨(R Z983 u84 84),(R (R (R Z5185 u14 14) u78 78) u112 112),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1889,Z6791,Z1889,Z1889⟩,Z2734,Z3866⟩⟩,⟨⟨⟨Z185,(R Z4676 u112 112),Z185,Z185⟩,⟨Z1326,(R Z5402 u84 84),Z1326,Z1326⟩,⟨(R (R Z2099 u112 112) u120 120),(R Z7538 u64 64),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,(R Z3073 u64 64)⟩,⟨⟨Z354,(R (R Z5060 u14 14) u78 78),Z354,Z354⟩,⟨(R (R Z1545 u14 14) u22 22),(R (R Z5746 u93 93) u112 112),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨(R u45 Z2301 45),(R Z7786 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3294⟩,⟨⟨(R u45 Z634 45),(R (R Z5129 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1772,(R (R Z6452 u24 24) u88 88),Z1772,Z1772⟩,(R u113 Z2549 113),Z3654⟩,⟨⟨(R Z1067 u22 22),(R Z5206 u84 84),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1969,(R Z6991 u64 64),Z1969,Z1969⟩,Z2787,(R (R Z4052 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4154 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1145 u88 88),Z5256,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2003,Z7246,Z2003,Z2003⟩,(R u56 Z2852 56)⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z4766 u14 14) u78 78),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1360,(R Z5532 u93 93),Z1360,Z1360⟩,⟨Z2204,(R (R Z7654 u24 24) u88 88),Z2204,Z2204⟩,(R Z3179 u64 64)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1584,(R (R Z5854 u112 112) u124 124),Z1584,Z1584⟩,⟨(R u109 Z2328 109),(R Z7848 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3460⟩,⟨⟨(R u16 Z794 16),(R (R Z5151 u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1837,Z6501,Z1837,Z1837⟩,(R u113 Z2617 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4188 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1191,Z5296,Z1191,Z1191⟩,⟨Z2044,(R (R Z7429 u24 24) u88 88),Z2044,Z2044⟩,Z2958⟩,⟨⟨Z308,(R (R (R Z4905 u14 14) u78 78) u84 84),Z308,Z308⟩,⟨Z1404,(R Z5627 u112 112),Z1404,Z1404⟩,⟨(R u107 Z2230 107),(R (R Z7674 u24 24) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3203⟩,⟨⟨Z505,(R (R (R (R Z5099 u14 14) u22 22) u78 78) u124 124),Z505,Z505⟩,⟨Z1616,Z6174,Z1616,Z1616⟩,(R u109 (R u107 Z2419 107) 109),Z3557⟩,⟨⟨Z928,(R (R Z5170 u14 14) u78 78),Z928,Z928⟩,⟨Z1877,Z6666,Z1877,Z1877⟩,(R u49 Z2688 49),Z3828⟩⟩,⟨⟨⟨Z139,Z4596,Z139,Z139⟩,⟨Z1304,(R (R Z5358 u84 84) u112 112),Z1304,Z1304⟩,⟨(R u56 Z2063 56),Z7493,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R Z2996 u124 124)⟩,⟨⟨Z342,Z5012,Z342,Z342⟩,⟨Z1473,(R Z5693 u112 112),Z1473,Z1473⟩,⟨(R u43 Z2248 43),Z7709,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3242⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5116 u14 14) u78 78) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6326,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2514 113),Z3602⟩,⟨⟨Z988,(R (R Z5192 u14 14) u78 78),Z988,Z988⟩,⟨(R u109 Z1918 109),(R (R Z6823 u24 24) u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 Z2748 56),Z3876⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4724 u124 124),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u92 Z1334 92),(R Z5418 u22 22),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7560 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z360,(R (R Z5064 u14 14) u78 78),Z360,Z360⟩,⟨Z1563,(R Z5756 u112 112),Z1563,Z1563⟩,⟨(R u45 Z2310 45),(R Z7796 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨⟨Z724,(R (R (R Z5133 u14 14) u78 78) u112 112),Z724,Z724⟩,⟨Z1779,(R (R Z6464 u24 24) u88 88),Z1779,Z1779⟩,(R u113 Z2553 113),Z3672⟩,⟨⟨(R Z1090 u93 93),Z5225,(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1979,(R (R Z7109 u24 24) u88 88),Z1979,Z1979⟩,Z2807,(R (R Z4121 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,Z5240,Z1128,Z1128⟩,⟨Z1984,(R (R Z7190 u24 24) u88 88),Z1984,Z1984⟩,Z2831⟩,⟨⟨(R u65 Z225 65),(R (R Z4754 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1342,(R (R Z5440 u22 22) u124 124),Z1342,Z1342⟩,⟨Z2175,(R Z7604 u64 64),Z2175,Z2175⟩,(R u45 Z3121 45)⟩,⟨⟨Z383,(R (R (R Z5070 u14 14) u78 78) u124 124),Z383,Z383⟩,⟨Z1573,(R Z5774 u112 112),Z1573,Z1573⟩,⟨(R u109 Z2315 109),(R Z7816 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3357⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5139 u14 14) u78 78) u93 93),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u43 Z1789 43),(R (R Z6476 u24 24) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2558 113),Z3686⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4166 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1162,(R (R Z5263 u93 93) u112 112),Z1162,Z1162⟩,⟨Z2020,(R Z7271 u64 64),Z2020,Z2020⟩,Z2893⟩,⟨⟨Z283,Z4860,Z283,Z283⟩,⟨(R Z1385 u28 28),(R (R Z5578 u112 112) u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2213 43),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3185⟩,⟨⟨Z459,(R (R (R Z5087 u14 14) u78 78) u84 84),Z459,Z459⟩,⟨Z1589,(R (R Z5982 u24 24) u88 88),Z1589,Z1589⟩,(R u45 Z2334 45),Z3491⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5157 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1862,(R Z6530 u64 64),Z1862,Z1862⟩,(R u56 Z2641 56),Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4326 u22 22) u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1197 u88 88),(R Z5305 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2050,(R Z7443 u64 64),Z2050,Z2050⟩,Z2965⟩,⟨⟨Z328,(R (R (R Z4910 u14 14) u78 78) u93 93),Z328,Z328⟩,⟨(R u92 Z1451 92),(R Z5645 u112 112),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u107 Z2236 107),(R (R Z7680 u24 24) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3208⟩,⟨⟨Z512,(R (R (R Z5104 u14 14) u78 78) u93 93),Z512,Z512⟩,⟨(R Z1621 u93 93),Z6206,(R Z1621 u93 93),(R Z1621 u93 93)⟩,(R u49 Z2491 49),Z3570⟩,⟨⟨Z936,(R (R Z5176 u14 14) u78 78),Z936,Z936⟩,⟨Z1882,(R Z6710 u64 64),Z1882,Z1882⟩,(R u113 Z2714 113),Z3858⟩⟩,⟨⟨⟨Z162,Z4624,Z162,Z162⟩,⟨Z1313,(R Z5373 u84 84),Z1313,Z1313⟩,⟨(R u56 Z2068 56),(R (R Z7507 u24 24) u88 88),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u43 Z3018 43)⟩,⟨⟨Z347,Z5020,Z347,Z347⟩,⟨Z1519,(R Z5701 u112 112),Z1519,Z1519⟩,⟨(R u107 Z2270 107),(R Z7731 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3252⟩,⟨⟨(R u92 Z594 92),(R (R Z5121 u14 14) u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1742,(R Z6348 u64 64),Z1742,Z1742⟩,(R u113 Z2519 113),Z3616⟩,⟨⟨(R Z1012 u24 24),(R Z5198 u84 84),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1939,Z6854,Z1939,Z1939⟩,Z2777,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4140 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1138,Z5245,Z1138,Z1138⟩,⟨Z1990,Z7200,Z1990,Z1990⟩,(R Z2835 u120 120)⟩,⟨⟨(R u65 Z232 65),(R (R Z4758 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1346 92),(R (R Z5478 u22 22) u124 124),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2195,(R (R Z7637 u24 24) u88 88),Z2195,Z2195⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z401 u80 80),(R (R (R Z5074 u14 14) u78 78) u84 84),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1577,(R Z5791 u112 112),Z1577,Z1577⟩,⟨(R u109 Z2321 109),(R Z7822 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3380⟩,⟨⟨Z776,(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),Z776,Z776⟩,⟨(R u107 Z1815 107),(R (R Z6484 u24 24) u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2603 113),Z3713⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4171 u14 14) u78 78) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1168,Z5276,Z1168,Z1168⟩,⟨Z2029,(R Z7291 u64 64),Z2029,Z2029⟩,(R u113 Z2928 113)⟩,⟨⟨Z292,Z4867,Z292,Z292⟩,⟨(R u92 Z1390 92),Z5596,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2223 43),(R (R Z7664 u24 24) u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3193⟩,⟨⟨(R Z484 u14 14),(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1603,(R (R Z6054 u24 24) u88 88),Z1603,Z1603⟩,(R u109 Z2361 109),Z3500⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5162 u14 14) u78 78) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1867,Z6582,Z1867,Z1867⟩,Z2648,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4366 u22 22),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1255,(R (R (R Z5324 u22 22) u84 84) u124 124),Z1255,Z1255⟩,⟨(R u56 Z2055 56),(R Z7467 u64 64),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2989⟩,⟨⟨Z332,(R (R Z4914 u14 14) u78 78),Z332,Z332⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R Z5660 u93 93) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨(R u107 Z2240 107),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u107 Z542 107),(R (R Z5108 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1625,(R Z6232 u64 64),Z1625,Z1625⟩,(R u113 Z2507 113),Z3578⟩,⟨⟨Z979,(R (R Z5181 u14 14) u78 78),Z979,Z979⟩,⟨Z1886,(R (R Z6781 u24 24) u88 88),Z1886,Z1886⟩,(R u113 Z2725 113),Z3862⟩⟩,⟨⟨⟨Z178,(R Z4640 u124 124),Z178,Z178⟩,⟨Z1317,(R (R Z5385 u84 84) u112 112),Z1317,Z1317⟩,⟨Z2082,Z7517,Z2082,Z2082⟩,(R u107 Z3044 107)⟩,⟨⟨Z351,(R (R (R Z5057 u14 14) u78 78) u84 84),Z351,Z351⟩,⟨Z1532,(R (R Z5733 u93 93) u112 112),Z1532,Z1532⟩,⟨(R u45 Z2298 45),Z7774,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3261⟩,⟨⟨(R u92 Z611 92),(R (R Z5126 u14 14) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1768,(R (R Z6402 u24 24) u88 88),Z1768,Z1768⟩,(R u49 Z2529 49),Z3635⟩,⟨⟨(R Z1063 u22 22),(R Z5202 u84 84),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1964,(R (R Z6973 u24 24) u88 88),Z1964,Z1964⟩,(R Z2781 u120 120),(R (R Z3978 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4148 u14 14) u78 78) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1142 u88 88),Z5251,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1994,(R (R Z7236 u24 24) u88 88),Z1994,Z1994⟩,(R u56 Z2841 56)⟩,⟨⟨Z244,(R (R Z4762 u14 14) u78 78),Z244,Z244⟩,⟨Z1352,(R Z5527 u112 112),Z1352,Z1352⟩,⟨Z2201,(R (R (R Z7642 u24 24) u64 64) u88 88),Z2201,Z2201⟩,Z3176⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R Z5078 u14 14) u78 78) u84 84),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1581,(R Z5825 u124 124),Z1581,Z1581⟩,⟨(R u109 Z2325 109),(R Z7841 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3415⟩,⟨⟨(R u16 Z785 16),(R (R Z5148 u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u107 Z1828 107),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2613 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4182 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1188,(R Z5289 u124 124),Z1188,Z1188⟩,⟨Z2038,(R (R Z7425 u24 24) u88 88),Z2038,Z2038⟩,Z2946⟩,⟨⟨(R Z298 u78 78),(R Z4878 u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1394 92),Z5611,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2227 107),(R (R Z7668 u24 24) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3200⟩,⟨⟨Z499,(R (R (R Z5095 u14 14) u22 22) u78 78),Z499,Z499⟩,⟨Z1607,Z6094,Z1607,Z1607⟩,(R u45 (R u43 Z2393 43) 45),Z3517⟩,⟨⟨(R Z906 u22 22),(R (R Z5166 u14 14) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1874,Z6622,Z1874,Z1874⟩,(R (R Z2678 u84 84) u124 124),Z3820⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4492,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1296,(R Z5339 u84 84),Z1296,Z1296⟩,⟨(R u56 Z2059 56),Z7481,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R Z2993 u124 124)⟩,⟨⟨Z336,(R (R Z4919 u14 14) u78 78),Z336,Z336⟩,⟨Z1468,Z5671,Z1468,Z1468⟩,⟨(R u43 Z2245 43),Z7702,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3238⟩,⟨⟨(R u107 Z551 107),(R (R Z5113 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1658 92),Z6308,(R u92 Z1658 92),(R u92 Z1658 92)⟩,(R u113 Z2511 113),Z3595⟩,⟨⟨(R Z984 u84 84),(R (R (R Z5186 u14 14) u78 78) u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1890,(R (R Z6794 u24 24) u88 88),Z1890,Z1890⟩,(R u56 Z2737 56),Z3868⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4692,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1327,(R (R Z5403 u84 84) u112 112),Z1327,Z1327⟩,⟨(R (R Z2100 u112 112) u120 120),Z7541,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u16 Z355 16),(R (R Z5061 u14 14) u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1556,(R Z5752 u93 93),Z1556,Z1556⟩,⟨(R u45 Z2306 45),Z7789,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨⟨(R u109 Z657 109),(R (R Z5130 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1774,(R (R Z6458 u24 24) u88 88),Z1774,Z1774⟩,(R u113 Z2550 113),Z3656⟩,⟨⟨Z1071,(R Z5207 u84 84),Z1071,Z1071⟩,⟨Z1970,(R Z7021 u64 64),Z1970,Z1970⟩,(R u56 Z2795 56),(R Z4062 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4156 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1147 u88 88),Z5257,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2009,(R Z7247 u64 64),Z2009,Z2009⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z4767 u14 14) u78 78),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1371,(R (R Z5539 u93 93) u124 124),Z1371,Z1371⟩,⟨Z2205,(R (R Z7655 u24 24) u88 88),Z2205,Z2205⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1585,(R Z5855 u112 112),Z1585,Z1585⟩,⟨Z2329,(R Z7851 u64 64),Z2329,Z2329⟩,Z3462⟩,⟨⟨(R u16 Z795 16),(R (R (R Z5152 u14 14) u78 78) u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1849,Z6506,Z1849,Z1849⟩,Z2626,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4280 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,(R Z5298 u112 112),Z1193,Z1193⟩,⟨Z2046,(R (R Z7432 u24 24) u88 88),Z2046,Z2046⟩,Z2959⟩,⟨⟨Z310,(R (R (R Z4906 u14 14) u22 22) u78 78),Z310,Z310⟩,⟨Z1412,(R Z5633 u112 112),Z1412,Z1412⟩,⟨(R u107 Z2232 107),(R (R Z7675 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3204⟩,⟨⟨(R Z506 u78 78),(R (R (R Z5100 u14 14) u22 22) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1617,(R (R Z6186 u24 24) u88 88),Z1617,Z1617⟩,(R u109 (R u107 Z2420 107) 109),Z3560⟩,⟨⟨(R Z930 u84 84),(R (R Z5171 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1878,(R Z6670 u64 64),Z1878,Z1878⟩,(R u49 Z2694 49),Z3829⟩⟩,⟨⟨⟨Z141,Z4600,Z141,Z141⟩,⟨(R Z1305 u93 93),(R Z5362 u84 84),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2064,(R Z7500 u64 64),Z2064,Z2064⟩,(R Z2998 u124 124)⟩,⟨⟨Z343,Z5013,Z343,Z343⟩,⟨Z1477,Z5696,Z1477,Z1477⟩,⟨(R u43 Z2249 43),(R Z7711 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3244⟩,⟨⟨(R u107 Z558 107),(R (R Z5117 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6328,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2515 113),Z3603⟩,⟨⟨Z992,(R Z5194 u84 84),Z992,Z992⟩,⟨(R u109 Z1924 109),(R (R Z6824 u24 24) u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2759 u22 22),Z3878⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R Z4733 u14 14) u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u92 Z1335 92),(R (R Z5420 u22 22) u93 93),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7569 u24 24) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u16 Z362 16),(R (R Z5065 u14 14) u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z5758 u124 124),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u45 Z2311 45),(R Z7802 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R (R Z3316 u112 112) u120 120) u124 124)⟩,⟨⟨(R u16 Z732 16),(R (R (R Z5135 u14 14) u78 78) u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1780,(R (R Z6466 u24 24) u88 88),Z1780,Z1780⟩,(R u113 Z2554 113),Z3675⟩,⟨⟨(R Z1093 u93 93),(R Z5230 u112 112),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1980,(R (R Z7110 u24 24) u88 88),Z1980,Z1980⟩,Z2813,(R (R Z4122 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29239 ok29239)
