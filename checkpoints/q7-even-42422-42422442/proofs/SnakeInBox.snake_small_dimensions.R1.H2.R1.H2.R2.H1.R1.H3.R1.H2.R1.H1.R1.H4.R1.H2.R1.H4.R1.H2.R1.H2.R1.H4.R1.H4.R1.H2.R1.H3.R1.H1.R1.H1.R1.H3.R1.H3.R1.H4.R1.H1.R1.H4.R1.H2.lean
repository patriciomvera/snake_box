import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s36420 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 57349) (lf 57349)) (node (lf 15637717129) (lf 6346364587667236257808) (lf 15637717129) (lf 15637717129)) (node (lf 130305886871693) (lf 1004393985495842824) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 765699907515662356) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110510650499205) (lf 3309941) (lf 110510650499205) (lf 110510650499205)) (node (lf 7449600043) (lf 8855211858086892765208) (lf 7449600043) (lf 7449600043)) (node (lf 9003002018649834406036) (lf 14966636582) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510992464) (lf 882808891795603516) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44531361898509) (lf 1080947480969109528) (lf 44531361898509) (lf 44531361898509)) (node (lf 1126004373065121946) (lf 9298077842039919706156) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 2056403) (lf 87970057437192) (lf 2056403) (lf 2056403)) (node (lf 66527500640313) (lf 8707655929791062081578) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10330573028832560988168) (lf 1144024269602144328) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8412670172896167502018) (lf 9371864833728054919240) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 8560027917512914272268) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 8781713131959281877052) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3457357) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 9150359758868735950864) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920481182758551566) (lf 950362884863918092) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 139104127639725) (lf 1044916484390387732) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 7583703057) (lf 9150485864056349065240) (lf 7583703057) (lf 7583703057)) (node (lf 2023641) (lf 1062965522348212272) (lf 2023641) (lf 2023641)) (node (lf 8255348851) (lf 1310800) (lf 8255348851) (lf 8255348851))) (node (node (lf 97316511015049) (lf 878307491996762156) (lf 97316511015049) (lf 97316511015049)) (node (lf 16980123837) (lf 9371954890327439704108) (lf 16980123837) (lf 16980123837)) (node (lf 1024093) (lf 6936723444023752441864) (lf 1024093) (lf 1024093)) (node (lf 8523833451) (lf 11409162282) (lf 8523833451) (lf 8523833451))) (node (node (lf 156136825323532) (lf 1008919579315667022) (lf 156136825323532) (lf 156136825323532)) (node (lf 1646665) (lf 8855392030659290234956) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 7231970430594467725324) (lf 16040927463) (lf 16040927463)) (node (lf 3522833) (lf 129757942218856) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 9298059812248247402512) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843434569) (lf 1071979316391034894) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298226494919463764140) (lf 846768000148668454) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112709673787531) (lf 878307490117713936) (lf 112709673787531) (lf 112709673787531)) (node (lf 1080969475564863632) (lf 8855392002071987912728) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5973385241) (lf 14966816828) (lf 5973385241) (lf 5973385241)) (node (lf 139104664576213) (lf 8560081973902582349860) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10403094675) (lf 900827140743299136) (lf 10403094675) (lf 10403094675)) (node (lf 1441187619047702584) (lf 7822338327135587500096) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709958095064) (lf 846751502105542664) (lf 123709958095064) (lf 123709958095064)) (node (lf 14020088513050675216444) (lf 882802289357127728) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 123158188531856) (lf 1117009263874179139) (lf 123158188531856) (lf 123158188531856)) (node (lf 972888033719779464) (lf 9150539936938691559502) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282196226605860044872) (lf 134149814779916) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3359007))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 8855446040869469945872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 696403) (lf 1826976) (lf 696403) (lf 696403)) (node (lf 9372026984762366017742) (lf 882802294725836848) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 122891) (lf 1134986279256612880) (lf 122891) (lf 122891)) (node (lf 12752044182) (lf 7600923344060025405484) (lf 12752044182) (lf 12752044182)) (node (lf 16711884953) (lf 720652915320127496) (lf 16711884953) (lf 16711884953)) (node (lf 8121147495) (lf 127554355527716) (lf 8121147495) (lf 8121147495))) (node (node (lf 954846693886673028) (lf 1080971125838446656) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1663171) (lf 9371900858127027437632) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 8781289767206029213708) (lf 1990887) (lf 1990887)) (node (lf 1720444884563640382) (lf 12616958008) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1876133) (lf 1135030264486920288) (lf 1876133) (lf 1876133)) (node (lf 1679437) (lf 9372062998708729348180) (lf 1679437) (lf 1679437)) (node (lf 16712016073) (lf 96766553096206) (lf 16712016073) (lf 16712016073)) (lf 3211569)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 1044931881714614408) (lf 8264825971336519286800) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 130306960629901) (lf 1062972116733624328) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930605) (lf 87970862989332) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 110511187435657) (lf 3408249) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449403407) (lf 7379562404179991855128) (lf 7449403407) (lf 7449403407)) (node (lf 974937) (lf 1062965521945559082) (lf 974937) (lf 974937)) (node (lf 13577312604388730732592) (lf 1071960076145508412) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 26939175837705) (lf 1116999920173121560) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362575917) (lf 8855364991469339918380) (lf 4362575917) (lf 4362575917)) (node (lf 2056347) (lf 1044923083607834632) (lf 2056347) (lf 2056347)) (node (lf 136905641238745) (lf 7231970447087142141994) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88520954912905) (lf 954875276826345539) (lf 88520954912905) (lf 88520954912905)) (node (lf 8412670172895966150788) (lf 9150539933640156676168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 6494019602851450667020) (lf 15638241477) (lf 15638241477)) (node (lf 3514795) (lf 130854635290686) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964965) (lf 7527136352371890192400) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717199) (lf 1062972117002059788) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823917) (lf 747687708834709540) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62126769446929) (lf 8265060162915189489688) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728663) (lf 14966718512) (lf 1728663) (lf 1728663)) (node (lf 1126035163149394130) (lf 1071986464424575084) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 97317584773261) (lf 927848737165393964) (lf 97317584773261) (lf 97317584773261)) (node (lf 532543) (lf 9298276000423524368428) (lf 532543) (lf 532543)) (node (lf 14832804045) (lf 765686708812726280) (lf 14832804045) (lf 14832804045)) (node (lf 2072827) (lf 130853293113386) (lf 2072827) (lf 2072827))) (node (node (lf 19193315342) (lf 1135020368882270286) (lf 19193315342) (lf 19193315342)) (node (lf 44535120437257) (lf 8855446073854818779212) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 8781496932788888633356) (lf 16040911047) (lf 16040911047)) (lf 3326229))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 9150503874056812068880) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843434513) (lf 1062972117538930708) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523751535) (lf 792727003643379754) (lf 8523751535) (lf 8523751535))) (node (node (lf 112711552868493) (lf 927848735286345744) (lf 112711552868493) (lf 112711552868493)) (node (lf 1378164161560985618) (lf 8855446045267516456984) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 8120901705) (lf 130849266360400) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028053) (lf 11006312484) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5704425491) (lf 918841539252813888) (lf 5704425491) (lf 5704425491)) (node (lf 106115691421873) (lf 9298077853035035983936) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709958062240) (lf 103363220307976) (lf 123709958062240) (lf 123709958062240)) (node (lf 139104664527069) (lf 1044931877553176624) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 319523) (lf 1135023662652096579) (lf 319523) (lf 319523)) (node (lf 1044953874296242312) (lf 9150593980134220103758) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175145191) (lf 846764700405825550) (lf 16175145191) (lf 16175145191)) (lf 3490079))) (node (node (node (lf 9740205138888510980100) (lf 3178861) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288686607) (lf 9150666003643397701648) (lf 3288686607) (lf 3288686607)) (node (lf 1728659) (lf 1004399484933111844) (lf 1728659) (lf 1728659)) (node (lf 1144046262788341966) (lf 11812470832) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 647183) (lf 1143993478645571600) (lf 647183) (lf 647183)) (node (lf 135252682260630) (lf 9150449846254446313516) (lf 135252682260630) (lf 135252682260630)) (node (lf 1007699) (lf 630578719991365640) (lf 1007699) (lf 1007699)) (node (lf 17114800375) (lf 6936741474914936373286) (lf 17114800375) (lf 17114800375))) (node (node (lf 188423) (lf 1116999922857476160) (lf 188423) (lf 188423)) (node (lf 46734143692805) (lf 9371954901322555981888) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925283) (lf 792721504743063564) (lf 1925283) (lf 1925283)) (node (lf 1148555360443678942) (lf 15838576696) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1324114368157466630) (lf 1144037463741677664) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 59928820162629) (lf 9372026976508780085344) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742795) (lf 103363622961166) (lf 7315742795) (lf 7315742795)) (lf 3277107)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 9371630615761105649680) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 116009215295500) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016824881924623630630956) (lf 1098966279941685268) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1006739467) (lf 3539321) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567661928462) (lf 8265006119719660945432) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 679959) (lf 14966669354) (lf 679959) (lf 679959)) (node (lf 132507057856689) (lf 1062957274937262148) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10035244958226898321416) (lf 1135014318682636312) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1423205656265465900) (lf 8265096202707324796972) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 6510321741) (lf 10738532360) (lf 6510321741) (lf 6510321741)) (node (lf 1121531563521933528) (lf 9002857878166480322602) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 972865490711134356) (lf 1117004865827602467) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4899528711) (lf 9371954905720602493000) (lf 4899528711) (lf 4899528711)) (node (lf 15906676901) (lf 93467883945996) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 129755526299716) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350181) (lf 8855301925681393827856) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071978770998050958) (lf 122606285078542) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104127590605) (lf 90170691551268) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1140957189) (lf 113262784528419) (lf 1140957189) (lf 1140957189)) (node (lf 16174686381) (lf 9371864807339775852568) (lf 16174686381) (lf 16174686381)) (node (lf 2023623) (lf 1004410481660166204) (lf 2023623) (lf 2023623)) (node (lf 66528306045013) (lf 6494019616045590200356) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 792713258540826760) (lf 1116999921515298860) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1581247) (lf 7600959383852160712768) (lf 1581247) (lf 1581247)) (node (lf 1827023) (lf 7231916385199915925512) (lf 1827023) (lf 1827023)) (node (lf 2056435) (lf 11811618864) (lf 2056435) (lf 2056435))) (node (node (lf 157234323701774) (lf 1008922871206674499) (lf 157234323701774) (lf 157234323701774)) (node (lf 99135164195684672269221896) (lf 9150666036628746534988) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 107761535320076) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473689))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 97318390243469) (lf 8855364976076177129488) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 116010289201200) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735119) (lf 882798996190953514) (lf 8523735119) (lf 8523735119))) (node (node (lf 7527046280383705464964) (lf 1008913528579162128) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16443023509) (lf 9150666008041444212760) (lf 16443023509) (lf 16443023509)) (node (lf 14564368585) (lf 1826896) (lf 14564368585) (lf 14564368585)) (node (lf 139104664461525) (lf 8707709969688055742500) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10182981044251920580612) (lf 954868685058244672) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115624304816) (lf 8855365002464456196160) (lf 106115624304816) (lf 106115624304816)) (node (lf 942187) (lf 9127460872) (lf 942187) (lf 942187)) (node (lf 1139548161054572732) (lf 8707908134668730171440) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1400995) (lf 1144030862041055299) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 8855446078252865290324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803301) (lf 1071944681774759950) (lf 136905372803301) (lf 136905372803301)) (lf 3227941))) (node (node (node (lf 84122371432583) (lf 3285391) (lf 84122371432583) (lf 84122371432583)) (node (lf 7449485351) (lf 9372062961325334003728) (lf 7449485351) (lf 7449485351)) (node (lf 102762089264516544363790356) (lf 122606553006116) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946257) (lf 127554087092274) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 927820697673220230) (lf 878296495538143256) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 171531867463704) (lf 8265042159511796252716) (lf 171531867463704) (lf 171531867463704)) (node (lf 1810643) (lf 6936615357632695353352) (lf 1810643) (lf 1810643)) (node (lf 2023667) (lf 7231970444888118886438) (lf 2023667) (lf 2023667))) (node (node (lf 1237139) (lf 1144021520621748288) (lf 1237139) (lf 1237139)) (node (lf 97926681115943859833552900) (lf 9298276011418640646208) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 1044923083876270092) (lf 7315726437) (lf 7315726437)) (node (lf 9408965512754617893054) (lf 107764756545596) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11879637157) (lf 1144046257687216240) (lf 11879637157) (lf 11879637157)) (node (lf 100344827939109294114947140) (lf 9298276037806919712880) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 107761669537806) (lf 16846266603) (lf 16846266603)) (lf 3211577)))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 1597575) (lf 1597575)) (node (lf 1053936882281627786) (lf 7600833256674315042832) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 61028331806735) (lf 1004393985764278284) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091627) (lf 8707709960891962720276) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403029131) (lf 3391869) (lf 10403029131) (lf 10403029131)) (node (lf 3288702993) (lf 9371810764144247308312) (lf 3288702993) (lf 3288702993)) (node (lf 12618104419557378146326) (lf 116010288545840) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 132507124990128) (lf 127554087092304) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 79724190736521) (lf 1144021517937393688) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548461) (lf 9371900847131911159852) (lf 1548461) (lf 1548461)) (node (lf 8389369941) (lf 7231862342004387381256) (lf 8389369941) (lf 8389369941)) (node (lf 8523849851) (lf 107763548586026) (lf 8523849851) (lf 8523849851))) (node (node (lf 1269907) (lf 1144026463994478627) (lf 1269907) (lf 1269907)) (node (lf 15503843527) (lf 7822347340931912024140) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 8707655913298387664908) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 15570108496) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 9463472261) (lf 9463472261)) (node (lf 59927477755949) (lf 7527172381168909221904) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750412365) (lf 122605076365326) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167116) (lf 765703206855852070) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5167489029) (lf 878296495001272336) (lf 5167489029) (lf 5167489029)) (node (lf 12953460881) (lf 9150512885654113337368) (lf 12953460881) (lf 12953460881)) (node (lf 1777753) (lf 1062972120223285308) (lf 1777753) (lf 1777753)) (node (lf 13724936101522781798484) (lf 8707628904894762926116) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1204243) (lf 1135014320024813612) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 9150485886046581620800) (lf 1581121) (lf 1581121)) (node (lf 1585320401323098192) (lf 96766150443016) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 68727732019261) (lf 8707709976285125509168) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 123708011454609) (lf 1080980466318344259) (lf 123708011454609) (lf 123708011454609)) (node (lf 128106595147973) (lf 9372062994310682837068) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 8707908114877520871436) (lf 66528037642313) (lf 66528037642313)) (lf 3440925))) (node (node (node (lf 10134610055) (lf 3260771) (lf 10134610055) (lf 10134610055)) (node (lf 6936768500368374268044) (lf 8855391997673941401616) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750363153) (lf 129756533358700) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192058063) (lf 11409817642) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1171471) (lf 1116982327450206224) (lf 1171471) (lf 1171471)) (node (lf 16375906452) (lf 9372062965723380514840) (lf 16375906452) (lf 16375906452)) (node (lf 16711950553) (lf 1099008066416705644) (lf 16711950553) (lf 16711950553)) (node (lf 9298276040563618513108) (lf 107763145932836) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10268876933) (lf 1008913531800387648) (lf 10268876933) (lf 10268876933)) (node (lf 1597507) (lf 8265096213702441074752) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 6051171644292049518604) (lf 1990885) (lf 1990885)) (node (lf 2089087) (lf 130853695766576) (lf 2089087) (lf 2089087))) (node (node (lf 10773348923200854310916) (lf 1117015863829921888) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772278987) (lf 9150666041026793046100) (lf 15772278987) (lf 15772278987)) (node (lf 15638241481) (lf 6936741461720796839950) (lf 15638241481) (lf 15638241481)) (lf 3162407))) (node (node (node (lf 110511187370119) (lf 3506545) (lf 110511187370119) (lf 110511187370119)) (node (lf 4228210727) (lf 7527046284777389129752) (lf 4228210727) (lf 4228210727)) (node (lf 119311307415701) (lf 14966620196) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722695761) (lf 10738073656) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 113259295359110) (lf 918841536568459288) (lf 113259295359110) (lf 113259295359110)) (node (lf 16845889707) (lf 7822338316140471222316) (lf 16845889707) (lf 16845889707)) (node (lf 1827019) (lf 738678308946083848) (lf 1827019) (lf 1827019)) (node (lf 2039929) (lf 11140726822) (lf 2039929) (lf 2039929))) (node (node (lf 31337759285257) (lf 1008916280780783688) (lf 31337759285257) (lf 31337759285257)) (node (lf 117111478853765) (lf 8265060189303468556360) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 6493992581253686394892) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 12617121852) (lf 3227907) (lf 3227907))) (node (node (lf 15637815463) (lf 1144052852273938467) (lf 15637815463) (lf 15637815463)) (node (lf 100344827939107644646129676) (lf 122608163643452) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943819) (lf 9003083042754686468110) (lf 16040943819) (lf 16040943819)) (lf 3350935))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 155653) (lf 155653)) (node (lf 15637815433) (lf 7084234350616960499728) (lf 15637815433) (lf 15637815433)) (node (lf 130306960629957) (lf 1004396184519131144) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 792721505279934484) (lf 1941613) (lf 1941613))) (node (node (lf 10268778629) (lf 3342709) (lf 10268778629) (lf 10268778629)) (node (lf 7449436175) (lf 9150359763266782461976) (lf 7449436175) (lf 7449436175)) (node (lf 9002984002601856041108) (lf 1004399485335765034) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488510992432) (lf 103364831084604) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 26939175854089) (lf 1080953530968047640) (lf 26939175854089) (lf 26939175854089)) (node (lf 137451571331226) (lf 9371864818334892130348) (lf 137451571331226) (lf 137451571331226)) (node (lf 1728667) (lf 87970057486344) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466164312) (lf 96768432144426) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10330573028832560971784) (lf 927853686511222860) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 7822338331541218279556) (lf 8855365006862502707272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 8707601870102859120652) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 129754989428796) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 9297933711458680799248) (lf 59926672416811) (lf 59926672416811)) (node (lf 12322920481182758518798) (lf 1004406080392364044) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 130307900154029) (lf 1062930883168305172) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 35737416605713) (lf 9298059816646293913624) (lf 35737416605713) (lf 35737416605713)) (node (lf 1777815) (lf 1062972119417978928) (lf 1777815) (lf 1777815)) (node (lf 7852679219) (lf 1071984265401319528) (lf 7852679219) (lf 7852679219))) (node (node (lf 97317584773263) (lf 918841537910636588) (lf 97317584773263) (lf 97317584773263)) (node (lf 139101174472877) (lf 9150666019036560490540) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101305045) (lf 6494019600652427411464) (lf 15101305045) (lf 15101305045)) (node (lf 17114833147) (lf 8707908131370195288106) (lf 17114833147) (lf 17114833147))) (node (node (lf 156136825651220) (lf 1080977173353726030) (lf 156136825651220) (lf 156136825651220)) (node (lf 40136939708425) (lf 9150539935839179931724) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 846753701128798220) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 130857453863016) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723149) (lf 7600977371862391160848) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535523123217) (lf 14966439950) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298240007367613317292) (lf 1044926383753330726) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112711552835723) (lf 900827137522073616) (lf 112711552835723) (lf 112711552835723)) (node (lf 168228701880338) (lf 9150539907251877609496) (lf 168228701880338) (lf 168228701880338)) (node (lf 6510288969) (lf 14966833214) (lf 6510288969) (lf 6510288969)) (node (lf 16980549875) (lf 8707655926492527198244) (lf 16980549875) (lf 16980549875))) (node (node (lf 945840594210685075) (lf 918839882200645667) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1441187619047702576) (lf 8265060184905422045248) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1013431976714764448) (lf 8560136001704948105224) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14020088513050138345532) (lf 8560172052492199690288) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1008911880453030032) (lf 1117009268907638868) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1044945627757707400) (lf 9298113889528636407886) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282196226605860028488) (lf 81373390077966) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3408159))) (node (node (node (lf 1122313) (lf 3228009) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 9150593946049359642640) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1745107) (lf 950352990869733412) (lf 1745107) (lf 1745107)) (node (lf 1144046262788374758) (lf 96767761317936) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5301723147) (lf 1135014318145765392) (lf 5301723147) (lf 5301723147)) (node (lf 16510337190) (lf 7822284272944942678060) (lf 16510337190) (lf 16510337190)) (node (lf 761931) (lf 6493884492663606050824) (lf 761931) (lf 761931)) (node (lf 8523800691) (lf 129753378816036) (lf 8523800691) (lf 8523800691))) (node (node (lf 1237015) (lf 1116998268757737507) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 8855446067257749012544) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 78074720927756) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902529086) (lf 107757508788280) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11611185285) (lf 1144037459110920227) (lf 11611185285) (lf 11611185285)) (node (lf 59928551710789) (lf 9372081013107238862932) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579048063176) (lf 7231970431693979353102) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3244337)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 127554490237064) (lf 8855121781696298680336) (lf 127554490237064) (lf 127554490237064)) (node (lf 1062970472097464516) (lf 1071979315988381704) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722466349) (lf 1044923084413141012) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13490069641) (lf 3424633) (lf 13490069641) (lf 13490069641)) (node (lf 7449600015) (lf 7527136356769936703512) (lf 7449600015) (lf 7449600015)) (node (lf 729111) (lf 1071979318270083114) (lf 729111) (lf 729111)) (node (lf 132507192107241) (lf 12617777212) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44531361882121) (lf 1134990677302861848) (lf 44531361882121) (lf 44531361882121)) (node (lf 68723839311917) (lf 9150512896649229615148) (lf 68723839311917) (lf 68723839311917)) (node (lf 9224371956932425629850) (lf 1062937482117349384) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521933528) (lf 846770193803214890) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 119307817394325) (lf 954875284275494988) (lf 119307817394325) (lf 119307817394325)) (node (lf 1630279) (lf 9298113886230101524552) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 6936741460621285212172) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 1062957271447371844) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898317) (lf 7600923328666862616592) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532684431) (lf 1071979316256817164) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091597) (lf 765702107344224292) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333661712) (lf 8855355973274968883224) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1827015) (lf 1826866) (lf 1827015) (lf 1827015)) (node (lf 2007157) (lf 15839002732) (lf 2007157) (lf 2007157))) (node (node (lf 97317584773257) (lf 1008900885470511148) (lf 97317584773257) (lf 97317584773257)) (node (lf 8523358271) (lf 9372062976718496792620) (lf 8523358271) (lf 8523358271)) (node (lf 16980353237) (lf 8560054936911655288840) (lf 16980353237) (lf 16980353237)) (node (lf 17114816755) (lf 134151828045866) (lf 17114816755) (lf 17114816755))) (node (node (lf 19193643030) (lf 1144027568137027662) (lf 19193643030) (lf 19193643030)) (node (lf 57729259970569) (lf 9150593979034708475980) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 103363488743436) (lf 16040911015) (lf 16040911015)) (lf 3375385))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 9298077826646756917264) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 116009483894820) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211023) (lf 93469226188842) (lf 7584211023) (lf 7584211023))) (node (node (lf 112711552835717) (lf 954842291477176336) (lf 112711552835717) (lf 112711552835717)) (node (lf 12684927125) (lf 9150593950447406153752) (lf 12684927125) (lf 12684927125)) (node (lf 5973286937) (lf 130856044576848) (lf 5973286937) (lf 5973286937)) (node (lf 16980582645) (lf 7231970443788607258660) (lf 16980582645) (lf 16980582645))) (node (node (lf 1677893637) (lf 927847087293972544) (lf 1677893637) (lf 1677893637)) (node (lf 106115691323553) (lf 9371864829330008408128) (lf 106115691323553) (lf 106115691323553)) (node (lf 843877) (lf 8707745983091911983112) (lf 843877) (lf 843877)) (node (lf 139104664527037) (lf 1062946276331094064) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 417827) (lf 1135023667417153620) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 9298167932724164952142) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 87970460336142) (lf 136904835915977) (lf 136904835915977)) (lf 3522847))) (node (node (node (lf 9740205143286557491204) (lf 3195245) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449485355) (lf 9298239956233342550032) (lf 7449485355) (lf 7449485355)) (node (lf 1744981) (lf 950362886474530852) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983758) (lf 10737877042) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 113809185431691) (lf 1144021517400522768) (lf 113809185431691) (lf 113809185431691)) (node (lf 66524816023577) (lf 9298023798844391161900) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007691) (lf 8707493781512778776584) (lf 1007691) (lf 1007691)) (node (lf 16712130791) (lf 93469628776486) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893331) (lf 1135012670153392192) (lf 10268893331) (lf 10268893331)) (node (lf 55530236715013) (lf 9150666030031676768320) (lf 55530236715013) (lf 55530236715013)) (node (lf 1990851) (lf 846764700271607820) (lf 1990851) (lf 1990851)) (node (lf 1148555360443547838) (lf 104466221613116) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1368199) (lf 1117024662070427760) (lf 1368199) (lf 1368199)) (node (lf 44535388872717) (lf 9298276029010826690656) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 8781505941087655018510) (lf 7315742763) (lf 7315742763)) (lf 3309875)))) (node (node (node (node (lf 1138823) (lf 3375433) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 7084324422609508073488) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 122606285062156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016382146554406048989228) (lf 10738630676) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2885787659) (lf 3187075) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567259275278) (lf 8855301930079440338968) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 974919) (lf 950362887279837232) (lf 974919) (lf 974919)) (node (lf 132507124990184) (lf 1071964474192019524) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10035389073414974177288) (lf 1143997876691820568) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1581245) (lf 8855392013067104190508) (lf 1581245) (lf 1581245)) (node (lf 8389402717) (lf 6272631650169745866760) (lf 8389402717) (lf 8389402717)) (node (lf 136905708339416) (lf 103365502009386) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 972861642219094152) (lf 1117004865827602499) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13893181639) (lf 9298239987019668127816) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 6936768482219049484300) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 130855037943876) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 9150449830861283524624) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978770998018190) (lf 1004393985898496014) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104127590573) (lf 1044925284241702948) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3020038157) (lf 684626312694005776) (lf 3020038157) (lf 3020038157)) (node (lf 106114751766673) (lf 7822347312344609701912) (lf 106114751766673) (lf 106114751766673)) (node (lf 1630359) (lf 116011093852220) (lf 1630359) (lf 1630359)) (node (lf 68727329300565) (lf 6936741473815424745508) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 792721505079378060) (lf 1135001672419213347) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 17114341567) (lf 7822320312737077985344) (lf 17114341567) (lf 17114341567)) (node (lf 2089183) (lf 792708306576998408) (lf 2089183) (lf 2089183)) (node (lf 2056427) (lf 7231970450385677025328) (lf 2056427) (lf 2056427))) (node (node (lf 106113677861009) (lf 1008922877850550356) (lf 106113677861009) (lf 106113677861009)) (node (lf 99135754527523827993837576) (lf 9298239989218691383372) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1908841) (lf 1044912086343876620) (lf 1908841) (lf 1908841)) (lf 3522841))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577741) (lf 9150512881256066826256) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395921) (lf 122607358967856) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735787) (lf 1044928582776586282) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 918828891648401546) (lf 1080943082922598416) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12617810068) (lf 9298239960631389061144) (lf 12617810068) (lf 12617810068)) (node (lf 16711885013) (lf 1062977070374420584) (lf 16711885013) (lf 16711885013)) (node (lf 16980549861) (lf 8781496945983028166692) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268876947) (lf 954868679756505152) (lf 10268876947) (lf 10268876947)) (node (lf 106115624304800) (lf 9150512907644345892928) (lf 106115624304800) (lf 106115624304800)) (node (lf 106994141370981130044981282) (lf 127552476479496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548160517701820) (lf 127555160834096) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1351717) (lf 1144030866671910996) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 9150593983432754987092) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388489) (lf 10738581518) (lf 132506789388489) (lf 132506789388489)) (lf 3260709))) (node (node (node (lf 9731907719) (lf 3375473) (lf 9731907719) (lf 9731907719)) (node (lf 4228259855) (lf 9372080975723843518480) (lf 4228259855) (lf 4228259855)) (node (lf 102762974726248130400632852) (lf 1062965521542905892) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946225) (lf 1310770) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 927820697673220230) (lf 864780748853870616) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1405189058732695576) (lf 9150485875051465343020) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1810635) (lf 639585919246123016) (lf 1810635) (lf 1810635)) (node (lf 17114783975) (lf 8560136018197622521894) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237127) (lf 918844288233209928) (lf 1237127) (lf 1237127)) (node (lf 117111747322053) (lf 9372062987713613070400) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 1062937482385784844) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 1044938474622943292) (lf 3162371) (lf 3162371))) (node (node (lf 11208532105) (lf 1144046259834699888) (lf 11208532105) (lf 11208532105)) (node (lf 100344237589254090412032012) (lf 9372063014101892137072) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 1044913185855504398) (lf 15906726091) (lf 15906726091)) (lf 3277113)))) (node (node (node (node (lf 1204363) (lf 3342667) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 7822194185559232315408) (lf 1417261) (lf 1417261)) (node (lf 61028197556295) (lf 1004396184787566604) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057873101) (lf 103364025614356) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 7583703085) (lf 7822320290746845429784) (lf 7583703085) (lf 7583703085)) (node (lf 1777875) (lf 122607358312496) (lf 1777875) (lf 1777875)) (node (lf 132507124957360) (lf 129753110380624) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 88520417992845) (lf 864785690750451747) (lf 88520417992845) (lf 88520417992845)) (node (lf 2072765) (lf 8855446056262632734764) (lf 2072765) (lf 2072765)) (node (lf 761941) (lf 8560027915313891016712) (lf 761941) (lf 761941)) (node (lf 8389615731) (lf 1044928579018293290) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269899) (lf 1144026463994478659) (lf 1269899) (lf 1269899)) (node (lf 13893165191) (lf 8265069198701746569292) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 96766418878476) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 15838576720) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416781) (lf 7822320286348798918672) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843434573) (lf 122605076414478) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167084) (lf 792724804620124198) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5167751181) (lf 864770297587589136) (lf 5167751181) (lf 5167751181)) (node (lf 16174817457) (lf 9298086838244058185752) (lf 16174817457) (lf 16174817457)) (node (lf 6510288981) (lf 1071979319478042684) (lf 6510288981) (lf 6510288981)) (node (lf 13724936103172250566740) (lf 93469494558756) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1543675923) (lf 900825483422728227) (lf 1543675923) (lf 1543675923)) (node (lf 35738356260921) (lf 9298059838636526469184) (lf 35738356260921) (lf 35738356260921)) (node (lf 193520556802136) (lf 74770549194760) (lf 193520556802136) (lf 193520556802136)) (node (lf 68727329366077) (lf 8781496952580097933360) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 105563922038928) (lf 1080980471888609364) (lf 105563922038928) (lf 105563922038928)) (node (lf 128107668906181) (lf 9372081008709192351820) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196226605860044900) (lf 127552744914956) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3473693))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488486564) (lf 9150539902853831098384) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843385361) (lf 129757338665068) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735759) (lf 96767761072176) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 139279) (lf 1116971880478695440) (lf 139279) (lf 139279)) (node (lf 134153036398740) (lf 9372080980121890029592) (lf 134153036398740) (lf 134153036398740)) (node (lf 15101272217) (lf 15839518828) (lf 15101272217) (lf 15101272217)) (node (lf 2023543) (lf 1062939679261327396) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235077) (lf 1080969471201902627) (lf 117108257235077) (lf 117108257235077)) (node (lf 565315) (lf 8855392024062220468288) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 6272532573176966791180) (lf 1876163) (lf 1876163)) (node (lf 1720444884832141422) (lf 134152230699056) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1315106069256880132) (lf 1117015860944044099) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893197963) (lf 9298239993616737894484) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803273) (lf 93468018163726) (lf 136905372803273) (lf 136905372803273)) (lf 3309863))) (node (node (node (lf 13490004103) (lf 3178869) (lf 13490004103) (lf 13490004103)) (node (lf 2886000655) (lf 7600833261072361553944) (lf 2886000655) (lf 2886000655)) (node (lf 134704470204565) (lf 1004396186532397094) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695729) (lf 127554087092280) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1187857) (lf 927848735823216664) (lf 1187857) (lf 1187857)) (node (lf 104466222497946) (lf 8265060173910305767468) (lf 104466222497946) (lf 104466222497946)) (node (lf 2056415) (lf 747685508200841224) (lf 2056415) (lf 2056415)) (node (lf 66528440393785) (lf 6936768498711723900970) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10330428896601853558792) (lf 1080973874818842696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 125907571875973) (lf 8855355999663247949896) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 6936714439023520940044) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 8707908141265799938108) (lf 3252619) (lf 3252619))) (node (node (lf 15637733513) (lf 1144052854756982908) (lf 15637733513) (lf 15637733513)) (node (lf 100344827939109294114897932) (lf 1004379691844468744) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 130851414065166) (lf 16040943787) (lf 16040943787)) (lf 3375425))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 96768164659336) (lf 7526956208386795044880) (lf 96768164659336) (lf 96768164659336)) (node (lf 121509793800333) (lf 1004399483054063624) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722712141) (lf 846764700808478740) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 110511187370117) (lf 3252619) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228177935) (lf 9297933715856727310360) (lf 4228177935) (lf 4228177935)) (node (lf 9003002017000365523092) (lf 1004406082405629994) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510795824) (lf 1044938478381236284) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 44531361898505) (lf 1080947480969371672) (lf 44531361898505) (lf 44531361898505)) (node (lf 137451705548954) (lf 7822347323339725979692) (lf 137451705548954) (lf 137451705548954)) (node (lf 2056395) (lf 846764700003172360) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466033208) (lf 846770192461004842) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88520954929301) (lf 954875276826345507) (lf 88520954929301) (lf 88520954929301)) (node (lf 8412634141899923931268) (lf 8265096218100487585864) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 90169349013516) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 130854501072956) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3408207) (lf 872488965) (lf 872488965)) (node (lf 33538124898341) (lf 9371720687753653223440) (lf 33538124898341) (lf 33538124898341)) (node (lf 12322920480632667160590) (lf 116007872626700) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 139104396091621) (lf 9003056024455457079316) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476885643) (lf 3383707) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446957) (lf 9371846792941266337816) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728711) (lf 1071979318672736304) (lf 1728711) (lf 1728711)) (node (lf 8255332403) (lf 1099005863165591656) (lf 8255332403) (lf 8255332403))) (node (node (lf 88520417976457) (lf 927836086473162787) (lf 88520417976457) (lf 88520417976457)) (node (lf 16980091053) (lf 9298239971626505338924) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 6936741458422261956616) (lf 15101305037) (lf 15101305037)) (node (lf 16980599027) (lf 127554758180906) (lf 16980599027) (lf 16980599027))) (node (node (lf 156136825651212) (lf 1117005968225271886) (lf 156136825651212) (lf 156136825651212)) (node (lf 57729259986953) (lf 9298113888429124780108) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 8560136003903971360780) (lf 15638257863) (lf 15638257863)) (node (lf 3227925) (lf 134155988795496) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 8265060158517142978576) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192783) (lf 1004396185324437524) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 1062940782262845478) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743109) (lf 918813493921603600) (lf 95117487743109) (lf 95117487743109)) (node (lf 168232929878050) (lf 9298113859841822457880) (lf 168232929878050) (lf 168232929878050)) (node (lf 8120967257) (lf 1062972120760156228) (lf 8120967257) (lf 8120967257)) (node (lf 16443662549) (lf 96768029491236) (lf 16443662549) (lf 16443662549))) (node (node (lf 1220629) (lf 918839888039215168) (lf 1220629) (lf 1220629)) (node (lf 1441187619047669808) (lf 8855355995265201438784) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714764448) (lf 8707709954294892953608) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14020088509751603462204) (lf 8707746005082144538672) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1008911880453030032) (lf 1135023662652096547) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8560262138234951729288) (lf 9371900865823608832078) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803303) (lf 765699907113009166) (lf 136905372803303) (lf 136905372803303)) (lf 3440927))) (node (node (node (lf 40133852274697) (lf 3309929) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288686631) (lf 9298167898639304491024) (lf 3288686631) (lf 3288686631)) (node (lf 1728707) (lf 1004396186398179364) (lf 1728707) (lf 1728707)) (node (lf 1080995317913796814) (lf 1062946279820984368) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 122887) (lf 1143993478645309456) (lf 122887) (lf 122887)) (node (lf 16510337174) (lf 8265006130714777223212) (lf 16510337174) (lf 16510337174)) (node (lf 1007709) (lf 6936606350433440595976) (lf 1007709) (lf 1007709)) (node (lf 8523800679) (lf 130852890460196) (lf 8523800679) (lf 8523800679))) (node (node (lf 204823) (lf 1116998271643877440) (lf 204823) (lf 204823)) (node (lf 46734412161093) (lf 9150593972437638709312) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 738678309214519308) (lf 1990891) (lf 1990891)) (node (lf 140204578824383) (lf 13153894456) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15369347237) (lf 1144037461594194016) (lf 15369347237) (lf 15369347237)) (node (lf 42336231399437) (lf 9150666047623862812768) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 846754800640425998) (lf 7449976939) (lf 7449976939)) (lf 3162419)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 127555161342088) (lf 9150269686876188377104) (lf 127555161342088) (lf 127555161342088)) (node (lf 990904631520952460) (lf 14966390792) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792233005) (lf 1062937482922655764) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490135177) (lf 3449251) (lf 13490135177) (lf 13490135177)) (node (lf 11142112670088564097038) (lf 7600923333064909127704) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 680007) (lf 1099000916034355242) (lf 680007) (lf 680007)) (node (lf 132507192107185) (lf 12751994942) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 44533509398541) (lf 1134996726496591896) (lf 44533509398541) (lf 44533509398541)) (node (lf 8389140541) (lf 9298086849239174463532) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 1071944681372106760) (lf 1810525) (lf 1810525)) (node (lf 136905708437736) (lf 8560136020396645777450) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 720660063086346376) (lf 1008918479804039244) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 5302198343) (lf 8855446071655795523656) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 765688907835981836) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 13153992772) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723179) (lf 7822284257551779889168) (lf 59927477723179) (lf 59927477723179)) (node (lf 1071978770998051014) (lf 14161117196) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104396091565) (lf 792723705108496420) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1140957195) (lf 3506559) (lf 1140957195) (lf 1140957195)) (node (lf 12953460909) (lf 9150503878454858579992) (lf 12953460909) (lf 12953460909)) (node (lf 2023647) (lf 130856849883192) (lf 2023647) (lf 2023647)) (node (lf 66528306159701) (lf 16375873652) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 6493974569610265067656) (lf 1008913530458210348) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8523358271) (lf 9372080991117006307372) (lf 8523358271) (lf 8523358271)) (node (lf 16980353229) (lf 93467615510536) (lf 16980353229) (lf 16980353229)) (node (lf 17114816747) (lf 96760781750320) (lf 17114816747) (lf 17114816747))) (node (node (lf 19193643022) (lf 1008922871206674467) (lf 19193643022) (lf 19193643022)) (node (lf 57729796874249) (lf 9298167931624653324364) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 882782498147827724) (lf 16577781927) (lf 16577781927)) (lf 3408153))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 9371864802941729341456) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843418185) (lf 122606687879206) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735147) (lf 93469226237994) (lf 8523735147) (lf 8523735147))) (node (node (lf 774698310208405636) (lf 954842291477438480) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16443220133) (lf 9298167903037351002136) (lf 16443220133) (lf 16443220133)) (node (lf 8120901657) (lf 130856849883216) (lf 8120901657) (lf 8120901657)) (node (lf 16712114405) (lf 846766895268331556) (lf 16712114405) (lf 16712114405))) (node (node (lf 5704458261) (lf 927848738507571264) (lf 5704458261) (lf 5704458261)) (node (lf 106115557105825) (lf 7822347334334842257472) (lf 106115557105825) (lf 106115557105825)) (node (lf 942181) (lf 107761266884616) (lf 942181) (lf 942181)) (node (lf 1139548161054703836) (lf 1071953475720052784) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1351843) (lf 1144030862041055267) (lf 1351843) (lf 1351843)) (node (lf 5302231115) (lf 9372062995410194464846) (lf 5302231115) (lf 5302231115)) (node (lf 16712016103) (lf 1044923084010487822) (lf 16712016103) (lf 16712016103)) (lf 3178789))) (node (node (node (lf 9740205143287027277830) (lf 3244397) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228259879) (lf 9372026932528314974224) (lf 4228259879) (lf 4228259879)) (node (lf 64327135043605) (lf 1004406082002976804) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 103364830920754) (lf 1974385) (lf 1974385))) (node (node (lf 113809185431687) (lf 774708756306296856) (lf 113809185431687) (lf 113809185431687)) (node (lf 171528109367320) (lf 9371810775139363586092) (lf 171528109367320) (lf 171528109367320)) (node (lf 1558312547454173258) (lf 76974940848136) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 2040055) (lf 792724799251415078) (lf 2040055) (lf 2040055))) (node (node (lf 10268893319) (lf 1135014321366990912) (lf 10268893319) (lf 10268893319)) (node (lf 97926681079912863791333380) (lf 9298239982621621616704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 882793497290637324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1148555359906676926) (lf 882808886426894396) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1892519) (lf 1135039058432458864) (lf 1892519) (lf 1892519)) (node (lf 59928820162573) (lf 9372063005305799114848) (lf 59928820162573) (lf 59928820162573)) (node (lf 8255299691) (lf 104463134605326) (lf 8255299691) (lf 8255299691)) (lf 3326259)))) (node (node (node (node (lf 1204359) (lf 3408201) (lf 1204359) (lf 1204359)) (node (lf 15772000427) (lf 7379472327789397770256) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097415308) (lf 950349690724188172) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 110016824868412175078228012) (lf 6936714443421567451156) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5033271307) (lf 3219847) (lf 5033271307) (lf 5033271307)) (node (lf 1450033) (lf 9150449835259330035736) (lf 1450033) (lf 1450033)) (node (lf 581655) (lf 1004406082808283184) (lf 581655) (lf 581655)) (node (lf 1085498367919587504) (lf 1098986071956291652) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10035389090457605750796) (lf 1144003925751349272) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12953559213) (lf 9150539918246993887276) (lf 12953559213) (lf 12953559213)) (node (lf 794717) (lf 6493992579054663139336) (lf 794717) (lf 794717)) (node (lf 136905574121688) (lf 882798990822244394) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 972865490711134344) (lf 1117004870861127756) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 15503794375) (lf 9372062992111659581512) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 7231916387398939181068) (lf 16443547813) (lf 16443547813)) (node (lf 3195149) (lf 134153572876356) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 9298023783451228373008) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092016033906830) (lf 1004396184921784334) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307497500845) (lf 1062939682751217700) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5167521805) (lf 878285499884830736) (lf 5167521805) (lf 5167521805)) (node (lf 132504104607917) (lf 8265069170114444247064) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023575) (lf 122608163618876) (lf 2023575) (lf 2023575)) (node (lf 13724936103172250681444) (lf 765702101975515172) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 792721505079378056) (lf 1135001675037114412) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 17114341567) (lf 8265042170506912530496) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 8560081958509419560968) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 846773492338098224) (lf 2072701) (lf 2072701))) (node (node (lf 123705863905425) (lf 1080980466318344227) (lf 123705863905425) (lf 123705863905425)) (node (lf 99135754527527676485877768) (lf 9372026965513663807564) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500755017) (lf 1062926485121794060) (lf 66527500755017) (lf 66527500755017)) (lf 3375389))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9597689991) (lf 9597689991)) (node (lf 103915460010125) (lf 9298086833846011674640) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843418129) (lf 116011094507580) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192090831) (lf 1062942981286101034) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 918828891447050372) (lf 1080943082922860560) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16376103076) (lf 9372026936926361485336) (lf 16376103076) (lf 16376103076)) (node (lf 14564368537) (lf 15571083368) (lf 14564368537) (lf 14564368537)) (node (lf 16980549845) (lf 103365099356196) (lf 16980549845) (lf 16980549845))) (node (node (lf 117108257235091) (lf 954870336271843392) (lf 117108257235091) (lf 117108257235091)) (node (lf 869299194305052832) (lf 9298086860234290741312) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892581) (lf 134149546344456) (lf 1892581) (lf 1892581)) (node (lf 9335178535360133824700) (lf 9003074054247129382960) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1315075282931302404) (lf 1080987068958376032) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 15772262603) (lf 9298167936022699835476) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 738668407570071566) (lf 16175145189) (lf 16175145189)) (lf 3309861))) (node (node (node (lf 110510650499207) (lf 3457393) (lf 110510650499207) (lf 110510650499207)) (node (lf 7449600049) (lf 7084324427007554584600) (lf 7449600049) (lf 7449600049)) (node (lf 102762974726246480931749908) (lf 1062972118612672548) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856913489) (lf 103364830920760) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 113259362508938) (lf 878307490654584856) (lf 113259362508938) (lf 113259362508938)) (node (lf 12819341483) (lf 9298059827641410191404) (lf 12819341483) (lf 12819341483)) (node (lf 2056413) (lf 78074452492296) (lf 2056413) (lf 2056413)) (node (lf 2089207) (lf 103365233573926) (lf 2089207) (lf 2089207))) (node (node (lf 1253401) (lf 927851487487967304) (lf 1253401) (lf 1253401)) (node (lf 112713432342661) (lf 9372081002112122585152) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 10738565132) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 1062952873400860732) (lf 3187075) (lf 3187075))) (node (node (lf 15637733541) (lf 1135043458626453624) (lf 15637733541) (lf 15637733541)) (node (lf 100344827885064449117683724) (lf 9372081028500401651824) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 1071934784022380558) (lf 15906726059) (lf 15906726059)) (lf 3195197)))) (node (node (node (node (lf 1335435) (lf 3375437) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 8264916043329066860560) (lf 26941055131685) (lf 26941055131685)) (node (lf 12322920481182758551622) (lf 950356287794053132) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507057873069) (lf 882786896194338836) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624254603) (lf 3441021) (lf 13624254603) (lf 13624254603)) (node (lf 4362477585) (lf 8265042148516679974936) (lf 4362477585) (lf 4362477585)) (node (lf 1827033) (lf 1044951123838697520) (lf 1827033) (lf 1827033)) (node (lf 132506990739632) (lf 130852622024784) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 97316511015053) (lf 864785697394393132) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091053) (lf 9150593961442522431532) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 8707601867903835865096) (lf 8389369933) (lf 8389369933)) (node (lf 8389615723) (lf 1062942977796210730) (lf 8389615723) (lf 8389615723))) (node (node (lf 4093812749) (lf 1144026468625399884) (lf 4093812749) (lf 4093812749)) (node (lf 15503777927) (lf 8855365009061525962828) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 9395650572) (lf 7047274535) (lf 7047274535)) (node (lf 3440913) (lf 15972810832) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074084997) (lf 3539287) (lf 11074084997) (lf 11074084997)) (node (lf 33538124849165) (lf 8265042144118633463824) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523155985) (lf 1004406080526581774) (lf 44535523155985) (lf 44535523155985)) (node (lf 8855504637150434525356) (lf 91270202933286) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 81000834017446539126980612) (lf 864780748316999696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686353) (lf 9371873814539030609944) (lf 16174686353) (lf 16174686353)) (node (lf 5973385289) (lf 12617146428) (lf 5973385289) (lf 5973385289)) (node (lf 139104933028083) (lf 6936768495413189017636) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 900825489529700416) (lf 3422724115) (lf 3422724115)) (node (lf 35738356228145) (lf 9371846814931498893376) (lf 35738356228145) (lf 35738356228145)) (node (lf 193520556802128) (lf 9127264264) (lf 193520556802128) (lf 193520556802128)) (node (lf 14020088513050675347548) (lf 103365904662576) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 123156108083344) (lf 1117009263874179107) (lf 123156108083344) (lf 123156108083344)) (node (lf 128106595131529) (lf 8265096221399022469198) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040712) (lf 129751768203276) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490077))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (node (lf 8707655931444491223180) (lf 9298113855443775946768) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192721) (lf 1310803) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773485263) (lf 96767761121328) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5301739535) (lf 1116999919636250640) (lf 5301739535) (lf 5301739535)) (node (lf 12819161239) (lf 7379562415175108132908) (lf 12819161239) (lf 12819161239)) (node (lf 16711885001) (lf 15973736558) (lf 16711885001) (lf 16711885001)) (node (lf 8121147507) (lf 11006509092) (lf 8121147507) (lf 8121147507))) (node (node (lf 14295441557) (lf 1080969474624847936) (lf 14295441557) (lf 14295441557)) (node (lf 1614019) (lf 9150539929242110165056) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 6936615359831718608908) (lf 1876131) (lf 1876131)) (node (lf 1720444884832141374) (lf 12616958002) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1417381) (lf 1117015865977405536) (lf 1417381) (lf 1417381)) (node (lf 15772246155) (lf 9372026969911710318676) (lf 15772246155) (lf 15772246155)) (node (lf 16712081641) (lf 6936768483318561112078) (lf 16712081641) (lf 16712081641)) (lf 3326247))) (node (node (node (lf 84122371432581) (lf 3195253) (lf 84122371432581) (lf 84122371432581)) (node (lf 7449436199) (lf 7822194189957278826520) (lf 7449436199) (lf 7449436199)) (node (lf 9003002018649834406084) (lf 1004399485067329574) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722499121) (lf 129753110380600) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9346855575561) (lf 954870333587488792) (lf 9346855575561) (lf 9346855575561)) (node (lf 137451705696426) (lf 8855355984270085161004) (lf 137451705696426) (lf 137451705696426)) (node (lf 1826971) (lf 765699906710355976) (lf 1826971) (lf 1826971)) (node (lf 66528440295481) (lf 792726998274670634) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10330573011789929414664) (lf 1117002671837872200) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 125908377247941) (lf 9150503904843137646664) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 7231862344203410636812) (lf 7315693605) (lf 7315693605)) (node (lf 3260675) (lf 8781695117560772362300) (lf 3260675) (lf 3260675))) (node (node (lf 11879620745) (lf 1144052852273938499) (lf 11879620745) (lf 11879620745)) (node (lf 130305886871749) (lf 1004380791356112904) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 134149948997646) (lf 16846250155) (lf 16846250155)) (lf 3408193))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127555161342116) (lf 7822104113566684741648) (lf 127555161342116) (lf 127555161342116)) (node (lf 130305886822541) (lf 1004406080123928584) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 882793497827508244) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268844169) (lf 3375481) (lf 10268844169) (lf 10268844169)) (node (lf 7449600039) (lf 9371720692151699734552) (lf 7449600039) (lf 7449600039)) (node (lf 729159) (lf 1004410480452206634) (lf 729159) (lf 729159)) (node (lf 13577312605488242360368) (lf 1062952876890751036) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 44533509398543) (lf 1080971123154092056) (lf 44533509398543) (lf 44533509398543)) (node (lf 1548349) (lf 8265069181109560524844) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 87970057682952) (lf 1663131) (lf 1663131)) (node (lf 13872496543862660726840) (lf 11408965674) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88520954929289) (lf 954875282128011340) (lf 88520954929289) (lf 88520954929289)) (node (lf 8412670170696942895236) (lf 8855392028460266979400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 6936723446222775697420) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 134153036005436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 7379562399781945344016) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813078204559) (lf 122604942393356) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057823949) (lf 130851816718356) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (node (lf 62125695672337) (lf 7822338305145354944536) (lf 62125695672337) (lf 62125695672337)) (node (lf 2023635) (lf 14161412144) (lf 2023635) (lf 2023635)) (node (lf 16846332147) (lf 15570567272) (lf 16846332147) (lf 16846332147))) (node (node (lf 97316510998665) (lf 927836086473351212) (lf 97316510998665) (lf 97316510998665)) (node (lf 1564735) (lf 9372026947921477763116) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 7231889363602151653384) (lf 16980386013) (lf 16980386013)) (node (lf 16980599019) (lf 129753781469226) (lf 16980599019) (lf 16980599019))) (node (node (lf 1279072875734794252) (lf 1117005970372755534) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 57729796874309) (lf 9371900864724097204300) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 8707709956493916209164) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 134156257230956) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 8855355968876922372112) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412305) (lf 1004399483859370004) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826572574799) (lf 1098969579281874982) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112709673787525) (lf 918841536031588368) (lf 112709673787525) (lf 112709673787525)) (node (lf 1378164161560985618) (lf 9371900836136794882072) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 6510288921) (lf 129757338239056) (lf 6510288921) (lf 6510288921)) (node (lf 139104933028069) (lf 846766893926121508) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1677893651) (lf 918839882200670272) (lf 1677893651) (lf 1677893651)) (node (lf 1441187618913452080) (lf 9150503900445091135552) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 123709958095008) (lf 8781496930589865377800) (lf 123709958095008) (lf 123709958095008)) (node (lf 139105067245805) (lf 107763951239216) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 303139) (lf 1135023665269669972) (lf 303139) (lf 303139)) (node (lf 1044953874296258696) (lf 8855446074954330406990) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789404873) (lf 792721504877281294) (lf 132506789404873) (lf 132506789404873)) (lf 3473695))) (node (node (node (lf 9739988966106397196292) (lf 3342697) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228259883) (lf 9371954874934276915216) (lf 4228259883) (lf 4228259883)) (node (lf 1990867) (lf 950356289404665892) (lf 1990867) (lf 1990867)) (node (lf 1144046262788374734) (lf 1071953479075741744) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 5301723143) (lf 1144003925214478352) (lf 5301723143) (lf 5301723143)) (node (lf 16510140566) (lf 8855301941074556616748) (lf 16510140566) (lf 16510140566)) (node (lf 680011) (lf 7231754255613330292744) (lf 680011) (lf 680011)) (node (lf 16712130803) (lf 134151425392676) (lf 16712130803) (lf 16712130803))) (node (node (lf 188435) (lf 1116998268757762112) (lf 188435) (lf 188435)) (node (lf 55531042054213) (lf 9298167925027583557696) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925315) (lf 765699906978791436) (lf 1925315) (lf 1925315)) (node (lf 140204310388927) (lf 655416) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1368103) (lf 1144037459110920259) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 9298240000213807661152) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255283307) (lf 8560136005003482988558) (lf 8255283307) (lf 8255283307)) (lf 3227955)))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 127555161325704) (lf 9297843639466133225488) (lf 127555161325704) (lf 127555161325704)) (node (lf 1062962225558880396) (lf 1004380791624548364) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110016824881924623630630988) (lf 1071944682177413140) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7379382255801213173892) (lf 3506553) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11142328850567661961230) (lf 7822284261949826400280) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 974931) (lf 14161362986) (lf 974931) (lf 974931)) (node (lf 132507192074417) (lf 107762877595716) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 44533509398537) (lf 1134990677303123992) (lf 44533509398537) (lf 44533509398537)) (node (lf 8389107757) (lf 9371873825534146887724) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 1098966279136378888) (lf 6510321749) (lf 6510321749)) (node (lf 136905708437720) (lf 8707709972986590625834) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7969714099905612644488) (lf 1080976073842098252) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 6912811079) (lf 9150593976835685220424) (lf 6912811079) (lf 6912811079)) (node (lf 15906676933) (lf 8707628891700623392780) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 127556503011396) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 8265006115321614434320) (lf 59926403964941) (lf 59926403964941)) (node (lf 999912930287337614) (lf 14966423564) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 132507057627309) (lf 846766900637040676) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5167489035) (lf 3539327) (lf 5167489035) (lf 5167489035)) (node (lf 11879686289) (lf 9298077831044803428376) (lf 11879686289) (lf 11879686289)) (node (lf 1826967) (lf 1826872) (lf 1826967) (lf 1826967)) (node (lf 68727597867093) (lf 6936723459416915230756) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 720655664502898824) (lf 1080971124496269356) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1040447) (lf 7527172407557188288576) (lf 1040447) (lf 1040447)) (node (lf 1843423) (lf 6936768480020026228744) (lf 1843423) (lf 1843423)) (node (lf 2089211) (lf 11811569712) (lf 2089211) (lf 2089211))) (node (node (lf 157234323701774) (lf 1008922875703066708) (lf 157234323701774) (lf 157234323701774)) (node (lf 99135754527527676485877828) (lf 9371954907919625748556) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 8707745985290935238668) (lf 15503777959) (lf 15503777959)) (lf 3424537))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 130303739125901) (lf 8265069165716397735952) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388905489) (lf 122606956314666) (lf 44535388905489) (lf 44535388905489)) (node (lf 8523735143) (lf 846770199171924010) (lf 8523735143) (lf 8523735143))) (node (node (lf 918813498284261508) (lf 1008885487811190800) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16443220117) (lf 9371954879332323426328) (lf 16443220117) (lf 16443220117)) (node (lf 15101272277) (lf 680016) (lf 15101272277) (lf 15101272277)) (node (lf 16712114389) (lf 8560136017098110894116) (lf 16712114389) (lf 16712114389))) (node (node (lf 5704425477) (lf 954868679756480547) (lf 5704425477) (lf 5704425477)) (node (lf 869299194305052832) (lf 8265069192104676802624) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 942183) (lf 1062924286098538504) (lf 942183) (lf 942183)) (node (lf 1139548161054703804) (lf 11811815472) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1368227) (lf 1144030864524427348) (lf 1368227) (lf 1368227)) (node (lf 5167996939) (lf 9372081009808703979598) (lf 5167996939) (lf 5167996939)) (node (lf 15638257865) (lf 1062937482520002574) (lf 15638257865) (lf 15638257865)) (lf 3195173))) (node (node (node (lf 9740205143287027277828) (lf 3342701) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3288653839) (lf 9298275985030361579536) (lf 3288653839) (lf 3288653839)) (node (lf 102762974726248130400632900) (lf 116009483239460) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946281) (lf 10738073650) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79174434898054) (lf 774702703288090648) (lf 79174434898054) (lf 79174434898054)) (node (lf 1405189058732695576) (lf 7822320301741961707564) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1827037) (lf 720654014831771656) (lf 1827037) (lf 1827037)) (node (lf 17114783987) (lf 96768163708966) (lf 17114783987) (lf 17114783987))) (node (node (lf 1253527) (lf 1144019869408149568) (lf 1253527) (lf 1253527)) (node (lf 97926681115941660810297348) (lf 9372026958916594040896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 87970326118412) (lf 1876069) (lf 1876069)) (node (lf 1148553160883421374) (lf 8707746011679214305340) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 15503515783) (lf 1135039060579942512) (lf 15503515783) (lf 15503515783)) (node (lf 59928551661581) (lf 9372081019704308629600) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 882783597659455502) (lf 16040960235) (lf 16040960235)) (lf 3178809)))) (node (node (node (node (lf 1335431) (lf 3424585) (lf 1335431) (lf 1335431)) (node (lf 15771984011) (lf 7527046280379342618640) (lf 15771984011) (lf 15771984011)) (node (lf 1695823) (lf 1004392886252634124) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623227781164) (lf 6936741465019331723284) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 9597722763) (lf 3375485) (lf 9597722763) (lf 9597722763)) (node (lf 4362477613) (lf 9298023787849274884120) (lf 4362477613) (lf 4362477613)) (node (lf 974871) (lf 950367285326413872) (lf 974871) (lf 974871)) (node (lf 1085498367919587504) (lf 13154648132) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10035389090457605750792) (lf 1143997876692082712) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16980123837) (lf 9298113870836938735660) (lf 16980123837) (lf 16980123837)) (node (lf 6241820749) (lf 6936714436824497684488) (lf 6241820749) (lf 6241820749)) (node (lf 2056315) (lf 8560172049193664806954) (lf 2056315) (lf 2056315))) (node (node (lf 972865490711117960) (lf 1135019269370642508) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 13490512007) (lf 9372081006510169096264) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 8560081960708442816524) (lf 15369543845) (lf 15369543845)) (node (lf 3244301) (lf 1062977062656868432) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350157) (lf 9371810759746200797200) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523156041) (lf 1004399483456716814) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127393965) (lf 11007164452) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 42334217707533) (lf 774708755769425936) (lf 42334217707533) (lf 42334217707533)) (node (lf 132503030833297) (lf 8855364980474223640600) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002143725928598) (lf 1062965523153518652) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13724918087124272316500) (lf 8560054952304818077732) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 792721505079361672) (lf 1135001672419401772) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 2089151) (lf 8855337980866691924032) (lf 2089151) (lf 2089151)) (node (lf 1585320401323098192) (lf 8707655911099364409352) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 68727732084797) (lf 8560136023695180660784) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 123708011454617) (lf 1080980469741125716) (lf 123708011454617) (lf 123708011454617)) (node (lf 99135754527527676485861384) (lf 9298276018015710412876) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500738633) (lf 9395896332) (lf 66527500738633) (lf 66527500738633)) (lf 3391773))) (node (node (node (lf 13355786375) (lf 3228003) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 8265096187314162008080) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 122608164274236) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 1098971778305130538) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918828891648401540) (lf 1080971122617221136) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16376103060) (lf 9298275989428408090648) (lf 16376103060) (lf 16376103060)) (node (lf 15101272265) (lf 1071986468652433516) (lf 15101272265) (lf 15101272265)) (node (lf 16443547861) (lf 8560172045895129923620) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295408787) (lf 1008911880586788928) (lf 14295408787) (lf 14295408787)) (node (lf 106115489988768) (lf 9371873836529263165504) (lf 106115489988768) (lf 106115489988768)) (node (lf 1925349) (lf 720654015100207116) (lf 1925349) (lf 1925349)) (node (lf 1139544861982818492) (lf 129754184122416) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1315106069726666786) (lf 1117015860944044067) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 13758980235) (lf 9371954912317672259668) (lf 13758980235) (lf 13758980235)) (node (lf 16712016101) (lf 6936714440123032567822) (lf 16712016101) (lf 16712016101)) (lf 3326245))) (node (node (node (lf 10268778631) (lf 3482023) (lf 10268778631) (lf 10268778631)) (node (lf 7449485327) (lf 7379472332187444281368) (lf 7449485327) (lf 7449485327)) (node (lf 134704738771141) (lf 14161313828) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856716849) (lf 107762877497400) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 113259362508934) (lf 900827138058944536) (lf 113259362508934) (lf 113259362508934)) (node (lf 12819194011) (lf 9371846803936382615596) (lf 12819194011) (lf 12819194011)) (node (lf 1810587) (lf 720657313366704136) (lf 1810587) (lf 1810587)) (node (lf 2023655) (lf 1071947978161913894) (lf 2023655) (lf 2023655))) (node (node (lf 31337759301641) (lf 954873085252239432) (lf 31337759301641) (lf 31337759301641)) (node (lf 125908377215173) (lf 7822338331533634011208) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 6272631652368769122316) (lf 7047258149) (lf 7047258149)) (node (lf 3195139) (lf 1071960072789819452) (lf 3195139) (lf 3195139))) (node (node (lf 11879637129) (lf 1144050657881211000) (lf 11879637129) (lf 11879637129)) (node (lf 100344827939109294114947084) (lf 9372081032898448162936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846282987) (lf 9530114062) (lf 16846282987) (lf 16846282987)) (lf 3244349)))) (node (node (node (node (lf 1597579) (lf 3391821) (lf 1597579) (lf 1597579)) (node (lf 33538393350187) (lf 8855211853688846254096) (lf 33538393350187) (lf 33538393350187)) (node (lf 12322785372643846045710) (lf 1004399483322499084) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 139104127639757) (lf 9002893894868871446548) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10403045515) (lf 3506557) (lf 10403045515) (lf 10403045515)) (node (lf 7583834161) (lf 8855337958876459368472) (lf 7583834161) (lf 7583834161)) (node (lf 1777863) (lf 1044957720908464176) (lf 1777863) (lf 1777863)) (node (lf 1990771) (lf 134151156957264) (lf 1990771) (lf 1990771))) (node (node (lf 88520417992841) (lf 864785690951942188) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953559213) (lf 9298167914032467279916) (lf 12953559213) (lf 12953559213)) (node (lf 761933) (lf 90169080578056) (lf 761933) (lf 761933)) (node (lf 8523833459) (lf 1071950177185169450) (lf 8523833459) (lf 8523833459))) (node (node (lf 156134677839884) (lf 954876383787122766) (lf 156134677839884) (lf 156134677839884)) (node (lf 8486430125394151096454) (lf 8265096220299510841420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 9395699724) (lf 7449927719) (lf 7449927719)) (node (lf 3457297) (lf 16375513168) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723173) (lf 8855337954478412857360) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750412361) (lf 78070896263182) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368015970476) (lf 91270202982438) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 95117487743115) (lf 864770297789153296) (lf 95117487743115) (lf 95117487743115)) (node (lf 132504104607889) (lf 8265096191712208519192) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901717) (lf 14161510460) (lf 8120901717) (lf 8120901717)) (node (lf 16712114419) (lf 792723699739787300) (lf 16712114419) (lf 16712114419))) (node (node (lf 3422740499) (lf 900825483422752832) (lf 3422740499) (lf 3422740499)) (node (lf 35738222010417) (lf 7600977398250670227520) (lf 35738222010417) (lf 35738222010417)) (node (lf 193520556769360) (lf 7231970428395444469768) (lf 193520556769360) (lf 193520556769360)) (node (lf 14020088513050675347516) (lf 104465416306736) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 123158188531864) (lf 1117009266760155220) (lf 123158188531864) (lf 123158188531864)) (node (lf 1044953874296258756) (lf 8855392031758801862734) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282196222757368004680) (lf 130851279847436) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3522845))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488486540) (lf 9371900831738748370960) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553901283135817486237712) (lf 1728672) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203773452495) (lf 846773497706807344) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5301739535) (lf 1134996725959720976) (lf 5301739535) (lf 5301739535)) (node (lf 16577454247) (lf 7527136367765052981292) (lf 16577454247) (lf 16577454247)) (node (lf 14564270233) (lf 16376389748) (lf 14564270233) (lf 14564270233)) (node (lf 8523817079) (lf 8707908128071660404772) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295408773) (lf 1080969471201927232) (lf 14295408773) (lf 14295408773)) (node (lf 1630403) (lf 9298113881832055013440) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 639588118269378572) (lf 1925351) (lf 1925351)) (node (lf 1720444884832075838) (lf 1062952873400696888) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1351813) (lf 1135030262339436640) (lf 1351813) (lf 1351813)) (node (lf 8634004080183119200394) (lf 9298276022413756923988) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175145161) (lf 792711605111881742) (lf 16175145161) (lf 16175145161)) (lf 3457327))) (node (node (node (lf 9731907717) (lf 3277173) (lf 9731907717) (lf 9731907717)) (node (lf 4228210703) (lf 8264916047727113371672) (lf 4228210703) (lf 4228210703)) (node (lf 8117540287063797563540) (lf 1004406082137194534) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129454063665) (lf 1310776) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26939175854093) (lf 1008913529116033048) (lf 26939175854093) (lf 26939175854093)) (node (lf 137451705696410) (lf 9150503889449974857772) (lf 137451705696410) (lf 137451705696410)) (node (lf 1728715) (lf 792721504474628104) (lf 1728715) (lf 1728715)) (node (lf 66528306077753) (lf 8560081977201117233194) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330573028832560988180) (lf 1135017070347386952) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 117111747289221) (lf 9298077857433082495048) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 738667310071709708) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 127555966140476) (lf 3285391) (lf 3285391))) (node (node (lf 15637815461) (lf 1144052856904466556) (lf 15637815461) (lf 15637815461)) (node (lf 112713566560397) (lf 122606285029384) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 747685509006147604) (lf 15772246187) (lf 15772246187)) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p36420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x181c2dc8fa0a1571d74855853aa24705742405121865e426229bc4c308ae14da88fc4670a15341e0328d06a23b124c1da50f3862e43ca88dc49502f94466032817ca22f130c22c8538a22b14ac240484f8a2a42723e0c7fb1002229442887c1109e432686481aaa2270cb4324829f22230d0c3fd910f914a1f0445181ab092e1d82886c153004540f6231903ca21742740b2910990a606ac3e5c8050f95441e2928542a20b136483451038e5243da880c4e120d143fe2848750a1fb1454263909d02fe212c3d7c88d0f5d43ee3038fa6a1f31bac373856ca0c7418c0d550f786361d4287ac52721e71ca43a850f18f8206aa82fd05f114543be32d842ca17b42f43e050ed8e5a1cac2b650eb88ce1cac35450b38f9242cc1a150e988c614a424050e788c61202872c37308f9438e1e9840ca1c3200486fd06d035943762c2863aa1b702ac09650d988c611f286bc851109d43562f7868b2081434e3db87aca1a3059482a81aaa19f3ee40bf50cd8a4e1d42839c5d120e5432e06980b51b554326245853aa18f1afc366856ca18b0a7c1a250c3829a41de2309076a183194c32b856ca17f13840c850bd914a211a85dc53b108e42e645287c1114641fa85bc4e120e142062909080a10b13042309084a16b213c859c851100142c60a282d2a15f13742ed8712a10f421c41850ad86620d4a855c8472153229445150a782de0b92852c0fd0341428e39490a18a5a18ac3a9509f908e3eb2840c32d21014276263853aa1371d7445188a50ff60d0284cc6490ebd425e424853aa0f314bc83c509587260f1a849c89b1131338605a806519c142461db908f9062205644d881490672234419508d8a36118425d847321173f7c7d650898e3241643ae8899210f226c453508588e605fc841c83111361eb2840c71920b2226444d87c3114e41fe7e481aaa0fb1cbc374853306661daa83dc83111361f0a83cc4d920cd41de2399075906622343dc81a29fa71d0429d8fd3113141ce37485330b8a15b439686530ed141c60b78190a0df1aac3a046c78d7a1b1c2b6506d90a21f22835c327035541a6376870e8f6f226c3db50678a4e1512832c4b50e1d223e4278851111d418e1a090618f82417e45287faa0bb05bc37a82e4a0b714cc374876aa0b31c643a05057853e39a282ac1a320a71f0445287b48c8714bc32150518d9e134c38741d9806e0762827c52906e611fa826c2eb099a0602825c3db1f7d16be04d90068b5b16bc2d684b6a09317ec33150478e5e1bd43b5504581360332821c7b30f9941062c2863ca03b04740665017a02e1f3a06bc5ab0cc5034e069800b01ad1f4680e87d09fef127c2508ff6a07f1684331503d8a46120281dc6ed09ba178438850398142086281bc50b1f560ffc06a480f908a203a81ac7d90f99102620084090a1540ce1ca83c68c2319bc3085031872e008a817c35b08da0dba816c1c70b02075a7f2c4d1096d220e0248fe48f0f1ad438ac78711051c3638684a10e29218e4428862a05717bc31d5029833606640114795912a1e52813c52d0ea1409619a86628ee71dcc003502383320bfa810c1c905891dde3bb8006a03f164431d501d910a1fda1c4c35d080e0e221b8c35b0afe11b41b847a58f4a22143cb501b89a212023f2c40307fa142a3d9c8930fc91e2e3c587b2a03314142084881882a2202308c5e50b3618443abc55310d2224c42a474f8e9e13d43ab487f86ba0e22403c05f096d1dd6438887e858f04f435181cb100e1dd43f282c6a02f22543f0486f8f0e21ba3ecc8930fb14056434861290bb154c3c3885ca02718e4808c5f10be6142a807c5f504311fa609e82c28e971d2c31d477f8efe1fa2806c7e511261fba3d3c35d0096165c1c2478386ba012c2cb8386882b1e0c3d343c983960f2400282c6881f1054279840ea0170f5c2084799908a1e62405c885101540264368857910a1f423bdc77b10ae154a803c5fb0431190e29184cf0a8518fe31f85570c8540163cd9003914a1f02800c5890bc503de24c87c5111a20ea07ac0f5002603da7ffcd3d07563e526aac5e303fe16141304d3d9a7a1bfc6aa4ffd8ada196431e4ffb8b563fe62f7866a9fef14bc3b485050859206643b88189feb14bc26b85429fe70a8414c8ae69fe314bc26c85449f8b14bc7e24fef819e14940e04fc18a623f027f6c09b048e03321ddc3bb077212da7f5c5fb0cc917f62fe82189fd30c0c7f3c7330e6215b21e4c59d03d10f0e1e4849f07853f961ae847b0b260e222fcc5f90bee142a7f1c4df03253f8626f81949fbf21242e1c89b106117062e1854b0b813f7628d84711fb706847ecc833111a1ee27ebc515034214e47eac7b71fa7226c4244fd1879a0fca414c3db08691e263c488289f9f135c2978fbf09e615027e6c4d707263efc7e183c707b216842ef86629f9705740c94fc9892e1d727e3c53107263f161e9842e9f8714bc7e0c39308653efe1c9852f085d1db6397876c9f7b14bc29285409f771ca43aa466987a6102a333c6690abe199a7dcc7c1114a1eaa7dbc4e103290bf63ae81978f922144456418d832e128c0c642fb85fa142417d4fb58b0e178a7d9c61f0c6215b2310c6210c6615b27d8c08d07893ebe33a86711ef53eb625d850f0a753eae04c809d0a153ea60e381d89afb35f4017802919cd35f66be80251a31) (ReplayFast.packedGroup 6 0x42067ee8ffd95ca3fce26c8fbc9fbb14d40df4fcb8bc20f0a452c7192241226e0f081df10fd1de63bc8796912b0e4c1df489389a6228a442c52909a62212446c6cf0905222e01d803f08fd221636790d890fb0e4c1e0487782e2008a438c4e1241521ae2f78ffc90cf13848f9485b8a36430a42cc4611fb92156186908083b3160c0ec4851853a3fca3f4c1cb0fd10db626a8fca858b072c16242c983960b22161c1cb05850d6e1ad836c86df0d6c1b741d7838e075a239c46108e511be230846e88eb118423a41db838e076a0eac1c703a91ef642887bc8ef322143bc4777912a1dda422c89510f9202644a88088feb22543fa47cf912a1f3a421c89510d5208643b88208f3f21dc3cf4785911a1e1241dc88d1115206e44d881a903f226c40f47f9914a20ea1e8c7f907a121063fc886690231fe44084791908a1e423f9c8710fe520fe449883e8ee7224c3b9455390b2154a41fc8550aa520f642d855289db210c276483b907e13b240dc84109d9126641e84988f0b20ec24c43d190360f42003c785000d1df63be80068ef31de400341e98b3a07260e481e8a437131c29c50e589a214a4872447d8a5611f28ebc4e123ad48660dc854686e300d41b8503983a240e22d7c1d10b5d17f60e885fc8edb14cc3b648298a6220a21c0c35d07010e1e1ae83868d53119c354414388d2050a2a1c52f0a851216231848488ff118c23f448388c6120a1efc36107bd0e0e1ae8382870b0d741c2442f8a6210ba1cfc35f073d08660e88218886314c4218442d8a6210b2219c531086510d629884348ee314cc3b847698a661da27dbc16f1f6d1dae299876a8edf14cc3b7521789ae441a82dc72320b543ae19a91328ddf1bbc875521589ae3ef2839c5b30e19195e396872b0cae41cc863870ca25714cc8955213872a12da908c63f0c0e3aaa907c3d3082111f623186d108f948362988393096d482e0c8818d096a018c38885b3076d48261b192078c06103a883c52f220d48160b78fe2a407176c26e91d6a40320dc44f51ff8d561c3240ac38d1fa20ec440a881ea3fb1bb48f851fb88ae3a828fcc6ed214d47de3768710a3eb05bc0c951f38dd21c3c38986bf20e547c6355870ea3df423c1d751ed8c0e3e0a8abc4cd0a42455a451c5230a812266197916290631b7c38c8461097e1abc38188871112229444d88a3106222643ad846f0e7a191c1b186030c0e2b8456f91eb87a647a6292840aa3cf222438145498a5e15228f2c15d22c1478e0b281aaa3c3051487351df828a06428eec7270e4a15b240bc88d102d201631291dc8f7f20143df51dd8c3215b28edc5272271476645288a30eb9419e29790668fcf22143f350bba176122c2449162a3af1bb438951a1a342284a891c4d5224547564118812a3a7031c011447188c211c28e8c0b50349473e27f84b6a39b1edc3fe51cb8a4e15062978540a3930e341da51c790461e6a8b5c51f22d547160da8ff4a22b134c88a50778a3641da8e1c4e123831b2c83451bf839a0b528dec6e90e1d46ee0238160a37314b42958adf06ca2b8a8dbc45108ae111456f8add1f8e2b823c0c007108a1e0282ec33720b946d628a910aa2471b5489151b385f6066c803c1d1200d46c60b2817ea35f066c1eb850aa0d71b6c24b906b05c946b60558130a357289405a8b02a35305140d151a78dbe46968aa8aeca34711840a28472a3432b7c06980b508a635ba8cfc31b214144ae223845315c244ac56f519d8db6466e0b784b6a33302247f0c16f1fc143be1c990ee906f214441b47a1900a1e82411c8a51045465e394831b05fd465601c80cca01f074480751938a4e060e39486cb21ed05ee0c1848b02f546468548872a31f13940d1511588c64452872c46321c9463605a843d0229413e231904e90eb21dc43a5065894641922e2c6eb0b8a1c2a8c5c52d0e9911f61bb847ca037118c29586d5203544563649114a3131fec1a2512d898244b28c3c2891bc1448e231852b224546162968752a16b42d4894518391561f7e43b87dea30305340d1517f82ca0ca4831517d88c6448a8bdc6df0e320cac84d5179853a45de06d90e1a1c20d0a8bac52721e314bc26d8540a08f14cc82347c9865e036c87881af114a1f2442388510a7622b4272875ca2af11840a69156a2e71b1436b856ca2e3057c0ab8022a2df12cc25882e4a2db14ac3aa516b816a06828b4c3d30a1545562999154a157144c38c90aaa2cf14648a242e3866214bc82342e185c212d417151658f7a214444f51458e321b7c23084bf0d5e451288ed11d0e05458e17e81aaa2671bd4899516182de13540c851338a6644ca8afc33122bb0c4c1a9515b89ea13dc17f515988c2455e35784728903118c36a8480a2ab0cdc82351538a42133435790c2a2a306ac8a7d0610689151629784db0a89453682f8342a29703fc1a150db81b2436a8a4c33705c9451e0448fe08a8f14bc2a3514588e620c441b889b10a22224453889f22871c0c3ad866f0e7945062e18888a27f01f40388022a1131b7c8444fd3898a144c7e9513d88c20d94237513b91121c12379c6ef0de615b285ad0b5068944e629784d70a81200e4028802a26f22ac413c877104d44d60a686af210944ce391876aa26301940c0512f8daa14ac3a8512d829a05fa895c65b07260f4c2165129898a449e28a853aa24b)) (q (ReplayFast.packedGroup 6 0x191429d884721520cbc3af4fb982ca03747dc52e1812e034296fc6ab0d5e2ba496ec5dd0e194b6e1c680dd25b64a62841d08308e54b6e40b83b4a2370edc1da846d22354a5e06d8112a103137425984b5078a4204388448589961aac2428363076e4a5c1d852d983da1bdc2d852d7807e023a96ac0df02254b4e06d81a8a5a320843dd52cf8bc2175c1c252cd94ea130441991ff08e51d36394874ca5972b7c31f92c981a64b1630392c4a58f1cbc3b552c5816a36f2961c8270f8d4b0635591a2a57f1c643ad52bd892e1c1295dc50508224ae620592b7808a0e1a95ac04101994ace37886a8a56313ac3ad52af890206ea956c56d25570f6432a842ca55319542b652a78b661a5a952c7190dbe1d6a17ec0db065e0bf40d752a38076023a950c03908194a7e2b086d8a11f423c237529d82e2050a94dc0a1200d4a663e281a8a52f125437f8180a52b11b438152938dbe1d72948c6510ec1478635591e0a51f17e421483dea51b0e4c217528b86ca49da942c38b07264a12840c6ab21014a261eb840ca50f0e3420f5285a4962b82941c03f07054a06357911d8b724472939ca13058221447a751a58542045a8b9c58d0c7542061b1846e9147059491b46fb857a022c2ef8137026a0f0c02285d5812e0352240c5d515be45cc53a81650a3e120429391db24f62b7457485410996133c571814d0df64202240c481057a45cc53a816515d64a042918ae3114649cc57448a389020af42ea85dd0d361a74386858d0bde1902240c5d515be45cc240891d12422b9c226843b15ba2b8426b808b072642542f08ae9250a228c29391a515c61b54873917102e607ac0768060914745cc24085d515be2b9c2268add08762b8426b808b212a178457485d907260f04575928311462b8a43bc17310ed4a16075904aa50729d4235915310fe226c183804905a517568b985250baa151a935d06d035d48d6935882e8bab45cc2928a75123a248491a82bd24f62ba4266928115d618ac34e85410baa172426791dd15c642843a6814d060e1aac83b5281a2e649ec57482bd14ea05942a084cf15c649ce8ab92371fb620bc0319003235a06a291ad1730a4a49cc93d8ae9234a48d293dc4d90a8149ce9398ae122e61494940811b24f63f12940c3d30a4a1044206858f0c7617bc216927b893e15028d2ca75099a45cc0b286fb029a46940be4fdb8a4205347ed9156a4e745cc2408ae7088249be90a8adca2e712045729273057a45cc56f844b08722b74570808b0bbe42541e184d1037e04dc022887f0b2e083a8b9d273057a2b942408a7524f62b7421f8ae107a606fc937806322e62bac315852d08220464218865b15da49a619791b4a2e714541e984c7123a2484934853b028a05344238ae320064a042178431093e0e6432a917321d14a0606c927f82ca06a2937c515098e04d406c816524dd49f638c873ca4f749cc5728a750116177c1e1836306e62b8c28784c71f5a21242e19279829a11c293bc50f0d5e3eb493acfdf08dd49ce53a8ae5098e120457391b701b20594938c51524df14ec936c84724d7400c0d452698a26131c93480d902ca3ee60be8fb90351499e0459266a4d310c4322865b15da1c6429d8847109642a43d7875b092e05f2933c4dd0bc24252932c471212f170c84b5263a26e10721f8c36508e20fc4930c8211069497e23885c323df212429c48798a2e0d948f784708f131e2443c525d8dbe496e38c875ca4b3463c3a043a38f0a0e8c238525780c605f292ac6d50909494e2c983849c3b0d9470e525187a610b2927c5270a8d44ee3258422a10b1304357851908e642142e184972275493626c8548a02f3ea480b82aaa4970f3420f52418aee3ea2240c4811d4148b628786af0a723f7c2395133a11e0ec2839c6d521b13ff628f814d225a0d94839483d8f0220f2240ca751ffa2ba4266922d248206fc29381652266478c3e287af02fa05140a68ae3099e1202924c7a705b149069168ffd15d249040df5247a3c6491683688ad248719243b05241a46a1bee53a8165099a118428d814d234a44b48ed8add2266478c3e187cb0b8611c423983a30df61262899c327065e44cc576523f8dea1daa8d2c7ab2006469291ec66f083948ee2ef83c2a47316cc2dc83c315b948b67fe8ae914ea2bac91681bf02ca48d491bc4cd029a455c841d08302f948b65758a7500c63d9c0bc8177037e48b491ad23115c548ce04d80d4a45748ac381522d8a423ff45748a7522ae20bc41a8839200621d43df81a90356068406c8327015645bc0988295057a2b9c074828b15c21a147e2922ca463148c2678540a45f1b7c44cc719113148b63038adea35b03648d6522983021ebc914522b89260eba914c84b0a7d489e20e8ae0a44b1c8c3b45223879a1072910c1f505cd486e28a921aa1570c9c855521fa1b2439c0af8384a43b12c4389520b80920e127fecffd09a63f744518ae48ef31de405e51f387a610ba861c603082142061b2817d20e7420c2384ffda10229d4571814d0a3613047fe8adf2186022c56e836508e220d441c88190f16446c1d84ffd9ffa420453a8ae3029a146c260921b1092212c2e188170f5e11cc0be86ab092a40ec56e907307694206571806321022b7c861ca75029a146c26090c308e220bc8018165234b06ac19791a4a1870d8c1b28fcb15b9) (q (ReplayFast.packedGroup 6 0x107a42ec6ab0c561c76296874c8e370c6c3aa46e19fa61d1438d871d0dbb20fc80a45ed909620ec976400795ca0f140c5800703810e4642f85ba800f2b8c56e8481010e1a24575928115d21814003843f08962b8456f83d30c5614b420880e3823610ba003cae31f5a21242e18aeb01f6212c40b884720062b7428784bb090205d448f891b2276001c56f836508e20edc1d7814f029212541c881a900ce1e340708772800f3eb442588171076211c41190030a1e12ec230891f123618ac29691a7075e0d8c1b48367081e102c05583cb07a63f5c3fc8ae108da052420e841f01c6039c38185ed000e1b8436e885ca34f12541c681a915c203648f9513b89022bac15e80871092170c423882315ba2b8c2d9820f03be07841c3913b15be0d9423786ff1ec944ee2d982bd0902021c315852d08161a5c6a883cb07a619141d292268d1312040438fad109620ec25d92eb15d21abc93b91a70e060e9c1d58d5083170f1456e8ae515c6143c25d8ae7245a47c457485b90a6e21242e1913b1426062c0a2847106c60d948dc8adf0a6e213443a884b102e21243db88471046115c91c81a115c202ac1e984130c061a2408480ff076a1254938418b95ca2b8c1e28add15ce47c4574850f0a6e212c40b883b0b72062c22b84bb0902063403183b7076a124c381846d1c2544ee5728ae3078a2b7457391f115d248b497b814522754bde0c5875709014bce85e85388eaf021c0c646158eae1852978c7230dd21da2940c481010e4baa916c18b15ca0f1456e8ae708ae2b8c28784bb09022bac29b884b23e22ba49169281028a018c0c651f195ca0f1456e8ae703162b8c28785371092170c25d848109c21bb4939814523e211ca939d0b70901468e0438194871f1204238846f028a1aac438418b95ca0f1456e8ae715c60e3c0a2818b15d24bc40e0913b8976115c28785391092170c23891b906ca2b7c1b180fb22763f5c57080ab21c5062e5718ae50a1e0f1456e8ae708ae12ec29c88490b860e3c0a284730902062c8fe438f89020e3c0438ae5078a2b74573845724e50e3e9798ae5078a2b745738ae32346115c25d850f0a72212c40b88490b86207c2408175123e246c9758ae9071e2b7c97b8605893e12cc0c9438f8b720d941db847108de0ebc01381490d621ab41c8838f00ce1e343b9883f015e0f3c30283f6a5ef16e450984570976143c29c884d10ea0f84296913b15c20f4c216842f0c8a046c8618680a27716e422b84bb0a1e14e44258817108e208c2408175123e246c1c683af076a44ec1b4805101c6019c3c6878f0ee61e540a480bd1fad4bce24092f325eb021c0e043d187a2001a979d2eb25e32b945738aeb078a2b7422b8ae30976143c29c884b10762ba42dc86af25db469c38152eb890205bc93252e98bae15b2940c81710764a02957c163035149962708192a473036c89dc38d22750f161e285df090202345728ae324724abc0a29264a5a7177c15e83c3041e01242cb887ea4cb177c240808d0a1e12ec1e1836324c94abe2409285811a3f8a91cc4df09660f1a902c4b5032947fe24a841ea36f10e491143c58902137c571808d078a29d60b78194878b2b941e28a75234703ec0e04a7595ce29d457484bb0a1e14ec425883b0902023426f891d1242284c8d18445236e114457080d902362b7c1c9909507a649c4296842d0b66173c20884970e06187c7d986ab0dde198a8d1c481142629d457484bb0a1e14ec42485c3109a21d44238823011a05d48d1814508e611c47eb86b106c602ac01891ff15be0fbc24084df078248e4942868901b20a5409851ff87420f841ad8d5110221e4c03751a389024676046920494eb1204046850f0976178429d88490b8629d21e2c481011a137c572850f09762bac29d88491096170c41d91a315d21abc93b847306c605147f184a9095e12cc8ce83c4a34712040468ae50a1e12ec2f08a75a3fe468c53a43c5878a42062d9870294eb42047f1479d8bde18f2240d2af0f3a12049278aea89031e7495784810c862b8a240ca750902284c9698add00ca4ba44518ae8a5d31e74957924ca5a71e7495791a189ae1522895c5271fe9446e3db81a08f3b12045098ae50f3a2b8c976911b08b24bac2688adca23729d4572921b108e400c53a848125a6284a3cecae5255e1204509911b25da1e7422c844723422b74570862b0a5a3f1c1e984110816025c1ba80cc8f3b1e745748a75029a145426384811426486c424884b0b86205c3d7847322562b7403292e902f544ae53a921b10961ebc95785df225605ec966c6ff1d4d44ae53a84812256284a3ceca75029a14542408a13255e1774966879d1096486c88b844715ba468457084dd0c5614b41c98fc707a61a7420883c701b20a5405592ef80c60442969c16525a54bb65728ae70902284c22e92af1d4144ae90d88472006131c0b281a901fa3f5a88dca75029a2b9428a84c715d6446c895921b1092170c96fd2df08e5446e5758a75029a2b9428a84c70902284c573845d243648b4424884b15d2170c40b87af08e61aac81d8add00ca446c2d992cca5d71204509845908a6111c56e8adf15c2177c1b98894a5d31bfc88d52e786c60fca848c3650a2e424423852e58d5611ca971c045070944ae2408a130a261164229844715ba2b7c570912b07260f4c576842d0e32) (ReplayFast.packedGroup 6 0xbf492c87b1265e2c6a3d8c2fd000e1ec498ed30f15011ec692c930f0f614a0626e85db077d491e0de9235857e0d423d8c14d0a362c6c3d88fad263a212232bc6e90ed6195c3b747b18f622c8a7efc165245d1ec658d8b251f5a3f7c8ab42fd800e4c843d882fd21d62c6453e9193162a451636f8aff865e491a17eca7d02ca06e450d8b1705c62c6438c891d05fa2c523d8c00726421ec42938729062e0cc43a9919705f6029480747b1800e4c8428d846103721ec454282e3150e1c6457f8a83097e1b7c35792350a4a485453b85b90e06221c44487f90b86424c1e5846f0e7a0d8c301840a95ff13647de92348f63001c99081b90f62053428d81b90a5e2bfc8a289351272288c84186ab06260cc497582e105aa0b5c023816108d205040b885ad05fe07847f34aff83722bfc84190a58d560cc41899280a1070594260814d0a36420c239882f1072400c3df90a503512bfe510891d89b21bb4389833106260b840fc83508f63001c0b284c1029a146c48e933915fe2cb437a83350ed61dbc27a864522722bd422d80650b7205f43d587ad0f62400c3db88750352068407f8686a6730b8c512491d923a001a99bc4bd07e14b2683d8472a46b2804542866d0c7e4b2453c4aff82ca3f6c8ab923701fa48d248ec66d123a2ca45108b2b0e5e0ccc3b584a11f7a18fc06992c515fd247633684d920fa2cb47de863f2356034c48e8b02a66b010c06653338d5611cc998c82f20064b2a997c14d0a363eb442485c308e61aac0038331062e46ea996c3e50ff14cae0508022a65301ec011532786620d42992c28b0d054c762e184730d560cc4189931c8feb1fd4188501f8bea407a990d32103794c8e19790baa643001c98fc33106260ae41a8531d8dda4bac38882e103ea0b5298dc52725d6150298cc4f30a814c5e3d7817ca62b026c10c53138d221c32988c03f10fd4c3e0de82bf06620c4c1a8530d8b2a1b62985c2bb06a14c2607481a8a60f058c172530586c61032981c50f0a714c0632d842ca22f400c4239116a5ff42f47d652fd82ca4bee38c82fd8dbe0bf297cc2a101b6045a395c76b0ede46f4389872d0e5616842c3856ca5ef43b43b452ed8bfe029c10c52eb8946128419882e4a5bf03ec0de52cb865e478a8ddd19705ae0b540a091ba8bb3173c2ec856ca52f16342f7856ca5030d4417081f105a949ce39782fea4df42a445251438e321b7c8a152618bc21c4a92fc0dd0351496692c8a7d098e2c4292cc4c1097629fa8f8cfa9106320443eb465f8cbe19742b644818b1e0e121cfc39f096d001e0038831090246e626d8548a2830374943506988de49841fd4aed8a2e3f44930846e95d711bc574d1410e052b9e3da900310462b8e8ff81a890631204003917510612b7e8c6867307ed2b7606d81ac9427146c2388859105e03f43fbd00303591dee3bd87f69063001c91888309243057423f4831a0d220c42408007036a284c26d8fbd15be034c05a8921011a177c26d88510786220c302492195be2b8c56e83651b62164c1c048518bbe0f1a418c85115d22b8c0038aeb0a422b9c8aa8aed106224842dc926e92432b9c5758481000e06d49658a12923b181c6de4851890221441c7c6ed071d214683486ab15d612040038ae30a42136c4288aed0e3205bc48e8193028a2484239882f065e400c854906b0eb924862408007036a284c245848905f9247624080070dda05bc26d82e703f61c4a428c481000e06d450984db123a248437487130b9a175c8768769218e197416080f510a2036c6f0506995c62bac8dc8481000e136c83451b995d21abc2408007036a284c26d8fbd15be034c05a8dc0800f46e4240800709aa47c40ae8190a4733f5429d522da1ae14ea913c097019946e6003848123e205748dc51f182de12028dcc481000e135497a8192a34f12c41e3513b872610b284bc7b72126496273bc4eb07ed2b961e687f895c31b9c354491f808a0e0a25ac4b50321246e283841090e3011442ec593070d0f161c69222871f13840c5c5dd0e25001e0c583c515ba2b94571850f097612040038145071e2bac3708adf0c5614b442e84730b86212429c8459087e284c570866900920e1c2c48597010e0af4107485d95c60514370885d15bd1b8628784bb08960d9492f468981da008a2f6d09708e516d61c3858f08210e3e5718fad1092170c571850f028a12ec96f4007878a2b745728ae30a1e12ec2408007071e2b7c22583650a72212442585c3102e11bc2da8ae9031a018c1db86ff01060e0c73b45b595c60f1456e838f15be0d94572850f0976112c29c88490b8611bc355884b102e001c4388480871f001c1e28add15ca12041c784590eae284a1c7c38f0a5a062c3158007078a2b745728ae30a1e12ec2408539108e212442988230b861e842da846f06c619a4570838d031a018c8dc8a1325aa02ac89d84128b6b0e3c42e818a871f001c1e28add15ca2b8c28784bb15d60e3c56f844b06ca14e442485c3234e11ba1c7caeb078a2b745728ae3071e11643448a12871f2bac003818b078a2b745728ae3090249cc574818d2372284c24084bb0a1e14e442591a7031a205c03188490b8611cc1c7836710a61e8484983e10cda247c48d85ed0b6a1b840ce9296a373021c24051a789021abc85b8ae8871f11bc1c786af15d144ee1e5901581be)))) (q (q (ReplayFast.packedGroup 6 0x14c4002825b04b22ff404b803301f2300c02d826518012ff6298853317f63fec5fe8c3504ca30ca5fec26928412fee6458269188100ce2988cc4800b302466c8005049e30ac5fd85310a663fec60c826f181e028462240059812336414a943504aa086c131809b00661f343e787d90f661f8460380051816335c63f8c4117fa2ffc33e8ccc97ff036c1554bfd867e32b2002c09b0a6250bc0028c0104de2ff407a811b17fd00162fd85310a6619ac2cc942f18fe32041378c39039200141614c7f8a623112603c5311976301ca178c7f04de30f4622c05501f1302666c9435287231146434033838e07640ea81d7205a00cc2bb857d181131161278c45043614c41388277198e310c07a80fb191a0aaa663ccc7187a0cfc61d4cc78a6203d408d941b1899323633b8673198d321e66c826b287131ee2cd85bc84d714c4135827104ee31ec61a805b012e03e2622c1c704361f8c42b81d903aa075c01480330ade15dc2c0857d1812093c1358c87188a3234203847b26c130266048cd2a873336414a825504b209c413b8c192836303a66ccca9284e091c6174cc5823203d2624c6a5027e458a604cc0918923364662847b077950de29885330d16199aa1ac25518f150ce311856ca863016c174542f8a6214cca11c5fb2845095612a824b185d50b628a81a0a8570b2ca14425584aa30baa14c193037d4fa636793e8a60712ec981425584aa509e27e84fb060550961348c90a84716ac335542184de31eaa0fc8410fb9507601781d4a83714c4a0cc0a100b603e2a0bc4e10e25505616a847b05a5504e10e941180523ea202fc05f00b610baa07c5f5049240e2a06c57d281640268048612a71b166c2bb938d281700bc7d454098f4e0e1401f820ea80f20443c9540589b606d488354038ca21d7aa00c38d087e107a9ffc03902324eba5c1cb8316f610fc5ce4b838872112c5c153fd8bde18e29fdc4d30a561b2486c53f98cb20e64216437d8a520f4c313837d08150ef61de8589007e0e1a9f4c4e102ba43a49f48482a5ab10f496a53f788e63f648b55069897a41a29fac4c3087e14e29f9c141013e008a9f8c4c30a7d18462b88610a7df0adc34b53ed890e1254884d1090a714fae6c98ebd04823ce22ebc5d70e214fa6376816f0e22064c01f8589077a0e129f3c5f50b22093431e53e58496010c06a53e3824a10329f0c52b0a5a21fa9efc58f0b261d3a8f7c44b23dd4f769ee8f3d1d8a08f46cd53dda7ba3b541198daaa7bb08c411b8d84a7b74f6c7868ecf043a3cda9edd3db043e08c475b53db9d82089477f53d9a7b23aec6c8823d1e254f669e1822b044a36129e1d3c31da935fe6bf8ecd044e368a6bfc22b044a35fa9ebcf0b1b1a08f475a53bfa7ae4efc6c582291af54efe11793bea7af369c76882271e1d4f569ea822b047a3ae29eacd8f044a360a9e9c339056606cc17e53d1845e3dd29e7c11d085d4f36005801b02c14f2e04f80eea793007c00880d4a78f078436982d4a78b0ab41a847a18f42214a9e1cdab044e3c4a9e0c1b720cd4efe1208eb2a5e74bcc0d44fd59faa06929decd751d5608bc72c53bb80ee008a9dcc4c50a754ede21084e30a714ed62ef9094a767144429c53b1808a4ebe04b80cea75b026c06753ab839e073410453a9808e012c23f53a78ac6159c33253a5864e46d29aad35510914e8e18781a489cf1f1c41387c501ba0e343c284e7083d446e88d87c2a7431f0c05a851f223505fe266817ea73f13ac20e430189ea13dc180539d8012033a9cdc507073610ba9ccc3db0045413e268904ea72f13441e35395843217ec2fa8698a727157c2f152638082011423f47638ca20e341e692630ec53e8e2dc8fa280ff01fc0398022a723025c079538f811604d29c6c5bd271721043eb51ef86ca143c7e8881f23dd4e261cd80ed085d48ee045923a8bdb143c2f6483190620d6a9c3c52d0c6e1d4a9c2c5bd00d21e44432538381364e0601c80cea6ff0f34210537d8c5a1d4a9bdc6470ec148f606d82a102290fc622683cd247a0fc29bcc4bf09922a6a9bbc6511ba14dd63258bc4a6e714942a3537186ca3a5a9b7c5650c7941a628b836520d11e5e42b8796a6db18343a1536b8c5a098a9b2d36526da4dac77d823d1b114db610e82330462362a9b5c225044e364a9b2d3651d7a35e41158eb0a6cb4d946bb82371d654da610e823504623c3a9b3c22504523ce29b2c221043e35ea9b1c6491f114d76262935ca19f059486791e2a6c3012443f4fb980ca3ee29afc4e50a754d7625f84cd157d169628b84728b4716942d184b6a6b7143c23953598976130425e8a9ca6af2b0c2638bd2a6ab207c1fb5353844a08c4781532fa65e14e29a8c36508e14d3e9009058a69b0d94576534b849e403a9a4c2ad04c54d1e10a856ca61f117429e52fb898a3f5a7f0c51522523f540d147b1811a3f8217ec00705fa1ec4589930f25f64c6c00352fb83722c5c53e816514364d1458a82e325f62c629a2c4d90dda062a9a1c5db215e4d0638684b10d9a0f1c988d311077d4c3e9878b12a67f1b4c3a75339862e4c9a3d8c00726721ec295dd1db0a4e18ac95d90a0a67b02d41b28db0a67718ac334533986620c4c975915b0a814c76198831322b51ec617e80070f624c72997d1d9108d1ec6003930f0f614c86296862b081549660a690fc8f63) (ReplayFast.packedGroup 6 0x329605d88c692430d7426a89209947480439f4c9b8cc610b264ac663086932462848752991b192c32889f2991735fc9eb4c878022007c63280d483a7074c9df823f27a9320e17b850a99031ca43a94c7f89be0d741af85df1f6131f6299846506be31d637a919a98d331a421c844b12e931a64c1843f12e531961ae8361264131862888439079a4d549814c5b86ba0d7c04484df0781315e1ae83610a5a18ac2094c5386c20d7c9804c4f86ba0d7c9404c4d8a1e3f549814c4789c211941af86ed23353116124863c98870774156820e988325241b28954987b26744c0836513a530ee175817e98730b840f581ed20523f9c17f4c37863230ce0ee82d4985303ac1ed842e87e30e3428f84cb06ca05342388879105e208c1f84c138c8a4a9a601c52308fd11ee23d838690b7173497447458982216a2fbc5a10bee15b2395c4d90dd21caa39fc73f09ca1d12600c53d17fb42f40d64bfb98160cc400247d18f9622bc948459989ca442a019c033190632941418c36895f0e1c2054389808a163c1c44005867a001412a8007095e2fec2cc8c9518d2089411f8c831106328a2ccc33d000a095400384af17f61664636821f047231944418c748b330cf40028255000e12bc5fd8231043a2ff44418c84895f304c2578c39186512be60981df03c207340028255000e14bc60182d1284e16641ae87d1024a046c04d84af221a06fa3e8c1cd09f60d7425686a90fa217d46004599895a13ec16886a903c207340028255000e16643e885f51852007c600c56d03da3002614c005201d166624e82d109de43646098c0303c20014255812501360f049a585989827001412a8007067a314c62b8c13043e08e4627888318b5304e6298c57046e304a19ec33d284d2c2e58586511655305e5b9865116a50cf66058c0118c20d2c0028255000e07440f882d5180604a419e85f50432007c2c681ed057a15b4361863a980b03a43288c408fa330bc660824319b50cf66028c23182e08fc614425598c20cf412a87d0895f12ac25781eb00c130360e883029107026c9a5459989f213bc020859884ab09540948c0c867b095419c852f067a220c630433d84aa0ce4297833d05ea31846548c910382046c1348c4298570d1482f8760801f003c06a4c0d8672300a5feccb9192a08d46364599870e1662441c1290381166620580d484ab09546218c0d18c2220c19c833d09fa13ec2cc8c3d0a5e12bc24e82cb037e2ff40e04c0d98563182441cc611876095462185311106047c07a4883867214bc257849d037e064c16582cf181a31e46178cab19be009444181d4987709546158c3b09fa13ec61ec3032836300261dcc3b187a0cfc61b4c2b8672300c12a81231885307e09180f498371a8c16445999836166460f8c6904420bd46324c1f8466089c17a8c829837307c60b8231043a308c17a8c1a97f7166460f8c230462305a2ccc59918d208dc6364599846608f464a425598c209543e8859919520bd4a12425598c20ce412a8c610672300c19c8c611856311429784af093a03ec0df817503260b3c6178cdf18f230342c0802f17f6076a615c339188a300c0028c2b0a6214cc6178c7919ba3304668823d08322c3c15e8649161131160f88c00987314bc60c81c0986b13248f74c338a5e12bc24e9428985713ec27e8303285e3002602cc05048208f465c4599985e166419eccc319520cf46574c19810e06fa5fdc0510e9730ac3ea45998672300c07d812b17f630640178339000a3034028859900ce1e3c3e7941d03b60904113856f0aee160466d8c9119aa337c2fa86910e951666297859898571e440334bfb97f6330a60ccc79067214bc257849d2855303e3c887d49813157c31e4c0598da090c63a4bfb995e0cec66047e78fce0b123e8cc0919811a96351813d059109ae5ba865116a900ce1358bfa800b00cc18c80050156086c0ee9349055a09643528c0f18861f4413b8cdc8fa331e4a0e87d50f221e6401780ab0a5e329464a828918fa1f4460280fd00a2019c0ba8c53026206f23e8cca5005e07ec64f819d18a6311c0c4869b0fa1303ea0d80a118fe0812605c4fb09fa0bfa5c1c0fd00a2019a3e8c0910a6214bc3e880bd07c206f40458c9b0cea2e0c20c8bc68fa314bc96f46a5a86e50bc10340338d4a0774002821b0a6214cc2978c61180603ec15787d116d22d3c6548c79283a1f3c3f082ab0cda191c01947d18d4a14cc29887d116ae00140ee8c6118060abc07d821b195231e4a0e87cf0fc20aac336864b00651f463e88c078e32144c99147d1863200140ee86a50436330463c83110fa250725fcc6a30d691a963528caa91071a8c3e687b305891a9618c942718c20774002821b095a12bc16982d505ce0514a0d942f180603ec6038c6d17f230f4017941d01221f343ea87b30f320b1405e86a507c2147c0d188830f6a4cb46584c07980e3026657833f1951301e0ee8005043609246688c7919b633741f686710bca5032601c52f0381300625684af05cd07be0f782e697fb047c0c9459982ea06fa12ac52f02560702002c319000900ce3338cdc800b086c66c8c09000a50d401481d50f9a1f6412a80330a6214cc5fe85fb285e19ac2cc8c8117ff014c0e44bfd98123372019c29504b609642988bfd012e03e407a805b023631341328c4e800b302466c829504aa)) (q (ReplayFast.packedGroup 6 0xbac0b286431afe2e9a37dd1552422190ca69889d061a1beca1dd17914211bee37d923b01160af461b943b026d227656386af097e0c3428e944f08de20e441987bf113a069439f80bb07da2a1c18c8e82a423455432194fb02ca0bac1868d7f1d162f7418c9210a9f71be456a8ac729f3181c3578eab0aca3ab29d4c05b01dd498e93180ce809b0de4445926327520132a7bccd102c60ca414f90b3a16606aa7fbcff70cb613cc27a842d09621da2a7ac0ab026545fe186917e878b10dc1e254f3865203a414f90e0a9e30a7414f8a0aa9df1ecc3f454ed8dbe05942cc9162a9d71314a6e54df861a537aa2cc51928b153a6252850a80eb40c403a83c0a9cf0bac86754e58a4a47bc92854e3a052142aa70c097026d537e29081a2a9bb144c29d47898d0e1e2421154db86520a7c8a854d98a4a151295ec48b2579331e0748cc6a9af0ca40d64ae781ba0f3457381a4a9ab0ca40d54819889a2062a69c30d05d645faa68c4392495533e32d94c0a99b0d94a6548198a2e0d942dc8818a99712fc28b846ea993366c69c80fd1bc14ed604693b4a4271bdc90954c7a2462f5aa20c24b2881531606d832f0fed530e0ee82d2a9831bd4a5fc3370edd52f62c783809033132440c54bba06212daa3ac2b728e952e61c9928a86171474185936ca96f1b4c361856ca96b1aac301874ca9671d848c1828ea963132428b836508de1bfc1d7549d8726135c98883bf0b2652743aa4aeb897e2baaa57c5b324571aac3814fc38dbe42a43fb8fc30ec1206623788350b862064444922a8bff30dc53e43df8bfe0f7aa56c43d1fa152ae14e8114a9530cb492e54a78922206aa52c36300c621f28a0c44f079a450281ec4cf207921f626b887ca94705948a7503186be40c23c2c2151fd10e961d28784a943036c150879b0229527e0a28c02a6230e4c26b9311273152762c78585077d526e0319398a9331e543c754979d36515474c547185d6133436f832d28e13f0e06c86451f85495e0a292569fef196c7fb8540a92b01946765493843a3b52a48c5850bc5518e0ee82af28c5523e1e6908ea91b0a7c14b8b1aa91707749b554898d5e1d02039c0730045521e197925c91230cb436f88871122400c85488030ec20d14a42c2770359453e14e914e8c671b443198754a90716e42268686a9031c8c9be53c1887603a49e0407390ee07ac03980ed07360182a3fc08b078d51f632d8430a8a71554a29547b8ab6158c2f14c958ac60d7c2b38361192951e604b947780aa03baa3ac089026d4f7e9ef8380a8e7163462254718e0a221ca37d00323c551b60ee82daa8d7025c07754698aba15a431e5467899e40f49298c02a6df15649b7546584623b8aa31c07303d60812a30c1cd03a209621fdc20f0bb23ed21fac3f509c60feaa2fd0a9252551762dc8f98a8b7128425182e69f6b083c10285a71f69516625f9158a8af163c2f98638a8ab16142f194538abe18e2a28c4a109460b92a15c4a309420b9c947942aa89f2b1c1b28aa4a47f0cd491f4d0b9cfa38340bc8d0aa89b091ca20543b8b26011443f45658aca50eaa25c16524bd127624e850a8acb15642b28638a89312fc2648b84a88f4a3c89f4397872e0f1aa22c4d12769510e0318134a76710e49d952d381164b4aa20c09b01a11a260758688a78b1b7c19793c4a87f0f8c453543d81b204b2a1dc58d0db150e67898f0304623aeaa1ac7230ea53366298839319b150be15d8de0a85707ac011476d86661db2a14c61d0ad9509e06d8299022950967bc8f21045a3e6a93ec6af0c1a49f2a10c33306a1506e21c8b50a81b0e4c61443e3a126170c28e84bf0d5e11bc1f1908ea4eb112c1b292750a714f96198835105c207c416943e387c61cf29ebc1cd05a528fe2258a3ea78b16643ae4c2b853e1b7c324832b18554f06325937ea73f002400580eea733135c84a514f81b60ca48a781aea6f30f3406e81a926cf4b0c20f5361a0064d429abc32d20c539de2728e76a6ab1764994c4d707260efc1e3803f26514d4619691e2a69704543fb879aa6933b0c89a8f00a65b077410252e986be119425b40bf817e031401152df9136083a0b5c16b028512d625084b4a54f05b4030529187b602a2947c1cf05cd330e0b78cc303294a2e1e383c12503162443f4a4f88aa114421d8a4ea11f118428b881a80df423c1d7406d80da00040375091889a16e484852778dbe191c3b09273a26e4dfa8d1c16f234548060b68079031d47be24f8542a3d3145c9a851d1848250328d2c51f23a1466e261928a99a713cc6695091897a424243cc4bd10f145e61949178988b17d46225149863e4f1289ac21d26cd44369ae9356a1df12ec93b50bd866e49ca82fc515034511ee2c9847aa05b026c9f24ffb899a4de20ecc53321dd071e0e381d89807133c6014fe589b64f0223ec4d108f93ec6394831b225d35fe290913499bf191c9cf875e99bb1c6419690ba99b710cc218839b273130e60f081df187133662318fe499af10fc1c6841c99ab142c669c0a3251d334637a9148999b01948d24cc7879a5002655c35d06be13446554cc58d961d3a661c4a105cd32ee4918939132e182c4f749239246181c306892e9247263c30489229973229c849873c9963133c29190d899370d842b3835f0ac6326a657c35d06c247a2656c35d06be135c655c08b0781) (q (ReplayFast.packedGroup 6 0x5fc85e896b12da05d437c8b490f5a2db4a1e8b5f029a1594668914516e915960b981711c1a0c6415781dd186e02fc2b282629c1b001c31f80bb0c1638346b9804102c150f60bf90bd2a0a190c5b3522f90561f2c0d447ada17a05fca828b67169213340b2864316be05343d6817d00c60af47408137167602ac8bb47ad8a3e1eac3d690030f6e06a40d080d9015602ec09982b7000d42f6a89937302ca42f47ed923722ae02ac031882f200653d40d450bda17a544c917817f2a322d0430391a116821be459985b9089a525a8d9c823278142f6917816502fe54645ad91531fb648dc8ab830f0156018c417800720060abca1e81a88edf0cdc85e91b30edd546e2c7863aaa33190ca8952d183ba0abc1314e77861e02ec306951113fa4b4473b55118a425442a8bc5df28fd54561eb83d301f148be0b2817f2a26190c8aa922f16c23f6c91b82bd0156018c09b551382fe54140b29155245e2da2a88c30f0c1a27f48b28742aa0b54144278847215205fca89550582fe145442788490f6e05944239003035246d419395112a0a0abc003830f034605e468881f705c154460bf8515109e21243db95112a12059442390030352036442587af099a0604031812eaa1302ac0649508aa2354444278847215205fc8aa93c51695544e8aa93c516e9544626294dd108e400c0b281a901b221243db817f2a2239fc0458d1102f2417ca16830f0156001c157812ca8a7181ca8994531d55544e37c86070b723aaca488ea6aa2346d40bf91552a1e112c750550f865e2cf2a2aceab28aa3a9a62ecc5d2a1b1314a6e88472152208ca72950c98bb1314a6e88472152144c54c8c5d1d421b7c38c875b08721fe43228a8d079644eaa86c6f50ede191432d8a8d26ff10e4074937eaa1704d409780ab056e54260d29507861e001a973c3cd25cd54161398e68a9eb036409754e5864e0cdc8da925d15315366454883b0e054b7e04392dea88f0adc09b44b582de063425a9446a82749748439458a5bf0af409b51cda1ae4fd22b4c5690c75442e1bf840ca1230dcc2064e818116177c91d82bd25bd398636292b29497144c88549f980aa008a3d2c6af10310d9e1a191cd034905fe4fc832d02fe39fc3d291e5172e1ec41b384db20e229d48d1814500c653641c18e81149639841849091097e146c06d87f70f6a20bc8b584732a022c028bbc36510b142465c58ba501b602d4227934a9cc30cb48bb4a4b94822974525950309924244730885914d602ec1588a229d030cfc14b829d2a06288c18c8e8086cf1e943d891e51cfe0bac4fc832d0dbe05fc7468e73039631243f587b30efe1e443e694131cd25394a7a836701b61fdc417884722520c245ea9449163e146c0ee8c371c6e1aac0e3846e86cf1b7c53288e1148229742628fad0a1e211c42490a90b864a4c3b087210e3e193c2a986b106ce11baa7ac32d1d1a1b7c1a18e8b0ff60bd485487f71cb20a0c3b054e581f6021c6888cc300da07e40f88ea71c6e16dca0ec02903b5504e19f8e8b06320bd472c9413052e0a7451154138eae021c16782cb1a223ab471b858128251e9673f82eb13f20cb436f817f2a0a1e94a0e8a0f01b61fdc3fd87b506860c1c18481ad150a1f2c0ee88af05a61d840a286450ca245ac55d94e5155d50760bf8e7f05d61e94a8289f9065a1b7c3218ac5097e146ca7a830706122a140ee8c37055e0b4c71686ab1cb6051462484730f6620e43e687bf283a0682a7ac32d0686438488987fd01b22b4c3db82bd29ea0692a82ce7f05d627e419686df02fe2b343d28e692252211c85487f70ec2036c3248a0f057a2b4a3d2c17f1cfe0bac19f8e8b06321e92a81ca5d14820d9452555018d5630da0b5c19902d5537e13b876098930b0c62482c48b6b16d420652e5853a0a7c5354b97810605640c649f99cfe0bac4fc817f22aa2b6c3d884db23ca0ca45cb907123462f8c264814514e6146c06d9179035a0c243e18b2d0b864b9461b514ba97a3aaa41fc83f10f527f628f80bb034927e60bf89f922aa2fba4fcc4c502fe452c82e87b1172e47945f18fad1092170c42390030a1e27e44fe8e73065206ac0d6816702d20b0c3f580e10f02053c1b48470a29705fc8aa86fb15b51e9614b8a8482ff05fc62e94a9115e200c456906d114e424c3db8719065a0c3442a8521034a537c8a581ab23c606b440d83430d5e1d0c01680910476059c1f3841582a21e9405e417faa0210540bf91e52a062f5c25f86af061a41dc0a2875729f6299aa81d05d0829540626294dd10a6200c4239003082a05bc1868fe11d16051425a82e5064e0bd40d6834304d23962a7fc5e90c251bee19491b4882b1bec20a54438e72206a904c0d9288510560bf91551ce62b3c26294dd1092424c3db8513061a3f840d28e8b027a1fa4055802d06321fac54384150176054455886af21de45ee904873e8df70bac73f417fa37205fa185c213060505fe37d94a911521ebc18582eb02ca51c40bf917b0d56051418382d686174dcc185514b861a14840d2914b03590c2e37d94ff2952229c84987b70e32190c18554ff8d5e2152185caa70a3a0c2c53e830d034a0c643a183ed1d0553f616981dd058153ee18691788df74dcc37d521181ea374a3c4c64b0f110d160d7834501b20a5409a4d7f8166069244ec64529811bee8aa86fb1562) (ReplayFast.packedGroup 6 0x2b3c15e86df1cba224414b87052a0229faa83c4c902ca0e948679063028a05341838bd70daa0b5aa6fd129108e212c4299003215220ec4018329236a42d41a087f703560c2424b92bd0d5630dca6f8a86aa0b0a941928a7ea9f3058c66854f59d4e51eca72c729010e0c6ca2981f9198511ee024847aa9ab0a7c14b8a80a71f115c9c754cb86361dbe37a876ea96b1f041a154b188ae14faa4bc49f085d51d6734833f1d15514e8a38b97010e468ca15819b0606028404d812ca7df165c1c3454b8a962ffa9c7c84727e14d862938544a45b0cfc72d520788fe494c87351fb889652c28dbc38d27e2211c41191b6a09b48b440047078a5a032431b920e874b0bac0b284c90dbe4d841969163110e1eac8f184e90e0e41341d287c4a363400ca6a516da5663ecc3aa515181f219ac0749376a28f054c0b5454d89be056c026413f827e021c09f817501f606346888e7300da1e343c787b30f9e0b14161854d0d46000c0ed8ead05a238da896c7cf03b52ad611c83f6827f01d4927813e8acb1b5481e413f8aca04fc8968329228e2ad41848b8514fd451e14f8ac9052a0a5c53f81dd0116177c107512d827e0bac0b2856522aa0ca48a882eb099a059403a8295053e45b40458c5d247604dc06c81af0f8a1f2c41d87af115e46c40a2901b0712451c8968bd6a2db433c0a2814d20362f4255ac08b21c20d0c06c80e90ffa2ad43db8fc7026a2aa415789fd14fd45660a7883c868b1b04354413f868a159407d9129108e400c1948e7301163444036878d0f660b0c09f81aaa28f1b7c3b08c130e0d4316a5a86829c77036462ec2bd271d0d1626282eb02ca44a442587af0302018c4298803108e400c1948344953b1b548b645658aca317454e82eb02ca536c5c64c5d8aca1bec54f912910a6200c194829f06860c2453b8b85855e39a2444c329218915962b28889170a2a74175814d0652433a5c2cfad10a6200c42390a9170a0af48aa8aa5065e1b7c3fb876101b2191413b828305120d0c71d8e49061204cc09a8a77049e07ec9f74b859f5a212c3d7816505d644b2444c07511123ec45c24889831e1bec54d47ad861227f22b2c4c5099a2a7225ac16529a9063e7d8807580ea05fc2b28a97237215940bf8075152e05bc0c78b5f097e2d9c2878fad1092170c8a38b3b096a2db42dc8e7f1d4e1d5c8d182ed028a12843f8847308e248843e786b106d2076c71b44b582fe01d42b28a97031e2d7c5b38fad10921edc957942d01564b7a1f1c145015650b20c7c07502fe15948f28a9680eb0f8c3d6940502fe063c62e8b6300ea1abc8cc8b350b7212fc25a88890e061b7c82e8b6898bb0f8c03a84bf0d5e14640bf8fad21de21241b187b70b86424ca8491591aea0674903873e831f05fc1f18075031e1eb4a0284b5114e317225ad40512b212fc35785190b86424c8ac814520ba05ac5b484b520b203040ce8d74831f1abc28c818f1f59430e1e990c28f5b0f8c9b9817f0aca1eb45498075097e1abc28c83e31522537442487b70b86424ca8491591aea0674745873f0632182400347ad80ea0f8c2b2817f26e612fc3578519152253740c7d0ef10920d8c3db90932a12103c301862f2a0e1cfa03ac3e302fe01d4a0291e516b2131428994dd108e212480187b72a12063c5ad87ad23f62cca855d15516c11eb6044812f01b206a40b19146831f01d40b791e502fe0f8ca028b59098a537428988490f6e54240c78b33108e42a4801905d0f5a2d8483584b11d421c643ad843f0c8a49445a647ad82de41745b082e520d642aa0c7c8490f6e137c0c79475028a1eb2a23c063076550f631782b704c54bee29883d306fa4fe47f3850b22874e2481440758aca05fc54786430aca05fc03a8a891522450c8fd8a92a2870f8c0bf85651522144c03a8a890992537442487b72a12211c801856502fe0af409980d9035206b40b1832f19a22a62848c6ff1cfd39de19781ac8f5b541c82f407587c614a42b2817f11e623d482783731fea134454884c50a26537442487b72a1242441eb815702be01d48b843e38aca05fc1f187ad23722a2a3d6c3e323721eb21d8c38d086e0ec23d6c3e30f5a15940bf8a8f0d5e05fc2b28e7729960d948d08a889cef20bc8549155290e2a623d6c64307c71eb40bf83e316b22d0c0bf8565152239dc8cc8b349cef12fc357852102fe1594548836508de20bc8548c5da0ba521c5b443e38f5a15940bf84c50a26317473b83e3168a2d0435794dd108e212442590a9212620ec8a1905d16950f8e2b287ad18ba39dc0bf9199098a5374424851322aa4bec357927507c61c6459e52fb96b6514c5994e778df205fc5458a9329f22a3a62ecc5d0a2613143d6817f1cee2d04a6e88490b864bea73bc16f02fe451c26294dd1092170c2898e7725f74564957c1450ead39de599844b0eae021c73b8145000e4bec055944698bb1eb42b2817f15162a3c8cd8c5d1511383607484248f5b159470687aca17b163c2c690d89c1b05fc8f28a91098a537442390a922aa229454c47ad8f5a05fc2b291e515251eb62b2817f23ca2a4426294dd108e42a43d694e515320cbc746418f90921edc42390030a420224a85818f01b24aba3d6c17f23ca2a2ca868a908f1311041c680e90f1115960bf90bd2a0a2d9c9b98564874751bc8f187ab105e1f141d1817c8acb))))) (q (q (q (ReplayFast.packedGroup 6 0x396e22c8065245138ee7e385e2999b20244304cc381ba312262ec0652239312692f849508452e1606d8ccc95d31abc381495387a644ea4a7c06323e9251e29893f9125d0a3e0d6828f12871f7c3e3493f8ed21dac32283270aa606b249dc4470a2214e442387f5a006208c3fa492f8ada3f9c88f47f5879a1e2606e8ae28aa71f1c8018827108e4eda188c3d32601063e1e981d8826f0e64219407588ae154a038c0af010e02bc03a818f00e2501409687f512762d8c2dc940516c606340ac9123074214b418881370b6a0a541e98789169d0c46a028959031a05640a9816f06224a3c53a849f125d24ee057818d02b2054c0a2831102de01d40389123031e13241d0852d0a2a23bc29d80ab108e400c947812f0b6a03641b083d7035a008c19394308feb02bc0c6815902a605bc188928f14ea127c03a9123031e0e84038852d18ca1fd4497c0c100461d5c0f592a691df145491c942c8feb06340ac812f0b6a1d5ca8a477b95d211ca3abc05b1985063e0c79199015d0bb62228b30831f04b40c78b33015e01c4a0292af166a3eb442485c30f6e143c26283e102ea11c4239942d0afe00c41ad880d0fe60bb473f46ad81c220f2038c0af00ea4d8403845a5873212da1d1c04907810da6228941a829746cc423407180e204b40a58b43015e01d48918b5906ca0e845cb83831d2d052e057808700e2052c0578075224604b41b48071099202bc22585110a7221243db87571cfe051482f942d017602bc0ba812d00ea1cd417687f50fe10da65a586df1682143c4a18947099205bc0c68311028a3eb44238849200642a42e1847308e20b9435886ad06d20c9c0d587f721761d840b4816701c21c841b7c64f10790c46250920480e302bc8cc814b015e01d4891812d0e6a2cbc59a8b33167a250449e8fad0dbe211c3949147063642a4188807d00e244fc814919706060c9c05087f70ec219140748cdb16610c467d688490b861edc42390a9098a05bc36f851f127e24ec53a818d09420514172905f285a11cc238832701761ab435883eb265e1d8418887210c9e1dea0a5d05d015f02bc9b9812d0296455454c86df031e2a3c28d84bf00ea02bc2968a910a76212442585c310761ca418d836f15120e8c54985b924561d421d1c31b0e5212fc296862b0e9a1aac239846f028a0d8c169840b03ba141c1eb83d504320c0a1b7c31b0e5212fc28d8a910a76212c41d88490b862a6436f852d06de2a4c3a88e8b1d421aac222847308de1c0c546819d06c616cc7e38d7502320f0a1b7c4bf0a5a18ac3a686ab08de0d8c91d414b815e4dcc0c7836f025a052c2d28b5916d2146c0a6832f0dbe118426681650745052e1b7812d0b4a2da436f814b025a16940b2818f16b2146c59a84cd00ea02bc296862b0e9a1aac1e7882f200638ec0d445a580ea0c6c39491b5064e02bc296919705f6066c3a986370c3e08621e7c14d08e50dbe03a80af2996060631b80c9064a4b42057c075249e04b40578a8b1522147c262853b108e42a48aa8a990dbe0cbc3fb876101b219245498c5d1512112c0968a990dbe131428f853b108e42a415e832f0fee1d8413b8e62815f04b42669155031e02bc0c08b4316d22d6428f8365029a4cc42384181899a04b403a8515109e46d442483270b8623bc0a6892f08e502be8aa818f025a02bc5b48b350dbe3a040a5caff16c502be0c784cd02ca04b403a80fb109e211c42490030f6e06a406c85a5011631740578d1102f250b4055812e828f3eac06a40af909e212c3d78849103e145492c90fd03022d045ad894f12a6052c0a3805108a201a43c6878f0ee6202405783cf07e60fdc2bd836e8b4b213c42485c3236a0c9c2668b2f166605342d2892f86361aac8dd48ef865e2d821f2c3e5211d22461e993888f9f115c2288b2e8aa710fc5a843af8b1e21fa0e5c2291c9d04fe82981ac825b072c09f83a100ea1be4096866d0b7253d2096c12d0612072c3ab814500ea448c8d184db075e0af41578b13163624bc73f908d29ca4b321d7c1cb2346136c096830906520c1c1d78757028a01d48918087027e1ca4a29855313d227544d9892d0dbe146c0ee8c3726d6083c35580c90b662bac382c3651319154e89488471092400c3db81ad21b650b2096c13f03961d5c0a2807509923f843ab81452246021c8d184db0aa60a54194812c8aa7468c26d8757028a448c0438329025a1ca418d945313660a5c83b950112590ebe82e81ca86d751d473f412d868643843fe80d90f6e067c0d180ab0a3604b415e8bd0839701d49279155027e01d407d81cb1cfe0bac194836b159e0ebc1578a7f0612444a1d7ce692a0a51d21b5c5b91d4e132428a912908ae211c42593ed200620ec40b81ab075e0ed424b816900561c0c033857f0f1e1f3c0ed8e3703fe415a0e5d15500ea1c14175832903962b2456782bd0dbe0dac184833f14fe396ca6f904318910dae18d8e6d1cbe312414b87b314fe1f3431681dd1d0e224471741cb80ea04fc8aa870505d60ca48948847200606ac0b38169092e12543fb884b102e42a428a831b1d160c2419f81cb170a2a020e5c0d909920af472d81cb05861fac3d9877f0f9a537c54388ef21761d8407087210e3e193c3c085530b6e0daca238134a9bf18b40ee8e651c5a22462be81d68e0b455409f84c900ea537c19495071592) (ReplayFast.packedGroup 6 0x331619794ec923b1844516891d066255e40b7831314752976296818294b7114429e4a578dda0cc48534a3b837a0d4a50dd31d0a852476308891d1459281e0fc8712919b0c3c4fe4335866a3daa465c719213118465038a5714b228ec4298803109620ec42390a92006297439a87630672232c466832b038206ac661910f0916125c7e482770e3e0d0c1848a1b0c5a331452d8c3705621aac73286110e0533163168cc4a1931b7ca9e4a57940e0caca968a3ba2aa297c195957f0ec6295c29d84c514b61bb42618a3b215e296424490c90f9622bc8aa953d14bd55fe3b1851514ad43263b190c914ad41368268342aafb0ca4ab3448d8f861f1c40d8827091a10923b1c76314bb29748aa8a5f10aa1aac8ec8c37052e286aab3c30d2165281e8aa8a5e8ec7149c8ed8a3b22aa297cab390790a8a296c1d28a0681ef0e3407480f70ec555ee1758c2aaaf31bb417255778dd252faabad54b108d55ce10a90c6aae31924887556f8dbe0bac84d54f59f063b541148f12a57718ac29387530e9e4aec28294f4aadb149cab5c62d2ad31ca418e8752aacf0ce4ab2c52721e206ea888c32d2221558e4459206a8cf148c4459466aac31b342c2870c84bb079431a825d0186032c011555f8b120e1aaaec3e907520d6aaadc21b0c79117e338841908bd4f56317840e9b9f0a246e753bf9cd2374c07f8d749aef4efc9ea8243045a35da9f6c13d02a14ec69d893ff07810d267458e8d069239a29b3c32d21a14bde32d86f325ed4a260da8544a263132c8985189836e1512440c0e9065206b49f693668a9b022426f852906e6413c2a683c102aa40c406092888d730cb4a62829d231111b609e846d0d46054444086b8aab335241d58f7081a3007c00880d0a4ef10ec93b55578a2a50b43db88490a794bce262851525e541be26292708f430cbc14741158f4204522a7d06f20790b263ec87b317fe153c16455558aea0eac03693f3a80e0d6a447c4c50b7214dc4478702832306540c8805500764fcaaa9cf530dfe3d6a77bc051004a03f40344d7b8ae216741d686790b7935e613682751ded0ed66bd8d7882ef132c24a8177076945f626a917c809b134402646d7836e0bf2362c3312a9e0bec17082d305aa07b40f591710dae1b14aa8c2170ad9553e1988c38a3b31c64196830d21660d0c24b91d8aa9b41740dd554b904642a40d855498a320c3494755478b564c2c82453eb885a10c41cd80ee9b0713843874d7b9af6360c11882331b4d360e6bd8d99047a4faa6bdc23f048208d46c94d799b0635ec6bc824327d535ee11c8d7a9b073b0c6c182371da10e7e2d6839eaa8b1c8c8664cc5864a3312aa1c51108a614f2aa0c51115c910861e6843d01be1084a9fd1c72319513ea278ab0aa7b0cac921553b8bc248be04693988e570cdc395453f867201c220dc48d0836206a0d8c4230842124c95840f789d203dc0d844e3888e14fc42384e295bf0f3421e80dd0a3e02d40d4922f0f861f1c40f879f15bd54e61d5835aaa6f03ec8dd8b3508b62d8a81cc5f52071433e0a690cea45748ac16b5535832a07dc1a755298c8e3742947c14d21a1330e19687f68aa705bc376928e88270ef4209453f9046400c66144878f8e154c41384870845138e29e853f09c654a280ad4df108e405200bc017003a03ba669c50719a554ce18b90a2a6b712ec9ad511f8976447aa24c4c52891515e1fe9456a3d312f48f4520189be480261cc1cd18714fde28d93f6a68713749a14cdd8a263372273c44309cd1d8e21b87629ffb13047fe4815886e20521f8c43b07e1546ea8d840caa630f54300552fa98a211a90ec49f243954b6324951caa570cb4323910eaa430cb47d686512a39189e1e98729181a189aa65c5ab2091189e31594cb0c4e1d542c98946a02b037422395210a7e138c24381ad258640529d4c0a1275154a6245922eaa4f0cbc56e522f81ba48bc2104c4986520a7406d82908ee3037422395210a7a0c9c42387712006208c3228c48aa4b05142f65523828a423285cc32d21714fc622c93f0a0af191482b5521888e14f4a6f8846aa3f0e541df493f81d224fa8ecd1d90ff5547688788469af708ec6bd5519908e14f2a8ac85b041d544e38c8742aa1b1c5c3a0540181d25002a85cd5f0212377a935c32f24d55426562905b158520fe41f86b4a86303a4a1855078d564232935c71928060bb4456848b21ae5372176d403115a03a4935407585da01d459b42ed88ae0bb22ccc32f0c9216643af88ad20da478aa82c4d321d1488637682d50e1a1c3c2519220a9eb164c20554e9865e500aa65c7330caa532aa72c019003e0d7c077842ea9bf400ca6dc0dd035906be0b281aea99714c41e994e924a152ae0a2919ca8a70cbc54c544781b652aa9b0c5d326c151060219440a8630ca40d7541b8422079c14653b783ba2c0a9b0c5c70ad94cc60b294daa65f060453e530da2da1b0c2b686d322d94b461158f02a59b0a5c1a152398c5e1042915d30d05a546ee8dd8a2708ba2cda914c5b90d01481603b91f4a377116422b8a30a3670af48d9407980f23f8a8d9c0d90261466631b8754a2d3059461d511f8a1e11ba88ec0630325436e2ef83bea0af0364821c3d3086139b6298916895c7208c80184eb15c511fe1bf847e925f3d847b4822d1e0d189e29883d327f219a4313861b125d)) (q (ReplayFast.packedGroup 6 0x11b470080270e290b2609e82c888db15e48488e2b06e20e841658e4f047239240ff8e530dfe16747f081e886e342447158dc519fa0dc40ff81f11ca638e472685710b3a11b4728859700960e1c23588451cae1bfc5fc82cb1c9e1cec35d8bff0fb221ea5fcc8451cae1bfc70081791c96218609e8c1a908b012c2cb838708d611ec7008e4b004e05e409e93ed05921e8a236c371212238ac0ff8e5303e238e42ce8dc519fa014c2b88e4d00560eac2368e4f0b7e395c3d4c2d11c021c567258179027a1ade03582c90f1916fe1d585710dfe1cec2df8861108a2fe4725446d99fa0eac01582c785960b347008e57205e0b341638e5686e342447158e490472393c16590911c56180c4cc888f0086392411c8e4f059a395c2bc8dc519fa380401383711ca24fbc2358e4b1c9a04f4351817902a21e8c3d482c90e2a38e435b81f51a3d0dc68488e2b1c9208e472782cd1cae0dc4163c2c71c950dc601390911c56392411c8e4f059a395c2bc83710c1a39340bc846d1c9537168488e2b0c06086c01e95251332392444781f31c7209bc6e28119244d549684881fd1c55539e00980cca03b025c80e406d80d601b402880fb244e3712848c2291cb1359e8488d6b1ace08b46b954b59c5638d41168e2e839752d411f81caa96b39541128e86a0831a448204baf975e507e72c82271c6d4ede1f5810b14713f86a0f85be975f2ebc1668e5904563a2a5d7cbaf1fc24b24524c0b314914b260ff870c9fc33f845d75091a12239541158e86a123090c1178e4e9fc307fc72dcead21223a9a68fc6ff1ca5292605d8a48975f266c5c0cd751cd2088472c499b8436034a4ccc999047608bc72449999caa0884732488f9ad235cc1118d668683396c558888f177626744cc899b296a2e9c68f8baf25923f840a2831b05a6467461c8b81064e0d02964d4b5174e347c5d784bf060e0c2458193b7186e0b4c35595249a3f52d45d3851b097e396c55883392036293468f830706122c0c9db8c3705a61aac0a292c915b9418656e90611111347e72d8d1f156152d672d8ab1111e448c5dd4d1f8672347c80dc1b500e1396e26694d320362e040b284cd05d605d44478bbb067252d45d781bf1cb601c4526501b911e2eeca738145029a406aa73c4cd29a70ca4a7354b5829a5722842c14d2109223e39a817f29a62ac418695cd111d46c618685152969406e80d8ba6911f223c8d88bae911f1cd4ae58ab117760c340bf888f2b9b06d468fd1791499223e24b848b17760c34ae58ab102de14840bf8339175e07048948fe101f6021c424884b028a3f8c1b687b70b86424c41d8b81174e0694357846f029e223c7e9873f0e060d8caaa85e723a234f4aac82cd1a3d46c689491b1108d572ea698bbaab932e9cae3c1450ac95716196910eab871f2c45787c7104e037432381b0ab83549c0cb9120ab7f135c98c913aa4c313743769260878b0f148f455bd8dea0ba2addd4c50f364be21fac0b70c1a0fd2abac38d0886108a958c6512aea4c0a8c7c6df25611d768598343092e1fec3fe90a90f6e463c3ae55b98e4a4aca9b6c521061e4db2958d3f50ca2211c41190a92562335a057c1bf015d56de19691b4ab6b1abc2f643c5905e208c1e252c78dd24b1a7f8c1b91fe156ce0b2832d22c54af60dc8642879f146c1e74c3b85d64af461d52d5816a1fd43cd92d4809b057c02655058d9e5412ad8c039011e56be00980ceab5b1cec1fa51718a4a1032242c51b029a06820bdc5e12b1505de242814502f605f437f8176a1cf45c487346ad8a56142a2cdc703223e166c2ba86ac86df12ec28a908d11de11c401880910afe0dbaab4c52d0c6e55a2ad5c4e100fa05640c955a9865a0c340d287b52b4f400c85495a58356125c92d55a387420d942278d6f123e3a3aad0c1b709b60574a33818ca69b1324357934cab3f051405588eeab3b020c0c9559b8d9e45f2accc14522d5045608a853ca88f2b748029446ab2f0c64a614ae7816a10f457355958fea1ed29d1c0b327450d068948847200606b407081ab02d2059c24a8add1096205c42485c30f6e14543e08fe106820d0c0d2814f23f60a5c3bc55938c421d3aac8c08703252b761948adcab1f1374906558d8a0e13dc1ba80c70819562e26e83c68f43036c3d0553f839e0b82a9cc5752a713c561e6953f083d33ce6798df29bdf1b7c3b04cf399e60eac6f74d299e2a0eac6944ef99df20a246fb4d7d805635f2ac4cf851e2609f477a55878a321abc8445585865e44840cb81aaab074d9412c8006ab031aac87a557f86620b8416a81f1069d54b636592dca1eb0c6c87a541d94660a845b55363853a29a299fcc41128131d62998c74a3931604a0e51358c92194458450c5a18a1c0a898c0b522d604444a7c145129d426e1e9925127d612940cd8e6ca0c70cb438c830d2136125c8314faf816a358a7c0c4db036a468a768ced11f5e3dcc3378f749da33ddc7be86791f013af675e9369226a3bea75ecebd1da2088c7594fab81a614b47d550a79f0e1bfc7bf50998c4a4cfa81ac6552275403629686370e992b8635f8ae098370bc48068c1a9f9300a45ff90351f51297e2be824128151bf62648443102e1ebc8e486fd22612966249875a945b18343038b128c23184451683310c2228b41898351057629648aa82e114be0becaa3832f26c5) (q (ReplayFast.packedGroup 6 0x54f4615910f115a221c417887320da06ac891848b0ec6431428d86ff0b7211cca558a1494473f940038527053a0cac26d86df298a036ca93879b0f6a1f2c89888af1bde4a4ca9e8645226a1c5c84d8afc907f062c35c917523262a0a35dc72906051ae60c586b90d765604a3846bb83161ae48c9832b031605940d587c30b861aea3e4c57f107d1aee2938541246243d425c8b150d560f3a35cc18b02ea001c91882fd1089062e51180070f922c7c0c58b290d7638e435c4a238f922c7c0c58b2922aa2cb435d8a8512730bac0b28935865a51c49ab946f0d560c1c3d582d7028a45a23e4c9350d762a148da85350f922ca483e832f165924d635d8a85236a0ca400349338de20b9235dc9330d762c7c5118fac92671aec4998b17127224d472986c50381120e0ae8482944724cc511884722aa39ea362c3130d8924ce58089331ca7479458b493392661aac35d8b1f1602394c42485c3255e4d6a729c6bb1f5a2c7a499c933000e2c0471e4e2bab8a427a580c1b31266001a35dc6bb036a394a35dc6bb237238ac35d8aef1602288c00384db298a0a7406d879b0f6a44c2715d54d16592bbe29290f08d771aec67e8b008d7706dc57783a107c2568458b83650d7638ac5114e5395de0e84a028b011266001cad086bb26e22c5a57ad53505c11f2658f86b90f922cb457a876f037d2bd63b780708f93331454246b99ca62cb436f8a23150a13340b286b90f922c7a35ccaf5000e0c4c7298b2d144624e449a86c50d71394e57a80070edf0c4c3b74af5950a059457a8a22964b036c93846b9950a1ae417e8b249c1b116cadd4b2595de4dcc750844f16011ae617586b895eb0bac8a7493386722bd4594893320362c7a586c277221d2bd60c58b1f0a2a2c344238fad0a7614f458b84c302ba2bd4827808916021814228958b0bb62c92586c939126a0ca48a39003035a06ac06c80e902c6417458695ab165a443c3228cda926f0574a824933965244a4423900302de21242e1893712660ca40d681ab01b203a4072816720ba2c340438b2d06da42e48878b170e3e1c84322836f08660514302418b9cae001c376818b164a0a7c706418b89b2062a706ce57000e49347378a23036a2a14194816521660c1c3b78b2d23c61f1c413958515fe192427284eb0912124c7298e0d1619394e9268e6f144606d45428e530f861edc0d080ab02ca1f143d7817d0f8e21d42e186ed09b2499c57a8e990d0e16cc1d5871124f21b3c58b4e99889a0eb458086830a4a430a73dd4c516592bce2248af29cdf39bc57a8e57000e13647de8b011cf3113c738c0b5288d39be72b924d01f606ec90a80d31cde54ec5864e6fa42a2c0405a843d1b6d395e92681b9036e347e9188d1e9ca705140a68b171ca31b3c81e4e4d887a4b52725c0dd05522b7c24a8f1495e70cb45794e47903a0fda577d1b915dd2bceae194da95df46845778007249a2bcc927817e9c870bac8424aef95de0ce43524e41829a459a71fc6ab1c7b0c4cabf4aef94ee211471c8a1515ea38f43218aee9c7b420c35586af220a2bca71cd31d243138ae05a80d31ad938a60a691e89c03146c265913324f137fe273925e9b8b56548b54d1f83760ce417e4d0f89b244e42ed90af0a464d02684c4cb2231340e19495489a030ca431e46bb8d764a0c0c64cfd8a4a462267dc0b51aad33e603292da99ef0bac31e4bff8a364602403c4b10dce4ab21cfc807073d01be25e8365086e0e3403747a981b61ea25fcd05f20a606aa4ccc52d2675223e37586e710f71a7494b869a90c3434c0be485f8e4a409c9b74845862e42b240ac02b2a711ea615080b52695194e3298600822f01941c680df0886045c8e384228e77122c29c471586ca205235dc04907051ade0da924c8d4b468489c852305f918f626090ce8c1f146c94745bf87da4742236c51f15cd0f26328842087231614345863a859b17bc3469172859317bc346863c858f027c09ed3eb01e901b6022903680cf162497140358cf21bfc1d685c0804f424471b83c9006a088c8488e69059a0b2c0fe81ff004e3a6473c8e6f1d3e354470486ff02f22182013c1f103fe07f416682cb0bd601b47058ea51ce2342473d8e4302f2009c09e85790592014c434878d0f46019c60d806b02a2116c22786af0c1d01b60f881fd059a0b2c33c839100da0b1c6ff8e471c7a0eb42e0885f0f661a921c8c6790ae216740e48d0319ee343c68086ff29de0e420e4c59d00a607221e4c035044608b472f81fd03fe07c46828e851c8216740298e83039335ec42f87d903910dc60bc802700d50b1e0f88e3f0dfe0b34723406d80da33ec0f88cf880db07dc0fe8e28806b39340368e5106e20e848488e2b006a393c11c8e4903fa07c467e8e390056014c3d490911c5600d472782391c9207fc72981f11c7216740368e5103fa33f42df8e56806b01b4728857b06e20e848488e2b058e0b2c01a8e0080db0dc41d090911c5601b467e820103fa07cc7298e491c7215c433d859d047216f4727885f059a1f643d98e571c961a8c1e4406d9c9a42447158371074201b472b82d1059a38047278e4b004e05e411c813d1c9207c471c80530d6d01b68488e2b0096086c1b883a10c0611b471c81f103ea26647248e53111e08e433d86ff1c9e170416588651c021e44013817900d911b61b883a100a6) (ReplayFast.packedGroup 6 0x41741ac8e4b07e250144ee8c5b12fa10fc1ae8087132a40bc63292df126227d481380ab061e31344e1499593ee25f41ac835d0ace158c4f5947b0cc2191c7498ea3075634321f8c3f1132a392c1ac91ed13ba316c4be84371c9606d41ac80e9003e006407c8dcaa13f199484f51ed803e00641ac8e4b132a0fc407c85111a3e03a41e6888112d206cc6e543f1921226541ac8e4b07e2277421c921b108e45068018e1d82ca4c221f8c99507e225a40dc91a10c8625f421b8e1c87e326541f889eb23da10dc8a051eda46238748a0cc9112f93876484835d002200844e18161029a38721f8c909132a0d742b3855b0cda32b44be83f11386414c6018cb113ea18e4167830d23d9392e1ac88dd249e49548a0896924be27ac22492251c962652912d26d06b2493c92a88dd1212004400f8019242e25f4047806501e24892936d141249e06ea92fc8dd1212004400f801918ae32444ca80cf12fa023c05a9494a283006400f80f306b2237492a80dd249e24240b281a90f8e209c8a089eb24be2b7c4fb8995242a1db44be86452ae9450646e8c57192226548a0897ca4bf1d6446e83590ace158c4f586610892191c6fa525591ba493c48489dd06b2111c06e816524da486a927c359249e277446e84e30c8a530432889f6a49f23741ac80dd0032007c07885670ac6493c0db8969053a2b743e3879f231a265462b89eb0cca11243258df4a49f0d6406e85670ac6493c4fb866b26ed493e26d8c7ca44b037467751e783724dca8c0c5152301475626f835d06be02341e051c786b2159c2b1866113fe191c71351738d5e26ca8b4c0e91bf5459e064863aa29f004400f83e1019e23441ac8019037a03c44d0513586ba0d84294840ca2671344839c52b06ba41ca88cc61112ee39360328e4c9c0f053470350fd91fa1abc48850db93a61abc4ff50d393761abc4f750cf8d5e25fa861c64b13e542be6468dd0a1473c2c77e82311d69427e3258dd0a137235c65689d4a123111c22288d69aef1abc6bb508593d248541a047058e0a26ca6f9c0dd1be5414e1ae86d5196137367518dcd0c8e03744754f159e2a419a81ec0dd1bf940de7898f3d04463e0a817c0c927a9409e29489209fc311941af84d518e93c5625093a7244939be60182d1196135de3a0909323cd33ee1ae9231188236b2648c35d06be135c86d4c5786ba00441b0801f0a4a3ef490a84cf0b6a102c31780cc935712ec93a49a9922201944bf459b86ba05140a6859b13a5074e0e98d76934f1454290851b11f5268606e8cfa930725240dc88c692eb321c62b494da7ea14f447b8445189e241a494c35d13a64fec4ff48fb86ba27849fd89b2911b0d744ba43599e2a22341ac88fb1fc225344c187ab1252269c64891689253223449491931351267e3768e6e9307400c1ac88fb1fc24d444a6492992523f84831894c925322341ac88fb1fc225341ae82eb134e24a44cf89758d9e32c2494c35911f63f844a688b1865a5522446c88d13560d6447d8fe1129a56dc4d0488d911a269c4d083591fc2253445888c9837e05fa458c35911f605941ac88fb1fc22534175835d24b243f44cf81450a564952446c9a106b223ec44689a9274a416a446c35911f6131c7f0894d29ba21243db835d061a417c0a2814d133e166e269888c86b324a44cf859b13520d644d088b1036a232426d835d0022007c8ed8fbd12ea260c067933c934754f40cb8adc9253166c89189a88b370d644d088b1036a23242cd89ab1fc225341ae83610a424764ad482a9054602d44d1892913061494317840a9163166c4d58fe1129a0cb41ac89a109b614bc62389a723ca41c44cf81452826419c4d4459b86be11941ac89a109b631d21b7c6cf09050d661ac89a71fc2253412a8c4686b344a442390a906b226a47f0894d295241744d543599fc2253489488490b86211c80188b106b205bc18d912320ba267c83589ab065a330c85c95c503561c7c390816902ce0dbc894884b107621242e184c511620d640a2814f05ae1aac2cd4fe18626159c00f833105f6452410c4fcda74e530278ad15513553a96189922a9d3f1314ada4e99836e38f273dc5231241120e26a84829cdf14bc26c92e88397072ca5a4e578022394e010816127c9347e62d8c6899230d740a2814d1806267a615d3a103552cb627b8c909653192c5ab419583f6065258fc62928512c5e1ab811f28ed2ba63da91a4950312f42dc8ae8883f025c9ce939087630e341b283cd0762475420f4a7b829a216253cd4dd0912496a53bc52d1cd91ea622a87a894470c6c851487ba15254f235cc18b0d72455443d48f185d6340243dc52721e22a1c478887b000e0bac9188d01163121ee29392191fca149c43d48f1a2aa464c59548ed878e0f0c1ba903090f7347c2a3483f8d8656e235cc18b0a4e43c40c586b9107e21ec293931b0376151a43dca230dbe149c94492310a8223c44768a7d0942128c28d82bd21ea29dc17386c30b6607b443d4a77a3b629dc394831b21ea42843558a7906ca2baa511c52714464a245118a81162e001ca6a86df2a7a22b483688ab10ea22a441d832b0c921d6429381ab1cee122c06c80e9218a29ec2dc8a7701163f3258bca231603149c90c4a238dbe288c5008a8115fb19241978761150b065ca934a239fca001c19586df0a4e288c50f8649053e)))) (q (q (ReplayFast.packedGroup 6 0x37cc4754d0d9a1a27a460086f928f63e8c4c04d0d8dbe0cb49bd88ad20da03a40d6459b93ee27ac01983590ace158c4b0895922aa25c433086470b35300665691d50375166e4b086f90b362504a3d8fa28b37004400f9215195a2524067859b118127de4fb8c0122aa27ca600c9f713d645541ac8445180225c24fbc9eb00660d64686875912c244a44238c8d2b8927ae01983591c0227ac262912713ee211a4f5c0331c0213148758359224e211c8018df1036627aa6f8ce0121d637c41ac4e018ace158c8758661062e1ca47048e0113d2149c7f281b90ea2414c48c88eb0d56420c4e94e0993aa149c7f281b90ea2414c48388d70d56420c4dd4e0186b20044010801f0032191c7008fe50372414c07881611bf6389c06e88b5029a1842700c3590c8e0d747c983171f0a007c00c916901e2048c08d8f591b7e3e741f58237131a55a44964df19be223ac64684e29be342441c74dc382ca03a48374d0d888a0e3a670c445180314540748329180126a648888e31396265c4bf89a9087a0e341b28e0099bf00440108161122227bc4e5814d238d331e0088019011e007c06788f512922304670894098d3262c3578996918f111c21c88c68bdb05342f64c418ca20cac3b04c3d92e2274c4ff8e4312313016867897695bf0c34357873e934f1944952499f8a2a463a4b9c5670ac619943b6488d8a4a486462b459b816a36fa276ccaf22ce2422019c9a709da00cc1f8d15512e100ce27689a700660fc41ac907d133e22342cd8ff3189e26744b98981071a4de4475892983724932446d07d0e6a41e47f2852721e624a40dc89190d56420c475459b87e200cc4cf83f120fa13b401983590022008400f801915be3fc48c480f111d6246444680dd0b3605846e14adf93fe27cc1ae85670ab6148c292899d0c72181c56f88eb0372468461e8e9089db301498e84ec986303a46e8497389b20d741af924d037225cc2f083be92e720cc4c1844312e520ce21e8437118513b60198c050a4a269c1f88359129213b421d843712c2313c4a044ed934e00cc602852312aa118428683590a4e25b438c852512920f342768833211e229c41283f118d225846278c3112821adc62084bd24f223d2634c6472446124c95f4c3186b2269c46080dd0032007c078803307e20d746188ff3189e25046208df098631d641ac85670ac6258433086471bf530161f8927b0065267e0b1899e934f30141f880330a5e311c19c8359003e0064618866d134e31a407888eb01ba11240dd8dca98d319b42b3855b18d2267465789092326459a634c43b07c2246433680110ace00842ad919313fe18e444681610c0e166c7114c31a2aa4d144f94c0587e200cc26c8c0518624d148e089ee986300cc1f883590e320cb44cf816305d93016196803307e2267c0b1852f188e0ce41ac8af3180a30c4471871905d930c60dd9078980b0d64196803307e2267c0b194310c8e13641ae836106be1f1c3e58827115e4dec3af84930e32337c21d84412326265c4bf91070a4a4f8c1e049a787e2159c2b186e90cca52fa019c033134e27a419b803307e2269c96389e8934f0d643288033186223fc60289a712b20fc41ac833118d2480c4bc80e902ca06a43e388272aea2344189923498d31c640b2958513a930c601989a712b2295c1f84c058066269c4ac83f111f627848e1831708d6395a4d3c9a70eb20d642b3801f0ac600648a849a786721d641f883590ace007c2b18019037e311c07c866b180924fe62388fe89df009c732414baa965462019c03309de052c1ac898f088a0e3c9d394c11339052e2778fcd06b210e40a5838f13e524760448fe282970d6421c8511029614f2277c35907e200cc6278c6909de55dc627891d098624fc9d988471046331a49fc38f133924761c7898089df313c2778973098631a41ac85670ac624743ac866a923b2674374872f127d13be6278c6906b2159c2b184ef20fa19aa277c645236e14441e68c4f11022502243cdb701fe3d3a1c7c0e90ca20cbc24381ac80670fc41c7803306ba13bc47193fb123a0d6407489a7118241f4a9988eb21224ac24d3c03306b20d7427788e327f624748aa952111d513be00c8033003e03c429a835901d249ac4758c311ba50e3e1ac83f1006614d427789a718623434271838f218534361ac865109c530c683e81c0934f0064019801f01e20d6406f8c31188d25360a2911c89df0fc4019853506b2007c00c80f1037a03746e94033a2aa25342708c47134e158c2b3866b003e006407c84ef06ba0d84206840b110600ca4d3c4ef06ba0d848d18129081925361ac853522aa269c4a68847200627dc4f54c5b81d239da4fbc65113eb0cbc88749eb9c3a24624cac8490f6e2652442c35d1109265692c833b230125f61869512929b213c4a6490986ba0d848b843f193ea2654484816507e20d740088361004227ac4ee91070a4a190c90b84b9081a270c0b0897d0156053442c84851c121ee41d4931693eb265448483f11c960d644fb89dd0a2a27d470e49f786ba0d8429281b9081a25a405580c912620c244fb91410f6927de1ae84851386527c0cf49eb932a242428a89eb13eb400c423909c93d726544848e1d06b126561f88e4b06b2501462d89dd12fa130c21f8995036625a428a8539108e41744fb952b19ba27ac63289f4932b) (q (ReplayFast.packedGroup 6 0x22bca4383f08c7b00cc096802101e218f48aa8c3d20c6215417590fc8c7b00cc1868521025a0084078848306ba300c65881450d56068c42a87b910761ebc61d91551231120e464895881e300cc096802106ba03c44ac89e120ba27a442a86ab0906166a078c359006604b401086f90ad6007c2ad80191cf61b6480d80f10c7a25b44aa88c10d5e40f231ed01b1cf618f43b188e30d5e215482e88ea8c7b406c73d84db0c7a0c342908ae70cc2262c3578c7d10aa0d02330d01b0c7a39ec26d8c570cc2434c63e885513e5198606e856b0df2156c73d86d909b62bcc63e90db1bf918f626d846506be18f462b89ef15e631d44ff463d81ba004400f80cf1f5e265a010c0330df204b401080f98626159c2b5801f0ab60cc498e892105f61b6461b821880430d64019812d004203e48aa863d11fe244493589188c7b198431e488d8e325442330c16506620d742b3801f06260bec10c82b1069e06f491d86611b8627a4419c71905db0cbc176466193c227fc4cf897e8c7b27544f7926b13e5166e8b989e081f319b44b985670cda158c3308359003e006407c8c8d22d100862b5812d0ab600cc37c802124621b621fbc1652b0900861ae8cb1025a0d642b3801f0ac600640108c91195a03c41fb89ef11c603741718cdf13fe19840db952887ef00cc1ac802107ee1abc00c801f192232b407885670ac60b8c74c86610b3623ac84189188b371abc2cd88b51c82235a2cdc0dd210637e4323890687ef3244656835d196226ec308844905c63a644e988fd2b86512a010c12d00660d6474c835d19620044010816107ee23dc6028977029a420c70881b911850fde1ae8cb107ee166c31e888d18d118f67fd80110042058437c90d328f616e4220863d131623f40b284ed19f21842276c5670ab613b231ec6af122205347dc8e0b0372238a2cdc01106ba32c4010816106721be431e8833111a51ec2cd891113de05342dc8e24906700441ae8cb10042058447c814d2106260c708459b80220d74658802102c21be4a3d859b120e05940a692371c3e0eac712463d86ba32c437c898b111a26eca3d859b8b723e921fbc35d19623fec1fb859b11fa44640dc8e3c8b3710dc008835d196200840b0836515da3a5470f80b50372053445a43f787c20044010816106ba0fdc3578365135224440dc8e0687ef10dc47e911903723a82096c3f70c7a166c096803306b2159c2b18833118e43ac15f88d1125a18b4335869891a30d64019812d0b3618f441988c721d6319446884391a3e267466288f891a3145426290eb18ca14e442380e9071e4bcc571899d09225502463cc6512b2252426283cd08724ecc423882301d247fc979483387ee18f42cd803306b220cc4c79569000d20ce096803306b243aca998833098a14544638539108e234449d94df065e2672468d533118e43ac1c788ea9067004400f812d2a66033c875801901e218f41ac85670ac6263446889e901ba02d433586511ac10fde31e859b025a00cc1ac821b07ee25d44bd898f062e26844c688d1229e31fc41949a192f613144638fd7028a4f924c7c95912922304262893a87ef31941fb89490e0b0afc99c43f786ba48ec1fb8439086e25e21fbc0bb0436321c632835d131e0afc4d0852b289227dc1fb89b30e0a21646b6814d036623fa1fbc0bb0a3e0f349d988490f6e207c4fe89eb07ed27de05d897912ee313463089eb8472366a4d0c3170176147c1e6872921e61d4c355860307ee207c42489a112f213149d949a1899241a49d9912f1365263e4ac8941186a3ec44aa463d8b3604b439a83590a4e31948ed956d0d72321c31e92191292250405d843719f518f6096859b06b2007c00c80f12ada321c39a86b918ca25ec31e80dd1ac520ce06e83cd0a3e20cc3fa8ae70f36207455a918c8c7b4c6c460459b8672166c31e889c92f702cc652489d8a4e55942a3477189b606ea31ec359006604b42cd852723b63194944923122aa1dc4196889d11ee0bac31e489d874a227447c463d92ee18f447b489d86ba10dc1d28f8d06ca23f23b8c341130224644e9816505d63ff22cdc03306b204b48aa87710b3622746328340913b1454440c3cd087222023b8c9e90b371b7c271cc5b032e3102096c72900660d642cd897b131e43ac27189d512c204b428a88d70dea1dc2271c98f21d625ec2cd803306b201c44d089591182227427149a1931e43ac4bd859b0066159c0388019003e03c41ac85631342037484f49a186b23384468498f8b36159c2b1866106b2007c00c80f9191a30c24bdc59b0ace158c4bd8661131e26840198359003e00644f58fe512e2191c03880f1118203746e849eb80220084829816113d625c447a89550c8e053470749eb863600448298e52934325849759066931f159c2b1866100660d6400f8019131e14fc07888d701ba42ba4c7c3390ace158c330853500660d64008801f003201c4078898f242a033c4f588eb134242124f5c6471861263e19c80710df251ec6e685b913022bcc461497b9e2a166e8aa89eb13ee27542cd803313e6263c4bd83a522ea241a4c7c9d506b2004400f8019242a32b484d898f019e03c406e8fae93d70d6401989eb13ee166c2b385630cc2343432389e90df200440108c0128f6260422085b91be2406c829891902c2274c0a68e209be30d6400f801901e2) (ReplayFast.packedGroup 6 0x1d9608e93908777134c1c3409f8a5239b202cc5a10bde198c3b38765286e16241dd8059273e027c28587e527c24ff21ddc589077612dc2f184d3273e0e1a63ec38701df14a4907405980b203ba63ac52d081931a626e83c098c744349ae84bb09822b2a630cf3d1bd209bc77a4c5d8c0e2d8a629c5890b0e4362626c1bf1d151d06290871709ea1edc84981a323c21d02620c25926ca062a61ed51b0c7d30ee1e992b9241d30d619695a48b4712a42d142f585ea0b92618c319000d00fe23184a509360ebca5e803f078d307e08f81ba983700fc1d745bd8aee16742de4c0f89e2126c2a049f98d1a17bc332446580721194234809713f11d2e3a58c73045a318a3a5c23f044a322224ec49b0939076e01481790e96076a22fc10507d2117a602c21f1b4d2e4e5c98c051b1208b46c94c05848608bc77d4b939b323c041158f3896ff079416a4b7b8e325702213cc0516950b1e21682c7084d29062aa85570cc51cb622c845d16f5006600c801f01dd0b3625e913c80070d2c09181bb0006028c091834b183e0a5419380d9059a475c0b7872d0382227491884db1f7a29045a58b61146e2dd405a84bf0d5e4fdc0d681450f8e064c3cf92ee9483290451a8b49016a549c9a587c7089e1e7c59d8aeda9360442520d25d0ed3437c456472d96e628cc0e084db1f7a549c5a387c7016a1e7c9a58111089e018c9cc8b38859b048c60f834b03822bb426d854109e613d41668769085631d2046c4df011a425216cc2d908aa114451e42d9947211745bc42cd89621d9c21640038006028c091939f0696307c14a832701b206ec0e0889d1fee48c426d8fbd245e0e0c8eb82d90e5a1c0416685b91f1e3e6422d95028e5b1cb43808a408e5b1c043d48b7e85b30b64380c30d21c10b665d98a6b1cf22e4a166cbf1176e1ea4537406b89e610b2001c123069606ec1a580a3183e048c8eb816f0382227491884db1f7a150427984f509ee000c0c9872d00d60e4c98883bf0b26165c16c406b932e4a0c0fb81fd00d60c64181406b864e0a5418182e7060e12c436d834305b210b43fd82cd0c8a42a43b08c0500bb303c6d88f8d07da3e42001c34b0246070426d85410a1a13dc27a84f309e2307c7de9231113a05bc05191d702ea4e7c14a8327028a06249cc838300d612c402e842b05ce03bc0f8809701420c0c1838319059e0b04349860306861ff42e190930006306c61a87011a7a3d9c6188f64986b354c7c78f9918630ea49db4c1b9492062c8ec91aa8e031c0437f8fff08e61cfc5c540039b0a37046cf8dbb00063672035d39f0a620c9c25b842d0db60b7c60d8303289a01aa60dc2cb041501ae322939f07060a5406c830304220284a07929b01de086c122804f00d6303ca598c0480d73e346a68f8f1db20eb403544278a621294213850a981f303c7cd83eb1b79303e1f483ef1b6d30161a08bb89803028407740a38696307c09181f901461a3c0dd81c109b61504279842d09622e0e0b782e695cf2cec1b28b5e83ab22740e040a382460d2c16083190145061659b844f1461028e1a5812303fe080c1608c1f0376070426d8185032612a402c93cb01de025c05080a304c2161457341858696048c0ff82c1183e061404b80a1013e028c130858515ce140418141858696048c0dd818503f205740ea85a3894e0b9a0eac12301de01741a581bb0382136c10182c1273e307c29884b70b461bb42a084f30a4a3fbc216928b0ece41246aa406b80520754607806a95db13c41a58123037643c40e04ae78376070426d8fbd0a622b9c27a830295cf142c39490128b3f167c7e44ab585f2320a416c025021601a222fc9a90752202c416845e93fb1abca6649f78756353a46bc8d712c20a8446048d7853e0a7446b49f3831256bc95149eb865a1f02313c02b2aa9071e2968626806f00dc0e349d5804a2e0a2f6c4bb0bd925f6290897c8e5b0284a3b406f8a2e01ba329c72d0ca5274e26092789357133ca3349a98af655724d0c5111355267e126901e872317bc1c8499d80c635f24cbc11928f10f3e26083ce931f0f6481a48e386c2238a1a2c731068905fe39a817e93073254010497b993600821efc4ff19a5029e05383de92ef314c0104975853a0a6400343fbaa2a0fea4b9c52d261924ee296916c9243132462e4911866253f247fc5272939189e63286268ef712fc3bd48fd8a3a49f247cc517266d23de064943c91c7539401048d1898652c21a2c6f10689232e293937c8ae70c4c9f240038dfe15cc60d82f1000644b43f8475b8eb644dcaba48c98dd6169ca0b48c78a2a44222a7c1450a9d230e1848d7e916b00e491348318e624aca0e3c5831062071a3dcc0450712101c9cb84808f2f15f47d4402f805e1e5c52f402f805e0fb408080bc88ff14a423f4779887229423b1c57d282119867a78db704763e6a31ecdb71f36090476e44af8c86149490b84ae89070cac46543bd85460d661848342825b0324317902f0d2e0ef409840e78122039c3bc40f18a3602c40a781a0806723bc018847080430d64019812d004203c489488472006120c1f8896c89070d64019802101e244a4423900322aa0fc4935897087e303a4a6b40f1806604b401080f109060fc44b6891105d618f468089ca8c7b2444266835d18060514a6943f1804203c431e88f506b200cc0108e1d0f96))) (q (ReplayFast.packedGroup 6 0x1774043871123ea2a9e168820e93a341742a991c30ade0954623816f0dda0b9c184830d031618bc15881dd186e07b4ab9825a939b444c5f149738a2a0ca43e08343053e0a5c589488f954e2f723c0cb5b111e2d822b7cb61180e2d7a172c1c11d1507969ee80b191063732056c0dd0996295c198953f02de41749758313228e0b8468682fb05ca2bd460585ad0de206cc30889731d4a03e40a28159174e2f844e889cd098a036c477906f016202cc056816702d22c643c08213042a1f543f580230ada0b0c02d856f03ca3ea46ea4ba78c2230d45d0cc0717bd25ce308833106260bec3949533232e30144c18973042a2e9c61a8ba0980b016c9e54ba18a2a2f645d08b14974f14545ee8b191743036c22e82a101660452553cc0717b524ee394831b0d9624ec60282d48997132c55380dd24d21bec5d04ba5a00612d25d0c84f108e400c2638b61066e0594938916f01b238748f98b4c973f21248934aa7899603744278847200649a493f833122de03648aa8e1d154d2e669e981bc954f47cc5e24321a48e0d4a174c3210d96419417444cb81ba132c5538ac5151e33744c44b7795822d06194829f23612a9e553898895f3400c56e4aa7911e288c5604a1b908e531430844cb81ba132c4c5cac5180e26268aa8ac68997132c4c3c4e7111f1924197910f108e449c24584890dfb49140d546a58182474a1acc2a506b1139e8758ac6899754cc56042e98dda1b2c386835103f20ba206ec0dd13110e96197957081bb0c4c856898922aa2e9c1d28ba50e3203745cf851526450e9606e8b9f22aa2e9c1d28611036649a455343a581ba2e7c28a8e0f1742117429e884722aa53145d340dd874a2d0406e8aa7063f06dc26d8a1a81bb037430883a516820ae40dc8357074a0c4c5a040dd9c1a2e9429080dd17420e945a08b7b01b62e9c93f87c30f6e4e8c57c8333229103761d28b411c1a2e944c5898701ba2e647fb8ba725fa2e8c26c85dd111d03761d28b4102ca05d47068ba501ba132c5bb91390a1a49fc3e187c50f6e1ebc9d186a5063e4d0c5d184cd0bbe0774621925705a5132e06e81650996019494c84e717461bf46ff44e782ca132c221806525b616cc06e84d90e261b6c273927e9c1b0e945a08e0d1742383e15d93389c1b0e945a085271c1a48643084e0d9c422a9c7078ba723b62ddc0328e0c9c433f944c44e0fa1d626264c48b40998b02246624989874a2e7c8aa8ba719ba2e94adb8aa71312470c5d14989874a2e7c8aa8ba719ba2e944c5898722521b7c42390032152330cae2831b107e316ca9e80d90c8a4f1c5cc8ba1026e15b44c2c3d908610e9671083a5130a2a9a433c197091d0e964c48ba30d6e18441d28e0f174d0e961d28ba113122e8c4c5898710cd26264c48e20874b0e94710d155174d0e961d28e111749262619c8989154e406c3088e0f874a383c5d2498985d605d419c8989173e3f7470fc071294618424c4d155174e26164c28989074a0cac5d291e323b21f2c14f88af091d0e967108e1f0c22149c8ed928916ee0e945534e21a3262e8a70fc735065a464c5d186df01b645e40d683090f961ae4457956d24862e82708c29f23b11d6e328875a9c1f0a74195830d068653143fd4e0ba39a22b25c2c45b01b62e14704d00524fd36067048e0b1d9e090c6c04e0b847e09046d24e099b723b7c11e8f7a9c0f029c55a4bcf8c92192c5e741c3838639a2700c5251cd904de32c8136845f36ac7c1822f1e2537c66b082bd00fe04d2009d38907a6004a6e8d0a31be208946e84df19be23b32009c009002603526fec0530b3a4e12691cd2f044a348a2d8c49f094216c26fcd5531e6137ce1108f3d25a2366a6b0c3611ac102a627984f7015108861108f13046e36426f8d0a3043e3afa6e8cf0b043a3cd26e6d4391b9a524c79e4dcda6a6087c7624dc386be0d8421680209b3b3af46ce8dc3043e08e475c4dc39d8608b47584d9d9d7a4da411f93489b331b543a74d8f86be0d846c480209aa7026c6a94d89885a35fe94d92ed085d35f628b82cc9adb1a642d0869c9ac30d7c217802099030c5c640401d865e2f5a007c01d001d2ff65588abd01d22ff49d94d55879e41ec8f148c78896231a602c6f705ae077c0f6816102e20b9a110c221043e36aa5c9cb931aaa35841108c049ac3355478782371b1d355611c823b0446362a006c01b001a03526a9c03901a91ab623186ac9a9f009c73e4d4d804e395269ec5ef0d1640fa68fc62b01a5343625484a705c9340614a810f0206542a67dc555253d33e60b284c7118d2bd60b78af499df199c52093108843192c2104ce19df23e7261ad52f22511b76394852d233115e603192f880f305b403c448f865a496c37186e5091e1c64290885523b230d4ad487c32126206c4be85e90af208ec1f386dc99bf15d441e4cd38b860f3a662c4df212929e619881b322b921360e0818c8e771e6c3cf9003109a1cec0d44681a3221a02400c3430ff6200485490d714f132961958c9ba29a497264ac21925da066c285402f848200ba648c4a70bf243e2447d2dd0576223c3894c8d8a42425a2bdc57b00620d6a644cc891aa2372c0818e6299133224083810f19dd322667f81051b8d321e34783c698bf014c0344c098aaa302225bc4b70246317a641c6bd0d5131fe7508e9707d635d23b3c52d0821) (q (ReplayFast.packedGroup 6 0x24d45ee42e99ac6343417487c11586455456386df0a4e0cb418d93c7053e54f48898649115222ac4568309107621d483681ab2a4e0fc424586111566431499785b30b724c4454d47c198fe34341748d6322aa2f844e189bf0e6a00740b2832d03561f0c3e290030f6e1ebc3fd83590d720c7441f81dd186e0b4c57f9585028a1224272817d0342018c05583fb055e18440dd87a90f82485c06e43fb84b208541fd4d639a1a358c5e886fb1581358e6868d631baa2b0c55f84511c1239c43084e09803a37fe0df853e9bab343463f86fb17a531fe63f8d0c9ac7343402f8bd318fe2afa210c2a10841343600e8b5b16ba2a3c8aa914516c11fae3c887ea85d300741748d0d1ac62f7c7088bd89ac700741748d0d1ac62b14abd8bda9ac700741748d0d061a1c647088ac1065655ba686ca8f16ba45145ad42e985d245545638bdd17c231fe1759330980b56348144bbf853e55f2174c01d21550ace9e092c31c3906ce1ec860083070cc4985401d8306037400e81b305661c143088453016a147c99c829501b60452159c18301ba0acc00e816f14ae29e430880b508a6555c0a2833112663a920d9c01d03060acc17481b301b92e2e06e843908a20d545df8b8789be0224a5c435588a2112c5c341b3862e05bc198915f25d60b840d98611016a114caab8145032607cc16942e9830603741aa8611016a0cc48a482e886ab29e4159401d8306037400e8b8b0e0a18441598fe521d62f5c1aa952697172e2c18f82b297170acc52b915f180a2f4a00ec33105662e2c7f28bd121d60c5c0c180dd18fe0d3c15c801c98ff0acc5c58fe517a243ac0c180dd03660076308801d0f51310e9d6825a826b538409a4b998f522f6a174c0dd0c7e034c1748dbd17b6182c0c54b8ba2be2e2c15981b703662f445ea8c4317ad2e2e82e82b2960354bcaa1498ba4de225a05cc0b91079261e5d0861089cf4fe4a5b432186260d5a159c33105650ad66cd8d63020e36da159c2b306264c2a159c2b503060374159852706422b0427392190c22232619787a88e7b02d428f83cd0fea391a190c18301ba0ad41598b010c2243ac1908bdd02ca0cbc4648c2a8643060c06e82b505662c0419042e3973219443248bbe85670ad40c182b3158a2b0439e861116f60b8c563473d83722b0406e8ac50c0e147c4c38ac70e32229445390931c7e1cf24c3c1b90572261a159c2b30c22060c06e80db24fe0d563e187b7119245aa190c61108aa02d406d8e0924790ace4c582b5030606e48d08b8b06420c54159833106a92f16516860b17b5262e15a8183074206e406e898b1aea247c74b924d1d420e9c1f4945497334dd45ee498b874206e406e80ab1d4231fc1f6914a930f0ccc18983548643037431f8a2d1d550ba606e863f01a628b46de42b58306037415a8abf06420ba438286112a86211c801952709cd0ba615a8ac1056a2afc4c38320856b0c840c180dd05d21c1430881bd016a35d4069833105690ba6174832121d60c5c19882ff22de0b8417d9269109e211c80184c7178a059493880d9299610d2174cbd1064243ac5eb833105d245145e943219732262c1904bc59c3a2f1217fc5050a0e0bfa5ccd15506422e649348be29733060c06e8321109e21244e8833106260d445cc835293a31edc4664321957e05945ea818301ba0cc44e88bd320fa2f5c38c951116220c54190958517a127460b28bd522aa2742652c4f30a0a1d42621cb7b0c21060e0c18ba7a5d63ef2464c1450ae5060e1f0805f1192060c8af81b30c22295c5e98ba72a662e845ea4c05836618445ea8ba1174f45545eb4ba1aa4e065ca434af58b421c4a0c1d15f119206cc30883e100be2f4457a852d21d6060c5eb8bd30dbe0074542924295eb23240d9861107c2017c5e88bd515ea2dec5eb4af5a0ba2326464831306620c824e8cbd70dbe1c6400e916291930f8402f8bd122aa2f5c1f0805f11922f4c1f0805f13a229745ea49d187c2017c55f816512e71c64ac248c9a28a2afa400cf3d06963daa3e0cb8517111b9628a930e8c2b02cc1518366864702ac13042b5856a0c8c1aa4483853e0cac324924309060d643af86870d0a1b8c37287210ae21852311d1172a4d132e5ed8bdd061a32920c8c31905624cb40c494c2815b0cac186880080bf02b426580dd0a2a017c0b786230322417446483292252211c424900321521edc8358add07e206b430880d9010e1f044478b412a7a2f8a3e0c2bd026202ac06481a506121f02464cba117c1064602f86230a2a41740c8956912e60c245898b19162a1924196951d27710646311831b20ba14b40b7862b0e9a0644894884710a6200c801832915ba0fc40d6861101b223240e387c196321f0458241918a5a18ac3a6831b00be14545f0832913d606444648b15038f0c249664191865226fc63285350c220704a629015108e2f0489393f1038e12e45c481911f8d232647b902f05a224743c147c1ab8a1914821462380be2d748aa9129108e400c5b0832f221e1fdc62d864501b2410c5a6405f8a2a13840b785530dda4174abc82e7064e470c2b782550f82311c4e8888f0e1e232414f8b4106b21b34863834303163f9c1ea82150c460c1c181953109ee199c02f920f019640a24e8d05d238615bc0b79579064e2bd418389d095eb14543e086ed09c245e41a18611052a) (ReplayFast.packedGroup 6 0x2ac1b34195812a0ce40e184e10dda475c0b782e703820652162cfad1092170c25d908d0f9211c20e1d155012a0b14482891103862f9c36e8ad292230ce40e28e7f0a363a2ca3a833b1d1a24440a2922124c21aac9ac8473211a20bca628a64920b2b6c36e8bee858b0ce40e2830d1d16070c16291791415070e19c8319053e0b040e1490195aa1b745f447778c9238aa165c1cf039a081204ac2cb1f020254165915512f6136423a877712021bba185c17310ee40a41854197865a122c24481ab032e54f2480c777060e0cb428d82af12022434569864903ba443c61b82d30f6a20bc35586bf028a068423980ab097a0fec0458aa292030c1c37691e30f861edc2e18485079e02ac355946110621c4442d821503ba31023bbc32d0c1e444c569447595b6213c25a83d18dde1f0c2e189bd186d02561658f810129039e83a91e8812b0c3407d851b08c211d438c8e11065a4764ad49549120a240424788a7115a1edc849881b20da068c4be80950bd206b40d5814f029208ec1f380e702d20f42341d34f08e511d6186915508ea213c56a4475861a455428d8d030652245c489829f2ace43841a1836702d2059c07087fd0f6e068c0a787770efa1fc43c7877f05e227543f48e6b1a7604ac79642cba2aa0b2c183830d131211d449a82cb060e0c344c484751c561b7456144758a362f9c1958649053e443c3da882f10e62e248eb9101156616cc35581450d0611d40d0860307de0d8c055840f17592e2656683cf0d5648824c4c2cb061a2fbc5fa86dd131224d6880893515652b0e3248ad28597146c165832d0c1e2b0c589c4bb1c563eb4826884704ee330a561d11317ce2b2449c885485970b2c36e8fad10921edc82f81451566262456a4ab389c22a6e0b7959093132d0456d42cb97d20ca4427829f159e42cc0b7910109161aac83b808713110b1673986ed029a384c16782cb1d5a1c348328e370d460b9c16287b30f9a07ec8e48d1094fb0e3421b88232495288e32d8fc0935f0c949c346358c6a50ca377c309061a1ae2329c6ef064a1c8c4bb94810c5a426427989af2182194ca5f4a2184c602ac85881a08ddf1b0c3774a1b853e4d8a43cc38d086e21e24e7c29d052e28824e0c1592b3926f635583ce9377170c8f449b78a4a483a39ec43d0e7926be5968c0c932b26548d244138a3611ac0d181a5028a02ac2099264932b2be43da4989828a499232fc65f01e925460a2806324c924e63559100926b0514a83473fa2ca1cfa447ca0f0f522aba147c32901b60a3a427c3290c1d201631b918a8dbb05948da8995109d0d1e86388310bae15b2174c521288503de18d883f296e20147dd40c3a2aa0d1c56180f7096a1f2c45787c30f6e26f44e080a30cda2f84061848f05d22f7a1a3c0f701460d1c4c4801d0dba2b1444781bf157e14fc50d9128911f0ca4293956d0a8229f424f8309052e444487086450ca203642198ab28dbb0ca4186885519361aac14b85fe8ca71bcc10a8652868f03dc00e8347037e0bac70f434781ee028c8aa834689971cd4ab686b8868f0bac26587352ada1ae41848297068e2e943fd44cb85d624e48bf8be281ef028c00e8b5d22aa00745478165099a25544a88b610dbe0cbca7691e316b21f2c29788af24ba2d7c394956d0a4e476c2a08b330936288c18d90f501ba1d4c07b8619169a325418185070d864fe440243598ca210f406542e9aada288c58a87ad01b90b8e192948a819749cc95240c395862f4cadb8be08147007417480c30196136c5ec89bb136e2d6c194905d17ba1b7c80d8611053a5314a93917901b6132c3cd87b50f960c1c18488af16261d848a393c72262077417180dd05a6056405140cb818600741748bd100be2f645ad8bd12252212c41d88490f6e211c80184c5137626dc1948add03561eb43088163092e2c4c0ee8087055e4cb410781ed0b661c0c3558cd1111e0c9441f959281870ba400e80c301960d622b7c0df2ae9032e5ae829f09b614bc4df89bd13820ca48aa8be10c92444c8ec95c5060e0c245ef87fb10e62c542938729228e3e04308952715e61ea43d087cb1782037410888af0c6e0c0c3b08483241e140c0cd86db08b6032c0b794bb17110d660618bd30a2a00745ae805f08a214f442390a920060ba40b7832920ba2f84835924281870ba41ac856f003a136c80d861122aa45e41869061067624d44d785270c2241848bc833b061a0c2435c830709b62b743d487cb01ba22bc36e863707a64324657920f0816273c0658593228e028e0ee883f0a4e18dc1e9920f0a86102c061838726524d549f58fc70bf60bec051825a935f2e647de80dc926b184433382e301ea036c6fd4781a222415c87043598ade0ba400e83590c2207040bf878100be1144738478197aa0ca48bc87a906120374ab48b1086b30d6402f912910921edc3d6884b1076211c2628087200605bc82e906b0f020abc0ee87c1986e52bc107478196320cb4ab8435986520a7c3c08087135e26cc1ac834316220c1c186914728c607741578bd5017e30dc41f83fa8f031fec80190a90356125ca9e905d17ad15be174801d0ade45545b086df0f02149c9448afd0c211e0600e91550f022d622b7c2e90ade00745af901b0c221f045d08b608f834174174456f803a2d6400e91550add0ba668682e915822f640b282eb22aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c8aa884f15b2136c28d8339280a06d42138a7520e202240a280e717290b3627b90fe82c30b340b08fad1092170c25d86dd06120c1c28d8323228e11d4715875d0c8a07347d68847008e45544988b0b03be1b9a191c04702c21b7416683231f5a211c1848339037e38ac32286510eae56dc66194c51572036413b8a0d1f82410c15b8aa1155a112c7314757ab6e2a0a191c2cd02c23eb442485c309761b7428d875d06451b9e66180d919b50c8e18480470eee2c8a166c339008e1b741848b1d061a2fac394816106560b34531890115ba1f0c2e187b7053a0c1c28d89050da618b453180db038220fc39489d913ba1d5c373914702de0b4c0a28159034207bc1914757a28e05bc5108dc703c607bc181825f2052265c3ab490588d6318c3ae490197ca26bc3d48baa89cf263c27342cd808e1b741848b1d02c2146c1668be5032e2f94474c6492b8a234e417875c8dcf0914596830288eb11d416a42cd8dba0c1c0238309163a0c345f588d315961b4c8a3816f107e0584195872913b2277428d862d056e1b9c3e187b70b8628840f181ef0606097c27b80c90e9a2eac35582d1059a24745c741ef842a084c2b680230dee07ba369c6d316fd239615b946303ba02fc9b548d38dba011c0b0832b06122c743f6d5011aa91b760b086dd0656146c58946e793b227740d683f101b22f2409b856d0caa261236ec0470dba45e453146dd808e0584196860f159605bc28d914722262f9436e91d904ba44441a190e117d6051432286510ffa036418d891d05ae2f242e18b8f0d56410c1668baa8dbb27644ee8295052e2c740ee8319186e518c35580bf10aa4dac5f54161808e45545f68161060e0c241868b2b17ee1b7453892ff15b91b7602391550a360ce47d686dd108e212456c90030b8605bc1f88bcd0e0e109c3738145123a0b5c5ca86ab05991f268bc8a7082c345540238bed1f5a21242e184bb0a3605843ae8b2a82c312ec28d832902c11e1e26f93b48dcf3eb442485c308d642348f486ab172a0f745c346a3828a2a6a2e6d2f523e90d1e044958a842f05640f182d282e3311c10b404782e2011c9a28255188e0ce410bc16f0dda0b9c8a3855309c217744e081eb03da0b14388902900460d1c16786cd042e3fa2162c4e12b22070485f42c38dd61b9c58f4171808e54b41619155008e05c4162952f1f590b169a2832b0b9a1aac61b809522f105c6351817085870b0c8aa80470d463eb44298803108e400c19c8535037e146c19595b719ba38ac85d81ab19862434507890b121e1934327871f02c6036413b8283057a0b14abc83431c92051404a82f704264a746f846a3865212ec29a851b1f5a2414424830d0b864134351875d86321f22351c6dd052e2a1a161d155008e05c49a2832b0b9a1aac16145cd9aaa215456642c3a68a0cac61b80950c1e2b3453f829723b105c69a2832917de55245674161852e413209cc29d052e289204ac309061a062a023c04723260252023c75d08d6025436583390b9a06fc3768fad1092170c3db84bb0e6a146c18d82d705aa0514023908d08e205842bf813902e20b9c0f8905f058648b473542c385861a8c3c387ec8b9b02548e185cc918709dcae245cda2aa02542e688c30a362b240a6936706121b2c1e88b1a9187470c480488f927242323c2c16710791d768e180948b9b02548e1875c8827104c365852d0e9a18c47d9861f21f21734388475d812a0ce43ae91550f0a0c6c39486cb037e11ac44747858d960ce40df846b159e245448c83290e520c6c14f84bb1f5a211c49d878520060b5c5588bfd0c8a06b40a286e101b23f04552475d812a1b2c19c81bf22aa11ac394831b0eba223e14f86490f0b1bb416b82d5008e05840cc817106060b9c0f894cb1ccd1d7636586dd109e0c241e88b208c6b484c3104601865a0b1a1eec15907b9104e39486e719050f7619281e305b50f461928c32851b14b4871425d865a1d720cac17d0216121204ac195012a45541e8841304ba146c5358bf52a4e1f0c3db88c303161f1c3ef879f01b64b9419684d905190a4633380f50ca237aa146d14713da27bc376816f226227041738c371766079c0f681eb0d9a1afc148828d068e18d47f380230c8a08441ee860084bb455404a819507a2104c447825d09b214bc28d832d058e0c64376816f0aa6311c4e082e7186e07b40f586cd218e40a43c248b18a4a30ea163c6ef0c2a1ae212ec9ff13f6223c15484d90a36451c376816f2af20b9c19381e701b61ea456e8bbb0f861f1c29287b70fbe230c624828d031619145e782112086441c1e98003058e016c0f6825d1fcd223e539851b0c92444c0cb95c5060e1bbc41787c983ba30dc23ad2c105a5104e8aa8095032a0f4423a94fb14da1c6446988d5061a136428d846110aa56a424786ab114e1bb40b787b72126206c388897d07960f9c3018a470a4a104a23ace1129f60c341e8809522aa23a4472816f0dda05d428d957905ce0c9c14f834321c242cc3fe80e501c2059c3db81a3028a053c932877d0efe1fcc3f481f705e23cb21e8c195012a45543e483d117ea2b4c535814d0a36420c9b386ab186e1bba1e8d155012a06543e483d115b6136419c81bb065a441c44743d1812a06548aa87c908ea053428d832d26ce0f448f147c98f9222c4a7891d88f930c34681943a8387) (ReplayFast.packedGroup 6 0x185691880ac8adf19442b745a5882e037c90841b38caa08540d944b58a621bdc2d2448f8a3e02ec14b83668297111c328814a82e30f3430a40ad891e0ce40568171038247920b8c48f02e202b6078804717a6017c05686a10c2102b624780f1008e02b425a8bd300be14540b78cdd17be0c6c19690bb0e2e27ac4df89c3228e22045e081c7162a085c18d86d3107e07bc344830319b604dc27b865501ed12d624786b502ba135425a8a9b091e448c0788bf7061a1f22364c4c329b91ad6078848f008e41745f045ff84d23c4a25ad05d091f03c48aa848f15962b6466e832d096a011c0788fb10185123e2ff95b7091d1ace3168d98891f17fc02380f1018602b433689db13ae059419681ab0f861f2c3db88af091e2fac29586d50e9a18ac3168bab0f5a2c722ffd15501e21bec5f64553864a239225ad1b515ad02b605680f10672011c05191e5038205c60b784d502ba5642056c04701e2028c8aa81711f621bec0564171808e03c40518be515960594194829f177e42cc5f58309163a1b5461b40ad81e22b6456b8ad1053e02b2078c171268a03c2241c717224107ae2598c2882e705cc0f582e68827148cacd4197836a190a078c171246205c48c9804702e2065c0788bdb0a5e311c2a9816f0dda1cac5f1864905ce079c7c0861115ba250c62440f1808e05c4078819686ab45e430840f18a420ca42978c470aa61cac1aa89b9136a2f7407883d19f0218421aac521061a0a7c8bc83430c221ff40da87b7235242da0cbc355060e0c343778bdb138a27244e389cb158a05943958be30c92065cac284b52b8a13943e587fb0f561ed443988af186e077435f82d3028a05f40d0806301560fec15786111192042c2414355a2aa0ca41aa89cd17b50d561aa89b9136a2b045ee886723c50d5614f91d92ace0594563417182e254b40b8804706a90d16269852b0d921bb43888c530aa64fec1ae9115068a0c748068fbb2416172c310435586aa44540af84d30d9647dc83993fb259e1b2c18d91bf08250d561e891c322aa145402f86cb20760d5429e88490f6e1eb435995b70bfd1ace61b8b1887a31cd447d91550d6644540af84d30d9647dc9fd92cf07a21ad4184892b08251ad636584d323ee4fec88a815f259e0f440a286b5291a097235ac9e508251ace8aa86cb17a22f5c8898309186e2c420b8c04702e21ad415486b28d6b1bb435a905117a91ad68aa86ed0d6a0aa429089b1135a03c45eb46b5a0a21842359c61100be1a8605a8453288d196e4618cc28c2b10dc9434171855205c21a3c0890bb618141a346018cb655da19dc15b08fd0b1682f8bf90f6e122c5cf4255872631a20b8c047067619b412a833922aa0b140b88601158a56dc5f1460199ba1bec56342c586722f544d889ad17ae0c34290848f065a229c45687b720da068c8f181ab028a2afc0b182c48677011c37686010a2a017c1f08615067605bc5598d83028a05643558b8b0a7a211c424900321521a845ed8be320d654f2350c30d19190cee02f8339037e39fc35083191d160c3419d91b515891a861f0863f1d562f14516818a8c2b011c300905d066e185437d95088c2b1bec5bb460197aa2f4418694f722262f5a1d8c4d30d9e439a191c6cf243e314c8fb42f180960f0a154c6ed20a10586808863a81cf146c0734111897a10dc1d840f1865a56a48ec80ff0552219c0d640478a360584373832305e2180407884db008e0a740b786152ada1a8406d94c50f361ed4ab4811117611a8637383231192011c19186e701e2058426d851b05e2180414e86150e5220fc18c86d315e61a84ab4816f1322264c56e94c50c921e843e587fb10e608444578483060654f422d85030db648345be46a18042269403b461581e205bc02381610dce146c19182f10c020a7419684db15ba036ca6287c70f361ed43ef861517e206445db8111816a45ac4a681108323136c31791070632077415881912836096a30ac32d02c2011c3d48fbd176d0bc6191832d01e205d4373851b08c20c3438c95a920c621548ec8615016a03fc35982a9035a0bc43e187f12126206c42194ff2a2501de0b78319228e07744e081ef06060bec814807703d629d410282e7000612c495346878a4a48e2078c0f106721b9c07d81bb06460cb40b080470a361a843008ad72ada2b44154912b154212f422d9179298a511c32495bb10e6067434383ab14251a8642a91d90d561b72078c323065a1b9c28d814d210605948f1954918561f0c3e287b70b861ebc07889d31a1215fc1ad880d0eea1ad435086e32b651b9e1918161008e146c373830d0dde1d5c537956d0eee29a23abc1611f020c8c19681610dde0c343f6956d0ead1fb6191832d02c21bbc023851b186e1aac6aa8ad10eef065c4744757808e1fb456b46e78dce05840b784db1382011c37387570646444c53488dd11b20cb48a3877722224384322865101b2336c529477782c2011c4e786dd2ada1aac42a8a6e8eaf0c8c196816109b6146c0da9071028a09740d187b520065214ae246e786460cb4307804722262b440b0846b0dce21548ec86ab052e30dc54146e795ae0c6c8ed92bb15422ab49ef83651ee11b7661b89ce8647011c8aa816106460c343778bf70a4e55b45f986dd15b24a2453883290f5255a45dc46dd8652355435583d08647011c8aa87c902c2)) (q (ReplayFast.packedGroup 6 0x11c05682a522f20c2482e94c7164212fc28d88d915b90a96023812d22f20c3482e8bee853b14b4315899912a6483c4388754851f14a48be412d825a02b419c8047015d04b614e812d07ce214c401828f054a280419681c6825b02b4023828f14fe282418480b305460cb41b383bd09ca04b214ec29d22aa284214ec29d054b0f9c57c8846853b011c8aa8ace851f02b414786df053a0a941f3887b108d0a9602380ad067237fc023828f053a02b436f89a314110a760238339037e02b4038829d051e0a941f388490b86145405684c501e230dc3ae86d501850a961f38847008e0ce40df80ad298a1d5a14ec047067206fc056828f01e22b24195813b00e22b345048729063a18b4a628add105e1f2c4578a9d03ba4a4c63180c309ca11d2147c2a5067e0a7418e80ad0cda011c19c81bf0a7e0cdca60864505f653c4108828f07ce211c801832929f206aa147c28f14110cfe02380ad06722b3c1f3884720060cfa152d155054a0f9c4239003015a0ce4023833f837e01c456e8a10854b0a740238acf0ca62b2214ec0ad008e0ce40df817f159a0f9c423807120062b745074047815a03c419c9231053a406c06188f1008d070e7a3833f1ec904e63558aea808f48c407880ad06720a7480d80c3008e04e428d81c30dde0a920e1c6df097e070a152c1392226011e8aa8047063602b419c8047053a406c09c83b30dde1cd435c82a5246203c4061851b097e0ca424781c729e643841b383410ffa2af406c80ab0b863f1c146878308e90ece0568139246203c419c80470a4e0a7480d80c32ad244e487a86ab22aa0d0440c8aa4827348c407880ad0672011c14e901b01861cd41d9832d02720f4435c86ef0b6e18842478aaa8c430ce480d86df29aa138c3c08ab68b6f0c6c15e82971e790f4691880f1015a0ce4023829d2036030c1d9832d02721b7cab684e3156e43d4ab68707155620fc4838903063a1b7c394851b097e1aac2db8a9f07a235f41b28621105e2bac1cc910f0b66191496c45b78dbe23fc2d987031f86221a1e8c6ab1556146c54f8d7d10721efc0ee82af14410ece1d986ef07a2011c0568339053a406c918831b1102476c95d93df1ee24554a2743d1a46203c40568339053a406c42780c28767011cab6923101e202b419c829d2036030c8aa88f115a9054e0a982d2860b2a1494942c78a36147c06e429d808e0ce444e41c38eba421ca9e41918b860d8c248412da8be1fea05ccf8d123e36da023c047027602b419c8191203648c4096829701721ae2096c0ad0672011c0c8901b065a48c407880c3027204ec36f84e3157602e40c586ef091e1e0455740b9865a03c40618139027602b436f84e31576242c487851b097e30dc3ae95970d5620bc41c8145200642a488787f70f7e06843bd81ab2a7a4a4c322864f0c9a036407280e102ce2b4c38f8fc1025a2a8c55785b7017106460568047065a064409c851b097e04ec36f829d141e136c0b7914709c6270452a82c70ff620bc0e381c2858f237c196910f0fee191406c8842853b011c19681910a3604ec1638047015a12fc28d94c511a5064691886112462011c07880c309b6028c196829d01b62b748bc94c50f8e1bbc3cd87b50fbe44c40c880dc82d712fc2dc9295076504e667b80ac808f02b446e8047027241740b541c38eba1ae20b5ca73036a14fa09cc04707a2455405688f115b5011e1e888dd22aa0c3405684bf0d5e41dc0a2851b008e02b419c901b09b60c34194920502de27048ce88e711d648c40b590292b2e008c5128139091e0c1452685251185011e1948d03015a1abc18684bf20ee0514acb8a87091e071c1a087fd0386424c3018046838702b428d84bf11ca11bc3ae8363150e103c14b81c291cb1494417883920061efc1f881a5157a02ac90748dd87a2146c05684bf22f22b7437788d98f86170c3ae48c387ae16d2182c30d0156026c1b381a5064e1efc18288a12a190f4691880f101860f4491880f10186136c05188c31fee3ef406e80b522f20c345e1843d288d230e91894fb17c51e0619687808db71b6c3e348b5a5ce300a440d15515a9219e21e8dc490bf00e44f9485594365072421cdc319b52036060900a8d9b1b342eb46d3864a1b4a22fc02b08bd00be048802e8feb10f43fa47ada16a02b22bdc02924810fbe1f7857a8d531cc43544743823222d227ccff31a1d124628d89d2882b00ac4d4433b89aa0cea1efc4f907bd0f9e89480ac81e31be4078413b861a1c6429080ad065a497445390930e861eb436f91630922206c1f391d9115a41b40d680ff0f6e068c016823b012256cc09d9587082905de2648176900f11acad147f188b62482243c68d090d1fb60508b168f931bac40347ad8a4256a23d5c3132a9d011e56f8046825b0adc09647a190be1d3a3bbc43726991dd629093a28eaf05fc507472b8136498a37bc6f70db91bee82782cf21c91b9e3db93a28dc71cc473046dd89621bc495646db904e05c2350c0ff19e90ece2dc84c9076518560dd864288ff057c23f435582aa05aa056c0ad01e2011c350861501862f7c18686db174650141aa46db8d42011c078861517be0c3436d89950c211b6e02380f10c2a030c7c080ac8d6b148c23183d31c024e240cc86a5221640a2350c0ad01e2011c293861521e2030a31ac4cf1f790c2e394830b0c69) (q (ReplayFast.packedGroup 6 0x10762c792e287f7046c74543f184ee3e121f3c3ed1ef10f8e78981fd03ee098477a93ff07a309ec6f443bd8cf23de21d9d40f1bd10dae5a18b5906ca2cd21b3c1051ef10d0e1448f84868355647bf433f8a4e50d219cc44d14890cae06d80e914550c961138daa854b0f34152431598ba2d0a186c6df0e3235da185c0271d510c26016851f0a422d22171c02d16be223406e41a78a36516441c87bf034d0b2e1e686470876206c41288a714b21072152c81b0f8620943c4429f804e3a1a14ec2331c5d0a5e10d82c0851b02ec6d3425d90023a2a0e3c3d3228639b20e1c32f0fa2316a078c0f10ee906060c086090c162d220c0cb6d0c1a2d120bfcb3706ca2d120b5c02d016602ec5144167a0aa49fa0a9c32f0c1d054619780ac81e34594078413b8c9219445a84139862a4c9a096c6dd19b103c62909058815b14848444095907e0c9454e804d09a20c2a023c1ed265900b60238339015a00b41758175037e39fa039c1dd05620822019c6ab0d5e45f4051402d805a0f9c42988031096205c42485c3108e400c0568515025a011c078832907e2071c0d581ad02c6125406c8033012a448c051883f224642a4262914719a20c6c3ae8983278e11d40e681df027204ec8648889161e01cc0cd940d0d762bdc3c1809b23f60a34581413b964e2c24ae280730c8a066c41486bb0732554209cc33903820b041b54095806604b401683e7108e400c19481ab02c6214c40180ad038e21242e18515098a03c46688095031633745a08b26812b1d74acb815d014500ce04a812d02a20af404382cb005a0f9c4239003065206ac24b813b107e448c0d680e101b205a40b3816310a6200c05681c707e221242e187b70a2a1314668831b278e04e44928927160a2c3c85c95c50e421c7c32781530d561ac416b883d028a00ca0a9c3e7109620ec42485c3015a13148468703223e053c66f41399ac204dc954813882a300b41f3884720060ca40d5813b10a6200c05681c715ba04b4023833903821ec450a91230c2222e445b83f1143212540b1884b102e21242e18cd1063628949e3865b02d61eb48fd8a16812b04b401683e7108e400c19481ad01b2214c40180ad038e21243db8515008e0ce40a8818b012a05fc8d881a503820a54055808702610546096802d07ce211c80183290356125c425883b015a13140ee82b102a2021c3e04151825a00b41f3884720062b7442485c3015a14542628047067207048f2875d0c2104ee01683e710921edc0ee82b105c60c9405590b1285904e6219813107c6181203bc4d50b9a4582016c0ad005a054c09686df008e451c09d912306361ca403b8139061224ac4968b11097e146c2718b0702a2523458d953d0c92229c45585c310ea11d40ef8073281a066c57887830606520c04d828d15f505468918b11125a24ac18d93c7057a05ac57d815115e20e041b281c2827301dc096802d02a604ec18d9123010e0cb402380f10272028ca468d491eba146c12e90e106ce1fa43f589d4827304ec196804702720604632848f1319060604382bd059604ec18d93c722460cb40568181097e0a740a88381008e123c14b8b791a5e3cd41d48f32853b0c6c8a3852d0c5620347dd86ab20ee051454d82d303be50aa0c0c32d015a1b7c02384e3091e2ef40b580dc8273021c15e82cb02760c6c9e39123015a1b7c023892d1622146c2718b0702d62bec0a88af107020d940738f6d1a7e05141d6813905ad05ae18d852d0c560f4c4cc920f1f76139c95b4077825a00b40a9813b2246021c05686df008e03c40ee82af186e0604acb820f05961aac16381450b6601dc3bd89b28277021c196813b015a1b7c02389e113be05bc1b68bd509c6146c5e5816b0316025414b911306ce43845f380ab236505ae8a38319042e518c3448073017e40a4109929082a7054c0238339038204b4016832d015a1b7c8f287b128920a7c18d872902d60a941848a1d15e2138ca938b070f9622bc6f786451cf2268c57d829d16350a9602382a51cbe0a5c8bc8a1c854b0a5412e8145031a07f4169416ba3ca1ec45cb831b278e0e1c056804728921b7c0788c372b2e1aac0a2816b01463a5c28d875d0ef620bc75095c5074e19d45c6416b863605aa14fc047027602b4195917917aa531404a851b11a5054e023833902a505ae158947480ef021c18d93c7228e1ca441f81dd186e154c03b82af09be3ed20a9c1c11cfd00b68aa8047005a0c345f7812d228e0c2459082a514ce27a44f28307010e0abc0ee883f0aa630dca3180bf07f500b68aa802c82a34b4c8ce402d825a00b402389e713c602b4194815117d20a7c859834321c2125424b816702d21ff43ff80e10f6e20ec40b815317ae146c1b381a3028a053c8ce877317221e344ea816a82a711aca634151808e04b4152802d14ce27a44f28151052e2c842a9832503ba054a0a8c04702a22f5c28d82a514ce04b415e808706520d9c8d690e082a304b4891802d825a4174152812d008e02b45f78a67065205bc0168295053e0a5c5f48b2103ba021c107836d0bbe2f5ca2486af20ee051418c82d2805b04b40238bef02de14841528a6713ce278c056870106ce0d0c85980e101ca1ff43ff849702ce1edc41d81a3028a00b448e87730efa2e443d1877f02a21fa45408f2f057a2fa2195c339038205fc53242a5825a) (ReplayFast.packedGroup 6 0x36ac0498109004a0aac3f0879507ce02f202dc11b00b5094601a8f831e2617ac0008ed5045207249934207805a07ec3aa8d48839307dc15682b90576352450f876307c2432a087c281100100d60168001006a07c40fa81f31e7a40dc6a480070a72097c6f4869d1ef2043c1fd8a30806b3e0c78985eb005a000476a8229000e098412d81f903ee0ac41578f7f1a922d8c36e803480b7016ca354107820e1dfc69740ef94a21944536402f8012539a000cf831dea00040178f3d040e09446d580ef1efe15c433d826f1bd21fb40e440ef9f063cf46d5823b005a09bc6f482f3040235241a8827102123e142d085fb06664124335866d0bbe0aac7bc80ef0fc63dc440583a907dd0bce79e826305e5094677a8f3d1f061ffc128427984360862128cf3d04de37a41288ed50d721fb46a442518e5a2032103c02f0a7e3cf2017c0011dea3e0c0178f7f022a3c4c1de82ad0572075c6d582bb052a081c76a8251048a3e14143825c84a337a4142820b86623daa103c24109c62c6c50f84591ef1075e2b885af01a63fb47c283e1008a00e430241159dea0a5413c825c805f00041568ef51f0607fc1018ed51a9215f43098f13022a36ac120802f1bd24a6c2cf8f84822b014c2d78f850ca61882000c02d1f06000479e8115101d072632d8d48822b000479e8ef5039204542e6824b0e86154a08ac1150002081a0e4c11500023cf477a82090b9a092c1ad40019f0604547bf8ef5005a00046d581c903fa3b547b08241000e0ac415783bd14be1f5c43782410ae216743d188030dfe02d48e886170bce3f4a0e4cef5022a3dfc7c18d4903923de2000c1151efe00b47c181d7024e07f401c8fed1daa3c4c114800707c60004ac441d79dea082c1288043203a0f4208acf83022a3cf43ff81d68a7317fc79e41d7822a3cf40168f8303ae203a179d29b0ff9045629c85e10bba1be477a802d1f0607fc10181151daa35247b08dab0482297c02980070fa61f5415787f30f2217a40168803166e01941794539805a14e479e8f830f12203e6d5823b000e077413147898a723cf47c187ff03af3cf477a826f1bd2075c2e683fb101917362e68f3c83af3e0c77a8f3d04de37a476a86b91a92075c9ff46b98afa08d401687548a733bd40168f83197a07fc1018ed51a92014c08a8dab0482297c00387d505620abc3c885390bd33de4085882d08ae28ba29cc241005a1e8c5b588030a2a131405a810b0a721d8c42385e90bce1fe208acef5022a19b41e8811d0d723c4c12382c08d733bd435c83d1901e37a208ac0ab1dea080c6a48053052a00b47c188151bd204743c487a3100600d428a83d1022a54dc223895316a11e2604b811d040635240ff802d1f060ac40039227256a194c0228788902b3bd4407c3d10685203604d824b2669202626188c68eff1dfc79a47979e164f446d1478f84a24cd23c4c78f0b761e243cb83a9082a501c1b84803805a28c232dc109004a196c6fe475580521d547bc47ff8cfa3de23fec2711f091fae0878f788fd3086c066402f805e3de23efc3bd1efd1f6605e84511ef11f4602980688f9b34146b5810b1d0516a6976866720924a6c2d447c189a613743c147b389ea40623d8c4f712351eb685085050ecd0a36306828c8f4700b45b147979c2e38541148e188f1f3c147af82291d8d16a62d4842e85b3116c16c478da43a05ea3c4c7891edd1e063c68f7a8b771e047ba459d8b3a15dc2dd938b28151e3676782291e191e2676582291e111e0678582291d991dfe0828ddc8ef3168482440ef8f4e03bc3c147578ef2043c0848da2820f1d5c6a0810719e11df643b82e680d30094034477999ca04346a84765846a3dea3b1c57d20121d8a3abc10f020637923aac10f202d1cb608d83568e0307447f346ef8bde1a341248c950e521cbc520863a8c2709ec35c8de88003000476a8251008607c477a864d1e2609ec80e8de88003193478985eb07c208a436e8d4903ee3bd43268f13045217ac2b88f790cf2184c434886d0fb2215c3cb800103d11b762b883e10af61f5c43783bd0c250f463268f1307a2193478986b99d16000c13c8f6a8c9b17ec32646b1851237a4a0795888cb70eb47bc46538cb6047404d86531ec1196e022901c8ca73de47c18f71082a0ea440892b50f260dc470d46059a9218147b8464d848e4c52310c2891bd1170612585ae8aa316ac2a5c5fb22aa198a0ebc3e1046a15f40eb82350afa1f343eb87b310de184c2a890211eb90d6e1388f852536154a015c10f07c2101c7b883a900563dfc33f88150c4e203c43285c11ec2429c0bc82d11c3500ae01581f51dea014c034878d0f1e1f64404854b06b5182e8aa866a8c0b556440a8ccd009d17361328f128a7f14fc78945bda25e226a2dbc1231d15154e1378de8806b034c128821b006a3de229fc2651de9139e2f7869a87670ecc247c4530e5901463bc8a46809f19bc63d40359daa139c7b880450afa352401487630faa1f5c3c8886f1082123c02785890b263dfc7c380351ec1013e0228d4925c621fc1d084d100d2013c02880531bd23bd40fc90950ec9123e07d845308ba5134247861289cf3b542be8d49005247c420a44e38b7a4e2c52f4245848a4a6a24bc1ff0785123e2f58f128767123c2288a3e8123024c04883b31e2512567bc810b07da123e52384571471)))) (q (q (ReplayFast.packedGroup 6 0x1a40cfd2310c2101a60168a350e321184a4486af112e227c8548837254a35f43228a272b7e2b945154037862601641838037005a2dcc0348b46806f067c26d802d006e472c1f7923116c10fbe5ba86af060e2dd402c8b4b0632001c466860d0e7d02360c49562806f0c6c918802d00b20c64003830705c600dc8d287bf114223f40464037806e2d220cfc02d07de0164183831b06322dcc5b88719168e2a5400380b526da227c3de9231033e053406143ef805a03ec02c83ef151602d418c80d308310fbe1f78428892b454c215d231018510a601680fb00b20c6c18c8b4901a602d420cc1bb1ae90fc63768b82868715bc9618c5a866b1b7c0e140598a4a43c419a93731f7a06e426c834300b200b454a405986860cd49b981b924620c6c8aa802d060e01621a1c31b066a3ef426c92310686030c8aa8fbd09b24dcc0dc8307005a054c5b9434386863ef426c83efa4620c1c8a980c2877b00b45b84343866a4dcc0dc8fbd09b20c1c91880c322aa0d0a1c8c02d16a90d9e0168b6c868700b40a98b7485830594160433586260cce0dd937285cb4b5c950405780ae3f1206bc51901ad0816357820482fb13040a6817c858313045ff814d10c104fe0038a370eea036c09f42ab805a2522138c02d128909b60168a26835306b40d48327260d09960388a9484a34c1424840338df200ca110c17919fd081e2ab9392827704ec59442059946455a096c3770259075e5a387192a2230c20e7c2ed16a5069e2a781a2822b070c546405980b22a62087c5170e290166197805881af147406e40bd897e1abc28c8682812305340d3408d969201a6a628ae880b32a6454b9587151d00de35780f08057070c5aa402994662ce42278b468003000407d80ef05c9000601580ef1a9200b4000808d281e3c4c01b81f903e23dfc76a802901ae28c451782c10436094c2bd8dab0faa02443cc87d8806f00ac000808d281e3bd4ac48f791a92014c046802b01de00b400080371efe0eb42db8a31145e0b04228821b04a636ac0488025017a52640344037800217bca078f13005a32fc2c281ff0b4234f476a8665085610a406b88c1146222f451782c10de643b422b845104361dac01b80591ee1035e01682af023a0c94003408d805603bc6a4802d1bd2023477a81f91efe035c7c28f790cea0eb420c8b371f822d4206bc08d04da3bd2046cde9011a3dfc1a18de9005603bc6a4802d198232fc000827b1e26092432686ef000e0b046d5812f017606fc0ba86271ee2163c2018c44811b37a41a18de90056330465f80010bde168413d8f1304921bbc1c883fb1a7a0944332402b9e7a35243f5810f1e7a352401680011ef200ac7bf867f040e00ac7bc8f3d1efe19fc077802d1a920eb459b83c306c62d8c000878d04de02345a88439168a101c1b982210146001c877863716d902367bc8f3d1efe19fc01683ad166e02347ee8e8a80573de40878f3d005a00042c2802b039e169c0fa81150bea40e410d915501ae3e146e186770ada0aac34f87e30fce3d7208ac0ef005a075cac1402b800216147bc810f1e7a03bc6a4802d1dea09c47c2802b000e0994789824d0409043e79e8de907e231846f485510a7103be99382bb264e0a5408a800101de503c78983331f0a043c74543338002035c1de904681df35246f483671bd2045499381f91efe0ab415c83331f0a0a0c78992ed0eda3de4218867501dd0cce08a826d8002455406b420d82ca131c9384207a0720fbc10d82071da904560008ef5022a083434686b11f090456199820d0002503c08a8f12841b3bd479e82711f0a083479e80011a7a09b419a402b9e7a000410d929b0f3a3734015822086673bd46f48c61055a1254142827b1ed63c4c19985a8892b0d0c6f443fb8b0a0b242d08e3b13f10ef62f783bc87df093481c40d78bde035a1e8c55507a10f9e2c882570c810f8e0288a6087a3157c32043bd8b5640921adcdd9044e375a105c20b19c90bce21e8453169d09be0168b6a84a313cc3a4842f093e46f2123c02d16c9082e69282271a2d081e2bb8029202d07262fa81c883ef31ac6498233184107263948c94809f1d5c6978d9302163cd201ac6bd0f4100060008035039207c40fa804f22aa1a74a65404f9f06072400081f51efe15c401a81f11e7a19ec0f98d49005a3e140fb835704ee37a402d93a91b5603ec11d82ab1ef21f8c1d68863009d07de0e4800103ea3dfc7c181f10d2a3cf433d81f71bd20774016800712ea08ec51883fb1b5507de7c281f104ee3cf20e4c035000207dc0e485ab0306152a0e4c1c91e7a07dc7c28275041507de76a81c9006a00040fb85511f063cf411a857d0cda081c34e41f7839200b476a8f831e7a08d4003826300023e1413b8de903af016c74541c99daa00d400081c90b56075c15d854a83af3e0c01a81c9000216ac0fc8f7f04de152a0e4c00103f23dfc01a8f831f0a179433781d703920ab415c825083af00040fc8f7f1f063e1433785e503ee352401a802d04de2d8c0eb8dab048247449c6800707c20e84157849483af3e14337802d048e075c976811d1bd23de4218841916a109be01682bd0562075c049800684a3075c049c2411b5500d601a8f8301261ffc79e4093806a3e0c00081f90fbd00d6789802d1f06000401a825103e207cc79e90371a920d5c29c8de900b6) (q (ReplayFast.packedGroup 6 0x48c436b80068e2b1da4a7442d782ba0b5a387d037043e08e479346fba9ea1bec771822d1d751bee112823f1e4d10a60b78429216d1bce0168b428c6714ac31946ef805a2572373c44908862cda36ec1d1268d1af606083d70ecd1ae68c38eee8d6304e43828d1e8d4308ac783469f847a08ac75d44ef89de087c6a643499c6e0d2410e8e58869f0d3c118823f1cc90d3e71682391c6903e698f80f8837b090c7ab40f9866214d40ac82e101f21a7c0de8e3d069e1aac36a81f1003a548c169469fa24616aa07cc33102b214d451d80f90b551a0e6b48d6b0462359233fc4630a52031ca71466f876a41146ce466581ea37ea32fce371d5609046ba465b865e504a329c9bb0f85066e0cd82130d750f962e187b7090a0f942484627a236478a2f5c3a5271d0ece28a90ba867317ac8f1401980320ecc51e833914c118863758af4885748c4215448f8b5627a216cc16f126611d48a386d3042e07ba00cc48f05b1005e00b80190cbd0b6616c8b8d089e2ea22a9c0db065e37b2156cd7d0aa61b82034d4c91a0201a209cc2ad0271185e33c8f36872f01ec1cb461388ea0b848b793a9299610ca302c6ab05ad17fe801832f161a39da2f5c1650f8a1ebc0be45e9a0964e021ccc6df0d5e536492e433d885e10c41cc90488197194406540f9a7d2057419e80f90d89179e20588830819131e19882e10d9e10640fa82d480cb019442543f5898e0594592424982b20cc48cb931d08ea0fd41a88503165a09240e44195829a1f0c3e287b70f5e06522e6c159204516de7e38b868b57056400e84bb0a2a0cc41708fad1092170c18c81f106a1169e0ac8e8a86db13541b689c12775167e499807c8297037c0a543c5878a304c43c459d829245621b7c15d0d9e0dbc49b92488afb073416a457b9886098a2bbc043019d027e231809e8adf0e4c94684dd239d157e31680c90f59155e6dd8d9f0dfe37022aad0a71ec1154e355814505b5023626a808c827719b409d455182b230e216cc0fb05b106ce39981b2842f056410b402f82b251b2009c013005d153e092885e8a3b0564a0a44ad82b24f1a23ac15905f510ae01b92ba883b00dc46543f582b2302a16bc15905ad0b6e0ac82da85ab056416a43bf880e10721acc0372a890cf60ac93d6865b05645fd400582b20012191c159067907be0e881ee86370564181431982b211d2189c4ad19210c361f0880680fb01f491543078662551a169c15905a50bd601b88fe851f134c19141fb81be0d620edc05303b5075e1878e8a831717843c64159863601f2054c4df02b101f601b80a900fa0fd2054c0a900fa45541898516815301f418380a90632062c19692cd065a1472054c07d06260cbc28a831903160c1c05483bd0dbe4ee47ea81c3108e02ec1c8910f0fee415c5a440a9815200b403e831324d22a5a03ec02d03ae01f48aa803706262da20ebc03700fa0c4c0eb802d16ca07ec5d08a2e83f700dc0168b650e320c1c05781fb05ea054435586af051e2d6205ec14d0179075e05481d685eb54445a142cf89fe4fe2162c02d12b1075e1898037005a01f454882cf060e054a03ec02d22aa301c2158513060e0c64189896f12e2001c03e8b7329d60c344238849146e208c3db85c32126274482f81a51696051405583bf16c2118c26a852921d21d0419d86fb0d56071c59e8fd316ae13aca00413f9b061c342e887c8815305bc0eb407da2aa301c18c8313085613848a3800712e225bc183816f0dda4fa48fc82f516c20c9c7d6813f058a21240a289d120e247d448e8b4b00fa049408f913f0152230a215c02d22aa301c1898319006e001c2158b73015e0c3451b442ba2aa0c4c603830715320c6421580068a971aac19390652af110ae289909d109227442158b4a8a7f048c34c4539888e2cfa1fac31307e90b3e1548b5883af44048eb86ed059e075c932451d8ff627ac80190a909ca41fa28bc02d16e9138e0168a928857427442487b717fe417c0a2950500bd10a648e81c088331b3c26991f687eb00b45b343ef88c2146440d43bf897e1abc8bd846e861b1484a7586e710910b8e0138eaa82ef09cc13f8f0280cb116c032883b102e1ebc0bb87f083f700b4618415982de05640428192806f455401b410f94fa207202cd231003900de1898037232600b40878b7500b22d2c01b830724622d840fd82e3167a0c341b2802d060e469422787bb10420fd461842e3805a13e45b7860705c60c367c08a3685c700b439e953b16ad07ee01684d9153247f43a2410f806e136437687130e1e0b3c087816f23ea075e0fd82e6821f00dc37684d90e1e1aac02c8309005a0c1c9a2810f152e2a4c4c59058821f00dc37684d90e1e1aac1838745006e0aa4016805905c630c2073c4bd021d01a63508cec806f0c4c034802d006e01641838a3303ae149c186802d22722ce49448a9501ce2d1a186d23116b9075e016806903ae2dc2073c14d01cd075e034802d16e601640eb406986360c4c1868069005a01642138b7524622d841df8f8115310efe0168307040a1834618430d862601a4183805907de0c347c0842a861b1c6418484bf017a1abca44830d029a02b444f85b3106e11bc1b1901b064e00b454589fd1512135c8b783be87df00b41f7923116bd0fbe0348307005a3e040a98a9680d30c4c183802d006e01641848a371452) (ReplayFast.packedGroup 6 0x1b1a2adc01110d513b60088fe6889300447f443e980223eca1f1c0110ad9008e008802287470044294846325f50d866a086751a850d7e2ae856886bb0d7476f82251e450d7611f822d1d6d0d264418d2a86533dcc1218db2864b0c9476787651e6d0c961928231047e3d42192cedf04723b02188c21f1a250bf67a88f370486365a175c13927ba001a162d00703a501d603a8b35169e11045b142aba37654dc517423398f230bc1198ca884c336ec77082271e49096e1d685711bf90866194950e83b30c9c09c81d9000d034e06982250649034e76a822b1b09024e0498ed51b0a090c771409381a6024c7c140d3847e034a0ecc34903af38dc1128e5881a708f46de40d198de31c4285405181a20144069843d088e2ea2069c3e301a3293c068844508922912068ca4f148611745cd4051978e01442298b9c819f00dc866403b80760e8a066c0271d3502de316800680cb396471b82271ae901760e881cd28c24d94003402184b63674003401f80220744995401787c202dc306863f01a6369a008c017019a00449759072802303340688017003e00440109053015d004601680170e1e3f840088961002e033429580d12266414c399894100ca0b12010cfe1002d007e4bd80118042033400b923100221c1416280d1098a007c288853b108e400c6b080d906be0d849808e77035a0ca44b8401f819a00443828c65055500460ac801f0ace004410c8017019a14acab54011819a005c3598011003e033463280cf000e075c02e8df283af001c008801f019a319406781d7002e48c4068912322661ccc0e28cc705d6353a0ebc139000e0aec6f940cd805a075c6b080d91b8619141af802106c24c0406680d112da25c4952832f0ed1075e0eb80cd01a209842b385630ab618e40ec82fd0bc600b44a0896d129244944b042fd9956005a0ecc02d019a1c3c008801f03ae033c2ad85670c7225b44a492c512c1075e00b8635019a0b1400b90270e66358406c820c819b033407c8139000e159c2ad86412792075c4f0898d0c1a02ec6de41d7802e0d7401b8e6f05f9033607c8139000e005c008801f03ae03343a192bd13c20c3c2d341d7a26a005a068c26101a2075c4ee40d18eda04e4068801706ba00442b3801f0ab600dc95e8e6f019a242430240d184c2075c06889dc83af03e43b640d1a0a6005a02ec55b0592370a00bc02d0eae005c4b68139000e076401b80110ace156c02e9219037235846e185250baa4a6c3208d6680bb1d5c00b896d0272076401b802106c2159c1af855b03ae01746c4864101a20aec12f41d7802e1d5c4b6813903b2159c2ad863b195e32ec06885aa802f076400b803704c2238c7c080c30d5e25a409c80070372075a02ec90926e61d0c62b401783b200dc2b582610ab61d5c36c835d06c2017400b8dc30622149465785e71f0e3cac317868d000e087c7ad431183b200dc2b582610ab61d5c36c8567003e252409c8007043219047c38f2b045a3e9a00bc05d002e0c44010856706be158c3319250802f005c02e83118ad609842ad87570db2159c4a4863907d1005e0ec875709da005a02ec55b0eae0f842b3805d0c7207642b582610db200841ae859b12c20c443038cad10fa4c4446b82031ea9166e2ad87570ace18e42b582610db20fa609c89231f4d0c46130896912aa25043d2896080bb01741f0856b04c2156c3ab86d906ba159c7ca8f9f07d23e9c3208139267d017601081d91b8635841f0835d0ab621f498893ff0d1601720ecc75704c200841b0859b0ed60c44016896d12d225544a486af134225043b781d90e811dbe3ab859b005a25b4130896912aa1abc18889490ad6156c36c85670c7243ec4b0473f82b23e0a188c0210e7e0d7c188876b0b361d5c01687408edb098401689688ed7166c16245ab8272001c2b3801f1b7a05647c1822b04323c9a2cdc1590272001c3ab85ab13c20c3c13089dd0b3615ac2ad86d91f0d1d5e1308757005a1dac4ee85ab12d11dae016875722aa1dac16289712252211c8018e7701b235823b5d15511c61c144bd476388ea4ea41704757a2aa25ec2938c6523b6472c26d802d0ead005e010856b06be156c92880171f891d5e6b080d911c64864399894912aa250493f814d0ca51d0e08d8d608e8325c4603896c84c3098439fd15512f5098647189771ac2036413086b71fe624a48c99231005a252447a897112da255493f8719091f0f943e1426191c600b439f8261091e1d0409c8007057e1c146c78743110a007407c89e10eab0cbc187860e8e8325641978165180e1d02247c02d11c625dc4b88139057e1c146c7848f110a1d0a130c0210a6224fc016826101f223d23a1c1390ace156c9e4864109dd1d064b6880918ca252239fc02d11c625dc627894112f226043828c0712fd1cce01688f48e1f00b446046d7847e3b12302c64105f913be0ac825e898f13bc14f42fd8ace007c10c81d284bf2e4c12f800685271c3c81b8f03045a3d5a130c0210a62311a127c24f2465074e13081d3000d019603293f08423226c16d41e7828a1812003c02d000e079c26381e7005a001c52b82fd0e65079e016800701f2056419884750ede0b8410882ff22de079c36b8b1d16421b7c1978d89160e03a4328829323061d8236bc02d0dae1cce016915f000d1cb601b81b906ad02a605485b68daf))) (q (ReplayFast.packedGroup 6 0x8fc697429d8f3a1a0c11b829c8f3b1a0c72f823d1c591e6601b83b50cde266c02291ea8f2b17d42c28304886710cc218849f26310c0e2b683028f1b455400b459d993a327c28545759aea3aac11d8e6885cb18fc098408f9d0635bc11e8e3080af015c172808e80af015402b45718c22289c1b28a2888ab113459a43d1805a017c5ac429187a228bc22a829087a3114c2288a3086d319b40168368879b00b403a436986d2111459f415582aa008a1e2c51920b10df61e688f90c060f1218fc5710e190b366168237194d0b160ac8df282e70f447fc4169a17a0c12099c133183204c2023d08b223d0046294837d07a64e249fc853109da0e8c008910a802f005c07c8090802f00b44af895b063e011c5b586df002e131489388471092212c80185c31076301c5b68fb102e62d6c355911f211a1c0c2ba8145058a0c9c1d981ab221e1fdc390871f02d2193c070859c858b1544169417382b21ca43a782cd0ea20c0c29693e705a9011e016831f008e05cc00bc2912462005a0b9d1c324d22a4a023c31f005a2db40b98c07008d05ce18f802d16da03ec0b98c070f4505ce29a801727d21852003c173000d086e10d82c48f13086c815435f84360d7a0cdc19b000d18ce31980068db31b6400342d985b2001a337c21b0cdd15ee2bd8006827304e400343d184360f423bfc21b25c1157e2af800687f7086c1fd477d843646522d4c21b0b511dbe10d8d528393086c0e44035843600d23b6c21b21a91dae10d92b4836706cc003407380e6001a04ac095000d085e10b8006805f00bc0034345868a001a0f7c1ef000d0b0e16180068ed330dc003416184360582369c6d3000d0f761ee80068ecb086c80746878d0e001a3aec805000d051e10d81468bab086c2ea400d84360032007c21b001d004e10d80128eaf086c6bf473584363622383c21b18111bbe10d8faa8d8b086c99a46bf8436325233fc707000d196e10d90dc8caf086c61e46418cae001a31fc21b207118ee81780068c6f086c820462f84361e72164c21b059101b610d806c8c53086c976461d91ee001a20ec41d000d17f6a4080068b5f565c003455b843651a205fc0bf000d154e10d929a89d3086c80344e38436489a256c21b2729126610d85ae886b086c2ad4419843617f212bc257000d078e0f18006863b0c74003424b8496001a129c253000d09361268006842b085400341dd83ba001a199c61d000d0ade15b800685630ac400343318c5e001a183c21b0c7d0c1610d864081ab086c06a426384c6001a157c629000d096612c80068427086c31d41ed855e001a062c0c5000d07ae109800682e71bb43668c3702e607b435f856d03d5005e14880170122011c176caef01f60cca0c2c75d000d05fe31b800682bf55a4003401781220a44023831f002e0d9c016919304de057c197830482bf057c5a282ed09d605bc5a280b50a3603eca6287b5103a06840bf8145250905fe5a2818502fe0fca176d193016a10d42714017805a1cd41488091008e0c7c01b8b45002e53143da916b028a565a00bc0fb002e001a0afc02d16b5011e0238091100600b40af41eb8db211220afc3070122138c1488b6f02be464c5b6415f86622d6c728815f0d9e106437687190dde059416a81f505da0b9c36281eb16a10cc61988b450a4a05940a685210e320cbc17691e30c4e2d443e180ab07a60e2e2e1825086631c641f287c325950c1e7c08290808f0244401830701220a44198802d16de06d413786df09c620fc0b2895d099a10d4256832f0386478c8b18b510f9613a445784990ec20e2c3229251085a10cc5a283d9183e048c05d83e3008e001a21ac26f0dbe0594197946f22c61ed427284850342571c0514331812201c413740c98192001a183c09105220d9c401826f060e0c7e0168b6e860f0c1c18f81b509c50c7e18391b909c50c1e0789231014503c60a6865a802f0c3c00b4091852202440788e3904922fd419882e10c0a4ea42a940f19c720924535409185220c7c0488e3914da1c64505803702ca0cc4170860505fe45bc9d48307086a0bb452840918272001c1878091214a03c2302c33108e9024656a8e39006e04e4003830f0e6a005c5da89f101663fcc5f980910c0a0072148c75714c20a443a18be70f4604e400391550eea2fa433f87b48eaf4c7c3d142918f4629e4198815920ba11d417082ff22de4ea4a65843505211d0e12487a28523298406d8be9065e0a445e347418cea1c42399cc8f0e66087c10e8c6a8e67324c1128c668e1f08e46dc470186960bea37bc7010dee3d42380c21f04723c8a37bc22d1dfd1b767ba8ecd046a3cd21a7c34f1d0e38bc11a8e5e8ba317441f1467f865e400c85491e3114a2b22008c0110cfd1b6600886dc85b3004416c436d80220db209fc011027d04b6008812c8d8f004438041c78022071a362c0110ef9025600880948d6b004437b46b380221ad20f7c01103dd0b0e00882c2876300441d840f7802203da352c01118091a2600886a48ceb004487c431380220c4a32bc011163d01fe008807e8c730044344462d802252da303c0110f55181600886c48bef004497b45e380224d822ecc011128d02fe00880be8b57004443b459b802217da2a8c0110aa115c6008885a8adb0044814456b802217622b4c0110cad159e00891dc8ac70044863455d8022) (q (ReplayFast.packedGroup 6 0x10f41b280ad0212040c0878fd082a337cc12c41158a460a3a088c4f709ea0c6a07fc0e90e2903c64d591f481cf1414064d4970a8102f636d81ae815b044407f80e6811b0ed4131405981b603a4529402b805a02b40468ff3085600dc01580bd146629bc09c8059061e045430740bd819214840788719005602b40ba818708c202f48ab8fdb061e20bc05587f907961a1a064c02b005a02342158ba7146900ae078802d015a05d42928ff30856486406481510056030c0a6851b065e189c05586df038651bc5aa882f07a60942015c525243210ac016815101e203244b586df002200aa0a8c0f101923f7c05640c99fe600b4292921908560ef4064830f01e21c644b280ad02ea05940a980c3099e11fc1d181ce819302b42929219005a3fcc0b28331019226dc5a980f1085620cc1de40f1805a02348aa85251fe605440788a7124322dca0a8c08d22aa14942158a732432145a078c02d011a455401b8151027203c451b4151815a05d47f9830f092903c60ee861c815b02b401680f0815b02348aa85251fe610ac01b813923ce462402c8a11141e2834357830f015a0456193930a81e303c48aa8ff30856045454c8a97152a1c64290830f02a2497405688a70d5e1edc84981a701850546078811522aa514a08ac08d22aa3fcc2159405146e28cc51a830f02a21aac35782d70c2103c608a940501e10456198808d22aa14947f98a0315322a5406486df241e045210ac02d166108466918d14834b00dc17d408d81f6149404683d3242a0bb409c8fbd2462127c7e2939f034907ae0168b38834b138c2da405787a6149402b41879fe6030c02c861482db00b459d408d81f60234078413d95322a3454487190dbe1d6a078c5250a82136c9b981390375023629280fb0ee20a6407d80db01ea50ba042c061004501ce1d383ad1a4e089468c40418082319c639823918d501060208231047e3282020ccb7046a324a017c74b191e32dc1148c6a803f007c292877107a604e47de849f0e69007e0168ff7027a2274017801f00822d844c38b5e808304f444e8ff7005a007c042807303a2010451b8a350e3254440b7835503d60db2020c13d113a0c2403984db0a461cac7fb802d003e021437c8041016a036c0468b7501e21ef46af939f02ba481a078c04100e605bc23184db03a222541bb86b52419023606d80b50dbe5314a938ba1065e1e6c3da881d0f9645ac457814525261d8460184eb0c8a0d8c1fc83f30c06113c34a8b3b052a2bb2042cb4916962e84514401f805e04f4016801f168e224c06e401f808204f4039801f005e02140168ff723ae136c5b98a3316ba148c04695270f861edcacc91f4810b136c01681d1273213e444a818716ba0ddc35a8cd8805f01cc3c3802f00e604f4020802d010a475c5a34085805e04f4020802d1fee07440428b7324f613cc9fc921d0e1a4aac2b14085805e01cc09e8041005a02148eb8a32810b11ac017808501ae04f4020832f01b61c6401681d1016a06b43e187b7103e170c1f78775034a0f2c9fc80f1167208542b1870c81e3113c1b295ad1af90216039813d113a010401691d716e100be235807309b604f444e8041005a3fdc25f808516ea2d2451a8309016a549c3e187c70f6e170c3cf916b028a03c423786ab02da2cec2279427005d05b626d8211112903c61b1889515cd021625f86f908d601cc26d813d113a01040168ff701ae1abc0428b4b146e036c9fb814502de03c44179003035a0c9c2cf40f18d5e12fc37c846f13fa0d8c44a8798810b2e8402ac719145250fca43401f80e6136c09e889d005a3fdc92686430a8613cc02a801f146e28d43088a33065e1e8a02ac4b302da3004217401f8c8604f444e802d1fee03c400f8b6117422d7a00fc07309b6150c279813d113a01040168055169202d4186801f16750156078813d005a3fdc02a8ba116950156078807309b6150c279924d027a00b47fb8572803f451c9cc8085251a015400f45738d5e12fc05a93f7061a05143cc920118024a32078c07309b6150c2798643249a04f444e8041005a3fdc1de8b7316ba2d1c38c80b52a220c3459c81eb273251dc9464073827a22740168ff70376493432180c300e60ef45b98a33168e2a5406b832f016a053431340738ae600b409e81bb249a190c061889d00823fdc03980f08c1b13cca4b40738562183405093a928ee01ca306cc8927064efa078ca37146a03c45014573827a06ec31487350ae3127c2a4413d808200dc09c86290e6a127c1cd85492396150460084310bf604f41a5915a8327266c049413d93361a74182859127b9010602081390c5248c439a849f0736152460081b7086213a49e685728083010434784330ee20284279813c808322747fb80370ae2183402080a1273e15ec69e87ba808301043d6842e808315c401b889d0c1a1e5424f8549037612cc2bd800b04c64e0402081928f331e6459c47bd8052113c3cccba116791e567fb8d3d086518363ca87988ae322740168ff7006e51040ee862904021cd41cd83930f4e39bc600843100d234f45148a350ae218341878f6e8f7704f43d6c4f30ee315043b885468bb315b42ec47ab83c6098a3d1d1df28251e8636f871924ba458ca5388a68f3b1e747a546838f421e8c3418d148f4708d411c8d168f4334dc68e82311a891e7611f8ebe8d07) (ReplayFast.packedGroup 6 0x11566088c51046e3152215c89b242e1e0a212c45108a90fee315801887f3199c7ce41b3856e1a720adc4d103660dcc2e3951e82ab056c0aa43f1805a2d72062c0c50f550f9e1f3823b847608dc39f43e79b7a08e419ac1591b550bc60168b4685c710f41784231838a0b8a0f9c3ab1f3106061e78fd9090905b60e681d1004103e6016818081230e44220816c80ab1b743ce823904623b6a018c6e716a2116c59840078062184400381c100aa47941f34055806210ac3084031800e28bc0188091084a1aac2f64031800e28bc7d688490b86143c25d8319146e22ec07c81c100aa0514477908d08e200c42bf8fad108e400c287832f1cee42ec88781ab01ca0384390871f0c9e1e1202ad071031a07cca2d4007946e227451a83f90c2211ac00384db14663ef402a400787f2184444e8a3508d60cd451384bd02b222f426c86ed07f608141f88d83028a1aac83b830f000d11ae1fc8611113a28dc51a852101221094260814d266510ae9f482a907cd10961f38091146e109451a91932a5a28bc2cc8a30884b024451b87550ed10cd68ed833514660fe43088a37146a485402a4335866a54ec5154335946e0cd48c984f9082628d451886110e32148490a8461059628a219aca37066a28ca1fdc16f09b627021fcc5230ee103fe19780fe87cf0f9c51943f38d021d821f3ca3701220f9c9348a2e87cf28dc36f8165113a226451a42f18a3e02d443387f5028a207445a403d807a0bc21eac0430efd0bce17986f2876b3b7411e8db687471bb426c871286ef1a842ab436d9ed2090c6cf435d847a30b21adcee51e52089c6df4357813603521a6c555064208b4792433f84563962190c92f062f3e9c37f8fa083ef080c3894037806e0cfa02cc05903ee08dc11e8c66851b209c212425d805a25aa124c02d065502461468321141204e41248a0f062e284438c8159061e0cbc12e951105362814015809086430c5c5088249180e283a18bc72f005a48fc5014249805a0924501428d805a280a102c16f033f499416981f307e102f619780bc81f3067c01680f9117d067e0cf802d117d067e4678037049223841468ff311b6067c18b88b2833f04e401588d50c120c3c102819e862f00dc7f288e119fa0a3609c830f0032266c14688c4857f04a414b42a583e2168a0dcc4a709520b9c252849b03ea07cc1e34183894a126ca3f401d803a00b454740ef83fe1c4a05dc2371bf1016615f81f68033056409c80ef003237cc00c8059069a1c0200cc019017601640dc8139030629242fa82a50272558418241838032060c29381390a5e03bc0dbcc2d039102ee05d80a727cd060e2fa8139060a16442c682db003217d409c83050b1a163c6588059036e4f343b240198bea0164077813900320c5c1a683050b22076200cc18300310bae63b8c790a150afe60e82311829006615f80ef27ce0bac2fa8139060e43acaad858d0b0a4f9c38380ef281e55841908a49209200646db43218aaa155c11e8ec91dce1bfc77042bf8bea0afc09c955b0e0a0c1215fc2bf062e164407782b905d50afe0778139060e0afc2c8829d827207660ac93dc80b305640ec85f502722114182859101de0a740ec85f502722114182858d0b0a0c1c07782bf0d1a503c31484312ac204e472d8a4900b2355a0ecc13902b203bc6f9813901de0ae45d78d7481df04e4077899b024a049c19040ef8272266c0ac81d9205a010c2ea82b90e5a0d5c35883e70bde03bc34d81f506b6087c35c8f5886b73bac6ed82891e510d5e09c81d90b2205643838139001e010c06a8099205a11220ecc88302720d4c0ac8139133604a40ec435382b23732188cd1b044a34aa108c21104620c4468a41d983b20d4a191cc59189608fc62a414188d205043f240518646072200cc0511f8200621a8ce331ae208f474243339c623a6c11f8e82810b12a425284690109018624f84a300c10c762dd82ed85da08b411f8eb485db3c741128eda85af36d41158f1c83270d6c18e40d381a63c1a05dc1390176064c396899a832702ec09c803727b902ee71c80a70df204e401b81930e0e0b5ca48876d0c6e56fc2fa80f5133602ec176431d9ab635641128d5c8177266c05980bb1486034c0748dda85af04e40c9899b014e00dc18e947305ad0c7609c93c3063a04e216bc139014e064c183899b0a4e00dc29785550aae1d44280813903920b5a14ac3070be632942c6955a832704e401b819284bf18a455a41a586ba1e02053c0a7006e0a520b9c5f50b220c12053c1a504be00dc1a881b9005604e4199801f014e17d43b280a528420be41aa830502e6161434d43558a4e12748e54333837200ac09c899b006e06946f9425f837200ac09c899b006e097c00f86991ada17eca10866a834b0d2c0d281f105c106960d281b9005604e44cd81b7006e48c40498765279a0b4a0d2c34b03490cc61168dbc863b0b5c176c0d31b210b5e34f8138854b149c09c852f1902303c0e4429585760d5a0decf3d037a366a0ebc1d71d15098e28f873d08da1ce40844259891e478a128c02b1335073e97891bd0c4219742ae412d931e118c2688cd9096a1bc409685e3112906ce1b990e5264211f436083d507c506be2888a5a834f15f43a0419b8a6215ba0c3ca792035054e19981b2821f0c740cd409588c60252084c43d0549040e34683fa815b))))) (q (q (q (ReplayFast.packedGroup 6 0x2cf43ff821900ea1c5c1d9407580321ffc59b8515127a49a41d28a89108e14f47d680750556181459983d3013e0cec9c4856c8fff00640168b348fe70e94a50429780320a5a10ac01904291f4e00c81c48f9f191421846ff8e520c0a37dc72b0df60ea43de42118ffe1fcc1d682110681181e3e9862507521a5229cc019038a169a179c01905e6114c29c45d78032202a135c01904d513e627c85d707cd181600c802d0f9d0f3600c83cc88ab076400c80050b2a0b1428783e70bea14b43a386bf059b0b3439943eb83da04c21f4d27f0f861edc2e1848507d6067423842b9843607b209cc629063500663038019057204e414ec1e505f506de296829d036e1cf215dc7291106201c4cd40198032181c09c856f0c0e04e437f801908a90a7640780b08033181c09c80190c0a0a7427c82d4853b0fa415d86070539006600c852d0c0e02c4196813907d2203e0e481b70e65181640783e99106181217dc81505f60fa430e42fb85f6519240ac5e505f63d5a407c6070d0204e237fc09b0ed60b4a375c1d10d01115609c860701250d364cd809286971c3438986eb0ac50cc6283831a86431554190833106961bfc1a641618a161d1c0b0415982b21152235c15908d500d60ac8034818b0564062480b82b231320c9c15903250d360ac834c86430564190416d82b205b2108c159042101660ac805880830564020480982b24f0a069c15901a50b5e0ac82d686a305641a8433382b20cca047c159011d0c8e0ac8322805f0564017410782b2041a105c15904151a0e0ac8682834b05640d2431d82b20c7214ac15905290c0e0ac8302900f05648c2434182b20d0202ac15900a917f60ac85fc8437056410d432982b20ca2192c15906490bf60ac82fc86c305641b0405d82b20172319c1590c6519be0ac866e8af705642bd455582b215522afc1590abd20160ac8ca4809f056402747cd82b21f322dec1590b790a7e0ac829e85ff056417f480182b2360235dc1590d751ffe0ac8dd08ffb0564768408d82b202323fdc15918191fe60ac94248fe705649ed47f182b2322a180c159060105460ac81508fdb05648ad444982b211223f5c1591b0d1f9e0ac8eae8fc7056463647e182b2308a3efc1591b491f660ac8ef28faf05646d047d582b2378a3e9c1591ee11f260ac8d3e8f8b056478447bd82b23cca3ddc1591de11d4e0ac87528f5b05647bb47ab82b23cea3cec1591a8d1e6e0ac8f7c8f3305646d4479782b23e123cac1591d111e160ac8c6a8f030564769477f82b23aca3b6c1591d95074e0ac81d28eb7056468b402182b200823aac1591c2d1d460ac8e048e9f0564642474b82b232d23a0c15919651cf60ac8cc08e73056470d473382b232fa396c1591ee51cae0ac8f348e4305646d1471f82b235aa38ac1591a411c160ac8d048e03056473a46fb82b234ba378c1591bcd1b9e0ac8dd68dbb05646ae46db82b23c2a36bc1591c9d1b460ac8ee88d8705646c546c182b23c4a35cc1591e211ad60ac8cf08d6305646e4469582b23de22cdc1591efd16660ac8f608a2305646f4440982b23daa1f4c2350e7d0e762368d36869708b4795433182b224ba17dc2390dad08be0ac8331045d075e790822b1b6d072e0ac852d0ace072c3618750839705642b383e92309057e37f8f2a8163056405881d702bd02c60e5852d0d0e43cc0af815905a60bec1a580b0839729740e54065837e01920e5c15902be3734288815f039619ec0ac93d9025201c20e5c1590a22072c30f86a1065a057c29687290ea218b49ec859b0802101c34a80c7024e04a4204858d26e615b41ce86b103f216641e083cc8d6316341e183cc8a230564350815f052e373215fc1290a21072e0ac86a10042074c0af82bf02b2072a350c15902be18ac37d469f82b23a0a34ac0c7279e12940e3468782b21bec0af41cb8396057a2cdc59b191d00060ac80008d0305649ec467b805a25920f2c15903c906de0ac93d90eca0294314852d0e520bac11e8c2f036d19ae792822b1b750146152859100a20f9a32ec2930b8317041d48d2d043e34e2327c2930b820e9c7a9821f1e4917067a3821f1e310a4e7a7821f1e41029e0539155005a001a0dec159037a1704149462582b235222f2c1591e7916fe0ac8d471a8233942f285be8c43056477a461d82b23b5230bc0450efd18461d483eb27e63bda0b9c1730056267a2ddc0f913360c1c6b945a38aa604ca058c15905a202c49ee459f82b2119c39981d10bea0f8a058c15905a202c21fdc0050d5901b631580b70086035404c83fb000a266c0e686250372177c91d808b27c21ee403683950acd166e0ac8c77044a32fa2ccc11d024e0182110ce03044239722c6c1591dba3de41128f208b0f056474244c782b2131a2bfc15905250b6e0ac82db0df50d3e0ac81c1069d0b6e049809b0ed60b6a2bec1590e9d15ce24c86968adf056437d455d82b20d3a288c1590395024e0ac809286630cc479382431b210cc611583308a1f05640de421d9cb238dc10e8e68894312848d3400d8056003227cc58d07cd106600d86290832066428543e78bea084a0dec3e70379128e11b8dba892b3d1c11b8db085af1e5c16b8243045a363218fc5870b3500d630f80350d960c7a247c6c10da20f8a23ec23719d511b611c824319c511ae235867d0c2d11ae7b9867b1e69) (ReplayFast.packedGroup 6 0x1b3c0c58870804f165c02281490e2217e4250878306de138c01341498bba069a03ec01900520c84168884d0461009e00c81c5004e0c2c6e78e4480f7010440684070afe01043e0840703fe01ec190802880f701043e0802f05a21a9c23b86bb00f9010620380450cde101c0228fed0add00be20383ff008a101424e8149094a11a4231814f005e01040e8809b05b6008c438807b10a101060a48041029f118c0dc87828083101c02081290645052600c83ff080a001428541179c16500a089c56323ed03fe10883c300e9039627985050ea503862b1870d15c21742067cea71d420e9c74b4029805a00a2026c04d1f9d02b637081e71341015e3b0875f09124d7a014c0190052455460b8b730432011e07480ff18b6070c27587c709260a32014c019005228cc023811700ae3e0434a8a95010202b40b387c30b860f941e787170e6e1aac0678b70815b00648f1832f0159020629283d326e63ef424f842f01b2046c93f840d03221f0a023c01900ae07ac08b93031092170c42390030976258c4b3815b008e044c03a81670dc20d940a6814f0292020415680e101ca1e9c3b98f630fde0bba0adc01900ae045c0f5826f2606211c1d280ac822f00641f89155003200a45198117152a065c0f58b73180e448c5b841178032015c8aa8b73065e33e491881ea80af455400c811700ae01d40148a330cf62dcc197815b02ce00aca02826f152a0e941fb882f0e2e1acc1f88339075212420adc01916e60cbc08b805700ea00640148a331f0248c454a83f1029a194c8f141178032015c03a81eb0896130c22b816704de044e00c9127108e400c08980d91cee533c5b9411380320f4c821947d0c8a27d45b94081803207ac1068e77152a41745b94057803200a4519867b0726011c137805703d6145422881671f8e03641068a95042a137c044854d10920f041f885c306c612ec3518470809b013408f94b880af006426b8029146648c41f8851b00ae44e42798525251a059ca5c8b8701b2018c54a82c109820fa202bc01924620fc426b804704de0e4c0148a33010242541e085b306c60dd40b3804d238a2a540b2814d0982124442c882f106a0fb4801887524fe06ac1399324809b135c1c980810782012c022837506f65034279852722764ff415c808c808f011c0f5804d0032011c0f58ff716e60cbc8ed83bd0e3200ac0b3802914660fc412c8f811529013600c80291466503433d8523009a16ac09640478032263c0148a330cf6011c51180d9041a2a5466285d30b8e17da023c01916e600646038b71131e0e4c0148a330cf649a454a84df011233141e085c70bc60d8c41880190cf61aac247804707e100a600c867b005207ac02b811308ba114c22c826f02ce01d40c78b73180e549c5b8900302b6211c7d683f08227006401480fb03823a8202bc019043200a40f58447071e02b2014c019005209bc02b8167119202b68aa8b7280af006407d805715de06ea014c01900ae03ec0158167037602b421e80290f0e0862056c01901f6015c0ea83bd0376136c06d802b02ce02d428f80ad1fee2dcca9387c30f8e1edc3cf81a1129e044a056c0fb043203d461f826280af015c056821880af006407d811702ce00ac292921704de151403a8057152a116c6834117803202d432183f1061a468403a40ad803203ec05681670056149490b826f10aa151403a864b022e2a52056c0190c860fc428d91a100ea455405683c916e5086600c802d16a5085600c802d0cf61b940d78fad11a228cc0b383f10a9a01d20f5c019048d059e00c82f0827f1ca43a94109816a1fd41b2881d295901c600c807081670774107409f856e1a6203ac02d0032027c136807501662a240c386b7167102ce00c8167165e04fc59d80b3166604240d1c14d0a42478c868821904b1059e00c813f1676148403a802b0a4a2cdc0f58b33029a068c1b18167081a179c0558627064e11d20b3c14d0a420f2c1e9821501d23874325848d02ce08663e1873719a507ae00c816500ea00ac59b813f1676133c4b98b3d08fe006403a809f04da133c23185250a5e24f439791af0d661bd42d58337073e56f20d1c01902ca027c136813f16761484260814d0922216441788390156400c3c587bf24fe05f40d180d900c60c3c1f5413f803201d409f9231166504fe00c80750e52033c35583cf105e400c08491e2816748c403a409f803201d4059809f1666104c15581ea8213455410c40b38032027c599807501f6185204fc01901b6146c04f8a89098249fc3e187b70b8612140598184813f006428d846100ea24f419d8b3922aa2cf4a9387c30f961edc457809f1676229438c8775166e0fbc01583cb165e042410a815327f2158c09f433b80320aae155905d16790aae00c8ba11676027e00c80fb113a01d600c807503d61ffc28a9155167a4ee442390a9013e4f14544409f80321ffc8aa8b3d013e301c59d409f80321ffc28a807503d6455459e93b9108e027c155900318b639dc1978629042a03643e7910e855700643ff851500ea07ac8aa8b3d2772211c80184750d760c9c283910f035a316c32280d90862085204fc019107e451c0b787ff0a2a01d40f59155167a4ee44239003127a043c10b86d3004607bc62d8e770d76085406c939a80eb006403a9155167a1ffc00c8c072a5a2cea03ac01922aa)) (q (ReplayFast.packedGroup 6 0xf543498291048a08ba148c6970aa613ba00cc0190b75019600c8064851b00641a7427980320fea138c019084909be00c83d081f3006407c4031803200c2048c0190121001e00c800684930064124425d80320972136c0190a2d04f600c813c82670064099426580320a42131c01906d1097e00c86f284b70064214425980320d9a12bc019072102be00c80ae849b0064573424b8032099209dc0190275091e00c827084630064401421980320c5210ac0190611084600c832a841f00641b54077803201da0b5c01902d5082600c8426838300640e041f78032252a0f5c01912ad06fe00c81be83cf006447941e380322d2a0eac019167d071600c8b44837b00645a141bb803228a20d0c0191699066600c8b50832300645ab418f80322a320c5c019169d05ce00c8b6082cf00645ac415b80322d9a0a7c01916bd052600c8b488233006454540ff80322a5a077c019152103b600c8a9881cf00644b740c980322da2062c027001a1a7400c80c5056e1dc2062c1fd03e2039c0e681df0a8210cc24f80610eae0c0a034c00d0d39009e015802701920f6c06280a7040207fc2bb8068818b009c06485070a0a00ac15e8201026240b418d40278b160734006802b004e195434783df0a8e01ac076811b09de154c06285d880d7150426d854700c700640dd402780c6009c00f406380c600340ff84ee80c7009c0158043275d009e00680270d31016e02180d4808311a420c824a804f048c2a3400d801a1a2c2198027016e1ca48e5863f093e0cc421640278082009c006868b08660c9c01592310b0a018c955842d060a13cc2a084b909b6036406182c700b5018e013800d0d1610cc02083272b7e01d406c9231093e150427a84f70a1a04443fd80290036007c2648f810186016e0c287f7105d010693d84f309ea13dc3fd831b001a1a2c21684b127f216142fa85630081009e3f680268083006c35486d8804f00343458541093e0bfc216400d803200343468433281e009c091800306021dc2013c5490a8e127c035400d801a083c01384f709e200349d5869b0cb217bc2c880ef0891009e00693ab0d3617bc9cc802b246252f42a0849b093e01042ac802701de516c00c8541093e151c9d587310ee20c6c2838199085e18e402d82c503c5009e006802b0d36150424f849b0a8e009c297820900c6220c17b82f919aa04c400f406382a2016c21785050661010632c85ef00c5009e34d86590bde00ac0069399246252f401380410a82127ca9f80638c820f8c3ab859101fd010629384f709ea009c34d86590ff60c0432081730291009e006869b08ea119c2ac85ef01de083a006c04100c6009c0e6825704a2003403f81250ae230a2031c03900560abc12881250a92035424f8c288083010403181190562007c0a8411983ba018e015814f00c607340fe869b0bde196421a81190609018e0a7802b02b61a342f7815100b2018a0a7c591029e056e219869b281e1a020a7c5910291006e2fa82790c7e002c00d8842808301042c882af029210cc090869a82931a340f24041805601040e681fd0d3617bc32c83e302320c140ee4119839a1c94293862d21ed03be015824d00c703bc1824041a46200ac9888f811836018c3018ff7005e047c0958433026e01740a886450bde0f8c016846701de0c1402082c309b2158c38540ef8a5e02dc29381c88083030c01480190082033c54b832f0671033e36f86af0a321c6465c92be8083006428b88a3153100be0678074804f009c08c81250a9218342a34027a46200ac98880272372153c1694027a46200ac98895b0800b009c30d8407004a001428484fd0a0613dc35f82c4804f00942878025004e008424c8698804f00940de8698804b0014013804501320092013c0270f620012013c027000a142427e850309ee00ac203861b0d221afc01781fd057a010400c802902be0b4442681bf0a7201ee19f8d7480831f041a5402f89fa140c28484f70d7e1a02013c1cd03a2009c0e681d10add009e2038680804b0af43f44005804a00bc0138019029e00143f24027804a00bc0138148805f009430d858f004e03bc01781e502b61bac33a84ed05a6012403d81f70081056e07780270dd600942c780ef0c5613b416a851d19f500be348802e81df00942c78027005603bc15e815b0d36172436382c482b7006415e85a3058903be012858f004e03bc3c1815b058a0be42a840bb8aae02ec2aa415b839a177c0f881fd0d1a056c276415f8aae1554115837702be19aa0adc5b1206503be0128403004e00ac1b9807501de07fc0fe815b262645f400c8029038a396a0adc01905a221340ad40ef89f6140407782c482b707147538d11075a3a82077c25f0aa100960ad80250bba1f0496e869d01de1b3c0fe84a10f050096013815b0cda143c0f881ff03fa059c19a86210c4a166c39f8695004a042c12d41678032056c01387b3233e143c0ff8693005200140a7836d02ce08bc27485530bf646bc294878319f63f1c30541678aae090c18b415b804e024a0a4c149185e31e411e873c82930ff403ec09308061f94175835d0e6501ee26e83ba80831714819847a805f07943d94027804e101c15e802f0b2e16242b98020805f101c013802f057a1a742e486c70afd009e01784fb0a02101c202802b008201ec406857f03fe07c40fe807d004e) (q (ReplayFast.packedGroup 6 0x11e40ab81a7005216e4396812f239606fa097c1cd025e046431c83cc828301d488a8565005206fc2dc858681a703cc0c5804f0012004c2c78005060e515c1af878904260dcc1bf85f100ea034c0cc81ff02a21fc40a081db24620f320edc6390861066600281990002076c3d683ad0f35076e3c686430246410c8aa81b3805a04ea0ccc1990009034e004858f0f12062c009800501a60666105879d03fe0d843c640d3809e0024183837300ea100c2c7878928ae03cc0c58013000a06640ff80d2833300140cc81f12a0a0004321878d0052048c2dc879b0fb20a2437841998fe20eb4130418b809e163c0028009188a0dcc1fe83e7038a503c23181c90a5e14cc0e4833d079a1d2a027c0090026163c0278783070e0e04005804908060ff43b280d380ea00143f880b104160eb432b878904c2081c1ad81f901a6062c0cc86d1044e1faa0ccc27d0d861d5408581db0b021ae43848fbd0001062e3bf827d0fcd05463f0874f044e1f8a027c009009e100c08240f3801203ca083c02300c223b2079c2970009015625284670ad60f1a027c04f0013001434880088027001420383bf0026013c34887b8809f0c1c0e2810480270e2423183bf080e01142c7800509560e541dc8009060e156c0e28567028d001602780050026011420383bf0b1e0e24268800f01aa026404e80f300aa12ac1ca83b902d21ab40d940f3860e1c1c2b3827880ab013c0028013080e266c1df838909a2545a009c01300aa000204bc26304be10ec048c02d0315019e44180b080ab004c3c6808f00aa173c2d0807501e61bea02ac08f0026001402a84d709b2524202ac00500263ef48e5830680270544002804f000e041c04b86c503c90016002800705321792002c73f009e00140f4878d033211ac2d08055018e030403385892abe1014800873f08d606642d0860902da0ec436780130406024414d872a80cf07a4303807480ab00143c681e900ea1cfc027806700aa1e9c33e86fa83d300140f4873e8407159c8c540558e7e1cac02a8223205a1b6a0f4c001242a135c8e580f8800b07a400281518c0e48ec03a406780ea013c341805502a20eb4033832483d3013c0e7c29d205a15fa0a8c6830e7e054437d404f809e143a0e2c527000106ce273830482d313d42f8856702d1013e16282e5009d041689c800081e71a5433b8796809f013c0034009857a023c33682b1004a002403a87a701e6002c02281050eca2022082c73f0c7a086c40083ad036503ce3d3848124a60b6a004c08f0562009400381050c2e1f34004944501e900260e28009001603cc00687870fa5071644d83af10fe164c16d4105800e189434a81050a21014e00182bd000e166c31286210d2a041408583ad00a6144419a809703d21f6c3ee879110820dc46bd87390e7e1dac12941bb8e2a1e7414486b4836716fc3ad40038c421a3c3cb82890a22169c0018287081106660cc867d0ce21eaa0ccc72b0ce61eb20bcc6b105061b5a0a8c055046a0ea43b641439a1608e4380875102f21c12047c3c3068201d2026d139242a135c006804c80cb1e3403a8127024204ac0f6820306a2019432f808f0b7218a41e68029085e0cf4374849f039e13e208cc643085504361d5807480b3054411980590391040638b875c800f00b48aa800681c709940de81bb08ba0712070c847109202fe411843901d24dfca688ae30835029e1f08535015e137c044809f8a6a47d40a2815d1d3e09ba046c175236a02bc193905b0051020e016819880d308c4227805b805a0712013c02d0231008615a8021020204346f04021890e37da00fc02d03210036006802700b6007c0538021056e023409280a08043007c053800d004e016c010802b0ede18a40468735025615c2010c021024e074a00fc06900ea03ec02d8027001a00ac00f84d707264ec42f44069805a0e8407d806902ea016c013800d0056027cad882b1011901a607d805b004e00340158069013e020a00fc01f03a5020e04182b10af5027e013800d04a2024a034c3a101f656c408c808d089e08ba02dc24500ea027c918805b005a009c0068ff7005602fc24f84b909b2136c3ab82910052030c265808d015601a42d980e301ae052407f824d14f501a605f849f052201a206bc0d701c1038e0768209029a45da070c6af0dbe06ca05fc245013e48c402d8027001a00ac05f864d0d1e038415b801e81c301d410d88010c7a002c1d683a707061f2468c823d19cd02fe02d80e30a8213d427b850d003e003402d809f004e023424c8655099602ac1cd84b30cb248c401681d11fee00ac05f8f810b9a0c9c0a180e1028a030c062862701fd038e013800d0522023415585410a9213cc07142ab803e016a148c09f00b61d5c1584245813e48c4013800d00560e4c26b887d2516321c022808c813f016c04f801e845f18f415841b395d61dec1b2814d0231027e006809f09e610c429f80a1a49a01c4014409f801a016c01380a10c52027a062c029282603b40d18208814310b4218849f0a86048c08d808c80b7009c00681d3004200ac02d82bf056d016e4cd82b0804f009c088801f018a016c00682bd09de04c405084ad03b90316006820103fa1a7202dc02b205a0444013c06b00b6009c00681b280b70314015822f01d6016c11780c5004e003415e8290845f003401380c50056) (ReplayFast.packedGroup 6 0x1e3493f803781da3d3c14d8077030a05ca008c09300ea023c15e86c9108e400c4118011006e007c074843f071a108c0d6827505020a1c6ef8efd28323bb201bd05d057a14d40df80af005239a401b80e9087e0e342118275035900de01b818e8023023c049809f0052180403a86c910961ebc15e801109c2134c05c8172802301d4364884720061bb442587af057a130c0088173017203ac06c81a881d70af48d180eb23ea567c09840eb8312081205cc535037e03b41068165241205f2008c0e706de03b4525832700221fb4147409f811e01d404986c9109214d437c80af299e039c0b7809f09fe0f2c1e9820913a2112c8cd8ccf0d2a05cc17484d51f3612d43718640813f14d40579389017210bc24f809f00ee05ca04fc535015e1b2442485c3010e027a05cc535015e01c436488490b86211c80180d9023e03ac0d6832728a2039c04f817302aa47d204fc9fd013d024e603808f805a455413680b902b603e4003832f011e01d426185eb224e005c42382bd200617fc8878e770c8a09ac06c8283208605242258efd0266220c34c408f805a02e40ad915504da49a407f816f01261bb4197808f224e211c801910f1cee09ac06c819a811f00b405c815b22aa09b493480ff02de024c37684890976070c047814e81f300b405c815b0a2a4554136862302962c0419794c52a4e01d412b8149108e1f2c4a988af0c8a015a079c421000d02e605c915501e6096407c825681e7040cadf810301e602e404984d922aa0974520810520963efc27984ff0a0e0f6418986632b1e172c8198cef111616aa082d155017200b408180f302920964136810519de4e64321811f1192001a082c1030bc2024a07dc11b09dd03ce8aa80b904b209b407d80f304ad03ee081937301f6018ca9d809281f7040c8aa93730126136407d825712a63f1c08d811f212a34f44db4103817209648aa826d005a097407d82570206041429283d3280a03fc19791e302121f2c0a788af09061aca084c14d0a36478c31387c301560e2a082c075005a052408280ff0212478c3e185c3021638a40a7410b822a024a084d155065e09b2082c103032e02e412c915504da00b40a4824d036a01d422686491d3a06d452083811d1d040e081915504da02e41d28258820702e412c800705424554136864900ea116c07d825710e61a1430180b904b24554136802d11921fcc0a480ab136d03ee05c825922aa03e613680f38c8e011a069c145040902e6016800d0056095c10a814901a601d405c80f3000d02e6016802b029201d421b82bd246202e434a814f033a0df2079c02d05c604240a740d3a406024e016915504da00a436f809302b6034c00b800d0386095a05cc1492462093405c40d381a6001c8aa826d00521b7c57e40d3a2aa00b4049815b005209b436f802d030e2bfc07f4093a2aa09b401486df0a2a4ee4423809320060cbc1d295270bfe005c00382bd1e7d024e8549003005a455413683270ec206b4322826b04ee036406d83a5000e005c15e8fc1208601d40a4844b1e9d023e66c825680ef057403b4053a3c61f0c2e18339294a1242027caa70e1900de01681f7236a0c9c2b492690321004e4fb8f8a80170eb41d38d4b045a349a004cc25047a0342002cf4107563d22001c1310c7e0b12000c001000a000c0ff808e8007001400580030c9a00dc3478009053e04a400280030d1e0a5a004c58501a5000e000808f000a00240fc8003052d0026002800b023a07e40dd8009000a002c44181f9023a0004009804f0faa0a243dd404f8e7e04a408e869f08be1ac2009c00500a6002a004c00b000a004c004804f052e014e0948794809f004c0048005052e002c002811d025205e2009c61d0e7e08a4360400b802603cc04986e700161dfc027827b0fcd013e000808f03f20012005c0530bea004c04987850fc60004027808f0016196a049c001011e024c02980050c5217d402780010cb631d431b40938126189407980130326089c00087c50b06267430887f081e7014c002940f0126013c00982970246507a049c00501261b74027829702461c7a069c62f01621e22049c62500021f5c0298005011e1c841d4807501b207e42f087eb02060a243cc4053809e18940008013133a001439f8053011e18f420a83a910221e4c04981f9052e1fac07d8c5e81271cfc20a88110f260ea4120810b03f21f443f340538fae09043b6404f8026002404940378002023a009c001011e07fc002400b838a0722000c037000a004c000809303e2002a000c00500020a5a01bc001000a00dc0128296806f00044cd400b80a61662000c005057a004c002878d0016011409480010c86046401b858925020ffc25740378e7e1ff4326831d0cf20692005c013006e15f4009873f0f1a03e406981d30e7e18f433c86711002013c2c485a104363fac005940d18f900de009809300261cfc01b80f901a7000490a86350f0500de2c9803700961b549f0810510b900de00980d3006e0002069c01303a61e342d4873f0c7a19c4027c79904821e02009c12f0b1e0024079955b01a6062c02780130f1a05040248379222a01d410380290b7209820a0c00901e6034c0e28105090104be069858f001203cc2ad87070ace16f2079c00901a603cc0c5804f0026163c002837306fe02c430f8075224607fc36a878d0282)))) (q (q (ReplayFast.packedGroup 6 0x4e01080130049010e021829c804b008401283bf00ea0004004865c807b00b41254025804200240128407008a04d406a40258042004c1e18009004a1c9c3928353039a15aa012c3c30b0a00840058025039a00f42e781ca807b06e4036402580120872010c0090aea0024005832d170205640e4401b8012002c166801583920b12009c09b0ec90026005801b057a0024009899b0f1e18ac012809d0815004e00481fd000200540eb87290c52002400a800b00421c6c3b385950026012c36a887e802707fc03081fd0002041404f80750486004a010c01500360af400481fd1aa21ca40ff862b281e16f4032400980360af400a800b00421ca401e875300121a5201ec01b057a0aea010c6a113361fc200dc2970036014400a80cd05ad006e028801b016207fc01e801b00a202c40fe80150786101c010403d80ea006c07180150f1a00f401a945d005100f6028803d003701a40ef80690b220a94005855b0e0e159c03681fd003616f40828068803707fc028801500ea0e1400d406d80860cb40a3406980a200542c64065800e041404f807501fa33ca030c3291f2d0146028800b0e52220c3a9405180160154028800b0e5201540308001002a00263b280a50e5218a400580d1001208f461381c880c318a43b280a5093a0a5c0e8812b03fa022c043854300c900860eb80008037000400d809f045634a200dc72d1b6608ac78d40158036008400a802b052d0056010801500ea006c003844308b6116400587430c56009433480908043005403a801b000e02ec00a80750036001c221844f08b601a400680928037008402a82bd00c251cc2ad8707002a01d43c6844d088203e404983592092006a030c06d00aa008415e801500ea002c3c6806101f216142c7919300e600a4095807080e70004039807b07523b5c1128f1680f70c44000407380e60002036c0550042005403a800b0b22018615e955b0be60b243c68103089a11040498431085a048c8f7402180420156005813e807b07fc05840218e520054005803d00aa140c27e850700c24dcc91881290b6a31d4025802080c3038c15e80150016018406381c70799018600a8c75036e1b543c14055807a038c02a853114ee22441e98469054a1a2403e8c7480ab0af400a83cd02720d5201ec00b21ed00860e480b0802b01b404b82bd01160cb40108015007a02c40ff83c307fa101c2cb82a50016058405c403d812e022c0368021016207fc1e18015080e07c400080e30d4a0e5c030812300f500560368021012e1af400a87b30f620c6a00ac06d004202c404b808b03fe00f40f880e3023a041c00a86fe804301b404b808b065a038c00586290bce0dd4010849b0952129c252818300aa12dc0fc85f50d7a0212010c06d001618a42f38375012e022c19680e30832072435e8411206204a401040e3839a0744058409780da0a5c31580250bbe4c8420783c307ae1df203ec74700f901b68ed80e300da025c4cd8007001600b40b582f30a621e1c4c787d318224ef439486be81c701b44cd80070016476c04b802d02d60bcc6168335185e1e1c0e487d300f5025e01680e2812700b40ea406d801644e415e878d012e01b4091928d052a0392036c2bd0f1a025c03892670051002e279852d0a4e024c036800b057a1e3404b80f9251a0e4c0918121004301c40bd802880170084295852d01fe226c04980fb0216002c03a810d074e03ac084823b0f79043617e823b0e1e1f7a005c52d012603fc295889b004203ec005806d09e6149c0858575023e4a3404b869d0f19042e010852d012603fc295889b01f6002c036902d024a131a005c001078601d4085902d00161bda07dc0210a5614b407f889b0126080407d8075039e042e000810907520e74236847c821303ac11d82431e8903ee07f820100da0084295852d1136024c29384f324763f2c3c68029012e44ec946855301f601c2036c0210a5614b407f889b0126149c003899b017601d4082850e804314ac29680ff1136024c293806d000e266c05d8075004204160fe84968043001c16293e70042177c34d4021858a154c01040bb88b2113c12f406d81fe16443a4852d0126149c279806d02060b149f3952d0052041410080ba820b16440018103857a0b243c68097227603e2036c0ff0b221d24295852d1136024c29384f3008640b42ea81032a5a01b40148075057a0414100864f0aa904162e0800082071e343178431012d03fe07f874905a903fe04985270a5a13cc17d834d057a1e3404b80f922764a34a06811d043503e603a8605089a097a049c093015614b407c8695046e0ed40eb8f4f0b2207c4a0782c919c103e604980ab0cc218f40fe80930002090c7cd40938a5a36dc295809300ea247c7c6869501f2163414981ff03fa07cc6a840f991061a547cd87f9047e40b476e40cd82520332049cdb701f214b407f876f012503fe0008db701f214b414e902d052503e6296899b0a560af409380f907120f0c0ff8585188a163207cc99b024e04a407c83c303fe0cca07cc99b024e000444d804506ae0bb2075cd951b5e08e43eb40b9a592057c014409f9b5a33a46d983c30219024e1498694806f1e340478457006e1a5418781ec806f14d404785130f1a14dc42390031092170c22b84c3012646d401b409381260a2c139828502ee3d64a658eee8127) (q (ReplayFast.packedGroup 6 0x642015c015005a0cbc8f187cb115e49744528029010600ac88281d50d9e068c0d04019806a0034003808f005a006426d905d002e2dec30983270f523ef40f14019806a018c00380db001a023c0169373007202d400c85af028a45ac3da90032a4e49fc0d486f501d900e6006802d004e016c5bd8b8503c601d419b87ed1fe900d6003808f002a00b410880f5006a068401c818f00c649fc0b284c1032a372a01cc015005a417400f952716f62e843e1808300521edc01582052b32075201ac007002a00b40478035031e41749f4801f174200a201ac4cf0a4605d403185428063136c926906700521e8c047402180ea09c4914401d931e1bb426e85db02260b3c9064015803a00540e080150b4a001a00ad155002a00843c684450c96105c1fc4015805a007400a802fa2aa0322010d155005a008401a8031005e0042018c0350a2a008403a93f5108e42a4411843f057a105c32881b119ae13ac0188116806b0074016801501910086010808f002a00ba018c27304fe0a147a68efd28463bb2017c01d2a5a00a4001802d019214542629127108e212405f855f03c5008600e802d0a42008401280150192039c074820d01da15340f1843901c214f2012c02d02ce301c0b94021857a00740168021004a176c01784c1097603bc0b78089009e3f8a017c5db09ba1c6400e91f70d5653a438c8521114e22b42e1909321ae0f3c239846f078a05141b1830f068e14ec31d948f1551009632882bd005212fc35786df134e033c45486031076420434e40218a42007401680c91f5a12ec0748847109249c480180bf02c606b40f18327014e55e4014401d804a00740179155011e00a41f08417005a008403a8031000e037c05a8e4d03f61ddc09e817309b605740784031804201d40748025086e00740179155011e00a401681710196209441585c30f9627f40b9819724fe03b2010c02507c2105c0188021000d00c60129155006248c41f08e808063105c00b80050cce10ec7ce402f800600bc01884cb002d00c629380030bfa1e32017d155005e00940798031004900be33684170cce0074012843b0c96149c001802907c214bc07981ed1e9a332c01792771f1209a47038f1e805f09cc1338d791bea506478f401da2aa464c047801d0c96105c3368667004a10ec6648035005e00c67c08030806b147c38c82ca806300b415980ec803b00bc376915509b2009401680171f0248c49018075220a1c4c35585b300de05cc00e80e9017900be8aa8007005e4d1400b402f88420096017802522aa005c20b802d0276199c90a8f9d088201d2017d155005a00540f140258056091c0128007005e023c15e802d24620374018869d0d36180c322915503c6033c1d18028806300ac0128007246203747c08027048e00bc04785b3006203a493f87c30bb6170c8ab8028806300ac91880dd1f02091c017808f005a01d48aa81e301ae4d14014402f857a000c05b841d0d3a15f434c8725063d0096016802b22aa078c1a1952700ea1f2c8ed88af011e269c90180288043037c21e80b51b6e107c6fb401b8006132a00ac651008d004e0f181a302e5003e355857c80030c3c000400b8b6616e40578cc500e9002641f816f000602dc26291470da6085c0f781110e9a16bc00180b7028a23bc05582d103a500160d9801680070154196801b1106001401c8003000e0024005800f01c618ac0588631080e1004100832d00261fa404c86ef006a05843918029002e0a9c6fc4013840212940dc8c8f08ca10bc03a80130546087c01887408027140c2808c9719320e9c2ce4005800a000c005806a800b004c0028003002a019c4cd4015800a000c004828c802700140048014800b000c010880d00420014005801327ce04fa009c0050012002c009402180120b140e68003001207842bf899b080e187c0e580250ac201d42b583c2800b001402a400f8006266a002c62b0006266c196801a8007002400580550006001402e8021000a0024162800f0012001402a800b27ce004e22a9102800b015400283bf00ea004c09280091106009632e8000804318642e480f6801f00240f28054800b000c2e780550006161400280e303950016004805500061614010800f065a0012010c1b90b3d001600480430009003e02a80030b0a00242b381cd053900160058146800701540098003024a00141df8407071201142c787b9007e12ac1ca800f09a2002c0b48146800b004c001812500020024002821f078601d402a8021004a00bc1d488831e3500be4418f16804b0494000821f069100860928001043e0f0c03a8021074e0eb44418d26804304944418d28800b0f0c03a8021004a00146994025874e0eb46984021878600bc03a40038012000c00ac00b00b20152001c015011601540048002802b008429780550012002c2a0849b0029008601081bf0025008603a80092246021c3c18001004a12541d58020805f3d2469a83a91e8500967a984a30b35008669c823719d9004e0048013098e004c0108025001240b42ae40258026002417d80250e3a1b2c168818d007a050c11040258026002401080c102da01fc263800905f60cb400580408027008401280c10eca00940108407002600240588201010e022c03a93730c9e175a012c021002600e412780250b22022c0048201281200ba012c00906a5) (ReplayFast.packedGroup 5 0x1c0e080db0ec6374a00cc00d002a00a4047800902de004448e81451d3e05740124013805244a44239003001205bc00281ad01b2036c0038011123a05740094011802a00b403a8011006d00568aa80030012001401680150052006c003867f0412006406c9123015205cc0568074803344a4423900300060064004401b802a00a489488472006000c00480db003306b419382d8802b455428a8009001a54b400b8015000e070406d845d1f6e1cec2bc4015a2aa000c00480050cfe0d1401681e3001205bc0028173002a01d448e8089170e012412a401581a61b82009c3930b6e247426f803a801300340168009005202bc003801307ea30d48aa80ec80270034016802f001200a4016800d01de02bc00380db24fe1f2c45787c30b86133419794872526023c27280031f6206140614009801a00b48aa800901de03240b2832f03561f0c3e585c3115e004c047925b091200541548166802b14843078319061e0772004c0090027000c365876880134554006802d011e301c15480ed004a46d42a585ec800b0054016800d012200140478c070069001600a800d012214540168013031e455400f832f000a06ac245853b108e0e9400b952d001200a2002d0030f96211c45793b900ae00a4a968004802700540068091005a08349348211011a0642006d155001a006c001802d002e464c014802b004e039c39480230cfe061c0f1801901da05cc009807500a60bd4193847505fe1de489d401380262062011c527005a001c011806301da3fd45c280748047000c0878729005a039c41f816f228e0b6489182170da607bc19380230f52078c0bf875d11621a1c1688078804f003400d8017232600a436f8031001a006c00b832f232600a436f9243115a41b445385c315fe00ac001802d0cfe061c01381e70356006428f848b030a028a015c00d002a006c00b9193005200b400f80050cce1b7c0158aff030e063a018cafd000d00ae124866480331ca429380030a5e159436a8cb10c66025490540138d561da2006d155003200ac006801305fe0b848b78475299610b2009c0a1001a3e043c6808f064e00f401880390dda0b9c0b18973005a03b40478fbd2462004a01cc00d0f1a023c0168038807b00343c6802d0972135c26c84cf00ea00a406185b90f4a0e64076808103c500c619380a1001a3e043c6808f005a00c401cc0291f7a48c402680c300ea1e9435780c5004e06040ce874480630b7416f85410d9a003429784f109e613d408885ad15c20e8c19e86d9140e07d408d81d88057006400a802d0056063c0b781b520ba190c00f81a1065e00c2015c015005a023c0158035a2aa))) (q (ReplayFast.packedGroup 4 0x1b2c00580070f52570408081bc8017000400486cb0e1a16cc00183dd005a003400893e902ce05bc002867f170e06f403a80f9041e0e94409882f076e25448f44001865e1d640088009000a003401680290dbe000400b8649074a490c57e888710e622b4003906d001639dc0d580d909161c0c355800f011e000c33f857d100a06f4301928d04e20fca007c759002e002c01685210f420e6401983cb02ce14a494681bd04320082000c00d00520cbc3ac8011001205bc002802d002a003c047852124ba2e8445380070b8601dc012808700020612007c02d001a0014004816f002200a400a832f0006004c417800f000e549c3e588af22464a4c0b384e50309003e0098887000602dc016800d000a00240b780110052005436f82bd0032003c3814019801216cc04380b2802b07ac26484bf00ea04b40b3401380060034197802d002207ac002910f0fee191406c8153026e10c427980f6802300443ac8c07065e023c0018013005244a461a8847000e0e9488780170c8a02dc15e869880270044603808f0eb200240b780050dda54b400b85eb074a01d44238cd91f5a06bc02f4011a2aa00540478009001a004c9f480250022096c0a2888e8023003400a808f0012004c9f480251f5a211c80186ed0022001c06d81a88027004c193800d0032) (q (ReplayFast.packedGroup 2 0x5bc0028759065e0004001848b09124fa40b384bd00ea007437e801680070024000832f000654b404795a7105e24e4000800d005a0044004816f27d2059c28d8473028a067a001c02d001a0044004800127d2059c28d8759002e000c04788a52202229c35585c301a611ca001c001065e0044006802d0006) (ReplayFast.packedGroup 0 0x5a0034008802f001a00b400881eb0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36420 : (runProg 6 (evenMask 217) (s36420,get4 s36420 0) p36420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1747 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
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
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h23 h27 h64 h78 h79 h84 h87 h90 h91 h93 h104 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u89 := (R u93 (R u91 (R u90 Z1281 90) 91) 93)
  have u26 := (R u90 Z1307 90)
  have u92 := (R u91 (R u90 (R u84 Z1441 84) 90) 91)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u15 (R u14 Z622 14) 15) 45)
  have good : Claims4 f s36420 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1031 84),Z4736,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1979,Z5976,Z1979,Z1979⟩,⟨Z2731,(R Z7175 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z180,Z3848,Z180,Z180⟩,⟨(R u23 Z1163 23),Z4962,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2204,(R (R Z6400 u64 64) u128 128),Z2204,Z2204⟩,⟨(R Z2861 u64 64),(R Z7363 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z357,Z4105,Z357,Z357⟩,⟨(R u93 Z1516 93),Z5486,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2323 109),(R (R Z6768 u16 16) u89 89),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3072,Z7574,Z3072,Z3072⟩⟩,⟨⟨(R Z590 u16 16),Z4620,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1778,Z5795,Z1778,Z1778⟩,⟨(R u49 Z2531 49),Z6941,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3325,Z7791,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1098,Z4810,Z1098,Z1098⟩,⟨(R Z2020 u47 47),Z6066,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2769,(R Z7278 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1211 23),Z5026,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u107 Z2229 107),Z6478,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2898 49),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z385,Z4332,Z385,Z385⟩,⟨(R u90 Z1558 90),Z5502,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6797,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u45 Z3119 45),(R (R (R Z7622 u64 64) u104 104) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4656,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1837,Z5824,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z7002,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3399,(R (R Z7845 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z4874,Z1114,Z1114⟩,⟨Z2055,Z6160,Z2055,Z2055⟩,⟨Z2785,(R Z7311 u16 16),Z2785,Z2785⟩⟩,⟨⟨Z277,Z4012,Z277,Z277⟩,⟨(R Z1251 u87 87),Z5043,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2246 43),(R (R Z6600 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2978,Z7429,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z437 65),Z4556,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5762,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6850 u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R Z3181 u64 64),(R Z7667 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z827 u78 78) u79 79),Z4683,(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨(R Z1885 u104 104),Z5840,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R Z2653 u20 20),(R (R Z7036 u64 64) u128 128),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3460⟩⟩,⟨⟨⟨Z139,Z3794,Z139,Z139⟩,⟨Z1146,Z4894,Z1146,Z1146⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2834,(R Z7336 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),Z4043,(R u23 (R u15 Z314 15) 23),(R u23 (R u15 Z314 15) 23)⟩,⟨(R (R u91 (R Z1407 u89 89) 91) u92 92),Z5466,(R (R u91 (R Z1407 u89 89) 91) u92 92),(R (R u91 (R Z1407 u89 89) 91) u92 92)⟩,⟨(R u107 Z2278 107),(R Z6715 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u43 Z3007 43),(R (R Z7482 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z507 u78 78),Z4576,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5778,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),Z6898,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3236 u47 47) u64 64),(R (R (R Z7740 u64 64) u92 92) u128 128),(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4704,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1943,Z5861,Z1943,Z1943⟩,⟨(R u84 Z2674 84),(R (R Z7117 u64 64) u128 128),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1038 84),Z4746,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1989,Z6016,Z1989,Z1989⟩,⟨Z2749,(R (R Z7182 u16 16) u104 104),Z2749,Z2749⟩⟩,⟨⟨Z185,Z3859,Z185,Z185⟩,⟨(R u23 Z1167 23),Z5012,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2213 43),Z6434,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2866 u64 64),(R Z7367 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z365,Z4112,Z365,Z365⟩,⟨(R u14 Z1533 14),Z5490,(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u109 Z2327 109),(R Z6774 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3092,Z7598,Z3092,Z3092⟩⟩,⟨⟨Z602,Z4627,Z602,Z602⟩,⟨Z1782,Z5804,Z1782,Z1782⟩,⟨(R u113 Z2551 113),Z6959,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3337,(R (R Z7816 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1102,Z4860,Z1102,Z1102⟩,⟨Z2038,Z6088,Z2038,Z2038⟩,⟨Z2773,(R Z7293 u16 16),Z2773,Z2773⟩⟩,⟨⟨Z244,Z3883,Z244,Z244⟩,⟨Z1221,Z5031,Z1221,Z1221⟩,⟨(R u107 Z2234 107),(R (R Z6492 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2942 u89 89),(R Z7392 u16 16),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z393,Z4344,Z393,Z393⟩,⟨(R u23 (R u15 Z1580 15) 23),Z5506,(R u23 (R u15 Z1580 15) 23),(R u23 (R u15 Z1580 15) 23)⟩,⟨(R u109 Z2360 109),(R Z6812 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7631 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4668,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨Z1850,Z5828,Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z7006,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,Z4880,Z1125,Z1125⟩,⟨Z2059,Z6220,Z2059,Z2059⟩,⟨(R u23 Z2796 23),(R Z7320 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z289,Z4024,Z289,Z289⟩,⟨(R (R Z1279 u26 26) u29 29),Z5047,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u43 Z2250 43),(R Z6661 u104 104),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2984,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u14 Z466 14),Z4560,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1653,Z5766,Z1653,Z1653⟩,⟨(R (R Z2486 u104 104) u128 128),(R (R Z6855 u64 64) u128 128),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨Z3201,(R Z7673 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4687,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1889 u104 104),Z5844,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u84 Z2661 84),(R Z7059 u16 16),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3465⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3810,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u23 Z1151 23),Z4898,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6304,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2838 u87 87),(R (R (R Z7342 u16 16) u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),Z4047,(R u23 (R u15 Z320 15) 23),(R u23 (R u15 Z320 15) 23)⟩,⟨(R (R u91 Z1411 91) u92 92),Z5470,(R (R u91 Z1411 91) u92 92),(R (R u91 Z1411 91) u92 92)⟩,⟨(R u45 Z2307 45),(R Z6725 u104 104),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3031 107),Z7492,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u43 (R u15 Z530 15) 43),Z4580,(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨Z1746,Z5782,Z1746,Z1746⟩,⟨(R u113 Z2517 113),(R Z6920 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3258 u128 128),(R (R (R Z7765 u64 64) u92 92) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),Z4708,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1955,Z5865,Z1955,Z1955⟩,⟨(R u49 Z2687 49),(R (R Z7144 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,Z4750,Z1042,Z1042⟩,⟨(R Z1993 u104 104),(R Z6038 u16 16),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2756,(R Z7186 u16 16),Z2756,Z2756⟩⟩,⟨⟨(R u1 Z195 1),Z3864,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1173 23),Z5016,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u43 Z2218 43),(R (R Z6448 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2879,(R Z7379 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R Z374 u16 16),Z4116,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1541 u26 26) u29 29),Z5494,(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3102 u92 92),Z7603,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z614 u92 92),Z4637,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u43 Z1793 43),Z5810,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2555 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3357,(R (R Z7829 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1106,Z4864,Z1106,Z1106⟩,⟨(R Z2046 u104 104),(R Z6108 u16 16),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2777,(R (R Z7301 u16 16) u104 104),Z2777,Z2777⟩⟩,⟨⟨(R u14 Z258 14),Z3946,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u84 Z1240 84),Z5035,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u107 Z2238 107),Z6576,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2960,Z7411,Z2960,Z2960⟩⟩,⟨⟨(R Z402 u104 104),Z4360,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u93 (R u91 Z1599 91) 93),Z5754,(R u93 (R u91 Z1599 91) 93),(R u93 (R u91 Z1599 91) 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6822,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4675,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1859,Z5832,Z1859,Z1859⟩,⟨Z2626,(R (R Z7021 u64 64) u128 128),Z2626,Z2626⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1133,Z4885,Z1133,Z1133⟩,⟨Z2063,(R Z6246 u16 16),Z2063,Z2063⟩,⟨(R u23 Z2807 23),(R Z7325 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z296,Z4032,Z296,Z296⟩,⟨(R u90 Z1353 90),Z5051,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2270 107),(R (R (R Z6672 u64 64) u104 104) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2989,Z7457,Z2989,Z2989⟩⟩,⟨⟨(R Z483 u26 26),Z4566,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5770,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2499 49),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3207 u128 128),Z7678,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4691,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1913,Z5853,Z1913,Z1913⟩,⟨Z2665,(R Z7065 u16 16),Z2665,Z2665⟩,Z3491⟩⟩,⟨⟨⟨Z172,Z3823,Z172,Z172⟩,⟨(R u23 Z1155 23),Z4902,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2177,(R Z6328 u104 104),Z2177,Z2177⟩,⟨Z2843,(R (R Z7348 u16 16) u89 89),Z2843,Z2843⟩⟩,⟨⟨(R Z348 u79 79),Z4064,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R (R (R Z1437 u20 20) u26 26) u27 27),Z5476,(R (R (R Z1437 u20 20) u26 26) u27 27),(R (R (R Z1437 u20 20) u26 26) u27 27)⟩,⟨(R u109 Z2314 109),Z6739,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 (R u91 Z3041 91) 107),Z7532,(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4588,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1756,Z5786,Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R Z6927 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3263,(R (R Z7781 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u84 Z1016 84),Z4718,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1964,Z5869,Z1964,Z1964⟩,⟨(R u113 Z2712 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1091 u87 87),Z4806,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2006,Z6048,Z2006,Z2006⟩,⟨Z2762,Z7261,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z225 65),Z3874,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1204 23),Z5020,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6470 u104 104),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R Z7383 u16 16) u104 104),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z380,Z4120,Z380,Z380⟩,⟨(R u93 (R u90 Z1550 90) 93),Z5498,(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u45 Z2335 45),Z6786,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3108 45),(R (R Z7617 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4645,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u107 Z1827 107),Z5817,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,Z6978,Z2575,Z2575⟩,⟨Z3378,(R (R (R Z7836 u64 64) u104 104) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1110,Z4868,Z1110,Z1110⟩,⟨Z2051,(R Z6128 u89 89),Z2051,Z2051⟩,⟨Z2781,(R Z7307 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u14 Z265 14),Z3992,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u84 Z1244 84),Z5039,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2242,Z6588,Z2242,Z2242⟩,⟨(R Z2971 u26 26),Z7419,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z406,Z4364,Z406,Z406⟩,⟨Z1625,Z5758,Z1625,Z1625⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6828 u64 64) u128 128),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3167,Z7656,Z3167,Z3167⟩⟩,⟨⟨Z823,Z4679,Z823,Z823⟩,⟨Z1866,Z5836,Z1866,Z1866⟩,⟨Z2645,Z7027,Z2645,Z2645⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3771,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1142,Z4890,Z1142,Z1142⟩,⟨Z2067,(R Z6278 u16 16),Z2067,Z2067⟩,⟨Z2819,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z300,Z4038,Z300,Z300⟩,⟨(R (R u90 (R Z1357 u89 89) 90) u92 92),Z5055,(R (R u90 (R Z1357 u89 89) 90) u92 92),(R (R u90 (R Z1357 u89 89) 90) u92 92)⟩,⟨(R u107 Z2274 107),Z6696,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2993,(R (R Z7473 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u90 Z499 90),Z4572,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1678,Z5774,Z1678,Z1678⟩,⟨(R u113 Z2508 113),Z6886,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3211,(R (R Z7686 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R Z906 u20 20),Z4698,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 Z1930 109),Z5857,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u84 Z2670 84),Z7098,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3498⟩⟩,⟨⟨⟨Z176,Z3831,Z176,Z176⟩,⟨(R u23 Z1159 23),Z4958,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2196,(R (R Z6348 u64 64) u128 128),Z2196,Z2196⟩,⟨Z2852,(R (R (R Z7356 u16 16) u92 92) u104 104),Z2852,Z2852⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4092,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u93 Z1507 93),Z5482,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2319 109),(R Z6764 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3052,(R (R (R Z7556 u64 64) u104 104) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z579,Z4604,Z579,Z579⟩,⟨Z1772,Z5791,Z1772,Z1772⟩,⟨(R u49 Z2527 49),Z6934,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3321,(R (R (R Z7786 u64 64) u104 104) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u84 Z1022 84),Z4729,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1968,Z5918,Z1968,Z1968⟩,⟨(R u113 Z2719 113),Z7170,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1034 84),Z4741,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1986,Z5980,Z1986,Z1986⟩,⟨Z2734,(R Z7176 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u84 Z181 84),Z3849,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u23 Z1164 23),Z4963,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2205,Z6404,Z2205,Z2205⟩,⟨(R Z2862 u64 64),(R (R Z7364 u16 16) u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z359,Z4106,Z359,Z359⟩,⟨(R u93 (R Z1517 u89 89) 93),Z5487,(R u93 (R Z1517 u89 89) 93),(R u93 (R Z1517 u89 89) 93)⟩,⟨(R u109 Z2324 109),(R (R Z6769 u16 16) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3073 u64 64),(R (R Z7577 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4624,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1779,Z5798,Z1779,Z1779⟩,⟨(R u49 Z2532 49),Z6942,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3326,(R (R Z7793 u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1099,Z4811,Z1099,Z1099⟩,⟨(R Z2021 u47 47),Z6068,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2770,(R Z7279 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1215,Z5027,Z1215,Z1215⟩,⟨(R u107 Z2230 107),Z6480,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2902 49),(R Z7389 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z387,Z4340,Z387,Z387⟩,⟨Z1560,Z5503,Z1560,Z1560⟩,⟨(R u109 Z2356 109),Z6806,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3134 109),Z7623,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4660,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1841,Z5825,Z1841,Z1841⟩,⟨(R u113 Z2603 113),(R Z7003 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3412,(R (R Z7847 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,Z4876,Z1115,Z1115⟩,⟨Z2056,(R (R Z6168 u64 64) u128 128),Z2056,Z2056⟩,⟨Z2786,(R Z7315 u16 16),Z2786,Z2786⟩⟩,⟨⟨Z283,Z4016,Z283,Z283⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),Z5044,(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2247 43),(R (R Z6628 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2979 90),Z7430,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z455 u89 89),Z4557,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5763,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2483 u104 104),Z6851,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨(R Z3182 u64 64),Z7668,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z828 u79 79),Z4684,(R Z828 u79 79),(R Z828 u79 79)⟩,⟨(R Z1886 u104 104),Z5841,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R Z2654 u20 20),(R (R Z7052 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3462⟩⟩,⟨⟨⟨Z141,Z3795,Z141,Z141⟩,⟨Z1147,Z4895,Z1147,Z1147⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6298,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2835 u87 87),(R (R Z7337 u16 16) u104 104),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u15 Z315 15),Z4044,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R u91 (R Z1408 u89 89) 91) u92 92),Z5467,(R (R u91 (R Z1408 u89 89) 91) u92 92),(R (R u91 (R Z1408 u89 89) 91) u92 92)⟩,⟨(R u45 Z2299 45),Z6719,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3011 43),(R (R Z7485 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z512,Z4577,Z512,Z512⟩,⟨Z1731,Z5779,Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3237 u47 47),(R (R Z7748 u92 92) u104 104),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u90 Z926 90),Z4705,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1949,Z5862,Z1949,Z1949⟩,⟨Z2675,Z7138,Z2675,Z2675⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4747,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R Z1990 u104 104),Z6020,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2750,(R Z7183 u16 16),Z2750,Z2750⟩⟩,⟨⟨(R u84 Z186 84),Z3860,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u23 Z1168 23),Z5013,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2214 43),Z6440,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2867,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z366,Z4113,Z366,Z366⟩,⟨Z1534,Z5491,Z1534,Z1534⟩,⟨(R u109 Z2328 109),(R Z6775 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3099 u128 128),(R Z7599 u104 104),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z604,Z4628,Z604,Z604⟩,⟨Z1784,Z5805,Z1784,Z1784⟩,⟨(R u113 Z2552 113),Z6962,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3339,(R Z7819 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,Z4861,Z1103,Z1103⟩,⟨Z2041,Z6092,Z2041,Z2041⟩,⟨Z2774,(R Z7294 u16 16),Z2774,Z2774⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨(R Z1227 u20 20),Z5032,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u107 Z2235 107),(R (R (R Z6532 u64 64) u89 89) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2946,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z396,Z4350,Z396,Z396⟩,⟨(R u23 Z1581 23),Z5507,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2361 109),Z6813,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3143 109),(R (R Z7632 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4672,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z1853,Z5829,Z1853,Z1853⟩,⟨(R u113 Z2614 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,Z4881,Z1127,Z1127⟩,⟨Z2060,(R Z6234 u16 16),Z2060,Z2060⟩,⟨(R u23 Z2797 23),(R (R Z7321 u16 16) u89 89),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z292,Z4025,Z292,Z292⟩,⟨(R u90 Z1350 90),Z5048,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u43 Z2251 43),(R Z6662 u104 104),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u90 Z2985 90),Z7454,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u14 Z470 14),Z4562,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1659,Z5767,Z1659,Z1659⟩,⟨(R u49 Z2490 49),Z6865,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3202,(R Z7674 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4688,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1890,Z5845,Z1890,Z1890⟩,⟨Z2662,(R (R Z7062 u16 16) u104 104),Z2662,Z2662⟩,Z3467⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3811,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u23 Z1152 23),Z4899,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2155,Z6314,Z2155,Z2155⟩,⟨(R Z2839 u87 87),(R (R (R Z7343 u16 16) u89 89) u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z330,Z4048,Z330,Z330⟩,⟨Z1432,Z5471,Z1432,Z1432⟩,⟨(R u45 Z2309 45),Z6727,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3033 107),(R (R Z7500 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z542 107),Z4582,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1747,Z5783,Z1747,Z1747⟩,⟨(R u113 Z2518 113),(R Z6923 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3260 u128 128),(R (R Z7775 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u91 (R u84 Z970 84) 91),Z4712,(R u91 (R u84 Z970 84) 91),(R u91 (R u84 Z970 84) 91)⟩,⟨Z1956,Z5866,Z1956,Z1956⟩,⟨(R u49 Z2688 49),Z7149,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3652,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),Z4803,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1994,(R Z6040 u16 16),Z1994,Z1994⟩,⟨Z2757,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z200 1),Z3866,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1174 23),Z5017,(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨(R u43 Z2222 43),Z6458,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z7380 u16 16),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R Z375 u16 16),Z4117,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 (R u90 Z1546 90) 93),Z5495,(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u45 Z2332 45),Z6780,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7604 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z615 u92 92),Z4639,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u107 Z1815 107),Z5812,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),Z6973,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3359,(R (R Z7831 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1107,Z4865,Z1107,Z1107⟩,⟨(R Z2047 u104 104),Z6116,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2778,(R Z7302 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u14 Z261 14),Z3975,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1241,Z5036,Z1241,Z1241⟩,⟨(R u107 Z2239 107),(R Z6578 u104 104),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2963,Z7414,Z2963,Z2963⟩⟩,⟨⟨(R Z403 u104 104),Z4361,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u93 Z1602 93),Z5755,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6823 u104 104),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7653,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z820,Z4676,Z820,Z820⟩,⟨Z1861,Z5833,Z1861,Z1861⟩,⟨Z2628,(R Z7022 u104 104),Z2628,Z2628⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1137,Z4886,Z1137,Z1137⟩,⟨Z2064,(R Z6248 u16 16),Z2064,Z2064⟩,⟨Z2815,(R Z7327 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R Z297 u78 78),Z4033,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R u90 (R Z1354 u89 89) 90) u92 92),Z5052,(R (R u90 (R Z1354 u89 89) 90) u92 92),(R (R u90 (R Z1354 u89 89) 90) u92 92)⟩,⟨(R u107 Z2271 107),Z6676,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2990 90),Z7458,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u90 Z488 90),Z4567,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5771,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2505 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3208 u128 128),(R (R Z7681 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z883,Z4692,Z883,Z883⟩,⟨(R u109 Z1918 109),Z5854,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2666,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2666,Z2666⟩,Z3493⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3826,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u23 Z1156 23),Z4903,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2178,Z6334,Z2178,Z2178⟩,⟨Z2844,(R (R (R (R Z7352 u16 16) u64 64) u89 89) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R Z349 u87 87),Z4082,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1438 u20 20) u27 27),Z5478,(R (R Z1438 u20 20) u27 27),(R (R Z1438 u20 20) u27 27)⟩,⟨(R u109 Z2315 109),(R Z6742 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3042 107),Z7534,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4592,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1768,Z5787,Z1768,Z1768⟩,⟨(R u49 Z2524 49),(R Z6928 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,(R Z7782 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u84 Z1018 84),Z4720,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1965,Z5870,Z1965,Z1965⟩,⟨(R u113 Z2713 113),(R Z7158 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3670,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z4807,Z1095,Z1095⟩,⟨Z2008,Z6052,Z2008,Z2008⟩,⟨Z2763,(R (R Z7264 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1205 23),Z5023,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u107 Z2226 107),(R Z6472 u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2891 u104 104) u128 128),(R (R Z7384 u16 16) u104 104),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨Z381,Z4329,Z381,Z381⟩,⟨(R u93 (R u90 Z1552 90) 93),Z5499,(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6788,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u45 Z3111 45),(R Z7618 u104 104),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4647,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u107 Z1828 107),Z5818,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3392,(R (R (R Z7839 u64 64) u104 104) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1111,Z4870,Z1111,Z1111⟩,⟨Z2052,(R Z6132 u92 92),Z2052,Z2052⟩,⟨Z2782,(R Z7308 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R u14 Z267 14),Z4009,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u84 Z1245 84),Z5040,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u43 Z2243 43),Z6592,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2972 u26 26),(R (R Z7422 u64 64) u128 128),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u1 Z408 1),Z4553,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1626,Z5759,Z1626,Z1626⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6829 u89 89) u92 92),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3176,Z7657,Z3176,Z3176⟩⟩,⟨⟨(R (R Z824 u78 78) u79 79),Z4680,(R (R Z824 u78 78) u79 79),(R (R Z824 u78 78) u79 79)⟩,⟨Z1877,Z5837,Z1877,Z1877⟩,⟨(R Z2650 u20 20),(R (R Z7030 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1143,Z4891,Z1143,Z1143⟩,⟨Z2068,(R Z6280 u16 16),Z2068,Z2068⟩,⟨Z2821,(R (R Z7332 u16 16) u89 89),Z2821,Z2821⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),Z4039,(R u23 (R u15 Z308 15) 23),(R u23 (R u15 Z308 15) 23)⟩,⟨(R (R u90 Z1359 90) u92 92),Z5056,(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u107 Z2275 107),(R (R Z6700 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2999,(R Z7475 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z500,Z4573,Z500,Z500⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5775,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),Z6888,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7687 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z4699,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u109 Z1931 109),Z5858,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2671,(R (R Z7106 u64 64) u128 128),Z2671,Z2671⟩,Z3505⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3842,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u23 Z1160 23),Z4959,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2201,Z6352,Z2201,Z2201⟩,⟨Z2853,(R (R Z7357 u16 16) u92 92),Z2853,Z2853⟩⟩,⟨⟨Z353,Z4096,Z353,Z353⟩,⟨(R u93 (R Z1513 u89 89) 93),Z5483,(R u93 (R Z1513 u89 89) 93),(R u93 (R Z1513 u89 89) 93)⟩,⟨(R u109 Z2320 109),(R Z6765 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3056,Z7569,Z3056,Z3056⟩⟩,⟨⟨(R Z586 u16 16),Z4608,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1773,Z5792,Z1773,Z1773⟩,⟨(R u49 Z2528 49),Z6937,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3322,Z7787,Z3322,Z3322⟩⟩,⟨⟨(R u84 Z1025 84),Z4730,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1969,Z5956,Z1969,Z1969⟩,⟨(R u113 Z2720 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4743,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1987,Z5984,Z1987,Z1987⟩,⟨Z2737,(R Z7179 u16 16),Z2737,Z2737⟩⟩,⟨⟨Z182,Z3854,Z182,Z182⟩,⟨(R u23 Z1165 23),Z4964,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2206,Z6416,Z2206,Z2206⟩,⟨(R Z2864 u64 64),(R Z7365 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z360,Z4107,Z360,Z360⟩,⟨(R u93 (R Z1518 u89 89) 93),Z5488,(R u93 (R Z1518 u89 89) 93),(R u93 (R Z1518 u89 89) 93)⟩,⟨(R u109 Z2325 109),(R Z6770 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3075 u64 64),(R Z7588 u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z592,Z4625,Z592,Z592⟩,⟨Z1780,Z5802,Z1780,Z1780⟩,⟨(R u113 Z2549 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3327,(R (R Z7795 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1100,Z4812,Z1100,Z1100⟩,⟨(R Z2022 u47 47),(R Z6078 u104 104),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2771,Z7285,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z237 65),Z3881,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1216,Z5028,Z1216,Z1216⟩,⟨(R u107 Z2232 107),Z6484,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u49 Z2911 49),(R Z7390 u16 16),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z390,Z4341,Z390,Z390⟩,⟨(R u90 Z1563 90),Z5504,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 Z2357 109),Z6809,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3137 109),(R (R Z7626 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4662,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1847,Z5826,Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z7004,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3415,(R (R Z7848 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1122,Z4878,Z1122,Z1122⟩,⟨Z2057,Z6184,Z2057,Z2057⟩,⟨Z2787,(R Z7316 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z285,Z4019,Z285,Z285⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),Z5045,(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2248 43),Z6640,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2982 90),(R (R Z7433 u64 64) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z459,Z4558,Z459,Z459⟩,⟨(R (R Z1650 u16 16) u64 64),Z5764,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2484 u128 128),Z6852,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3184 u64 64),Z7669,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z829 u78 78),Z4685,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1887,Z5842,Z1887,Z1887⟩,⟨Z2659,(R Z7055 u16 16),Z2659,Z2659⟩,Z3463⟩⟩,⟨⟨⟨Z159,Z3799,Z159,Z159⟩,⟨(R u23 Z1149 23),Z4896,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6300,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2836 u87 87),(R Z7339 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),Z4045,(R u23 (R u15 Z317 15) 23),(R u23 (R u15 Z317 15) 23)⟩,⟨(R (R u91 (R Z1409 u89 89) 91) u92 92),Z5468,(R (R u91 (R Z1409 u89 89) 91) u92 92),(R (R u91 (R Z1409 u89 89) 91) u92 92)⟩,⟨(R u45 Z2300 45),Z6722,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3016 43),(R (R Z7487 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u43 (R u15 Z519 15) 43),Z4578,(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨Z1742,Z5780,Z1742,Z1742⟩,⟨(R u113 Z2515 113),(R Z6917 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3252,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3252,Z3252⟩⟩,⟨⟨(R u90 Z927 90),Z4706,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1950,Z5863,Z1950,Z1950⟩,⟨(R u49 Z2682 49),(R Z7139 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4748,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R Z1991 u104 104),(R (R Z6028 u64 64) u128 128),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2754,(R Z7184 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u84 Z187 84),Z3861,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u23 Z1169 23),Z5014,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R u43 Z2216 43),Z6444,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2870,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z369,Z4114,Z369,Z369⟩,⟨(R u14 Z1535 14),Z5492,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨Z2329,(R Z6776 u16 16),Z2329,Z2329⟩,⟨(R (R Z3100 u92 92) u128 128),Z7600,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z612 u92 92),Z4632,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u43 Z1789 43),Z5807,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),(R Z6965 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3351,(R (R (R Z7822 u64 64) u104 104) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1104,Z4862,Z1104,Z1104⟩,⟨(R Z2043 u104 104),(R (R Z6098 u64 64) u128 128),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2775,(R Z7295 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u14 Z249 14),Z3885,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u84 Z1238 84),Z5033,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u107 Z2236 107),(R Z6560 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2949,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z400,Z4352,Z400,Z400⟩,⟨(R u15 Z1582 15),Z5508,(R u15 Z1582 15),(R u15 Z1582 15)⟩,⟨(R u109 Z2363 109),(R (R Z6817 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3145 109),(R (R Z7633 u89 89) u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4673,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨Z1856,Z5830,Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R Z7016 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3433⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,⟨Z1128,Z4882,Z1128,Z1128⟩,⟨Z2061,(R Z6240 u16 16),Z2061,Z2061⟩,⟨(R u23 Z2802 23),(R (R Z7322 u16 16) u92 92),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R Z294 u78 78),Z4027,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u90 Z1351 90),Z5049,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u43 Z2252 43),(R Z6664 u104 104),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u90 Z2987 90),(R Z7455 u104 104),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u14 Z472 14),Z4564,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1665,Z5768,Z1665,Z1665⟩,⟨(R u49 Z2492 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3205 u128 128),(R Z7675 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4689,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1892 45),Z5851,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u84 Z2663 84),(R Z7063 u16 16),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3488⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3813,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u23 Z1153 23),Z4900,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2175,Z6316,Z2175,Z2175⟩,⟨Z2840,(R (R Z7344 u16 16) u89 89),Z2840,Z2840⟩⟩,⟨⟨Z333,Z4062,Z333,Z333⟩,⟨(R (R (R Z1434 u20 20) u26 26) u27 27),Z5472,(R (R (R Z1434 u20 20) u26 26) u27 27),(R (R (R Z1434 u20 20) u26 26) u27 27)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R Z6730 u64 64) u128 128),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨(R u107 (R u91 Z3035 91) 107),(R Z7506 u104 104),(R u107 (R u91 Z3035 91) 107),(R u107 (R u91 Z3035 91) 107)⟩⟩,⟨⟨(R u107 Z547 107),Z4584,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1754,Z5784,Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R Z6925 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3261 u128 128),(R Z7776 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u91 (R u84 Z971 84) 91),Z4714,(R u91 (R u84 Z971 84) 91),(R u91 (R u84 Z971 84) 91)⟩,⟨Z1959,Z5867,Z1959,Z1959⟩,⟨(R u49 Z2692 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3653,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),Z4804,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1995 u104 104),Z6042,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2759,Z7193,Z2759,Z2759⟩⟩,⟨⟨(R u1 Z201 1),Z3868,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1201,Z5018,Z1201,Z1201⟩,⟨(R u43 Z2223 43),Z6460,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2888 u128 128),(R Z7381 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z377 u16 16),Z4118,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1547 93),Z5496,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6781,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7612 u104 104),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z616 u92 92),Z4640,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u107 Z1818 107),Z5815,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),Z6975,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3373,(R (R Z7832 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,Z4866,Z1108,Z1108⟩,⟨Z2048,Z6120,Z2048,Z2048⟩,⟨Z2779,(R Z7303 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u14 Z262 14),Z3976,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1242,Z5037,Z1242,Z1242⟩,⟨(R u107 Z2240 107),(R Z6580 u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2968 u26 26),(R Z7417 u104 104),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z404 u104 104),Z4362,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u91 Z1605 91),Z5756,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨Z2435,Z6824,Z2435,Z2435⟩,⟨Z3158,(R Z7654 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z821,Z4677,Z821,Z821⟩,⟨Z1862,Z5834,Z1862,Z1862⟩,⟨Z2636,(R Z7023 u104 104),Z2636,Z2636⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1138,Z4887,Z1138,Z1138⟩,⟨Z2065,(R Z6258 u16 16),Z2065,Z2065⟩,⟨Z2816,(R Z7328 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R Z298 u78 78),Z4035,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R u90 (R Z1355 u89 89) 90) u92 92),Z5053,(R (R u90 (R Z1355 u89 89) 90) u92 92),(R (R u90 (R Z1355 u89 89) 90) u92 92)⟩,⟨(R u107 Z2272 107),(R (R Z6688 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2991 90),(R (R Z7460 u64 64) u128 128),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z489,Z4568,Z489,Z489⟩,⟨(R Z1675 u128 128),Z5772,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2506 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3209,Z7683,Z3209,Z3209⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),Z4696,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R u109 Z1924 109),Z5855,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u84 Z2667 84),(R Z7071 u89 89),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3495⟩⟩,⟨⟨⟨Z174,Z3829,Z174,Z174⟩,⟨(R u23 Z1157 23),Z4956,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2180,Z6336,Z2180,Z2180⟩,⟨Z2846,(R (R Z7353 u16 16) u92 92),Z2846,Z2846⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z4084,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨(R u93 Z1494 93),Z5479,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R Z7538 u64 64) u128 128),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z565,Z4596,Z565,Z565⟩,⟨Z1770,Z5788,Z1770,Z1770⟩,⟨(R u49 Z2525 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3318,(R Z7783 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u84 Z1019 84),Z4724,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1966,Z5871,Z1966,Z1966⟩,⟨(R u113 Z2714 113),(R Z7160 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3671,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1096,Z4808,Z1096,Z1096⟩,⟨(R Z2017 u47 47),Z6054,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2764,(R Z7272 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z227 65),Z3876,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1209 23),Z5024,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u107 Z2227 107),Z6474,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R Z7385 u16 16) u104 104),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨Z382,Z4330,Z382,Z382⟩,⟨(R u93 Z1554 93),Z5500,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2337 45),Z6789,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3113 45),(R Z7619 u104 104),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u14 Z688 14),Z4648,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u107 Z1830 107),Z5819,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2579 49),(R (R (R Z6991 u64 64) u89 89) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3394,(R (R (R Z7841 u64 64) u104 104) u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3724,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1112,Z4871,Z1112,Z1112⟩,⟨Z2053,Z6136,Z2053,Z2053⟩,⟨Z2783,(R (R Z7309 u16 16) u89 89),Z2783,Z2783⟩⟩,⟨⟨Z270,Z4010,Z270,Z270⟩,⟨(R u84 Z1246 84),Z5041,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u43 Z2244 43),(R (R Z6597 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2973,Z7425,Z2973,Z2973⟩⟩,⟨⟨(R u1 Z414 1),Z4554,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1630,Z5760,Z1630,Z1630⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z6847 u64 64) u92 92) u128 128),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R Z3179 u64 64),(R (R Z7659 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z825 u78 78) u79 79),Z4681,(R (R Z825 u78 78) u79 79),(R (R Z825 u78 78) u79 79)⟩,⟨Z1879,Z5838,Z1879,Z1879⟩,⟨(R Z2651 u20 20),(R (R Z7033 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1144,Z4892,Z1144,Z1144⟩,⟨Z2069,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2069,Z2069⟩,⟨Z2827,(R (R Z7333 u16 16) u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u15 Z309 15),Z4040,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u91 Z1403 91),Z5464,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u107 Z2276 107),(R (R Z6708 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3002 43),(R (R (R Z7478 u64 64) u104 104) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u90 Z501 90),Z4574,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5776,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),Z6892,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R (R Z7704 u64 64) u89 89) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z4700,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u109 Z1936 109),Z5859,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u84 Z2672 84),Z7109,(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3506⟩⟩,⟨⟨⟨Z178,Z3843,Z178,Z178⟩,⟨(R u23 Z1161 23),Z4960,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2202,Z6356,Z2202,Z2202⟩,⟨Z2856,(R (R Z7358 u16 16) u92 92),Z2856,Z2856⟩⟩,⟨⟨Z354,Z4100,Z354,Z354⟩,⟨(R u93 (R Z1514 u89 89) 93),Z5484,(R u93 (R Z1514 u89 89) 93),(R u93 (R Z1514 u89 89) 93)⟩,⟨(R u109 Z2321 109),(R Z6766 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3061,(R Z7572 u104 104),Z3061,Z3061⟩⟩,⟨⟨(R Z587 u16 16),Z4612,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1774,Z5793,Z1774,Z1774⟩,⟨(R u49 Z2529 49),Z6939,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3323,Z7788,Z3323,Z3323⟩⟩,⟨⟨(R u84 Z1027 84),Z4731,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1975,Z5960,Z1975,Z1975⟩,⟨(R u113 Z2725 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1037 84) u92 92),Z4745,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1988,Z5996,Z1988,Z1988⟩,⟨Z2748,(R Z7181 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R u84 Z184 84),Z3858,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u23 Z1166 23),Z4965,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2212 43),Z6424,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2865 u64 64),(R Z7366 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z363,Z4108,Z363,Z363⟩,⟨Z1519,Z5489,Z1519,Z1519⟩,⟨(R u109 Z2326 109),(R (R Z6773 u16 16) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3077 u64 64),(R (R (R Z7596 u64 64) u92 92) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z596,Z4626,Z596,Z596⟩,⟨Z1781,Z5803,Z1781,Z1781⟩,⟨(R u113 Z2550 113),Z6950,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3328,(R (R Z7796 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1101,Z4859,Z1101,Z1101⟩,⟨Z2035,(R Z6080 u104 104),Z2035,Z2035⟩,⟨Z2772,(R (R Z7291 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1217,Z5030,Z1217,Z1217⟩,⟨(R u107 Z2233 107),(R (R Z6490 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2924 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z391,Z4343,Z391,Z391⟩,⟨Z1572,Z5505,Z1572,Z1572⟩,⟨(R u109 Z2358 109),Z6811,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3139 109),(R (R Z7629 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4664,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1849,Z5827,Z1849,Z1849⟩,⟨(R u113 Z2605 113),Z7005,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3418,(R (R Z7851 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,Z4879,Z1124,Z1124⟩,⟨Z2058,Z6188,Z2058,Z2058⟩,⟨Z2795,(R Z7318 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z286,Z4020,Z286,Z286⟩,⟨(R (R Z1278 u26 26) u27 27),Z5046,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u43 Z2249 43),(R Z6660 u104 104),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2983,(R Z7444 u92 92),Z2983,Z2983⟩⟩,⟨⟨(R u14 Z460 14),Z4559,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5765,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R (R Z2485 u104 104) u128 128),Z6853,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3189,(R (R Z7672 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4686,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1888 u104 104),Z5843,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2660,(R Z7056 u16 16),Z2660,Z2660⟩,Z3464⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3800,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u23 Z1150 23),Z4897,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6302,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2837 u87 87),(R Z7340 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u15 Z318 15),Z4046,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R u91 (R Z1410 u89 89) 91) u92 92),Z5469,(R (R u91 (R Z1410 u89 89) 91) u92 92),(R (R u91 (R Z1410 u89 89) 91) u92 92)⟩,⟨(R u45 Z2306 45),Z6724,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3028 107),(R (R Z7488 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),Z4579,(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨Z1745,Z5781,Z1745,Z1745⟩,⟨(R u113 Z2516 113),(R Z6919 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3255,(R (R (R (R Z7758 u64 64) u92 92) u104 104) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z936,Z4707,Z936,Z936⟩,⟨Z1953,Z5864,Z1953,Z1953⟩,⟨(R u49 Z2686 49),Z7140,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1041 84) u92 92),Z4749,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R Z1992 u104 104),Z6032,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2755,(R Z7185 u16 16),Z2755,Z2755⟩⟩,⟨⟨Z189,Z3863,Z189,Z189⟩,⟨(R u23 Z1172 23),Z5015,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u43 Z2217 43),(R (R Z6446 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2873,(R (R Z7377 u16 16) u104 104),Z2873,Z2873⟩⟩,⟨⟨Z372,Z4115,Z372,Z372⟩,⟨(R u14 Z1539 14),Z5493,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u45 Z2330 45),(R Z6777 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7601,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z613,Z4636,Z613,Z613⟩,⟨(R u43 Z1792 43),Z5808,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2554 113),Z6967,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3352,(R (R Z7826 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,Z4863,Z1105,Z1105⟩,⟨(R Z2044 u104 104),(R (R Z6100 u64 64) u128 128),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2776,(R Z7298 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u14 Z256 14),Z3886,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u84 Z1239 84),Z5034,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u107 Z2237 107),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2958,Z7402,Z2958,Z2958⟩⟩,⟨⟨(R Z401 u104 104),Z4356,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u23 (R u15 Z1592 15) 23),Z5753,(R u23 (R u15 Z1592 15) 23),(R u23 (R u15 Z1592 15) 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6820,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7642 u64 64) u89 89) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R (R u15 Z749 15) u16 16) u47 47),Z4674,(R (R (R u15 Z749 15) u16 16) u47 47),(R (R (R u15 Z749 15) u16 16) u47 47)⟩,⟨Z1858,Z5831,Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z7018,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3434⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨Z1131,Z4884,Z1131,Z1131⟩,⟨Z2062,(R Z6244 u16 16),Z2062,Z2062⟩,⟨(R u23 Z2805 23),(R Z7323 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R Z295 u78 78),Z4031,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1352 90),Z5050,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2269 107),(R (R (R Z6669 u64 64) u104 104) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2988 90),Z7456,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u14 Z477 14),Z4565,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1672 u92 92),Z5769,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2496 49),(R Z6870 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3206 u128 128),(R (R (R Z7677 u64 64) u104 104) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4690,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1899 45),Z5852,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u84 Z2664 84),(R Z7064 u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3489⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3817,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u23 Z1154 23),Z4901,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2176,(R Z6326 u104 104),Z2176,Z2176⟩,⟨Z2841,(R (R (R Z7347 u16 16) u89 89) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4063,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨(R (R Z1436 u26 26) u27 27),Z5475,(R (R Z1436 u26 26) u27 27),(R (R Z1436 u26 26) u27 27)⟩,⟨(R u109 Z2313 109),(R Z6732 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3037 107),(R (R Z7511 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4586,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1755,Z5785,Z1755,Z1755⟩,⟨Z2522,(R (R Z6926 u16 16) u104 104),Z2522,Z2522⟩,⟨(R Z3262 u128 128),Z7778,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u91 Z982 91),Z4716,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1962,Z5868,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R Z7152 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3654,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1088 93),Z4805,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1996,Z6044,Z1996,Z1996⟩,⟨Z2760,Z7218,Z2760,Z2760⟩⟩,⟨⟨(R u65 Z221 65),Z3873,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1203 23),Z5019,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u43 Z2224 43),Z6466,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2889 u104 104),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z378 u16 16),Z4119,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1549 93),Z5497,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 Z2334 45),Z6784,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3105,Z7613,Z3105,Z3105⟩⟩,⟨⟨(R Z617 u92 92),Z4644,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u107 Z1819 107),Z5816,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),Z6977,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3375,(R Z7833 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1109,Z4867,Z1109,Z1109⟩,⟨Z2050,Z6124,Z2050,Z2050⟩,⟨Z2780,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z263,Z3990,Z263,Z263⟩,⟨Z1243,Z5038,Z1243,Z1243⟩,⟨(R u107 Z2241 107),Z6586,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2970 u26 26),Z7418,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z405 u104 104),Z4363,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u93 (R u91 Z1611 91) 93),Z5757,(R u93 (R u91 Z1611 91) 93),(R u93 (R u91 Z1611 91) 93)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6825,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3165,Z7655,Z3165,Z3165⟩⟩,⟨⟨Z822,Z4678,Z822,Z822⟩,⟨Z1863,Z5835,Z1863,Z1863⟩,⟨Z2642,(R (R (R Z7026 u64 64) u104 104) u128 128),Z2642,Z2642⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,Z4889,Z1140,Z1140⟩,⟨Z2066,(R Z6260 u16 16),Z2066,Z2066⟩,⟨Z2818,(R Z7330 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R Z299 u78 78),Z4036,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R u90 (R Z1356 u89 89) 90) u92 92),Z5054,(R (R u90 (R Z1356 u89 89) 90) u92 92),(R (R u90 (R Z1356 u89 89) 90) u92 92)⟩,⟨(R u107 Z2273 107),Z6692,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2992 90),Z7469,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u90 Z495 90),Z4570,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5773,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2507 113),(R Z6885 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3210 u128 128),(R (R Z7684 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z4697,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R u109 Z1925 109),Z5856,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u84 Z2669 84),Z7073,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3496⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3830,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u23 Z1158 23),Z4957,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2195,(R (R Z6346 u64 64) u128 128),Z2195,Z2195⟩,⟨Z2850,(R (R Z7355 u16 16) u92 92),Z2850,Z2850⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z4088,(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨(R u93 Z1506 93),Z5480,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2317 109),(R Z6748 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R Z7554 u104 104),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z573,Z4600,Z573,Z573⟩,⟨Z1771,Z5790,Z1771,Z1771⟩,⟨(R u49 Z2526 49),Z6933,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3319,(R Z7784 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u84 Z1021 84),Z4728,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1967,Z5872,Z1967,Z1967⟩,⟨(R u113 Z2718 113),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3672,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1097,Z4809,Z1097,Z1097⟩,⟨(R Z2018 u47 47),Z6056,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2768,Z7276,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z231 65),Z3878,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1210 23),Z5025,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u107 Z2228 107),Z6476,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2893,(R (R Z7386 u16 16) u104 104),Z2893,Z2893⟩⟩,⟨⟨Z384,Z4331,Z384,Z384⟩,⟨(R u90 Z1556 90),Z5501,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6792 u64 64) u128 128),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u45 Z3117 45),(R Z7620 u104 104),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4652,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1833,Z5823,Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3395,(R (R (R Z7842 u64 64) u104 104) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1113,Z4872,Z1113,Z1113⟩,⟨Z2054,(R Z6145 u104 104),Z2054,Z2054⟩,⟨Z2784,(R (R Z7310 u16 16) u92 92),Z2784,Z2784⟩⟩,⟨⟨Z276,Z4011,Z276,Z276⟩,⟨Z1247,Z5042,Z1247,Z1247⟩,⟨(R u43 Z2245 43),(R (R Z6598 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u90 Z2976 90),(R Z7428 u104 104),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u1 Z420 1),Z4555,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1636,Z5761,Z1636,Z1636⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6849,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R Z3180 u64 64),(R (R Z7666 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z826 u78 78) u79 79),Z4682,(R (R Z826 u78 78) u79 79),(R (R Z826 u78 78) u79 79)⟩,⟨(R Z1884 u104 104),Z5839,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R Z2652 u20 20),(R (R Z7035 u64 64) u128 128),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1145,Z4893,Z1145,Z1145⟩,⟨Z2072,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2072,Z2072⟩,⟨Z2830,(R Z7334 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u23 Z310 23),Z4042,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u91 Z1404 91),Z5465,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u107 Z2277 107),(R (R Z6712 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3005 43),Z7479,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u90 Z505 90),Z4575,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5777,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6895 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7737 u92 92),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4702,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1939,Z5860,Z1939,Z1939⟩,⟨(R u84 Z2673 84),(R Z7112 u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3540⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3847,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u23 Z1162 23),Z4961,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2203,Z6368,Z2203,Z2203⟩,⟨Z2859,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z356,Z4104,Z356,Z356⟩,⟨(R u93 (R Z1515 u89 89) 93),Z5485,(R u93 (R Z1515 u89 89) 93),(R u93 (R Z1515 u89 89) 93)⟩,⟨(R u109 Z2322 109),(R Z6767 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3067,Z7573,Z3067,Z3067⟩⟩,⟨⟨(R Z588 u16 16),Z4616,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1775,Z5794,Z1775,Z1775⟩,⟨(R u49 Z2530 49),(R Z6940 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3324,(R (R Z7790 u64 64) u128 128),Z3324,Z3324⟩⟩,⟨⟨(R u84 Z1028 84),Z4732,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1976,(R Z5968 u16 16),Z1976,Z1976⟩,⟨(R u113 Z2726 113),(R Z7174 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36420 ok36420)
