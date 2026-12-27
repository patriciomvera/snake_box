import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s31749 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 140750239547452) (lf 57349)) (node (lf 128104984289417) (lf 123158389915744) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262138234951729288) (lf 8265006123018195828766) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 1004407182856798264) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110510650499207) (lf 3211577) (lf 110510650499207) (lf 110510650499207)) (node (lf 12953460905) (lf 1080980471888609364) (lf 12953460905) (lf 12953460905)) (node (lf 123709085573321) (lf 1135043456814514296) (lf 123709085573321) (lf 123709085573321)) (node (lf 8855504637150434525356) (lf 8781442887394336833544) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 945853788350218387) (lf 3309933) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 66524816023607) (lf 1116992772810670134) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385289) (lf 7822320312737077985344) (lf 5973385289) (lf 5973385289)) (node (lf 16443662515) (lf 140753461166092) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302681) (lf 109964250185800) (lf 1302681) (lf 1302681)) (node (lf 1614019) (lf 7527091320773662916632) (lf 1614019) (lf 1614019)) (node (lf 193520556802128) (lf 17181597708) (lf 193520556802128) (lf 193520556802128)) (node (lf 9187586568371679461560) (lf 1153055656032239652) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1597575) (lf 3178773) (lf 140753863868476) (lf 1597575)) (node (lf 11611234443) (lf 123156845822019) (lf 11611234443) (lf 11611234443)) (node (lf 59929625468997) (lf 8855446048566051340318) (lf 59929625468997) (lf 59929625468997)) (node (lf 136905372803273) (lf 127558314950716) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1006739467) (lf 3227973) (lf 1006739467) (lf 1006739467)) (node (lf 1378164161762451490) (lf 900803498022076440) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 8265082710607389065360) (lf 1116998272247857216) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194343) (lf 1153035862943596552) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 16711622809) (lf 927853683088670796) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 9298167925027583557696) (lf 14564270233) (lf 14564270233)) (node (lf 136905641320661) (lf 8560081961807954444302) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 417827) (lf 136350381768824) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 8855337958876459368472) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 950356289404665892) (lf 1892581) (lf 1892581)) (node (lf 14020088513050675347548) (lf 1153055656434892842) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11074084997) (lf 3178789) (lf 8707908152260916215888) (lf 11074084997)) (node (lf 16040468651) (lf 1116999922186387510) (lf 16040468651) (lf 16040468651)) (node (lf 1695823) (lf 918834390816620598) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 140753327874156) (lf 15906726091) (lf 15906726091))) (node (node (lf 1215988393071165446) (lf 3424597) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16443187365) (lf 1008893187614048286) (lf 16443187365) (lf 16443187365)) (node (lf 102762974726248130400632852) (lf 1080987067414872160) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992464) (lf 936838887815544844) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12282159251) (lf 3408255) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 1117015862554853472) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 9150666041026793046100) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 8781713106670514438158) (lf 2023543) (lf 2023543))) (node (node (lf 15369347237) (lf 1008889885857701912) (lf 15369347237) (lf 15369347237)) (node (lf 15503843527) (lf 9150539907251877609496) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 950373881993625642) (lf 7852597349) (lf 7852597349)) (node (lf 210014909087806) (lf 8707800048277673082928) (lf 210014909087806) (lf 210014909087806)))) (node (node (node (lf 13355786375) (lf 3309867) (lf 13355786375) (lf 13355786375)) (node (lf 16040583311) (lf 954873085252239432) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092016033906830) (lf 1008916278968844360) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091627) (lf 7674485120582419595272) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7600770206283894702214) (lf 3490145) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638307680295) (lf 105564660170816) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827033) (lf 7822338321638029361206) (lf 1827033) (lf 1827033)) (node (lf 141303419347121) (lf 1071957873766367244) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268876937) (lf 13087604880) (lf 10268876937) (lf 10268876937)) (node (lf 35738356228145) (lf 94569275523096) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305037) (lf 122605076070412) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543863466033208) (lf 8560081973902582349860) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8486322021408760414342) (lf 1008913529518686238) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485877768) (lf 864785697058848798) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 950373882396278832) (lf 16443547845) (lf 16443547845)) (node (lf 1157561459784024256) (lf 1153025970560024632) (lf 1157561459784024256) (lf 1157561459784024256))))) (node (node (node (node (lf 155655) (lf 3293449) (lf 140750642249788) (lf 155655)) (node (lf 8560081976655523119240) (lf 100067101401142) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302231115) (lf 7527172388865490616350) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960349040712) (lf 1044957721445335096) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 92919001325701) (lf 3244349) (lf 92919001325701) (lf 92919001325701)) (node (lf 16174817457) (lf 1080987068958376032) (lf 16174817457) (lf 16174817457)) (node (lf 123709085573265) (lf 927841590339813430) (lf 123709085573265) (lf 123709085573265)) (node (lf 1957999) (lf 1153022668803866632) (lf 1957999) (lf 1957999))) (node (node (lf 1243006692703223812) (lf 3285391) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953526455) (lf 927847086018904128) (lf 12953526455) (lf 12953526455)) (node (lf 8120967257) (lf 7822338327135587500096) (lf 8120967257) (lf 8120967257)) (node (lf 68727597867123) (lf 6125057700878335901710) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12953313433) (lf 113259361976387) (lf 12953313433) (lf 12953313433)) (node (lf 46734412161093) (lf 8855256894083166552088) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821457) (lf 1004399483456716814) (lf 17248821457) (lf 17248821457)) (node (lf 1024123) (lf 1153035864956862502) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1089541) (lf 3293461) (lf 1153049060707205182) (lf 1089541)) (node (lf 97318390292645) (lf 864791188308672547) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344237589254090412032012) (lf 100067102228534) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063176) (lf 130856044576828) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2885804043) (lf 3408201) (lf 2885804043) (lf 2885804043)) (node (lf 12282388627) (lf 1008889889079164952) (lf 12282388627) (lf 12282388627)) (node (lf 696403) (lf 1008916279237279816) (lf 696403) (lf 696403)) (node (lf 1080995317913796814) (lf 1153051256106614792) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (node (lf 9150449853405433495704) (lf 1117004867438575692) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 761931) (lf 7600977402648716738632) (lf 761931) (lf 761931)) (node (lf 16443662549) (lf 7231952417295469838350) (lf 16443662549) (lf 16443662549))) (node (node (lf 1466531) (lf 138548129792067) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 7822338305145354944536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 1071979317867429924) (lf 1876131) (lf 1876131)) (node (lf 141304224719085) (lf 1153022671488221232) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 8781713142954398154832) (lf 13221798021)) (node (lf 12819243151) (lf 918841539252813888) (lf 12819243151) (lf 12819243151)) (node (lf 61028197556239) (lf 1080963977402253366) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943787) (lf 639585914816921608) (lf 16040943787) (lf 16040943787))) (node (node (lf 113809185431691) (lf 3359063) (lf 113809185431691) (lf 113809185431691)) (node (lf 134152768077988) (lf 11544101008) (lf 134152768077988) (lf 134152768077988)) (node (lf 8117540287063797563540) (lf 7379562420672666271798) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 855775192826560524) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6715326495144419672198) (lf 3539327) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228309023) (lf 1135043455203901560) (lf 4228309023) (lf 4228309023)) (node (lf 1728715) (lf 9298276029010826690656) (lf 1728715) (lf 1728715)) (node (lf 974951) (lf 1153018271562596372) (lf 974951) (lf 974951))) (node (node (lf 1324114369164140578) (lf 1116999920173121560) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 57729259987013) (lf 9298167903037351002136) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 1071979318270083114) (lf 7315693637) (lf 7315693637)) (node (lf 141304224751841) (lf 8707908134668730171440) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13356032135) (lf 3244337) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176731369614) (lf 927853686511222860) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62127843434573) (lf 1008918477992099916) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091621) (lf 7674512142180183867400) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11879456911) (lf 3195235) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730988573316399126) (lf 116559776448596) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728711) (lf 7822347328837284118582) (lf 1728711) (lf 1728711)) (node (lf 132506789224625) (lf 129749620326412) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080595987) (lf 13087637648) (lf 2080595987) (lf 2080595987)) (node (lf 12953575609) (lf 918826693161484312) (lf 12953575609) (lf 12953575609)) (node (lf 16980353237) (lf 122606955347980) (lf 16980353237) (lf 16980353237)) (node (lf 141303956299961) (lf 936838887815741476) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 128104447402149) (lf 1135014319085289502) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614601) (lf 1116987276192055326) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274567) (lf 1071979318672736304) (lf 7047274567) (lf 7047274567)) (node (lf 3195139) (lf 1153029269094957112) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548875) (lf 3244301) (lf 140751447654460) (lf 548875)) (node (lf 163830118498314) (lf 105564659540032) (lf 163830118498314) (lf 163830118498314)) (node (lf 15772278987) (lf 7822338308443889827870) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803303) (lf 1098994319904112696) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (node (lf 132503030833321) (lf 1117024662070427760) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912724066449) (lf 1116992774689718326) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856897103) (lf 7674701293364533772296) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10268876947) (lf 3482023) (lf 10268876947) (lf 10268876947)) (node (lf 136902151184567) (lf 1116998270368809024) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901657) (lf 8265069192104676802624) (lf 8120901657) (lf 8120901657)) (node (lf 68727597867093) (lf 8781388847497343172622) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1843353) (lf 116561319952468) (lf 1843353) (lf 1843353)) (node (lf 46734412128261) (lf 7822284261949826400280) (lf 46734412128261) (lf 46734412128261)) (node (lf 942181) (lf 116008006680590) (lf 942181) (lf 942181)) (node (lf 1007723) (lf 8560081977201117233194) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 8781587035567761784900) (lf 4630585349)) (node (lf 96768634470564) (lf 900827140072210486) (lf 96768634470564) (lf 96768634470564)) (node (lf 130306155323589) (lf 113261241761870) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579047833768) (lf 17181597756) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1207006482449645572) (lf 3375437) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16308953267) (lf 92369581113374) (lf 16308953267) (lf 16308953267)) (node (lf 1745107) (lf 1008918478260535372) (lf 1745107) (lf 1745107)) (node (lf 62129856946225) (lf 792711602964119564) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080563219) (lf 3219847) (lf 2080563219) (lf 2080563219)) (node (lf 12752142506) (lf 1080977169931173966) (lf 12752142506) (lf 12752142506)) (node (lf 1007699) (lf 8855365009061525962828) (lf 1007699) (lf 1007699)) (node (lf 136905641205973) (lf 7674728318260832927758) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1315106069256880132) (lf 878301993096364056) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1630279) (lf 9298077831044803428376) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1004399485067329574) (lf 1990891) (lf 1990891)) (node (lf 1153060609606975708) (lf 1071953475719888944) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2617319431) (lf 3227943) (lf 8781713156148537688168) (lf 2617319431)) (node (lf 11476983951) (lf 1008911880586788928) (lf 11476983951) (lf 11476983951)) (node (lf 12322920481182758551566) (lf 918839888374759488) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 68726792478797) (lf 936823494652559368) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13892722831) (lf 3539287) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 112161461502028) (lf 1499191) (lf 1499191)) (node (lf 729159) (lf 8265006136212335362102) (lf 729159) (lf 729159)) (node (lf 132507192074417) (lf 936845484885409804) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 31337759285257) (lf 13087604771) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575607) (lf 7084261376612771282968) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 950352988990685192) (lf 1810525) (lf 1810525)) (node (lf 16712130743) (lf 140747420958740) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282306727) (lf 107213927727134) (lf 12282306727) (lf 12282306727)) (node (lf 57729796874309) (lf 94569275572254) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 1004400585250062384) (lf 6778560549) (lf 6778560549)) (node (lf 141304224555201) (lf 1153051258790969392) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 40133852209157) (lf 3195187) (lf 40133852209157) (lf 40133852209157)) (node (lf 20401618993) (lf 1117004870861127756) (lf 20401618993) (lf 20401618993)) (node (lf 53331750395977) (lf 1080977171541786702) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091565) (lf 7674584199774221926408) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14026940553) (lf 3178857) (lf 14026940553) (lf 14026940553)) (node (lf 7010591510958326464662) (lf 138550009004156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023647) (lf 8855392018564662329398) (lf 2023647) (lf 2023647)) (node (lf 9445818464107209818288) (lf 1071964470836232204) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1302559) (lf 107214598701110) (lf 1302559) (lf 1302559)) (node (lf 12953526449) (lf 819749700382408728) (lf 12953526449) (lf 12953526449)) (node (lf 2072797) (lf 122607894986764) (lf 2072797) (lf 2072797)) (node (lf 136905641238713) (lf 8781532974780047196196) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101716705222821) (lf 100066833752118) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107668906181) (lf 7822239229252087496734) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 140752455073840) (lf 6912794663) (lf 6912794663)) (node (lf 3260675) (lf 9002947957855609290808) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 1071986461069115452) (lf 1204357)) (node (lf 1342130965958639626) (lf 113262785298510) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 59928551710789) (lf 8265069173412979130398) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803301) (lf 122608297689148) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7379454317793297612932) (lf 3522881) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132503030800529) (lf 92369178460184) (lf 132503030800529) (lf 132503030800529)) (node (lf 132506252353737) (lf 927847087897952320) (lf 132506252353737) (lf 132506252353737)) (node (lf 13503521126143666995278) (lf 8560226073697495678984) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1253525) (lf 3195253) (lf 1253525) (lf 1253525)) (node (lf 12953526441) (lf 1008916277358231624) (lf 12953526441) (lf 12953526441)) (node (lf 14564368537) (lf 9150539929242110165056) (lf 14564368537) (lf 14564368537)) (node (lf 13724918087124272316500) (lf 6494019603950962294798) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1008911880251703440) (lf 131951059927075) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 117111747322053) (lf 9298023787849274884120) (lf 117111747322053) (lf 117111747322053)) (node (lf 843843) (lf 950352989795991572) (lf 843843) (lf 843843)) (node (lf 2056435) (lf 140748897353770) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 1153049061109858372) (lf 2483200005)) (node (lf 129754184655012) (lf 1008913531129298998) (lf 129754184655012) (lf 129754184655012)) (node (lf 1062963875027697860) (lf 136350985945208) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7315742763) (lf 140751649931332) (lf 7315742763) (lf 7315742763))) (node (node (lf 147339658502148) (lf 3457359) (lf 147339658502148) (lf 147339658502148)) (node (lf 12013838485) (lf 900806796556959774) (lf 12013838485) (lf 12013838485)) (node (lf 1744981) (lf 1008919577772163150) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 882786895388639244) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671562903) (lf 3441021) (lf 10671562903) (lf 10671562903)) (node (lf 21206925373) (lf 1080980468466057300) (lf 21206925373) (lf 21206925373)) (node (lf 1007643) (lf 9150593980134220103758) (lf 1007643) (lf 1007643)) (node (lf 16980549861) (lf 9002947934765865107470) (lf 16980549861) (lf 16980549861))) (node (node (lf 125905692598437) (lf 954852741401444376) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302181895) (lf 9150512885654113337368) (lf 5302181895) (lf 5302181895)) (node (lf 1597603) (lf 950356289807319082) (lf 1597603) (lf 1597603)) (node (lf 8255299647) (lf 8707746005082144538672) (lf 8255299647) (lf 8255299647)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 1153052362329145452) (lf 4765048839)) (node (lf 16040419471) (lf 1135012670153392192) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297862) (lf 1116998271979421760) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314408036) (lf 6051171642093026263048) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10671480967) (lf 3375457) (lf 10671480967) (lf 10671480967)) (node (lf 34638441930775) (lf 131952670802032) (lf 34638441930775) (lf 34638441930775)) (node (lf 581655) (lf 7822320307239519846454) (lf 581655) (lf 581655)) (node (lf 141303419347177) (lf 140749299908620) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330573028832560988168) (lf 86871082819614) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819292319) (lf 8264852997332330070040) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 122604673794056) (lf 6241820749) (lf 6241820749)) (node (lf 2039929) (lf 7231871364596804927524) (lf 2039929) (lf 2039929))) (node (node (lf 127005875314855) (lf 900827138461597726) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874249) (lf 954855490583167006) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 122607358148656) (lf 15638241445) (lf 15638241445)) (node (lf 1157563659344281824) (lf 140749434224690) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 9740205143286557491204) (lf 3359031) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879686313) (lf 1080977173353726030) (lf 11879686313) (lf 11879686313)) (node (lf 114912858317001) (lf 1135023665605214292) (lf 114912858317001) (lf 114912858317001)) (node (lf 130307497500845) (lf 7674611221371986198536) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1204243) (lf 3342697) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 927841588460765238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023575) (lf 9150593966940080570422) (lf 2023575) (lf 2023575)) (node (lf 7986913395) (lf 140751447654412) (lf 7986913395) (lf 7986913395))) (node (node (lf 1288063580369010702) (lf 107215269789760) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1597507) (lf 1008900884732313624) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 127558314950668) (lf 1843297) (lf 1843297)) (node (lf 136904835801273) (lf 9002947946860493013028) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 128105521160357) (lf 109964250382408) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906121) (lf 7379562407478526738462) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 1071972721737187378) (lf 15638257831) (lf 15638257831)) (node (lf 3326211) (lf 1153051259327840312) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 936856480001851452) (lf 90117)) (node (lf 128105521160329) (lf 131954482937968) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769480) (lf 8855301933377975222302) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 950367285863284792) (lf 1908841) (lf 1908841))) (node (node (lf 92919001325703) (lf 3277113) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879653521) (lf 1135023667417153620) (lf 11879653521) (lf 11879653521)) (node (lf 132505178595529) (lf 864791195556511798) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298240007368015970476) (lf 1153018270757289992) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1220629) (lf 3342701) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 1135007171320184886) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901717) (lf 8855337980866691924032) (lf 8120901717) (lf 8120901717)) (node (lf 16846315699) (lf 140753863868428) (lf 16846315699) (lf 16846315699))) (node (node (lf 1302673) (lf 112159850332227) (lf 1302673) (lf 1302673)) (node (lf 1630403) (lf 7600878297068635340824) (lf 1630403) (lf 1630403)) (node (lf 193520556769360) (lf 17181696012) (lf 193520556769360) (lf 193520556769360)) (node (lf 9445854497302006923448) (lf 7674638259462424887334) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1597579) (lf 3195157) (lf 1153029269497610302) (lf 1597579)) (node (lf 15772000427) (lf 123158389948512) (lf 15772000427) (lf 15772000427)) (node (lf 51132458639373) (lf 9150593953745941037086) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905372803241) (lf 129749620514876) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1812045835) (lf 3260741) (lf 1812045835) (lf 1812045835)) (node (lf 11289920813158002606098) (lf 918817896531591192) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8855446076609906966672) (lf 1135012670757371968) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194319) (lf 8707908112678497615880) (lf 16175194319) (lf 16175194319))) (node (node (lf 14295408773) (lf 3375481) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184553) (lf 954875280852942924) (lf 136902151184553) (lf 136902151184553)) (node (lf 16711884953) (lf 9150666030031676768320) (lf 16711884953) (lf 16711884953)) (node (lf 16712114419) (lf 9002803819577788989454) (lf 16712114419) (lf 16712114419))) (node (node (lf 1351843) (lf 136349106503747) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 9150485864056349065240) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 1004399484933111844) (lf 1925349) (lf 1925349)) (node (lf 14020088513050675216444) (lf 7674674293757002055728) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221568645) (lf 3195173) (lf 8781695128555888640080) (lf 13221568645)) (node (lf 12819243175) (lf 1135014320695902262) (lf 12819243175) (lf 12819243175)) (node (lf 44535523106831) (lf 927841590071377974) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726059) (lf 140753462091886) (lf 15906726059) (lf 15906726059))) (node (node (lf 1216014781350232070) (lf 3473749) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 16443187349) (lf 1080950781652107294) (lf 16443187349) (lf 16443187349)) (node (lf 102762974708232082422267924) (lf 1117015864433901664) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312604388730732592) (lf 1044925280483049484) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671546503) (lf 3441023) (lf 10671546503) (lf 10671546503)) (node (lf 35738356211743) (lf 1135030261064368224) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056413) (lf 9298276022413756923988) (lf 2056413) (lf 2056413)) (node (lf 991351) (lf 1153051256509267982) (lf 991351) (lf 991351))) (node (node (lf 8412490009117514285188) (lf 1008913529116033048) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893165191) (lf 9298113859841822457880) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 1044951123436044330) (lf 7047258181) (lf 7047258181)) (node (lf 210014640652350) (lf 8781587024572645507120) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 10134610055) (lf 3326251) (lf 10134610055) (lf 10134610055)) (node (lf 855780697633505422) (lf 1008916280780783688) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1712209) (lf 1080973873006903368) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 8781289765007005958152) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731956873) (lf 3514795) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407855638) (lf 109962706681928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777863) (lf 8265060179407863906358) (lf 1777863) (lf 1777863)) (node (lf 132507057660081) (lf 140749836845068) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416393353) (lf 11543904291) (lf 12416393353) (lf 12416393353)) (node (lf 35738222010417) (lf 819747501359153176) (lf 35738222010417) (lf 35738222010417)) (node (lf 16980386013) (lf 122605478772748) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543862660726840) (lf 8781442902787499622436) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 97318121824421) (lf 1080971123556745246) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 900814494077878302) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 1004417077924724784) (lf 16443547813) (lf 16443547813)) (node (lf 9482761497348356702400) (lf 7674728341350577111096) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 286727) (lf 3326217) (lf 1044949469739221052) (lf 286727)) (node (lf 8560118009301034123400) (lf 107214598930486) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893214411) (lf 7822320294045380313118) (lf 13893214411) (lf 13893214411)) (node (lf 13282196222757368004680) (lf 1062965522885083192) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 110511187370117) (lf 3277117) (lf 110511187370117) (lf 110511187370117)) (node (lf 16174686353) (lf 1117015865977405536) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595473) (lf 954863188104085558) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211051) (lf 936823494652952584) (lf 7584211051) (lf 7584211051))) (node (node (lf 1243039678052057092) (lf 3342703) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12416639145) (lf 954868683783176256) (lf 12416639145) (lf 12416639145)) (node (lf 6510288921) (lf 8265060184905422045248) (lf 6510288921) (lf 6510288921)) (node (lf 66528306159701) (lf 6493992582353198022670) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12953313425) (lf 113262785069134) (lf 12953313425) (lf 12953313425)) (node (lf 55530505183301) (lf 9150404799263056248856) (lf 55530505183301) (lf 55530505183301)) (node (lf 9445746397716005191888) (lf 950357387439915022) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 8389615731) (lf 1153051258119880742) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 872488965) (lf 3326229) (lf 1153051259730493502) (lf 872488965)) (node (lf 130304007577771) (lf 864791194952532022) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947084) (lf 105564660367424) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063144) (lf 130856849883196) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624500363) (lf 3424585) (lf 13624500363) (lf 13624500363)) (node (lf 16308953267) (lf 1080947483117223960) (lf 16308953267) (lf 16308953267)) (node (lf 680003) (lf 1080973873275338824) (lf 680003) (lf 680003)) (node (lf 1974385) (lf 1153055654153191432) (lf 1974385) (lf 1974385))) (node (node (lf 2080579607) (lf 3506553) (lf 2080579607) (lf 2080579607)) (node (lf 12819259563) (lf 1135019265948090444) (lf 12819259563) (lf 12819259563)) (node (lf 1007709) (lf 8855355999663247949896) (lf 1007709) (lf 1007709)) (node (lf 139104933028069) (lf 1153022669206519822) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1351717) (lf 138551552508028) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 8265060162915189489688) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 140752454975524) (lf 1925351) (lf 1925351)) (node (lf 141304224653533) (lf 936845484885508144) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 882795696851320965) (lf 3326245) (lf 1153051260938453072) (lf 882795696851320965)) (node (lf 16040583345) (lf 927848738507571264) (lf 16040583345) (lf 16040583345)) (node (lf 61028197523471) (lf 1116992774421282870) (lf 61028197523471) (lf 61028197523471)) (node (lf 15772246187) (lf 738665108095467528) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3408215) (lf 9731956871) (lf 9731956871)) (node (lf 134152768077972) (lf 100066833596470) (lf 134152768077972) (lf 134152768077972)) (node (lf 9003002018649834406036) (lf 7527136373262611120182) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107185) (lf 792726996127137804) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1253401) (lf 13087408163) (lf 1253401) (lf 1253401)) (node (lf 12953575607) (lf 756691609017630744) (lf 12953575607) (lf 12953575607)) (node (lf 2056403) (lf 9298276037806919712880) (lf 2056403) (lf 2056403)) (node (lf 974903) (lf 1153022669609173012) (lf 974903) (lf 974903))) (node (node (lf 1324114368157466630) (lf 1134996726496591896) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 40136939708425) (lf 9150666008041444212760) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 1098994318964588586) (lf 7315693605) (lf 7315693605)) (node (lf 141304224751809) (lf 8781695110963702595632) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 7305658333200028598407) (lf 3309873) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176731336846) (lf 954875284275494988) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750412361) (lf 1135019267558703180) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823949) (lf 6125057697579801018376) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14026940559) (lf 3228003) (lf 14026940559) (lf 14026940559)) (node (lf 101717107957927) (lf 123156846215264) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023635) (lf 8855364996966898057270) (lf 2023635) (lf 2023635)) (node (lf 141303419117745) (lf 130849266171916) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2080595979) (lf 100065222246435) (lf 2080595979) (lf 2080595979)) (node (lf 12953575601) (lf 1008898685709058072) (lf 12953575601) (lf 12953575601)) (node (lf 1810645) (lf 116010288283660) (lf 1810645) (lf 1810645)) (node (lf 136905775456441) (lf 1062939679261163556) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 128104984289447) (lf 11544101027) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147913) (lf 1135001674701570078) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 1098994319367241776) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 8560226100085774745656) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260685) (lf 1062977062656868412) (lf 77978150488493595035746308)) (node (lf 163834346430498) (lf 107215270019136) (lf 163834346430498) (lf 163834346430498)) (node (lf 13893197963) (lf 8265060166213724373022) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404873) (lf 140751649833016) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6198790635083801870468) (lf 3375425) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 132504104607917) (lf 1135039060579942512) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353741) (lf 1135007173199233078) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211023) (lf 7674728314962298044424) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220755) (lf 3506545) (lf 1220755) (lf 1220755)) (node (lf 101717107875993) (lf 1135012668878323776) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272277) (lf 9298086860234290741312) (lf 15101272277) (lf 15101272277)) (node (lf 66528306045013) (lf 6494001589552452780046) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1581201) (lf 123154966773795) (lf 1581201) (lf 1581201)) (node (lf 97926681079912863791333380) (lf 8265006119719660945432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827427) (lf 122605076447246) (lf 827427) (lf 827427)) (node (lf 16980599027) (lf 1153018273038991402) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1409392645) (lf 3490073) (lf 1153035866970128452) (lf 1409392645)) (node (lf 1062946280693907620) (lf 918841538581725238) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306960662733) (lf 116559776645204) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150666052578913616040) (lf 17181696060) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1207006482449645572) (lf 3391821) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12416606373) (lf 94568604368926) (lf 12416606373) (lf 12416606373)) (node (lf 1728707) (lf 1080976072298594380) (lf 1728707) (lf 1728707)) (node (lf 62129856913489) (lf 936826793187459084) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080563207) (lf 3375485) (lf 2080563207) (lf 2080563207)) (node (lf 16778772658) (lf 1117005966950203470) (lf 16778772658) (lf 16778772658)) (node (lf 679963) (lf 9298086866831360507980) (lf 679963) (lf 679963)) (node (lf 16712114405) (lf 8781532962685419290638) (lf 16712114405) (lf 16712114405))) (node (node (lf 1315106069256880132) (lf 878307490654584856) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5302198343) (lf 7822347312344609701912) (lf 5302198343) (lf 5302198343)) (node (lf 1925315) (lf 1004403883113906214) (lf 1925315) (lf 1925315)) (node (lf 1153060609606910172) (lf 140749300006960) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 4764803079) (lf 3260711) (lf 1153051262549065832) (lf 4764803079)) (node (lf 16040419495) (lf 1008913531800387648) (lf 16040419495) (lf 16040419495)) (node (lf 12322920481182758518798) (lf 954868685393788992) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 68727060930661) (lf 1044909887320064008) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671480971) (lf 3391835) (lf 10671480971) (lf 10671480971)) (node (lf 34638441930803) (lf 113260973129806) (lf 34638441930803) (lf 34638441930803)) (node (lf 974937) (lf 8855301946572114755638) (lf 974937) (lf 974937)) (node (lf 141303419363537) (lf 1044931877552914444) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10330428896601853558792) (lf 107214597963811) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564855) (lf 7379409281792660979736) (lf 1564855) (lf 1564855)) (node (lf 6510321749) (lf 1004396184519131144) (lf 6510321749) (lf 6510321749)) (node (lf 16577880247) (lf 8781587009179482718228) (lf 16577880247) (lf 16577880247))) (node (node (lf 11342766215) (lf 819744752982736926) (lf 11342766215) (lf 11342766215)) (node (lf 44535120437257) (lf 819747501761806366) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 950360688256548912) (lf 15906709733) (lf 15906709733)) (node (lf 141303956250849) (lf 1153052358302613552) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1188963496369373188) (lf 3227955) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 167133284139057) (lf 1135019269370642508) (lf 167133284139057) (lf 167133284139057)) (node (lf 62127843418185) (lf 1135020367070330958) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 8781388844198808289288) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114910844559497) (lf 3211625) (lf 114910844559497) (lf 114910844559497)) (node (lf 9076653869361651925158) (lf 864791193677463606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826967) (lf 9150539923744552026166) (lf 1826967) (lf 1826967)) (node (lf 9445818464106941382832) (lf 140750642249740) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 34636696870927) (lf 105562780467235) (lf 34636696870927) (lf 34636696870927)) (node (lf 17248559289) (lf 864785696656195608) (lf 17248559289) (lf 17248559289)) (node (lf 1843423) (lf 14160461836) (lf 1843423) (lf 1843423)) (node (lf 141303956185305) (lf 8560226089090658467876) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 97318121808009) (lf 100066832965686) (lf 97318121808009) (lf 97318121808009)) (node (lf 119310502109321) (lf 8264961087021922041886) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 950360688390766642) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 1153035866164822072) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1099008059235991612) (lf 1597573)) (node (lf 1417387) (lf 116561320181844) (lf 1417387) (lf 1417387)) (node (lf 59928820162629) (lf 9298086841542593069086) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388457) (lf 116011630624828) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7379454317793767399558) (lf 3547567) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8855301943827363070096) (lf 94568201715736) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 123709085524113) (lf 954868685662224448) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192090831) (lf 8707800026287440527368) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295441557) (lf 3228021) (lf 14295441557) (lf 14295441557)) (node (lf 16711688377) (lf 1080973871396290632) (lf 16711688377) (lf 16711688377)) (node (lf 15101272265) (lf 9298113881832055013440) (lf 15101272265) (lf 15101272265)) (node (lf 13724936101522781798484) (lf 6789194530728616263694) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 303139) (lf 131951059927107) (lf 303139) (lf 303139)) (node (lf 125907840344261) (lf 7600959361861928157208) (lf 125907840344261) (lf 125907840344261)) (node (lf 942187) (lf 1004393987374891044) (lf 942187) (lf 942187)) (node (lf 2056427) (lf 7674728333653995716650) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630683653) (lf 3473695) (lf 1153051260133146692) (lf 4630683653)) (node (lf 11879669927) (lf 1080963973643681827) (lf 11879669927) (lf 11879669927)) (node (lf 1062970472298815690) (lf 138550009200764) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7449960491) (lf 140752455336016) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 3539279) (lf 1171471) (lf 1171471)) (node (lf 16443138213) (lf 918821195066474526) (lf 16443138213) (lf 16443138213)) (node (lf 64327135043605) (lf 1008922876307046484) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 747687700647411724) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268893319) (lf 3506557) (lf 10268893319) (lf 10268893319)) (node (lf 173731159212093) (lf 1117009265485086804) (lf 173731159212093) (lf 173731159212093)) (node (lf 12765696388744587329562) (lf 9298167932724164952142) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 16980549845) (lf 1153035863346249742) (lf 16980549845) (lf 16980549845))) (node (node (lf 11342749829) (lf 954870333587488792) (lf 11342749829) (lf 11342749829)) (node (lf 13893181639) (lf 9298086838244058185752) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 950360687853895722) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 7986864191) (lf 8781532981377116962864) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 9597689991) (lf 3195179) (lf 1153055660864077932) (lf 9597689991)) (node (lf 12819161231) (lf 1135014321366990912) (lf 12819161231) (lf 12819161231)) (node (lf 8191291231262545068174) (lf 1135012670488936512) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429734148749317144652) (lf 6124958618387998687240) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 113810124955783) (lf 3408225) (lf 113810124955783) (lf 113810124955783)) (node (lf 65425170178103) (lf 136350717313144) (lf 65425170178103) (lf 65425170178103)) (node (lf 974871) (lf 8265042165009354391606) (lf 974871) (lf 974871)) (node (lf 132507057856721) (lf 882806686598234124) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330573028832560971784) (lf 107212988088350) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1581121) (lf 8855148807692109463576) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 936823494854443016) (lf 8389369941) (lf 8389369941)) (node (lf 66528440393785) (lf 7674593222366639472676) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282290311) (lf 918841536971112478) (lf 12282290311) (lf 12282290311)) (node (lf 57730333745161) (lf 1008898686111711262) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443613413) (lf 1004407182319927344) (lf 16443613413) (lf 16443613413)) (node (lf 1157563659344281792) (lf 936849882932019256) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1188989885655097350) (lf 3424567) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 12953460909) (lf 1117005970372755534) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573325) (lf 1080987067146436704) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104127393965) (lf 7231916385199915925512) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3422724115) (lf 3178861) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 954863186225037366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002143725928598) (lf 9298167919530025418806) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8255348851) (lf 140753058463756) (lf 8255348851) (lf 8255348851))) (node (node (lf 1288063580368977934) (lf 109960827043875) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 565315) (lf 1116987275789402136) (lf 565315) (lf 565315)) (node (lf 1585320401323098192) (lf 130856849883148) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445854497302812360920) (lf 1153035864822644772) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 128104447385737) (lf 112163273637964) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 7527136360068471586846) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 1098994319501459506) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 1153052358839484472) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 1062957271447273532) (lf 155653)) (node (lf 6789194545579406164104) (lf 138551552704636) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443753096) (lf 9150449838557864919070) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 1004410481391730744) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 92918464454789) (lf 3178813) (lf 92918464454789) (lf 92918464454789)) (node (lf 16174686377) (lf 1080987063388209187) (lf 16174686377) (lf 16174686377)) (node (lf 114912858284177) (lf 900819992575541302) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298226494919463764140) (lf 7674647250169005228040) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46730922074131) (lf 3162479) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524816023577) (lf 900825488254632000) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973385241) (lf 9150485886046581620800) (lf 5973385241) (lf 5973385241)) (node (lf 9224480056519836713138) (lf 6493920524759159963662) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1581215) (lf 112163273441356) (lf 1581215) (lf 1581215)) (node (lf 1663171) (lf 7822239225953552613400) (lf 1663171) (lf 1663171)) (node (lf 17248821469) (lf 1004392886386851854) (lf 17248821469) (lf 17248821469)) (node (lf 9445854496202495295672) (lf 1062940778772791334) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1597587) (lf 3227925) (lf 8560226103384309628990) (lf 1597587)) (node (lf 1400971) (lf 136352529481848) (lf 1400971) (lf 1400971)) (node (lf 59928551661581) (lf 9298167906335885885470) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789159081) (lf 129756532932668) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2885787659) (lf 3293509) (lf 2885787659) (lf 2885787659)) (node (lf 1378164161560985618) (lf 927825095786348568) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 8855446076609906933904) (lf 918844286689706056) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16040943823) (lf 8781695088973470040072) (lf 16040943823) (lf 16040943823))) (node (node (lf 1745045) (lf 3408249) (lf 1745045) (lf 1745045)) (node (lf 136902151184537) (lf 1008918476381487180) (lf 136902151184537) (lf 136902151184537)) (node (lf 9150593986187708924056) (lf 9298239982621621616704) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 139104664576213) (lf 1153018271159943182) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1368227) (lf 136352529252472) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 9298059816646293913624) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 1004403882979688484) (lf 1990885) (lf 1990885)) (node (lf 14020088513050138345532) (lf 8560118009296671146032) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 9003056057440805912656) (lf 11074183301)) (node (lf 11879637135) (lf 900825489529700416) (lf 11879637135) (lf 11879637135)) (node (lf 61028331806735) (lf 954863187835650102) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 140753864646772) (lf 16846282987) (lf 16846282987))) (node (node (lf 9961593097067773902854) (lf 3490133) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16443023509) (lf 1116979578671136798) (lf 16443023509) (lf 16443023509)) (node (lf 134704470204565) (lf 1135030262943416416) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 1071946878649925644) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282224791) (lf 3473791) (lf 12282224791) (lf 12282224791)) (node (lf 4362592311) (lf 1117024658647875696) (lf 4362592311) (lf 4362592311)) (node (lf 1827019) (lf 9150666047623862812768) (lf 1827019) (lf 1827019)) (node (lf 8121147447) (lf 6493992585651732906004) (lf 8121147447) (lf 8121147447))) (node (node (lf 1368103) (lf 1080953530968047640) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 8855446045267516456984) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 1062965521945559082) (lf 7047258149) (lf 7047258149)) (node (lf 1720442135784570942) (lf 9002947953457562779696) (lf 1720442135784570942) (lf 1720442135784570942)))) (node (node (node (lf 13355835527) (lf 3178801) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176731369638) (lf 1080973874818842696) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523156041) (lf 1135017068535447624) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639725) (lf 9002650693891923230728) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 97316511015049) (lf 3539297) (lf 97316511015049) (lf 97316511015049)) (node (lf 93696104703966975552176150) (lf 112161729937484) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023641) (lf 8855355989767643299894) (lf 2023641) (lf 2023641)) (node (lf 141303419314385) (lf 107756703416332) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14563877001) (lf 11544060048) (lf 14563877001) (lf 14563877001)) (node (lf 1441187619047702584) (lf 864783497632940056) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843421) (lf 122606552645644) (lf 1843421) (lf 1843421)) (node (lf 13872496542763149099064) (lf 9002803831672416895012) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 101716168335525) (lf 1116999920575774750) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147973) (lf 954857689606422558) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 1044957720908464176) (lf 15369543845) (lf 15369543845)) (node (lf 3162371) (lf 8707746009480191049784) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548871) (lf 3178765) (lf 1062963868517138492) (lf 548871)) (node (lf 8560118009301034107016) (lf 105564659515427) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15772262603) (lf 9150485867354883948574) (lf 15772262603) (lf 15772262603)) (node (lf 13282196226605860044872) (lf 1071972722139840568) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 110511187435657) (lf 3309885) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751766697) (lf 1135030262339436640) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085556937) (lf 1008906383632629814) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856929871) (lf 1062924286098374664) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1243039678253408260) (lf 3375473) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12416639129) (lf 1008911879311720512) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 9298077853035035983936) (lf 8120901705) (lf 8120901705)) (node (lf 68727329415253) (lf 7231862345302922264590) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1253521) (lf 116557896908835) (lf 1253521) (lf 1253521)) (node (lf 42336097181701) (lf 9297978751853001097240) (lf 42336097181701) (lf 42336097181701)) (node (lf 843877) (lf 1004400582968360974) (lf 843877) (lf 843877)) (node (lf 8389615723) (lf 6789194546121779052586) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1409359877) (lf 3375385) (lf 1153055657777070142) (lf 1409359877)) (node (lf 130303739125925) (lf 864791188510081078) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323595) (lf 109962706878536) (lf 130306155323595) (lf 130306155323595)) (node (lf 8855486620552901755048) (lf 134155384815676) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 111062084075659) (lf 3457353) (lf 111062084075659) (lf 111062084075659)) (node (lf 1466515) (lf 1116976280136253464) (lf 1466515) (lf 1466515)) (node (lf 942163) (lf 927853684967718988) (lf 942163) (lf 942163)) (node (lf 62129856946281) (lf 738668406630367244) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677910023) (lf 3539321) (lf 1677910023) (lf 1677910023)) (node (lf 16845889707) (lf 954876380364570702) (lf 16845889707) (lf 16845889707)) (node (lf 761883) (lf 9150503904843137646664) (lf 761883) (lf 761883)) (node (lf 139104933028053) (lf 1062927584633257998) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 160531180961796) (lf 878288798956634136) (lf 160531180961796) (lf 160531180961796)) (node (lf 8412670170696942895236) (lf 8855355973274968883224) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 950352991003951142) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131228) (lf 1044931877553012784) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1105927) (lf 3162407) (lf 1153052360450097232) (lf 1105927)) (node (lf 16040468623) (lf 954868685058244672) (lf 16040468623) (lf 16040468623)) (node (lf 12322920481182758551622) (lf 1135007172930797622) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1941613) (lf 792708304429219848) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431687) (lf 3424599) (lf 113809185431687) (lf 113809185431687)) (node (lf 134152365310100) (lf 105564391735360) (lf 134152365310100) (lf 134152365310100)) (node (lf 9002984002601856041108) (lf 7600923349557583544374) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363561) (lf 828759092217905164) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13745439023113) (lf 10939924547) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581247) (lf 774706007527112728) (lf 1581247) (lf 1581247)) (node (lf 2056395) (lf 122604673400840) (lf 2056395) (lf 2056395)) (node (lf 16712130803) (lf 936830091722719252) (lf 16712130803) (lf 16712130803))) (node (node (lf 10847144912192639614982) (lf 1135014318682636312) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874311) (lf 9298239960631389061144) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 140751649718314) (lf 7852564549) (lf 7852564549)) (node (lf 141304224686305) (lf 1153049059767681072) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1122313) (lf 3326257) (lf 1122313) (lf 1122313)) (node (lf 1071961176328683662) (lf 1008918479804039244) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843434569) (lf 954876381975183438) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823917) (lf 6493992579054663139336) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114910844559503) (lf 3309923) (lf 114910844559503) (lf 114910844559503)) (node (lf 101717107957911) (lf 131952939237488) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728663) (lf 9298086854736732602422) (lf 1728663) (lf 1728663)) (node (lf 9445818464107210014896) (lf 17180360716) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1810581) (lf 100066498052150) (lf 1810581) (lf 1810581)) (node (lf 141300197744817) (lf 1116985076766146584) (lf 141300197744817) (lf 141300197744817)) (node (lf 16980353229) (lf 122607358050316) (lf 16980353229) (lf 16980353229)) (node (lf 141303956283625) (lf 140748494700580) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 128105521160359) (lf 13087637672) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035269) (lf 7379517371482252951582) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927751) (lf 1099000916437008432) (lf 7449927751) (lf 7449927751)) (node (lf 3227907) (lf 8707800052675719594040) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 1071984262045827132) (lf 1106053)) (node (lf 1342130965958639626) (lf 112161730093132) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8634004080183119200394) (lf 9150503881753393463326) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835915977) (lf 140752455139384) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379382255801213173892) (lf 3440961) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132503030833297) (lf 1135043458626453624) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085556881) (lf 900825490133680192) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449960527) (lf 8560172030501967134728) (lf 7449960527) (lf 7449960527))) (node (node (lf 14295408787) (lf 3424627) (lf 14295408787) (lf 14295408787)) (node (lf 136901614297257) (lf 918844284810657864) (lf 136901614297257) (lf 136901614297257)) (node (lf 14564368585) (lf 8265096213702441074752) (lf 14564368585) (lf 14564368585)) (node (lf 68727329300565) (lf 7231871352502177021966) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1843345) (lf 123154966773827) (lf 1843345) (lf 1843345)) (node (lf 97926681115941660810297348) (lf 8855301930079440338968) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 936826793389326350) (lf 876647) (lf 876647)) (node (lf 16980599019) (lf 1153022671085568042) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2483134469) (lf 3522841) (lf 8781695121958818873412) (lf 2483134469)) (node (lf 129754184655018) (lf 927841584031383587) (lf 129754184655018) (lf 129754184655018)) (node (lf 8707854109071898132676) (lf 123156846411872) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1925227) (lf 1004417078864248894) (lf 1925227) (lf 1925227))) (node (node (lf 147339658502154) (lf 3457357) (lf 147339658502154) (lf 147339658502154)) (node (lf 12416606357) (lf 819742003264143390) (lf 12416606357) (lf 12416606357)) (node (lf 1990867) (lf 1117004869317623884) (lf 1990867) (lf 1990867)) (node (lf 62129856913457) (lf 1071934784021839884) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691241495) (lf 3391869) (lf 3691241495) (lf 3691241495)) (node (lf 16778772650) (lf 1135020365459718222) (lf 16778772650) (lf 16778772650)) (node (lf 1007691) (lf 8265096220299510841420) (lf 1007691) (lf 1007691)) (node (lf 16712114389) (lf 1153029266276384782) (lf 16712114389) (lf 16712114389))) (node (node (lf 11611218085) (lf 900827138058944536) (lf 11611218085) (lf 11611218085)) (node (lf 4899528711) (lf 8265069170114444247064) (lf 4899528711) (lf 4899528711)) (node (lf 1925283) (lf 122606687060006) (lf 1925283) (lf 1925283)) (node (lf 1139548161054703836) (lf 7674728336952530599984) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 1153052362060709992) (lf 2617368583)) (node (lf 12819193999) (lf 1080971125838446656) (lf 12819193999) (lf 12819193999)) (node (lf 12322920480632667160590) (lf 1008911880922333248) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 68727060930637) (lf 1071931485486940168) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113810124955787) (lf 3440987) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772796967) (lf 116559508013140) (lf 31339772796967) (lf 31339772796967)) (node (lf 729111) (lf 9150449851752004452406) (lf 729111) (lf 729111)) (node (lf 141303419363505) (lf 1062946276330831884) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10330573011789929414664) (lf 83572547936280) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819292319) (lf 7526983234382605828120) (lf 12819292319) (lf 12819292319)) (node (lf 6510321741) (lf 1004403881100640264) (lf 6510321741) (lf 6510321741)) (node (lf 16577781943) (lf 1153051256911921172) (lf 16577781943) (lf 16577781943))) (node (node (lf 15503532199) (lf 878301993499017246) (lf 15503532199) (lf 15503532199)) (node (lf 57730333745221) (lf 864783498035593246) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443580645) (lf 1004403883784994864) (lf 16443580645) (lf 16443580645)) (node (lf 141303956250817) (lf 1153055656837546032) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 9740205143286557491204) (lf 3277107) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 20402012209) (lf 954876383787122766) (lf 20402012209) (lf 20402012209)) (node (lf 62128917192781) (lf 1008922876038611028) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590605) (lf 7674593206973476683784) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14027202705) (lf 3228009) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 900819990696493110) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023623) (lf 9298113876334496874550) (lf 2023623) (lf 2023623)) (node (lf 9445818463007429755056) (lf 1044949469739221004) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1288046537603203086) (lf 105564056191040) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 17248559281) (lf 900814493675225112) (lf 17248559281) (lf 17248559281)) (node (lf 1827023) (lf 14965768204) (lf 1827023) (lf 1827023)) (node (lf 141303956185273) (lf 8707800041680603316260) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 128104984289445) (lf 107214598897718) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595131529) (lf 8855256897381701435422) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 122607492366386) (lf 16577798375) (lf 16577798375)) (node (lf 3293443) (lf 8781695115361749106744) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3293455) (lf 140753326932028) (lf 1138823)) (node (lf 11611234443) (lf 123156845821987) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 8265096195010743402526) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 122608700391484) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7379454317793767399556) (lf 3178821) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1466419) (lf 819738704729260056) (lf 1466419) (lf 1466419)) (node (lf 132505178546321) (lf 1008911881190768704) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194347) (lf 8781587002582412951560) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268876933) (lf 3277173) (lf 10268876933) (lf 10268876933)) (node (lf 12416524441) (lf 1117002668415320136) (lf 12416524441) (lf 12416524441)) (node (lf 16711950553) (lf 8855446067257749012544) (lf 16711950553) (lf 16711950553)) (node (lf 13724936103172250566740) (lf 7231916388498450808846) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 319523) (lf 131954482741360) (lf 319523) (lf 319523)) (node (lf 112713432342661) (lf 7822320290746845429784) (lf 112713432342661) (lf 112713432342661)) (node (lf 876611) (lf 950352990869733412) (lf 876611) (lf 876611)) (node (lf 2072701) (lf 1153035865225297962) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 1153052359644790852) (lf 4630814725)) (node (lf 12819243179) (lf 1116992771199516707) (lf 12819243179) (lf 12819243179)) (node (lf 1062970472097464516) (lf 864791195288076342) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040960235) (lf 140753059438696) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789794827) (lf 3375445) (lf 43432789794827) (lf 43432789794827)) (node (lf 16443138197) (lf 927828394321231902) (lf 16443138197) (lf 16443138197)) (node (lf 102762974726248130400632900) (lf 1117009267364134996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722499121) (lf 792723697592205324) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282175639) (lf 3359103) (lf 12282175639) (lf 12282175639)) (node (lf 21207416893) (lf 1135023663994601556) (lf 21207416893) (lf 21207416893)) (node (lf 1827037) (lf 8855446078252865290324) (lf 1827037) (lf 1827037)) (node (lf 16443547861) (lf 8781695092272004923406) (lf 16443547861) (lf 16443547861))) (node (node (lf 15369314469) (lf 1008889885857439768) (lf 15369314469) (lf 15369314469)) (node (lf 15503794375) (lf 8265096191712208519192) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 116009885728810) (lf 1876069) (lf 1876069)) (node (lf 210014909153390) (lf 1153029268558086192) (lf 210014909153390) (lf 210014909153390)))) (node (node (node (lf 10134560903) (lf 3244331) (lf 10134560903) (lf 10134560903)) (node (lf 16040583335) (lf 918844288233209928) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092566125297806) (lf 918844286421270600) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788191944845590604) (lf 6493893499862860808200) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13892706439) (lf 3440993) (lf 13892706439) (lf 13892706439)) (node (lf 31339772698647) (lf 138549740568700) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557378146326) (lf 8855337975369133785142) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 132507057856689) (lf 936849882931986444) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84122774184073) (lf 11275624592) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356260921) (lf 9150296712871999160344) (lf 35738356260921) (lf 35738356260921)) (node (lf 8389369933) (lf 950373879711924232) (lf 8389369933) (lf 8389369933)) (node (lf 66528306077753) (lf 7231916400593078714404) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15503646887) (lf 927848736225869854) (lf 15503646887) (lf 15503646887)) (node (lf 99135754527527676485877828) (lf 1134999475678314526) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 950367285326413872) (lf 15906676933) (lf 15906676933)) (node (lf 1157563659344150720) (lf 1062950674377441336) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1188989885655097348) (lf 3506487) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 11879686289) (lf 1135020368882270286) (lf 11879686289) (lf 11879686289)) (node (lf 132505178595533) (lf 1117015864165466208) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298240007368016167116) (lf 7674638242969750470664) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 1008906381753581622) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 9150666024534118629430) (lf 1777753) (lf 1777753)) (node (lf 7852679219) (lf 1071986461069115404) (lf 7852679219) (lf 7852679219))) (node (node (lf 12819095695) (lf 109962102702152) (lf 12819095695) (lf 12819095695)) (node (lf 581699) (lf 1135001674298916888) (lf 581699) (lf 581699)) (node (lf 1585320401323098192) (lf 134154579509260) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445854497302812360888) (lf 8781713118765142343716) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101716705222793) (lf 116561320149076) (lf 101716705222793) (lf 101716705222793)) (node (lf 7969930299079227113608) (lf 7600923336363444011038) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 116010825252920) (lf 16040911015) (lf 16040911015)) (node (lf 3449251) (lf 1153055657374416952) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90119) (lf 3227913) (lf 1071964470836232252) (lf 90119)) (node (lf 8560118009301034123428) (lf 100067101294627) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 9298023791147809767454) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044900) (lf 1004417078461595704) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 110510650499205) (lf 3195197) (lf 110510650499205) (lf 110510650499205)) (node (lf 12953460881) (lf 1080987063388209219) (lf 12953460881) (lf 12953460881)) (node (lf 132506252353743) (lf 918834391085056054) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298240007367613317292) (lf 7674674271766769500168) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46730922074117) (lf 3211631) (lf 46730922074117) (lf 46730922074117)) (node (lf 1405189058732695606) (lf 918839886764146752) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 6510288969) (lf 9298059838636526469184) (lf 6510288969) (lf 6510288969)) (node (lf 2007157) (lf 7674512145478718750734) (lf 2007157) (lf 2007157))) (node (node (lf 1843359) (lf 113259361976355) (lf 1843359) (lf 1843359)) (node (lf 1613893) (lf 8264961083723387158552) (lf 1613893) (lf 1613893)) (node (lf 15101272273) (lf 950352989393338382) (lf 15101272273) (lf 15101272273)) (node (lf 2056315) (lf 140748628918310) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 1153035866567475262) (lf 7158066364012550996100)) (node (lf 1925291) (lf 138551552737404) (lf 1925291) (lf 1925291)) (node (lf 100344827939109294114947140) (lf 9298239963929923944478) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835670185) (lf 129757338239036) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5033271307) (lf 3342661) (lf 5033271307) (lf 5033271307)) (node (lf 1499315) (lf 954846693550620696) (lf 1499315) (lf 1499315)) (node (lf 8855446076609772716176) (lf 927851485944463432) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16040911055) (lf 8781713103371979554824) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408773) (lf 3424633) (lf 14295408773) (lf 14295408773)) (node (lf 136901614182553) (lf 1080976070419546188) (lf 136901614182553) (lf 136901614182553)) (node (lf 761939) (lf 9298276011418640646208) (lf 761939) (lf 761939)) (node (lf 16980549875) (lf 7674647253467540111374) (lf 16980549875) (lf 16980549875))) (node (node (lf 1400995) (lf 138549405024380) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 7600977376260437671960) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 122606552842276) (lf 1876163) (lf 1876163)) (node (lf 141304224768237) (lf 8781478938181588418608) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 1153049061915164752) (lf 13221666949)) (node (lf 16040468647) (lf 900827140743299136) (lf 16040468647) (lf 16040468647)) (node (lf 43435743043599) (lf 1008906383364194358) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 140753864745076) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 3539285) (lf 9731956875) (lf 9731956875)) (node (lf 101167016476820) (lf 1134993977180651550) (lf 101167016476820) (lf 101167016476820)) (node (lf 9003002018649834406084) (lf 1117024660526923888) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363565) (lf 91263491948556) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12282159239) (lf 3506559) (lf 12282159239) (lf 12282159239)) (node (lf 4362592287) (lf 1135039057157390448) (lf 4362592287) (lf 4362592287)) (node (lf 2056415) (lf 9298240000213807661152) (lf 2056415) (lf 2056415)) (node (lf 974963) (lf 7674638249566820237332) (lf 974963) (lf 974963))) (node (node (lf 1324087979878400006) (lf 1080971123154092056) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1646665) (lf 9150593950447406153752) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 1071972721200316458) (lf 7852630117) (lf 7852630117)) (node (lf 141304224751857) (lf 1153035865627951152) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 11208417415) (lf 3211569) (lf 11208417415) (lf 11208417415)) (node (lf 1071953479747289230) (lf 1135017070347386952) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750412365) (lf 954875282463555660) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307900154029) (lf 1152999579059339272) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697059465) (lf 3162467) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407757334) (lf 113261241565262) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777815) (lf 9298077847537477845046) (lf 1777815) (lf 1777815)) (node (lf 141303419314353) (lf 114354578489356) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7969822186296669536392) (lf 11543904323) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1441187619047669808) (lf 900812294651969560) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 14832804045) (lf 116009885581324) (lf 14832804045) (lf 14832804045)) (node (lf 141303956300009) (lf 1153018272636338212) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 92919941079177) (lf 1134996726899245086) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 1008900885134966814) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 1062965522348212272) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 8781532985775163473976) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 3195149) (lf 1071971067906097212) (lf 155659)) (node (lf 1400875) (lf 105564660326464) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 9298059819944828796958) (lf 13758980235) (lf 13758980235)) (node (lf 13282196226605860028488) (lf 1071979319209607224) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 110512261177481) (lf 3326269) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390276241) (lf 1135030264486920288) (lf 97318390276241) (lf 97318390276241)) (node (lf 132505178579145) (lf 1080963977670688822) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211047) (lf 140746615652360) (lf 7584211047) (lf 7584211047))) (node (node (lf 10268876947) (lf 3457393) (lf 10268876947) (lf 10268876947)) (node (lf 16711622839) (lf 1080969473349779520) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 7822347334334842257472) (lf 5973286937) (lf 5973286937)) (node (lf 68727597867109) (lf 7674584203072756809742) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1581209) (lf 116559172468820) (lf 1581209) (lf 1581209)) (node (lf 55531042086981) (lf 7527136356769936703512) (lf 55531042086981) (lf 55531042086981)) (node (lf 876645) (lf 1004403881503293454) (lf 876645) (lf 876645)) (node (lf 1007731) (lf 7674638261661448142890) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 8560226106682844512324) (lf 2483101701)) (node (lf 130304007577765) (lf 878307492667850806) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871749) (lf 112161730134092) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150634525732254580904) (lf 17180549180) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 147335430619140) (lf 3490121) (lf 147335430619140) (lf 147335430619140)) (node (lf 1990835) (lf 1134990678645768216) (lf 1990835) (lf 1990835)) (node (lf 679955) (lf 954875282731991116) (lf 679955) (lf 679955)) (node (lf 62129856946257) (lf 747675606019325964) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3691192343) (lf 3187075) (lf 3691192343) (lf 3691192343)) (node (lf 16845791403) (lf 1008919575893114958) (lf 16845791403) (lf 16845791403)) (node (lf 680011) (lf 8855365006862502707272) (lf 680011) (lf 680011)) (node (lf 16980582645) (lf 140747018305550) (lf 16980582645) (lf 16980582645))) (node (node (lf 160535408844834) (lf 107213927677976) (lf 160535408844834) (lf 160535408844834)) (node (lf 8412670172895966150788) (lf 9150503878454858579992) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 1004396186532397094) (lf 1892547) (lf 1892547)) (node (lf 1153060609606975724) (lf 1062946276330930224) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1006706695) (lf 3211559) (lf 1153055658985029712) (lf 1006706695)) (node (lf 12819194023) (lf 954870336271843392) (lf 12819194023) (lf 12819194023)) (node (lf 12322785372643846045710) (lf 900825489865244736) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 62129722712141) (lf 882780298318807048) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 113810124972175) (lf 3490135) (lf 113810124972175) (lf 113810124972175)) (node (lf 134152767963284) (lf 109962438246472) (lf 134152767963284) (lf 134152767963284)) (node (lf 9003002017000365523092) (lf 7822284278442500816950) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074449) (lf 882802288551657484) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 31337759301653) (lf 107212987195422) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953575583) (lf 6715326495137909162008) (lf 12953575583) (lf 12953575583)) (node (lf 1126021967398977738) (lf 1004392885984198664) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 16712130791) (lf 1062930883168141332) (lf 16712130791) (lf 16712130791))) (node (node (lf 10847144912192639614982) (lf 107213659291678) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259986953) (lf 9298275989428408090648) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 950357389721616432) (lf 7852564517) (lf 7852564517)) (node (lf 141304224686273) (lf 8781713125362212110384) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 40133852209159) (lf 3162419) (lf 40133852209159) (lf 40133852209159)) (node (lf 1450033) (lf 1080976073842098252) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 1008919577503727694) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091597) (lf 7231862342004387381256) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11879456905) (lf 3342691) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669491) (lf 136350985748600) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827015) (lf 8265096208204882935862) (lf 1827015) (lf 1827015)) (node (lf 8892402629997261095088) (lf 936856480001851404) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1802388) (lf 100065222352950) (lf 1802388) (lf 1802388)) (node (lf 17248559295) (lf 1134999475275661336) (lf 17248559295) (lf 17248559295)) (node (lf 1810637) (lf 116010825220108) (lf 1810637) (lf 1810637)) (node (lf 141303956283577) (lf 7674728330355460833316) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 128104447402121) (lf 100066832859171) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455598217) (lf 7527091324072197799966) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 140751649767472) (lf 7449927719) (lf 7449927719)) (node (lf 3252619) (lf 8781587028970692018232) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 140753058463804) (lf 1138821)) (node (lf 1342130965958639626) (lf 112163273670732) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1679437) (lf 9298077834343338311710) (lf 1679437) (lf 1679437)) (node (lf 136904835915945) (lf 116011227922492) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7379454313395251101828) (lf 3506497) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 132504104607913) (lf 711652313672171544) (lf 132504104607913) (lf 132504104607913)) (node (lf 132505178579089) (lf 918839888643194944) (lf 132505178579089) (lf 132505178579089)) (node (lf 7449927759) (lf 1153029265873731592) (lf 7449927759) (lf 7449927759))) (node (node (lf 10268876933) (lf 3178869) (lf 10268876933) (lf 10268876933)) (node (lf 136901614297241) (lf 954873081829687368) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711885013) (lf 8855392024062220468288) (lf 16711885013) (lf 16711885013)) (node (lf 13724936103172250681444) (lf 7674593210272011567118) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1843393) (lf 123158389719136) (lf 1843393) (lf 1843393)) (node (lf 97926681115943859833552900) (lf 9150449835259330035736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 1099000914155307022) (lf 942183) (lf 942183)) (node (lf 2072827) (lf 1062942977796046890) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 9003056050843736145988) (lf 4630618117)) (node (lf 129753983303844) (lf 927848737836482614) (lf 129753983303844) (lf 129753983303844)) (node (lf 990906280989769924) (lf 131952939434096) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7449976939) (lf 1098994320709419076) (lf 7449976939) (lf 7449976939))) (node (node (lf 1207006482449645572) (lf 3359055) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16443187379) (lf 864777999537930270) (lf 16443187379) (lf 16443187379)) (node (lf 1728659) (lf 1135019267827138636) (lf 1728659) (lf 1728659)) (node (lf 62129856716849) (lf 792714901499052044) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893331) (lf 3416479) (lf 10268893331) (lf 10268893331)) (node (lf 16778674346) (lf 1008922874427998292) (lf 16778674346) (lf 16778674346)) (node (lf 614427) (lf 9298167931624653324364) (lf 614427) (lf 614427)) (node (lf 139104664461525) (lf 8560226076996030562318) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 95119098552453) (lf 927848735823216664) (lf 95119098552453) (lf 95119098552453)) (node (lf 6912860231) (lf 8855364980474223640600) (lf 6912860231) (lf 6912860231)) (node (lf 1990851) (lf 1062965521677123622) (lf 1990851) (lf 1990851)) (node (lf 1153060609204256988) (lf 8560172052492199690288) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 4764852231) (lf 3326247) (lf 1153055660595642472) (lf 4764852231)) (node (lf 16040583339) (lf 1116999922857476160) (lf 16040583339) (lf 16040583339)) (node (lf 131405666967695) (lf 1080969474960392256) (lf 131405666967695) (lf 131405666967695)) (node (lf 68726792429645) (lf 140746615259144) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13892706443) (lf 3318163) (lf 13892706443) (lf 13892706443)) (node (lf 34638441930791) (lf 123156577779808) (lf 34638441930791) (lf 34638441930791)) (node (lf 974919) (lf 9298023804341949300790) (lf 974919) (lf 974919)) (node (lf 132507191877809) (lf 1071953475719790604) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10330573028832560988180) (lf 107212585435160) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564831) (lf 7822131139562495524888) (lf 1564831) (lf 1564831)) (node (lf 8389402717) (lf 116007604027400) (lf 8389402717) (lf 8389402717)) (node (lf 1117028513516142774) (lf 1153055654958497812) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 100616656707719) (lf 878307491057238046) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 900812295054622750) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 116010288382000) (lf 15638241477) (lf 15638241477)) (node (lf 141303419248833) (lf 1062947375842558002) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1188989884648439812) (lf 3309875) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 167133284139057) (lf 1008919579315667022) (lf 167133284139057) (lf 167133284139057)) (node (lf 62128917192777) (lf 1080980470076670036) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590573) (lf 7231889363602151653384) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 936845489248256136) (lf 3309929) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 9076626847213796245654) (lf 918834389206007862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1630359) (lf 8855446061760190873654) (lf 1630359) (lf 1630359)) (node (lf 1990771) (lf 1071971067906097164) (lf 1990771) (lf 1990771))) (node (node (lf 1288063580369010710) (lf 105562780491840) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1153027620231119024) (lf 954857689203769368) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1826975) (lf 122608700391436) (lf 1826975) (lf 1826975)) (node (lf 141303956054201) (lf 8781587017975575740452) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 101716168319113) (lf 107215269986368) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 9150404802561591132190) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 1062965522482430002) (lf 15638257863) (lf 15638257863)) (node (lf 3318163) (lf 1153049060304551992) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3326223) (lf 140753461166140) (lf 1204359)) (node (lf 15772000427) (lf 123156846370912) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 8855392005370522796062) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899561) (lf 122609505796156) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1138699) (lf 3195205) (lf 1138699) (lf 1138699)) (node (lf 1378131176212152338) (lf 864774701003046936) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 8855446076609906966728) (lf 1080969475228827712) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192058063) (lf 9002947931467330224136) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295441557) (lf 3342709) (lf 14295441557) (lf 14295441557)) (node (lf 16711622825) (lf 1135017066924834888) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 9150593972437638709312) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028083) (lf 7674638246268285353998) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 352291) (lf 136349106503715) (lf 352291) (lf 352291)) (node (lf 125908377215173) (lf 8265042148516679974936) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 1004396186398179364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727329366077) (lf 1153049059365027882) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 1153055658179723332) (lf 10000343173)) (node (lf 11879669903) (lf 1116992771199623222) (lf 11879669903) (lf 11879669903)) (node (lf 1062970472298815684) (lf 900819992307105846) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16846266603) (lf 140753327775852) (lf 16846266603) (lf 16846266603))) (node (node (lf 43432789794823) (lf 3391829) (lf 43432789794823) (lf 43432789794823)) (node (lf 12416491669) (lf 954849992085504030) (lf 12416491669) (lf 12416491669)) (node (lf 102762089264516544363790356) (lf 1135023665873649748) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129454063665) (lf 882795691481792524) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671546515) (lf 3383707) (lf 10671546515) (lf 10671546515)) (node (lf 173731159212093) (lf 1080987065535823968) (lf 173731159212093) (lf 173731159212093)) (node (lf 1810643) (lf 9150593983432754987092) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618513108) (lf 1153049057485979662) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11611185285) (lf 1008895936929988632) (lf 11611185285) (lf 11611185285)) (node (lf 13490512007) (lf 8855392002071987912728) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 950367284923760682) (lf 7315726437) (lf 7315726437)) (node (lf 210014909153342) (lf 8560226095687728234544) (lf 210014909153342) (lf 210014909153342)))) (node (node (node (lf 11208302727) (lf 3260715) (lf 11208302727) (lf 11208302727)) (node (lf 16040386703) (lf 927851487487967304) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125265038) (lf 954873083440300104) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788193594314358860) (lf 7231763262812585050120) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13892837519) (lf 3473761) (lf 13892837519) (lf 13892837519)) (node (lf 65424767508519) (lf 100067102031926) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777875) (lf 9150485880549023481910) (lf 1777875) (lf 1777875)) (node (lf 141303419347153) (lf 1062950674377408524) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268893321) (lf 11275468867) (lf 10268893321) (lf 10268893321)) (node (lf 35738356260913) (lf 9297870665461944008728) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305045) (lf 1004417075240370184) (lf 15101305045) (lf 15101305045)) (node (lf 13872496543863466164312) (lf 7674638258362913259556) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15503515783) (lf 954870333990141982) (lf 15503515783) (lf 15503515783)) (node (lf 99135164195684672269221896) (lf 819749700785061918) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 1004410480854859824) (lf 15906676901) (lf 15906676901)) (node (lf 1157563658807279808) (lf 140749836877880) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 92918464454791) (lf 3522871) (lf 92918464454791) (lf 92918464454791)) (node (lf 16174686381) (lf 1008922877850550356) (lf 16174686381) (lf 16174686381)) (node (lf 114912858316945) (lf 1135030262674980960) (lf 114912858316945) (lf 114912858316945)) (node (lf 9298240007368016167084) (lf 8560081958509419560968) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013707411) (lf 3260781) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 1080963975791640630) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288981) (lf 9298239977124063477814) (lf 6510288981) (lf 6510288981)) (node (lf 111830139851395719213236274) (lf 140753326931980) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 999903581552427150) (lf 109960827043907) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 614467) (lf 7084369463003828371480) (lf 614467) (lf 614467)) (node (lf 193520556802136) (lf 134155384815628) (lf 193520556802136) (lf 193520556802136)) (node (lf 9445854497302812229816) (lf 1153051257985663012) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 128105521225897) (lf 123156577386531) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560226109437932765320) (lf 7822284265248361283614) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 122607895019576) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 1062953972912341052) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p31749 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdb6868880c85bb085c85c8e8705ae3a44745819d0bd60b743ce879f1d363a842ef86e10cfe18d43218e790492398405490a705bf213c3f5885b04290b7610b90b91d0e17ac3ae85c1087e39a4343860b078e208c38e89170fce085c85c8e870eba170421f8e690bd61a1c30583c710461c7448e87f31146181c16f82dd05ae1c1c1b6855108423a4a2a8c381009217941d54421887e39a41e38823042e42e4743875d0b821c1c6ad8d5d06f60e1c01d83d507920e5c26e88c9119a20043fe88d91286154444086fb1d3610842bd8cbf1d421f2465d46fb91ce1aac2f585c1033a177c34086350b3e1bec3df4881842e32f22a8c4cf099a15442b4855f0a2e15f46a4436d887e39a420b836d1d260dec01d839686db085c85c8e8705ae3a4421f8d5d070201242f283ad0ace132c28b85130d563a841b687e0904712e425d8e930f570e0402485e507591a1e10b90b9087e39a447888f30fce1fac4268823110e3a2c728833f00663a1c2f5819d05fe042400481ca880b39d40ce843f1cd2085c85c8e870d0e07d474c85c10eba17ac20284b909763a4c1c080490bca0eb41e3860b0f5623c2202ce750d0e07d474c85eb042e42e4743875d0b821c1c21f8e691aba433c74983810092179420286070c161aac1e383ad0756159c26585170a2632dc18388810fd6246438e879d1d420dd43f14cb78d5639d474c85eb1d0e1d742e0819d06b63a843f1879d196e1c72202c19d11e223cc3f387eb109a208c202800121ad433e34381f51d3217ac10b90b91d0e1d742e0819d087e39a401d90cf0d56181c47888f30fce1fac4268823080a435e004810aa19f10fc734803b0d0e07d474c85eb042e42e4743875d033a1eac86750d38a2e1332867c37b0b8222744788917072e181c38e84170caa1e7486b4687887e39a410b90b91d0e42d4749837b0b9a00ec25d86871d321d742f590cf0e3a1e74869884d0fce227447883970c0e105c355865521af1a0c74d50d38bd620a60ce81c88fef1fdc41450cf8bd6067465bc9170f571f9c42681c88d0f10fc7348217216a3a4c25d85cd219e3a1438385d91ca232dc75090d50f56434c73c879d014a1a1c20b90c2a1ab39447498d5d1d3610e42128caf0ad6133a869c217216a3a4c21f8e69097617648678e851ca232dc75085cd033a1eac73c80a52186105c34085ab0c6a18ac3ac871d042a245c868c92f10b11eae321867f0f5605ba65bce8b1ca23a4c38386dd0dce3a6c21c879f084a32dc657856b0f6d433e0ce843f1cd2085c85c8e8701f61bf416a82a310de1f9c44e8917219e42d4749837b0b9a00ec25d8719072a1d643ae83c71d323a843738630a19f085c85c8e8705aa067437e843f1cd203ec15188710fd6213c0fa8e990bd6072221fc21721723a1c0d18045087e3a6c2ef81c303c607d415c82c51cea3a647428e9f033a17ac16a86fd03920a84865c84f218b24c443850ad84863a4265ac1a10012013415182d103c110fe7288045042e42e474382b9058a3a2c7428e9f0f3e068437e85c7087e42d40f181f51cea3a6416a875d0e2e245c3f3884d10de101400482a2887f3a7c742864d042e42e474381a31d2610e4212843f0386078c0fa8e751d320b543ae8c87196a1d4417b84e70f0110fe10b81bd185d10e621f85410871085e8568e930bca08bc74d8e8b1ca208a473c81bf014a18e48628e69042e3a1415d8e9f0b8e3a7c3cf8e690066029431c8d5d2196197405b90cd9202205646b8814a1970e0420b83ab075e432628a90c78ad6132a10bc033070202940cf80fb042e21643f3880d104202dc085841709720eba862c639033e0afc15c82c51d0e3a1474f85c70f3e1bf410b885910ba1f9c3f78885122e21cc19d871706020a82856ce51045239e4052822f1d3618e40cf8425006e085c42c87e72159430e01b837b05720aec7348e9f097602dc1cb90c1902242fe49088a0a17307c485a8e93217200a40228e6905660b047428e9f034203ec37e84bb217b042c85b8820a177029405b50b983e242d474981a303860afc15982c10b7a177c7348e851d3e3a2c74d80fb0976068437e879f0e36245c85bc7e710de0a9285ac1a3009217940e150b391fa42c64908844a15f172c01c81b2a15b203405b48eb8fde23ac2cf50ab8cb6216449788faa153179c30346838d06168c34350a7833e01540e54ea3927e20da74ac301060a2d8a729ce951d46109472950a580a217ac0e550a3837e048416748ad8156153a319c911115918c631985a10c6142862b984b10a2613ea84fc57308f6102c22d50838aea420a1f8c3f107ca13ea84ec6470d51426e19b90998f361e642dd44058bd607321ffc40509c60ffa84bc381098a17841d746478c8e19142a750958a42059a849c8db0c1f24dc45f460d8c1e16343065091926e236a847c41308c1423626d87bea11715d41dd840b08f2116a844c797210f086c19a50858ae61204841c3bb08bd42061dd85730902116a83fc573091a15842c5507d8f2e1ed283dc40b086941e641b893f105941de3df9075907a238c4a350738bce18ec34c50718cca19dc2dd506f89ea13940488400a0db14441818760a0d70d0c833506989fe154c2bf5067826a05da832ce9d1d361ac473e50638a1615ea830c19f0425417e0cd81b0a0bb417401a802f1c9d417675f802b1cdd) (ReplayFast.packedGroup 6 0x43743558341075e06f40dd891b0cbe3a1c10b8e7d034623fc1398e7510ce21a40f481d303a2094c0ea87eb0fde3a64377888711ea42f41698e8505763a2c74f833b0b821eba85eca0b004e16ec15690bca1bb197c74383af042e190c3248e9d0dde07a473a819d05ae17bc0e450d590ca4352869c3af037a246c321867f0f3a434a86ac21704e239f2869c33b1d1542f63cc8332a16f067416a82a0923706d41d7465d91fe0154748865d03951fa63f480128cbf246c32f50a98bbe19fa48ec8251242222248dc91b075e079473a819d05820afc74f8e690dfa03ec152491b875e079473a81f91d3217ac43887eb109e245e0ce81c903960b8402a8e9104aa398232ec5ef0cb923fe0ce82d70392071c2f780551d3a096473047af8f3a19fc75086ab0d8e1b6474e8e990eba42a2343c24f1ce9101648c893111e50e5e1bd85cd09760e5a1d7c6871d3e101474387af075e011473486871d3e012474984bb0052101474382b31d0a068407d90bc90df24bc437488186be0ce241ac1590fff1ffc41a43af8d0e3a7c2028e87075e1ebe37e865e875f101474383af0cbf0acc74243af8cbe39a40d0829d01f642dc1d7465d84ae3a721f2c54d08750ebe3438e9f1d161ebc74d879f0b8e197c73488fb122e1c6c25c84bb1d260e042f283af082e0f9432e86391cf11ebe32f8e69080a3a1c3438e9f0346177c0e1822d056639e4742819f0dfa03ec152888110e6248442e46598c6e179c32c859f11f624bc473465f880a0afc74345938f5e150c3db44058d0e3a7c0d18d5d1abe394432f85df080a163c2c885930b82173474c8e93216a08b473c80a5042a216442e87e70fde203443988ff1cd20ae474282a11d420b4416a86d9114239d247fce51014a204e01980ae880b197c3438e9f1aba3a844098049008a3a4c73484bb11fe3a6436c8d5d0d0e3a7c40980451cd2012474984bb080a1e7432f8045009206fc61986830ace133a47fc04500921d740df90d2914317e40f0862b00ce01a43b9876709f5204e728865f21ba08b473c819f1d16085c73e836308411fce42c87e721c5101632f85df1ca2085c73e8e8b06c61a1c74f84051142437411682b91cf239a40cf80a500660cfc442888911161f9c3f787f310b2246c4098215016e166c20b871b097212ec74988a387020eba450c65f042e39f474583630d0e3a7c0148049008a3a4c734837b09760cfc44487ef1142246c1ca871d078e1d643ae8e991d421b64318440585fa1a1c742840521ba011416544058342197c10b8e7d1d160d8c11684051cf1197e45180490702085c73e8e8b06c61a1c74f8e9b0f3e43540e085c70cbe105c1d785510972145447f82b91d0a1bf4873871a91ff3574863465f842e39f474583630d0e3a7c74d879f21aa07042e3833f1112222c3f787f3123623fc32e865f0b3643da1f2c3810d0e3a7c7458e9b0f3e171c10b8e7d034635746af865d0cbe18d435586bb20ca3a642f985bb0c5618b43a683e50e0a1534354825908b5228e10b8e7d1d160d8c3438e9f1d361e7c86a81c10b8e3944749837b006e10948778e6905723a1437e88a307260f1c48e87f311fe197c35586bb20ca3a6487cc5f30c59247674d86871d3e085c73e8e8b06c61e7c445833a91471a1c74f8e8b1d361e7c2e382171cfa228445187ef0fe623f448e865f21ef1c5c35586bb20ca1d6474c90f58be618aa879c8a321e3242448e50ef884a00dc1bd879f0b8e12ec19f8397217e222286ac6871d3e42d486e8e93008a39a425d90d4880b2204202833aa1cf246c3f78889067d437610b8e7d1d160d8c3438e9f0346070c2ec85df1d323a6c35d879f186e30ac61d87cf0de9434e61990d318711a1e74590e70bc6085c343822d21ba085c73e82c11d0e0d8c19c888721db1fac4338272a1d7203c874c93110cd1a1e10b8e7d058a0b0415d8e691d0e3a141b181a1067222143f3886f0d0e0b4c748834d1855439e73c819f042e39f4745888110b20b043f38e87110a43961b18338a1c7203405750e19d3a098473049038ff6240a86fc92f1099437674d8e7d0d561aec8328e991d42436e2f9876d0c5543660e580551cc1435e20b80b6a19f1b1c75050c38fde2142477c59f0ff623ba85cc639042542b633e863f8c7e19042a74d5b909a24bc4324d4990ca09d265bc7a91d4122067288823814a0842400c84f05bb24c442d421785ba42b416e8217033e200210bc21705ba42e47438e511d160d7411d84211cf1200611d8e7885bb0b74745468781f60a7a16ec2171cea0b7474886871cf242e4743835d05ae0674120823f1d3a39842f78055039e21343f387fd910a0ce237dc7f310e91a1e10b90b91d0e0b74748835d1cea067421fce510843029419c8211080b434444242dd9cea067421f8e69042e42e474384051d3608f473c82dd005201247288e93014a172421290c3016e3a1440680fb05aa1f9c437829e85bb0b7474f85e31cea067421f8e69042e42e474381a3038607d415d8e991d0a17ac07d82d5053e21c43f5884f0391101673a82dd1d3e3a842f1819d042e42e474386e10f5219fc31a863d0c863a7473c85ef049239840548055042a216c3f5884f039e0b5415d8e8485bb39d40ce821721723a1c0d1840505ae3a4416e8e9903ea17640e180291ca208f41258e791d3a18ec05280af042a)) (q (ReplayFast.packedGroup 6 0x214c42f826d1cc2093474e863b0bde1f92136c0a900aa437410c41cf83da3a141098e9f0dfa072473883751d22066c11f823b0482398473a8e9d05c201542f782a12196073a109c1c91ce2197410985bd0b96171474d8e990dba09b41158643196e19fa136c65d04260dd474881ed1d0a07247388e7904da39841228e75219e0b8442e89210b22066c3fd426d86ea0b7c0e48e710cba084c2e28e990b963a6c05d826d212e43b216fc65d042616341ba8e9103da3a140e48e7103360904123824d1cf239d473082e100aa02a416f81ce8cbb0dd474881ed1d0a0724738819b0b2a0b4c73a82e10cba3a74120824d1cf2398402a80a9039e213c498885b042119760e48e7103360b4c73a859503da3a141ba8e9105c218ec73c823f1cc201540e7884f126221c42cd82a085a708ec123865f1cf1084e1ba8e9103da3a140e48e710336084c42882e105a639d4743823b048e091473c8e9d1cc2179c0548e9904321dc442e90ed12423a6c422865c90a30724738819b10b23a741208247049a39e473a8e6100aa02a410c885d124221440e348598b2e07b474281c91ce2066c2f78e750476091473c8e610152086442e89210ff721cc15041b3800a06ca3f7c19b2171084e86a81ed1d0a072473883751d22066c0d98841125e213442c82131aba39e473a823f05c2357c73047e58fca073a32ec1c91ce2066c16190af1cd10dd60e48e7103360dd473a824f04ba096c73c8e9d1cc23944880437586ea1fbc73c437583da3a1412b8e9d0bde245c3fd884c83db0724738819b03da3a1c0d68841125e21348698e7506ea3a448708e7904aa197473050e186ea3a448698e750fdf06b4420892f039239c43f790fd21c1434e1ba8e91035a21044978859039239c40cd824f04ba096c8818e7886eb06b4421893110ce07b474383751cfa0d84138491f84e223fe874884286eb0dd411e8e79039239c4121824921fe39d21bac3751d22247c0f68e8711fe3a2c1ae8c2aa12f1db475048ff839239c40cd88ff1cf2434c73a87fb212d434e47f8e79039239c40cd81eb1d32171412390d31d390dd61ba8ea091ff06b4420892f109a23fa876c6dd0ba617e40f5862a91ff07b447f8e86923f07b474381c91ce2066c48f90ed1cf1247e0f68e87039239c4882891f1ce944160e48e710336091473080a90422394642c87fb925e1fec72851039d3a3984880c63b042906b60e48e71033606b248fc91f049243fe73090fd80aa066c87e81cb0b1a16540d790d9042943f60cd884d109e24bc498884110b606bc2c78214923f0724738819b1d220b5c48f892f108206b686a81aca1f7018c27d488b9212222a10ac0a9042943de3a890ef8a3e189c3c050ed84563a6c72885cb006a06cc420892f109a23fe11d823d1cea23fc74850e78ae21ec248fc84d10b2247a867c1c91ce2066c86750dd8b2a073a86cd0d11081433e72890cf0421229646b88a4a19f02940508e79047e3982832d0df1081357e02a81ce923f084c1088595000e073a0f6c1c91ce2066c15b8e9f0b9e0ad4734803903662104497885903da247c73a41ed83da3576123823b1d3a438c73c491f856a39a40e48e7103360adc74f85cf007206cc420892f109a07b448f8d5d0bde090474e4d5d839239c40cd823f21b1247e0e48e710336433a32cc6ad0cb122861df802691030dec25d839485d7066c054821110ba248442281b283db220448f8e7d11020bac0d48d5d1abe094c1278e9d1d223a2c86e86ab20ca1ad474c8ea10ba607b445050d38c76084c42e8921108a06ba48fce7921a621044978859123e02a4730825f1d3a438e31d9060a1bb434c1af90ed1085247e0e4891f1ce12206440892f1082434e0e48e7121a60adc74f50d5839239c401a8e50a1a7066c2e781ae91030ad44408e8aa19f425c73c47ef8bde18ec3f750bd814202ba440c1c91ce2066c73e8e69007206b44228921111239d484b88811cf1425e42c884d042608442ca80070395220619588811d21247e0cd821092371aac33e48f58a2a13ea447c6c50c591fee42081c91ce210fe01a83af833606b219dc035042f066c2e281b280d301a40f041d3808e425a0e4c3af036a3a2c0e98e79087e18e474d85df0c763a7431a859b0b1e0ebc0e481e91d32079474382171cfa0d8c867867f1d421e743d4833b1d3e223c3ae87170f0b1fec48f477d8efa13943c2443f887e3a2a3f5c8690fcf248447a443f875e06f410b8e7d03920794743836303d23a640e98e79033e084c42c87e710ca2214139833b0d561ad435d879d1d3a3a6c31e867e839310fc15981c88843067c1af842083933a1473a83af03a639e40cf8217087e07e474c85eb1236216c3f5884f03920b8474890a71cc221643f388651cfa098474e86b504e9246e73a83af087e07e474c85eb03a639e40cf82130422166c003800f0396432c15247ef833e213442c81cb0fcb001c10a47af9262203a21fce8b1d0e085c73e836303a639e40cf843e8d0f217486190a68cbf18ec74e41d58fca004a0e9c2171cfa197c74381d306c63a2a0e9c1d31d221a1c0ce81d31d22197c74382171cfa095c12a8e610cba21343f38865110a09cc35590d320c9074e32f8e8721aa1f9c42681d311fe39d20e9c1d304a20ebc0f48e991236085c73e80f715da094c35a8e9c83a7089486a87e7109a) (ReplayFast.packedGroup 6 0x44f63a18760861b0a9c18682ca917f130445f88c5126e238c4928941127643263af87bd0d5a1e82619c60f124930be284885b8aae216a418d105106130a625890c897a312a41c484bc90f324fc43c4b61924a1d82564c157227a20b2470d0911245232649f88c909b920c686e883090a30a741714831985220f461c8c2b06021d1461a850910a22d84194812f159230ec2ab857f11c223744718929125620c483681570e0e1c440818c33096215ac26790b5059d2b266148c3510a22d842b8914315922f44615883d068630d43f08797185e24fc41b893d20ce14e474c4c2f907a30e4284874512462364836857f0e0e15543da866f185d450e614885116c220f461c850918561d145648bd10686449c383906d1246249c49f8929106e23748919066a18f12c4863513d927e20dc49e9067225b14e4743489b8ae6126428d858a9133226c44c511f928a22e648888b8a1c31a4c2264e858ade19bc24b843a9abf1cec2b487b0985b0d2489e49ed8f7e425c2bf49eb853a0c0c17148598a1a18143b1483d907a43823b5c2a705960b24090876a907b441441e457b8a0e11dc2bd483da23e20f4614875110b2139c1a9873090b320f461487510af2216488f8d5f13d627b43c08c2d0fbe18643088c37a1323a12616d11f1abe20f461487510f0230dc61686150c3a27ac4f687971d09443625a854e9d0b0d4c199833505623a1261bc8590f8e30dc2b8911f1abe20f461487510f022b245e8885116c204ac2858c2b068e0f1c23b910d0b0609bc46c893f106e24f40bb817b0a7202ec3cb83530f821ed434485d304d644a62fc862ca21b21643e38c370ae2447c6af883d18521d443c086030b06238447189130d86193483e483d98560d1441e8c3195922f4242cd105223e357c6158859186a14743bf8751225a30a242ccc2b1abe447c3be86030af2449c61d87892252155c614910d0ea2236446e877f127e24a427084e309fa148c28b851f106e24f44558b61186630b48a18bd103320d1c09587bf0f8205ec26b86890176451c61b869308ee30c41ee845f071221628a3c0bb0d124514618844507ba0e241a98c2f092e409a8a2c48b08bd450e6af911f0ea21dfc27383550e6145063c48e86a27f13640aa513d8f1241d683a9066a27715a426551099126225c49f88e3106e23848848176a27339d409588e502ee20fe44d883ea26f0a9c3a8835305e9447e18d911ea26b0b8c43dc92910f544ce46e9131925220c2890c74f0e9a16ea88fcc2b15922f4488f834721c220f66af91211d0e24f44a3893f11c6236441e910d0a5a419a897c565222d44b66af9127187644a48705075a0ea3a1a564c183159144ae08a8026a24f15c489351299abe1e242ab8e99212e44323fdc7fb02ed449e3cb87b0a24b224c44b893f11c620dc4708177224714b42bf51219abe14e4295906721aa4432734c3451cd23a6288fc30f1851435686a8836813b02740bb511d819e116a88dc4b10ace132a88cc56f02dd445e25884caa22b0e64263510da0d215fc61984fd0a1612c42b5910ca22715bc23f840b086d101e203843ca22312c4263510f91c62382886cb6120f3046c265409da0f2055a04dc09b002a0272885c5630f61223e2f985d3111d442626a857ea20f1c8c39985baa20b064c56450fd854e0cc2874c2a70665435649f88d8a1a715fc46c8e8b927e20dc49e88709abf1cd46198e8b17a243f46af8b610a461cbc3998c3b13d604640c88c35215e30a409e82a702ce0b1c02081c29abf357c86a8c2b21fa27ac4f690e905fe30a43a882a70e660d4c86950e98e6a30cc2ad8e8b17a204ac38390e9185223fc0819103854e05bc2a190ff86a60cca47fc505095223fa87ece8b17a21cd4619872f061e30ec61490e9a15e438661a90dd832a2b2243fc89b10fd435618d8e8b17a21cd46198197186a27ac4f6872f0e6630ec8578c2906961d4415390d386660bcc0ee9098a19f147c3108782922f245c45f50af8f1241a4743909791b2424649f893c9d173a2c0c28c2a9d3f15b433787b29d173a2c0c38c349d171cd4619906911b224fc49e872f18761e247458e9918523a6e3a88145054e0c3c17a4e998e960d143df4e9191b241a2745c34106aa1efc3a58c289d0f1d2c1a487be9d0b089c2dd4e758a1615fa738c7bf1cd324f449f889306c9045e46d857e821f045c08780269cc30eec2014e51926e24d2454c8bf126e22a26afc72f1875230649488c09abb12a427f84c1196f424c8344917926e250247fc4c102ae21d645f8937105d21c6846817690b71e8c2bf90911269216623f8c2e8e630a9c17a464789621cc432385ba90a30634564484d8e3e1cac2dd484591c620f2419c761101f2384471892a8ff70d943f2c837127e224a3bcc7890f451dae2ec81c28cbf145c3bf41b1807a06c232ec5150ad613222ffc567073213221bac3050a220562169c7890f8109b603b884d125e200a034c1a50bfe01a2109c21f0b7507b649581b391c620ca0d6c1ad06ea3a440d98e7d06be3a2a0e7c5d30c5506b60d98e7d04e223fc0d641c99262203c85e41b383da3a141098e9f0dfa072473885cf0336073c73c826d1cea09141698e610152086442e8921108a21cc0d982a485bf1dac3bc84fa84db073c73c81ed1d0a084c74f86fd039239c41ba8e9103360b8415088751212))) (q (q (ReplayFast.packedGroup 6 0x12f434181d5071e394c478860a9d9b28445068417092211fc64a8c990766464c05f80bd03aa203443280b104e23932037cb730a1620c45088a0d1936154c83188d911b6183c7668c97235246ac64a806f00e20e2425f8151020a0c7c79491451db546ae45b8831093a121428f86270802327c64c83b1081243828d4c831063e469c10686270bae0e9a8d3c1bd0376228a766cb730aa6418c46f890f11b6183c46c88b71d46142c09584170ade124423f8497192a326464f806f00e20ecc8c980bd1d9a12fc1c383d70d26101a766c83116e628445068151020a075418f880d10ca02c41388ecc926324c426581ad96e6065464e850b03062f8409588311422283464d855320c62374455913102aa040c08281072232325c0d680e3010a023c1d48c9507120f7c7778f31076b0ed48a2d0bd014242e63f688109abb205405c4931832a32740c18be1099624c249bc7510f0124c65b9850b1062326c2a9906311b2236c75188b70c1e24c464a8937192e0e2425f84bd02060544383831f1fc632d62a882ce926f2dcc4988c9500e201bc036812b1062105c49b84bf070e0f2c8898c99232602ec14180f6926f2dcc0958831142228340a88105063e3b7405c88110fda05ac0508174926301b45b9812b1062284450683c70a3e189c8c8840307fe32641d88387232612fc05e80bf125f00b408280770fd22012494c3bb07f5249e01f80430991248603084fa9233157c2c549158e0e19343d0491185161bba485c141004d242632a84268c8f1c84323439f89620e7a482c1a5196923e62a98d5c91db15d48a241b18ba206c210ac19d0429208e0cf882291c7067c85c41c7833a071a151c1a105450a860d082a0854b0684152429f83420a7a0e5c19d039508460cf82108433067c10c439386f60e4a1cac37b0729130e25484c2835f066c0d744c18952130225ec4a90979232e47188ca915f238c45747ed92421fb2412c9211049201e490880691a324c446847e992621fa2474c9311231227e498889e910f24c444348439262210a45ac91111691bfe49486fe919b24a446648e79252249a467c937119d22ce49b88b29123224448548d7912223e2453c891114d207646b881c9013235c40448839212220a413c909104d167e497859e83ab24bc0ea48d5925e241240cc92f10311bfe48a86fe8b3f239c2cf48d391da167a468c8e90b3d14ee46a853a919f234c29d44dd91a21372466c8cd09b9232e46784dc8ff3232c26e40138ff2004a3f8c7f100251fb63f68012a34b17ac0e6c19d0399445628a8567222941b63a2906ca2d3148c8b4465d896219721cbc03b072d44060cf9100a1ef0c5487b508f8aea423a1d3c381074d0eb61c083ac8e0b12d43824101896e04020e1c1a3038507860d281e08b1715cc2c544cf8962133a264c4b10991133625884cc882b0e1420a43a987020ea21d5c3810755116e2ba845a88bb15d422e44598aea116222fc57508bd11862ba8460a3470d54618507f8a3641fa8c7d18f193d468628f86210f0105fe2bb817ea33f326c265c517099546762b8851f0e5e1dfc3be87b10e9e18748b944cb8ad612c409284caa337040c0b7519987120f7a8cbcc9f19463a842488c970d061954754519588ea1954825519382ea14dc227519187761214201518f88de458c0688c9889971cd4265518d8a16056489990628f5b45cc3d683aaa317102c21d4835906a23928c4c51f0f8e18843bd47b78f8e15c4397914d0f621edc8b9518791c21d828c2c711193612c48c245ad8baa1cfc2d6862aa30b15ac38381250995460e09782e6a28715ac258812522851ede33487390f6d46062ba83bb09f545fe30183fa918b231449d517d8bb218b289bc321027a44da8bdc8a907b945e649a87a2a2ef04ac0bb516788d6459a8bac103222d45ce3ca87930b750a6e07a829a915724a445551718b7621343a6877aa2df19a48b751558ac645528b7c6610b7545b62328cb0927f1d8c491893d927e24f43df4873924221ca8b5d13102a5434e86984d509a641da8b4c751062e1e0a203c6c1089a1934203511d8aee0eec242911ca0f31d143b144c78a3241e225fc4a9097d0e7e2639115073e1a028b3c3b307c120de41b893f12461d8a89dc517227545961c483dca2c711d423b846f192e32548458c98a2b30b248ac82ca8feb004c46b87f4a0f31cec83c51618256055a8afc34920cd45761a990e8a2b712a408184c0a2b301140e148c591c6231245bc93f116d455e3cb872f0f61056e2f986a882a7056c26a8152a2ab1f3444d5153a122243289dc4b12275445625891148bff12c42ff490f9222243a8a8c4e709f21dfa3d6c66f0f5945363a786110ef544ee396913aa257224c1b35079896215a483c51058f8e3a7a86ec483210524d68a6893483db14440f64831a1ba20c261dcc330ec120c688288309873094c1784c358242009a093c127225530c62bb814502fd30ae27b84f505e920f63e7828906ed20c68a88c35185620c41a38c30906320f461c87430a1220c44f690e9187545461a9883093db155c3c489eca29f14e43df48bf8ab622fa0f6c15703da1d828a6c93712490bce198823b05e30bc427c82f2917f1e243a184a90a061c4445f5077a0ee05da8a5c34b21d31e5c87451498a860cca8a3c4a90e2213028a1c73b09951f960bb87e506cd) (ReplayFast.packedGroup 6 0x59a904c5e51145481e45c88de95c3119c641406f80de06345705205a12222dc3c486930f7a135c229520380be081a900c54d0f6947fe45c89450f8547f661d84c0a3f723143d051f9825e1d2c46589470f7944fe351845890eb113488f87bc87c721d426043e187c60f8425d913ea3ef15c47f851f58a9a10f28f9c1d90eaa18028f8c0430129479e3cb91e6a3df016c04a51e18f121d0c8f051ed928604bc46651eb863e1e0a8f4d1730a9d479e3d987b10a9e176c3208680a2b71c1c8ad51e58f121ef28f1c4db0ec1478634987bca3bf13d43c151dd8cde0f9474f42ab8ea60aac38251db8a6a1ef28bfc38722fd47667519091225b44b48af51d78a26450a48cc513123147562dd869b88221a6c22c51d38d3616ea8e8c789239f1d0c3de51cd86a6409a743ce8711c241b23fcc4a908060ffc1d883870ff2183c25e51cb87c622a645484bc828305048cb46478692191c743406f80de2b828e4c50b0c0a0f8c1f084d909ae055425d875ea38f1d0c3df51c5870e10e28bac70722e941e61819078a33f0eec22d51918a2a450a8c2d14d22e61ec28b1c389193d328e2078436994304bc1818158993b1d0c4f64c9b8c0e326646888f2992f010c1d44c958bb619fa5b9c40d0a9d242e0a3890a8c8f251c422817a80df065403743b58a3a1f4c2c543a58a3a1f242c5406f80de32741d28c9708e232542318831011e191c312846719320ed46508b730a160ffc1c391910a2a326c64f8ca3192e15542bf857111b6183c509d19b097d0e960378c9d22c632542358c990c8e0ed46508b7308c60e92507c6a308b90e96205850b141e284c2b7911308760e1c326866f1946155c64f857f1936236c1d28e51233e116c271918523871e243d0519f819a0324013918f822a05ba8b1c8310c8e0a641da8ca1193a01bc2318b73011e18941ff83870732326c2a9850b193e328c33786ef0d1241a446c88db0e86424430787bd097a15b43c390938e0e1ed264fc5530e2241a4498d0930979191e64e918f00dd0ed664e806f08c620c43238c9f0c460a641da8ca30f8e1bd43378c9708e2119c64a91c31931191e23b846f192a32640478930876b32742ab8b730a1601bc2318831076a32643239163193e188c8e18c9508e2325c205919f00da038c22e86890f1215fc46c88dd212244c43de84db02a9467e64e8557076a3264037883122c6327c418829900de118c06880f6a2c7458c23b80e3192a24c628f86272321191e2ba806f08c620c45078a13020624c464f8623238632542388c97081615bc889919f0876038c042866b08b611741d684e30782191c88d519f881620c431191c3053201bc231856f222610ec335919f106212e41d681bb063e08328e1c08f0a3e4642498c06f08ea46fc64b43b596e6142c0378463106211ac2338c95192e023c1da8931070e326c8df91c1897e045e3078116a37f040c88c51bd871212fc21388b5118546ee25f860f11b615f28bdc559071245ec25f413f827e009a8dcc341236f1d0c8dac7890f7d46ce28f86271e533ca420051af8c061e028cbc2a9020130ce2f083aa96c330cc25e48ff8a0a1c442ad84c111fe183c26d8b609fb710242274f4d8aa61c44766c57d2126130265ac13f02012f8665a84ce94231fd44694a0d8ec60f3c464487590ea0552346cfdb0ebd01be03791ab1935193e383906c8b3f239c7a68f69070e1c1c26741ad83aa2082037c1ad01ea03c45b9818317c204ac0ca8c9d00de328428885530afa236446d88dd1d4622dc30791310b3e05540818105020e3b3464b91b1193a154c6508ca30e2212f41c48c95093a1f8c8cb459f96e601bc6508511032a32742a9857d11be243c46d860f11b212a40d6818317c204ac5088a0d235e054425f84c100621d6c38587130eba232402983cb192a01dc24e84850922200c64f8c99192e0edc2cf864f0d1a1b028d7cb7300de32842888195193a154c2be88dd2262239c0c18be10256055c08191af236315c40b751af96e632842888ca30e2244f28d6c71120d906b60d691ab8ad63fc6092816e9fb7135c1ee4f698c0a1d927a6c8ab11ce18141ee84d70ec5320e204844c835b2dcc0c18be10256065464e806f194214444188c9b035a12a42a9806d0afa236446d88dd0c1e239c89891ab1fb612fc2608157070e00c4388875b0606232464183b100a60f2c03b8c95100a0ffc1fe8843110e139427383af067e3da47a682b903d20bda7edc06d1936154c5b98511106205440168fdb0e0e12f41c38ff1192a0f5c3b24ff187fe180c3b24fdb8206326c7f8871109763f8c7ed82cf067e469c4468417102a02e476e51ab96e601bc6508511032a327464d85530afa237489888e711b212a40d6818317c204ac41882fd02ae0c2c64187451192014c8d583cf0ec546ae016883100ee2014404888710d60ce413882831f5546a60e89145854e0bc2794c4f50f01394e02383aa9c9f193421d493187320ed2478c3410d23074417843b58c4e0ffa037c83116e628445068183032a2f8464e812b0a1624c407580f101ea132c64d806f0aa6418c8c688d911b6237417e8ea3116e183c455913102aa04140838ecd192e46a43488c950712393c72f83b507bd1a4664b8759142228341e3849d090a147c3138401193e326427a83b108121e048c9844d0e0e1cbc05f80bd0d22)) (q (ReplayFast.packedGroup 6 0x41b229ac535089945d68ba8156a593150c19a52c7843608ca962c7890ec223843de52c38826009a2ffc5150bfd1fde06380cb004d12be23885570a1646340ab802d079e0f5c464852f095e109c32888d30fee042a960c8d710954afe1e180cd08b54af62e2905f20ca072a951c08f25454aee3a589ec822f154c08b52b98e960b8a419c8330afd4ade10d8234a56b182403b92b3901223da958c45709454abe2048450a55b19c43d952ab84360cc2954c797066504fe0a1813ea1c311cc20483b321c130ee3888c3aa54f01b41fe4c3b987612f2952d0b110214a8e312849d07fd03f607e8148a53b142494e409d82560272950c04711454a7e295857ea12f425c2be529d8a0614445de529b8ab2130294cc5f70bea13ea94bc55309814a4e94a92930a1214442868b9ea52b13fc2828501173d4a4e5e0850b1a7d494e2ea9252a52311e421b528f833e06c2935c74b24d615f28dec55923794a360978156a5171d0c9395289871212fa462c8c50ef1461e3c491870f7d4a1e3b0880f0af94a1638891fca507144447391310ec6136c0ab52818152084293fc52d0a5641da93ec34d210d49ee10d8230a4f3086c19b5277851a08e293ac87f129149ce28187110ab647f289ac74b226a250a16ec2dd10cd49c61dd8483080549be1a18135224a0d92936c49101ed491e923857e8cbb0e84091865ca3bb117c271858a943f287c1fd50cf9206196a249c56309264772188c3110ea2433a935c93d11b110d62b6866f086949a63888760a4cf147c31083faa4cb125c07b525f8a0246f291fc7f5247d494e2e98592a49b037c230524b86961cc291fc68b11a542a632190a88e631d441888731054e1e0417882cb059201142ec81e90385062e0378197031548f624386a30de548de2a0858a831701bc0c5914b246d48e61848351107948de9259238a46b41a48e4d1d911b132fe23e845c997b15c48ab4be9869a0cca50fc043114514961c2854e831748f491f818b00de2fa45118a1f06960a9c184925f0a492fa6037923500de064c578855300de41a446d860f246e1c44260810300de14961a58309054e0ccc16582c70f32178c39f418b80de06140c58b7716f22df45a690af16e1062e91f806f030a062c65d8cc517ce323466187890e223a1a0c5d23f00de061491e8525197a2f945f5818b025e2fa265ed23f00de064c91e91c9197e32f4645874524a547268e4806e97d3154c254806f20d2236446d88dd21222fa472888e70e22327c3a187890f7a1de4464875f0bda0ce42e183c90c121f9c444523f80de149491e924d247d49861c38436a4871f541889242a49b0c440c98aed0faa490e1449242a47f01bc91f924d24c1433e3ea90cea4c70c6c1bb5261997e32ec645874b24a70d244f6524d80de064c8e45245851249061a68376a39348e457890af24813da62a9857c8a4b01bc0cb806f0a4a48e23b5c61722e5149603792530a49194e3e591568c3f187c3be45258a4a48e4037452580de194c3b58525249a0c44398476b80de1dac922806f246a01bc91e8653032641a446d88dd0c1e239c45591310aa62bc4571871108ee13047b481512391497e19882f10226048492ac22513d7076c013476b8ed649324b2c34b0f470a9c8a4816e8ed71dac03742f386120bca3b5c19312ca25a491b83110ea20d2c153833305e21e6c0e881dd220e1dac3c0465380de1e8c329925316f227ac64683090e6127ae4f5924f86d20dcc927465380de48e491e87a300de064c28f83c70ca51cc627384e506961cc2329c06f246a2bc491b90690e221e2432988daa49b492c037519d8e2243225f4cbe919211e8e3d1806f249a49545bc89eb229632324f5c18517ce04ac2b88a1f14461d2c1a4879724b627ac3d88707233a330c92ed06d1d0e248c29c8ea322bd27ae3cb836f0f960ccc4f58cc2a4b721f443d884524b3250c8965255a4aa1e8a92bc1d1040d49560379253a296492a928c1bd040d2fa68488ea3225a2fa2925d23524963a42926d24d2471493e8938797056f0adc199524da46a41a446c830924974244751923f225a4902924c63d0b75491e407906c8f4701bc91a806f0f46064c57842f386960a9c1798376a1931e243a190c8a47743041c94be9830a2fa287bc22706690b9646e913111b221e4097815702b2040c03682cb04160a740e282e48f4701bc91e923b00de48e483488db078e1e8c91b871121ed1e8e037906911b6491c3d19240a1ef1e2432947a380de0f1c3c486530e0e43dc92446539ca2183c2ad84bd09821e8c3d0803b067219543298889217e0e4a924c7510f02064c4b2876aa48f42bc91f524583262a6a921c35106ed49060c98adea47f064c0c28ab283172b7c0c58bdea47b48f45bb850b197548f628284ff16f148ee18c8830a473064c575523783262bba91ac19315d148ce311877ca46317741d5522f826a45043a588cd128548b61c3843ca457443c2bf522991de013c009522787761162905c8e711561a32041c0830276482a912c5e10759488e1d98c82a443148c31183270f05487e2a984ff08e20e248dd521d8c460c9c3be4117822e130290dc56f2226102c90cc3ad0bba10ea90bc17f242b034c06c8026941f11f42058a0ea3eb47d43da507b88fa41ea909c6a311d948463a591b4a41f187c2dd520d8e0e449a905c523064e) (ReplayFast.packedGroup 6 0x2d2a4e7c54509de15cc2bb853d09c21a042dd83811402273c4fe89f525da10042a9929525a135d6995830b106135c601a93869ab31b8429e816f057e36ac6c1853d1ab20b0c0b74d59a716391a370c6e127324d726aac80710b9282e23592f68edb176450546e18dc2386405d835b265635c4050876d1aea068c2ef8d551ab2369c99e86d91bd24d6c9938ded057237448ac86fd03d236c46d28d789b4f177c9ac932b0a7a37946d380f10082378c0e1808f02de4db416283ad1bda36cc6ef4d599aaa02ec70c86e10eda177c6b880a106b64d64995853d06c635647108da701e2010470f81c3011e05bc9b682c5075a38b470e8db38b8210741e893189b4f4d64278857309c203dc99386df058a1e043f04d599aaa0d8c05d8e190dc21db42ef81a306b64cac99e86d91bd24d6c7168a0b1ab2013c99382b922b237d40f486fd1b6a4ce46d2c84f218a42da6aac0bb1c321b843b685df1ae20d6c9ac932b0ae636946d3933d0db237a43f08a0b1ae2028405d932b01ee355402788310aea15cc0f486271b66127c99c84171c0b213c6eac7af0165369e6ea85df017613c42b984e11c12369c07b86df0fc24d6c3c04da781e2010470381c30d7e079c9838db29b4b4d649958029005600dc0e18d551c0a023c9b683ac9aeb1b846b88d7520ca36926bac6e11ae235d46d39065806a4e4c21f4d7581420d8c6d1803526c210fa3b6cd7106b641943b64d719ae235b41b18d74a0cb4d249ac932b20ca1b942ec80f7141707ec50550658a7a4c942a384f10ae614f427087b526a1282e02081c28edb0d6c9a4935926564e84078876d054e0cac505825d0dde07be0f7937a9417099c41886cd040d1db61ad935926564d249d080f1058e044c163803f05920d6c9a4932b0a8e0cdc0d393a31bd21bbc3b6824f06a60894832883100fe009c512830114154e8e2a38257066d4e8607b86e5041a20c2370ce1901760d6c2a393a10dc208f419b46e1a6b203d4077854709de13c42b984f30a7a13840d4816f0242044c15e87b50dc21f843c0824300d6174c2a284ef09c208f414180ad004e16bc1c083fd0c594e861ad85730fbe0d6c14593589c334e64700cdd92732376e6ed8e0106c638629cfd39f10914e661ad939926b14e7e4048072a73b01dc9cdc80910914e66995828310614e5e2d58680a72b0a644185357843e08749c1935703c14e4e95290bca72300ac057538f88121e2497a538d87ee025a9c5c5cf271300d40509387a6c2417a9c2c0e326b14cf699e86cd26914e0e2d781df004d4e062fc81e0a6ff0ae4118537d80be016c133535da6ba38ca4f5c21d13d54dee2fc937980be07829bbc6390431223619f80af102a22329bac6370cb541ce2229072a6e700fc04b53718a8e14f4956536fa16210fa9b6c53d1fe14cae2a3927d26554dae1e3849ea0cb36946c78db3087e37fe8328d789bb337fc6ec835d1ba949ee13c927aa6d314f49b3c2b502dd4d9613e927aa6c7141c680532ba6b209f4995927aa6c34a94057535f902a42f29acc53d26b205ba9aece1506c637c29adc5730f521f7a9acc5730aee04640cc5357804216ea715c815015d37a67158de906c6383a9aac78921a54d4e0289338a6a31e043ee534f85ae20a29a6c84310ce09d29a5c0a90431073602881cca693151c2b9853d0fbe1f8439787b4a68f0d7c1384dff86be0d846ff53458c7608629a1c6b50bce18229a0c6b704e935fe00380769af3015499c4d7780be009a6b1c055038d35360cd81b1075e06bc01780390b8a173c6bc8d771a9a358c6bf84c525f14cfe02a81caa67b17cc2ba863d0d8a1aa26adc0071ab54cee86181caa67317bc0e553378d564bf299ac6670b754cce33887e0a4af0c2c92b533180aa17ac0e5530580aa4c12995c21b26554cbe1598336a65b0afc0b7532b8a8e4c9c994c2b9066d4c9e29e816ea64b0b140b753238f061dfc30891069ed313fc7b45321900e21a298fc8d710ad4c76569846715a14c2e054930b04e1436686c821885d304d41a4925b05d14c6e28f852301314c6601b9317872643040585315805e417a859c5cb262642cc32d530d814a4c32989c03520bd4c462a883ab00860832987c3ef0aa14c3631d827526170b7410c530780aa4c1a984c27521d602ca983c5eb260b09d46adcd5b03954c0e2c685950cb54c0603b88a710154bfe05282189a630ecc235844e9a5f037c8d14d2b9a5e34ac2358d309a5311d423784771a5134be23384711a5d4bf631e867ca5cb039c253415d80ba057497252fb8a2e15a439691108d3f1a7c1e08458a3d315b48f452f987ea175c02183ac9e53147c79452f78a0e160a32cc5bf0cb14bd6237869325ea1ef426984d70afa481c22652f5928a251c45c910f089a13442be52f38d2643843a591fea5e3010c2eb83f507554bbe32185df045a1a02976c0f1086d4bae08d84c8a5d30f1c31452e78bba17842c952e5807e0262971c1bd0e720b22970ca8b0c0a298a96fc16101254b7644490b120bd3b3627f8ecca5b74a9482f52d98a5215f296bc62524e1036e2aa857c81ab036c06a8026a5ab1bd422b86eca5a7011402484c8a4ff04d43a28509069249fc968d1c90afd06b6016917702f614cc0b58169009e2334085837d035945d6473913122e94b3e2ab857ca59b209c08552cb8a22055a8bac51122ea)))) (q (q (q (ReplayFast.packedGroup 6 0x4632348c691030a060c587469197d24e5c34853a58f1214242aa857f193e30bc46d83910c1e10648a3891d82d20ce448e8108a72f0634587469197d234746018b950d2234949cb8cd326a22364848874326b24e8e1a090e8a72f2fa46018d1d26d314242aa92d08d232fa46018d1d0aaa4da466984170d221c1c3888d170ad6049462b830b222d1a462aa935111ba23649b48cd311ce42442848743236e1d841a082fd054e1a4462b53698a124b42950c5dd254122a602f809688333944307855d0a061c4425e8419115124c62388389126215f25f4cbe926d120ce3a1883297d32fa49cb53a188ba11841dd84a6a72f064c59f538ba12246da5f4d38b272e2fa29ccc1b524ed4e5e3ce875927071f641795117a706445a20cc4190f414e2e0c99348a70b0c0c8b053838a2a2f825f4cbe903262d1a9bdc551099d2fa60c78be8a6db068c163533d88e22c6a8b1c51922c52fa69b4914b267a452c3cb812b0e864db467b830324b60d24171829d17d14db63a1935124fe2364848935906821e5c19a821b191d0e7e28a839ea6d3064c561535b8ae2049439d8be0a6b3317c3df53518aaa39d29a4d27f15fd4cf65e2927f17114cb68b0932ba26639d23b2c7110ec94c9e3da92ef0591241e28d84811cc123464688906a5db3a8c84892eca4f31e5c93c4e71868e1fec29c8e70959304bc564493d86a642223f2c743068e0d9c3f288930a7224f2976c34725d7471c29c9176a5c340742c4900ca5bf3e8c2c48fa8a58b3a8c84881790a72471a961c35322894a5628883050ec54a4e2128fb4926b24d43d0526788e62c12907c383096613ea8d3d1a7041946f60e785d3272d46ee6c785191866458a09bcfe91ff210947714101855a04dc080519f9fd23b8c20e8ff2a2f7104c0564ffd8352069417b4f4b9ffa3d2c25d8fe8a2d711d42348b2e915312a42ac88ce80fb22a41ee407b80f6000403e511f8d46489a5b0c6930f86447c95747658ab2140c302838916c21d926a6c5031a99275606b908e93a7274c4ea802693cf279c4f48026a2c7046c8635143890a467a86dc70721cd42de3519082a14b15741c48c3aa0f31c1c821c5650a26049488b4f4d8ab24a22766c7432589124e3e684929c8f141c8b14647826a191a716c50122f535d63218d749ad30c646b44d2b834a4e0a694cd291a5538862ea90da9c3f00fc96f4e1d8aa63b3270cc5c5035d327e27f8c9e9943144483c46ff8a223282256c4ad0dfd31de2f08c769c131e2474c4ca38ade328a0d8c35521d1066e0cd81b09c0f13fc2a991ba874b158c1d24df58f2e357a29ac6930a6a1f026f6c789068e434a6f4c45f08ba0f0c9614de58af611dc46f890f0d85356615381bd1ab123d625888f48e030b3c16387010e7d377e2bb87970ada153a264c3810ad604942644d31881234c26edc461093d36c61c083830b5e169c28a8db09bb31cbc2c94dd18a16141453f4dc98b66169c6d5867f1b6b0e041c2856f092e10da6d5c56f1b55363e2b58d8e9b67144c2af91109b630fec1fe808f0c5536362488d8c9b5f0e046c74d4d8e2235326d5c381070a10f26d4c5751b2d369e8208fbf0d62410a6d2c491086d367e0f981c29b374b8454444db89b605da6cbc571070a12cc3cb854e886b118c6c284351b27364c233847114bd364e534846b14b910d61c083850869363e28c92ea9b1b0e041c1808d0a420ff26c2c3810706499a6c1c5170ad613226bdc52309660e0c3a8813d09f535d611586809ad306d4146820c9acb29241c48a4e9ac30c149654d5985e2076484c83329aa706d41644d4f8192104c22d4d4d8ab647ec2604929890624a263dc1d106a60be263bc4c5075931be10d81c10461185e30b920e98db17cc32285ba98cf14247a642e9853a0ba262fc52b0a7244e2500c83f12921f024fac18f0315273e350869d0b751b863f087b08db33164629871118b519d60a9932b00dd14f60d481a7066d0ba63a582e889df067485244e180be024a11ec4ff25a1054e270823d02a60d6c9cc853d264e376c2a38675057213ba33ad385265620c412d82048a7b363c6c983631b11138611e815306b637649ac80e91b1e0d746c9423d89c2151c29e823c89c314f499684e089df095419b44e186b6054c2708d611aca353412a8261108235a46bd90d121c5138627780350a7a13841d78841109221bc40a80af02de4da400782c31b1a365c279c6fd0549138601a83af1082437c868825504c2096c4118daf1b9213849a98d5289df361412a826104b6367c6d48d9b1046217486184e126a6353a270c5730aee058c071819882a70d6c99585730dc235640a987dd063e20c20a9cd590dc202ec1ad85470a7a054c11ec16f056a0cca0a9d35906820bf499585470a8a13bc27885730a7a13848a1816f031a040c16182b5057e048408987050f6a19346ba8337034e08f41278257044a089c279831f0fc21b6474286df0cd2180410492a107f616ec03692930cea273c0a9913111ba15fc834855514d5273e2bb89b1139249fc4d646758aea15cc5368a6314ee29fc2048465237913ce17e857509de13c42b984f306521dd43e38601139e169c33a802700d6020403689f518de31ec6238c6925e631824fac9f51882311490f8c3e93eb15d44fa8c7718da317c9798c6693eb15cc2bb8553252a41a496888dd22d6) (ReplayFast.packedGroup 6 0xc641b98df48e772f2492e8cfa8d23064c5a14421836a08c218cc73b222d05360cb814d08421c440c98b36829b065c0a6428d8ba24b720f6c503228d053621081ed029a0a3408186550f121a42146c42106b60a349cc818a851b053432a86ab0aba1e7420b87590d061f64146831915191a466a68c748b5b1774320867c884304940f643718c8619f21b5c5ab0cf905361ad817102990da602d809286a31d0c3c4883c83db065c0f642938e8642920f6c69103da1e741ad8171082e0b0c32a819306d60a4c1b9836906e22aa482d90211faa40b43418351045a3c0c2108fa086a340847ab8ffb1f010a4e1b5835b02e20b0c32a869103da1e7420b829306a20b3c1c7905b1ff21c443ae905303ea31d21c7c22f0d050d461ad8377059e0d441c7905a86a31e743ac86830bbe06d433e92fd0b56073c49c83510f190e3e38893a718e90dae1ad817105861954348929d03da1e7420b87590e0e16c41b582fd06e60c641b885ad1fa2414c35a8ecc86d71d64348879d082e07b42d8870706b605c416186550aba0a4c7fc8a8d06d640ac4b2838e95531c4459b45b18b624ea2348c19703da0d6c0b88417058619541498aa90d223d5480e8be91efe3fee01c8339111242c41d746918f3a15ac348867d0c861a0c5f4837104612fa62b582c126f52aa6149835b02e20b0c32a856b03da157420b91170e0e2aa47fc82f324820dac815838f871e0d245c3438f85020e3a554c79d0d0609ec546c377068227f69c58933238524e67d48ffb0d6a3fda3c6c38f16d51a462ed85dd099d16c62d285b10cf90e3e1818c46852707b43ac879d0fb107b61ad81710d5605360cb8691029a0b0c1498be9071e040c3c68745060604bc0c981ed158d1e360c98ac722962ad21c7c1930f12040c0928abf18ce353420d8c9e8527040c5ac82930e8a0c0c097838f03da30921c7c3030e8a040c939812518390a4e5f9829324723092149c55d17e62d642888103032604940908309183a451c388860f124a2f9c14987430ebe180c5ed918d071d0b0e16193690f19036e23380da8f1b2aa416183030a22053408182e586922b22161c14d0d220b0c172878d03262a723c6c691029a0b0c172878d06120d2c0898121054e452c19882f1139a272c92a478d86121e3241ec9350ec11e361a5812502260484153833105e2069c3c6877993764952172c50902064d4446c88dd212244c48b082fd05ca1de43a193590682064c41e47798a12040c9a888dd2262458417e834b02260484153914b06620bc48d481a7140a4952172c50902064d4446d860f0aaa451c172812503262bea172d35111b6183c28485550206451c46e913122c20bf41a5812502260484153833105e246a40d389fd24a90b0e1618b8706960a9c9d742c38d220534089812105ca1de467d87cf272e0b0c922477986120a9c8a5834b06620bc45478a8d24a90b960a681210226049428881030aba0b942f68cef054e0d2c198920305e117b63c487430aba04ac28884a90e22451c6a688bd0c1e230432b86512122232449289390f7a17b43af87790672222444287e711aa18241d98698a407069c53f925483db07b4383939685cb0bf41848743250a33ba0a6c14d24060b940a68691275a2aa29d7c33104362de29d6d3ad026a0d2492c88e7274a41b418c8707272e31fa9d6c303026a1d1420b834922821e244a18e8710f61c1c38882e3053a0b340c98b37275715ac9bdcc2926f54ea62ed873ea4b320e492c53a586061d14473887b20da0b8c3839277853a0b2a923c3c308c1480e0c98ac0993315ac2a74be1843609a2554c19315512d5e10d826485cb05344b2819315f905360a68691193249fc28482e516a61554238857d2406105c5f08b5f0f9e4d6c5ab920d12612f8690188db1ca2105c5f08b4d169606d43c487a10c9a49da5f0c7070e222d5c2b58be0a4070c645a542e58326142417280db08e22ae2172c8dd11ce41b43838ca10c060c0c3a2850905ca2ac2723c56b099d32660a6927f17d2064c64c91b1158d35a62aa857e993314242aa92470e0e1c446148abe85cb0a5c18c82e497d3064c54b414d829a1a42506c6630b750e3e6b481b5240602520a6c14d029f15ac0b7414d829e05344b28bf0829b064c1c7814f152e1554284857f11ba239c46c874309522ae490f8be9029a0544506414f829e064c4b28afa829f064c2848555071e25949d2857d11ba239c3a1814f19320bf43b08707272e2c0a64cc9651c8e32643e792449c8f14242aa93a50afa2364848874326b20d0441ec83d1605053e3a18c671c8e053a9d2c47115e90e3e4b2838e93d709ac4f58268a4af119c596518d8c4a06d492b438f83260e3a64ccb8d0f1b1c449d2438f8e861554284857f11b2424446e83c7231a2ad457d896b12de2a7409584a9119a0e3c581935906821e5c9cb82b7856e20f21c7c5550a1215fc46e88e711b639443888c9f0ebe0e3c20d85e90f4218243c5878d1931463657d918d0aaa14242bf88dd11ce23648488ab516062a749cb93590e0e0d043b082fd10794e9e0da818aa72f1f3c893511f8906447a8c6c3c718ce053e2aa8711193e0e3c254814f274a2d3a0a7c5090afe2374473875f0ec2236c728814f119a17a430488f3110e0ce43bc4be98a121554238857d11ba44c4455893107120f841ef875d09b2)) (q (ReplayFast.packedGroup 6 0x248c65082fd06022a7454c82a725c60cdc48393270c0637d6383875e99430eec240851b154e140c3b087630e0e180c650907c8ea71d0c84892c50ea61f0a42cc85911830c048ae8a9c90b31d0c42c88e71536496449e8a9c863306543468293082e45543e68487154224642868347154e15641c4912706321c1c81184bd118249641a98a9c953f053454f80568d1b0a4c7168df48c97146c240858a867f154419f83aa8c6712f4461860f0c66249434644158c961052716c195153e0a4c50f8e2d154d3a1e32a89fc9c5b15742b28c531282183c8cd81ec9943241c2ee83fa98a70d1c8db4c4f854e354a4fec34713f92a7e1498195153d20fe036883e9383118c8cf492d8c0a3282176c2ed09f52286289912e907f146c1dd848107f920be1a98f808ff306d41944765870622821f1c2a712590a4e149812b0aca4bb4416919b1ac10d463e692ac867f1774119429387c60a4c17e8303143e0cfc0ca85ec867f06542b28c5323361d92149c3e30526144450f83510e8606541e3812b0a2225dc4b98b0b09521fe4898833f119a055c0ac8b09077224bc23480bd107d1fe692c85eda2ba2bca1a8c743032a1594585835116250f8e14985110aca105c41782fd0606287c1f1879722aa345c66990e9054e0d0419b8f7f264e22f4383919b25350f8e18182fd143e159462983e30bda335a1f1c56505fa0c0c50f8c53054e1d0c2f68d2518b6126431283e30e0e354c03743e38ab2146c095851113821fe4081806d07c517b68cd85ec905f0a4c0ca8a1f105e4554587492d86160b2a417c51b0aca313c2ac882f093234948cd88fe905f1d0c254812b0a2205bc08192cb105a20bc3ff88c90c1e24b41d884bf22fe1d8a627c19516150d462ac919b25090a4e50f85110aca0a4c0ca83511c5a0bf4181913d02de040c8e78c4f199243a4153806f068247f46a94e2d86a2499c095851102de040c5858e2d259620b489891a89c5b156430292891c5a183c26b892510b10d460b7810306a20bf41818c530ecb22fc58943518a222c2c2ac87651a0e195438883508ecb1d945894293943e14440ca829306063a1c4e081031616473c6818cc90f9a43a4893834123fb1c1c7bf88bd2535473e2ac8511251222f457993a31efd3a1e2b28a1f032a0a4c17e830323363a1a89ed15d199d3a1e62985ed1625314e6298e87199d0a4e0ca8a1f0a220a4c585913d1a061f343a191270e0e1d8449188e723533dfc92c834121d2332289ec559071244f438391270f9a2c3a89ec511097a183c492913ca31b314c86dc30b1d0f07449614293832a287c5898b0b0e220a4c3c48e87199240b6153806f06a64aaa149c5110525287e09289c18aca05ba4dfc92310b122ee3a18e70907f1a4c95788bb117220fc4a289bd82ea14e48e7490789020eec28d8a1f120d0cfe28888e722621d8c0ac860300da241a146c28d067d20f63d788048cb3109c32c83dc8fe33fbc44a83668eab0c142888743068e20f23a9c0bb0d124212385c71117a1015e0a6870b1726270c4df805717921e5c3a991ab23622ef409085590fe20bf41808b8716d60a9c9718d53066e1c9c11182210b76242c3aa81d905ed1fc62b891ab177a46c4081929d0f2e1d648ae8b870e8a47f438390db266641f202bc70b138226f40a68b930aba2de48d5929d177a12a4388902d170e1d141808343026a1d848fe8c3b124600ec75188c902ee05ec02b816902d61fc44138108a05b1c441538743068e46dc4a089430c1e239c0f6876102060bf416381b516d523c63a283010ec11d4e3858b788e771d4c4e7470b829a1d6439d85710e1649e48d882bd20fa4ccc893470b8e1623c41a3874302563234815d2591fdf0c14473913110f632848368d6106ea0b8c17386fd01f63fba7f0c4ef00a209b2564d2a5075d23c68ae873b8e163f841a388f119f61d14182812b0a221cec7bf88f524b62b24491882d0dfa03ec1738ca106ea3fbe15290cb09dd23c60a6817103321c2c7f7821b04fa08c40da88f08e7b049439e4fe18e160c140a6875920560d4c3ee88f106163f827f7ca1d1fdd40ae1a3870a9f030a9c95549ff8a8605ba380c2cf0bb61c02478cc7f13fe3fba385c14d0e160c0c668915d029a1c2c1818cd118aa0bf469082a711e215748db89410c1e01bc8d581b51a2a0b1c08181ec8e170534815915d19a21d140958511069223d492c925b15923e0407d88e722620b9c68a87630ec20564277870b109e4314152502b8256053420b8d21205a33443a2878911ea3a1c14e902aa22f0d24668473d8e7a431a816c14d1a42144420b82a70e8640ac3b08923212201bc8db8341255540ae38387111a2a04949d582cc9ff71fd442a4fef860a04ac2888743068e1e243df8f7f1286251c491882d108a1d841ba81570e2206b27d0c35304d53e0609585111efe20b40ab8103029d3dfe751909125d53d5e2429082877f242c1df414d831e05327aac54908c10dae2d0836a9d9b08ac3414df5832a2aba0a6c197029931d684887c2955301249044a8d87520e9c2a880430bae083229dc8cd0a750c6697383a6829b053418c835b069a2596844818a91eb496c1a482e2907b1d844918ea32122453c8bb4691836a0b3a0a6c14d0d211e3635a8fee8633065c0928318877f0efc47a43738346069c11843198ad6053420b81931686) (ReplayFast.packedGroup 6 0xcc417887870a9a446408181210ef235344e6925483b3064c1b7818f03b243243cb9397069a0ada864c57906b605c435582c3219204ac3a18b2b1d0e2c8c1a581250f45432693f8af683b307641b78e9f8f9e1e5c74f41d98af2063c1ad817106de1aac161819303b24322312c62507f543262b7812b0e861aac2bc8b431d0e3fc497141d98326063c1b7812b0e8615e41ad81710d560b0c0ec8e8720f60d2c4c789910612050415392c303b60cc488c8c35844a30d20ecc1931356269c1b7834b0612076456e4cbf881632fa743c50913fa237447388db0c1e236438892c70ebd356691c836e83b30a9c17883330ade35640ec82c92132176c92e436f86de064c9a485790eb23a1c3ce93829d0f0dbc0c9914b168d26f620584792539167e28486051fb611dc46e8e870b3d0dbe0c781930eb215e41b789bd0f3a1f6417992d2937b063c1b7875925ae408c1a69089234d0dbe0c992d906de46ac28489fd11ba239c46d8e5111b242442ab90c886df46ac4de92d903260dbc2bc92e324fe2d0c57b847512cb4b7470e436f8e0e4b640c7819306b615e45a1912706de25924ded2d90ade26f47f8850913fa237447388db1ca22364848855703264326864871125c749fc57d49bda0f64b64095819325c611dc237927f15f62bd457c90691172422c46c868901763a8c84889bca5c74b640c7835b0a12160c46c88dd11ce4b8c8368f7f0682259467a911902063872971d2d90a12160c46e913111b2105c0c9857924fe2d0c57d805325bb040c8d852d98eb24b5e2bc914b27054b4e93f8a9ca59714b483b522d8cf644642b78103245a381a930c4f500d50f2e2b7810324c212fa029c713095204ac284916102aa381c3ad803111920f2c029930107254b1e2ab85090952451c64f88c90076170c2f483c90c120e4c479c89f11e54ab6443884ea0f715bc7f841418226050245cc40b08f2489a41dc40b0ae219ec3d98593087611e483d444f90763a8c45c88d925b2113a92ec54d0876123c83dc54d24ba05ba34dc47d08161a7c2ba83bb0d364434335839b20f544362dd909922194a762b78399086d4a1e2b79286a51315c48738707250f466c260528584fa47fa937c6030d8137d66fa87b0a45717744514d09a53a49bc684927f16fd34268b0913111ba48ac8348d08a5072d941818c3ca4df015c6855269805e499e2e5905e9f4307447d04b8786020c145c34bbd87122ef292ec43d2483011c63b522ba6a2015a4dfc74325da26fa7edc4770b0524ae4918fdb1255488e46c92f6813b02748b0852d2655486e12c86eea433437c6a452139122215a904c3b325ee236445b8ae098d3015c63452038d1247fe1a98be0a3fb48ac44b493f8e8624fa8f1c47f2435044605d8f56820304440804fdba122443c7ed51d7872228428e7c6250fc146a60df8230a34f49fc5b8519f8ec61ad43e1517f8352069c19848c1a0d6230441c515581a2484a89ec57900ad44462ee85db222144e61a490db19ad44be0da828f047143ee0da92c698eb31d446c4e4fa36e245c6504299811e18949518299234d019603290fa9a9b319c6a684631c9d448e2ab9138a1c3155c99650cb8a0649a218cc7110631429628690a4a04749fc5c64fdba53e471a5a1cb4324fe2c0a7c0c44517751c6e90c8436880b1c6c2028608854b14244fe88dd11ce236443c8ea30e8a0c041a1813510fa2cbc83582e70ec605ec384816900aa17ac15290cb0395230609588c09d0f040c9414e4580ae2a8a493c0bb02f10e862e8905e80970e8449392d3009538b6232922299df14241a3874302564bb462f88d9224641da650c55b03d92d861cc8d8e953f430c99c43bf873217fc651865d077e049a43ec745026a0b8c43e910f108a2a7a597c8f1124624ac751910f153f448c83549fd8aae15fa4c9c5570a124a1a26ac4d523c525163a28301068604d4173876306ce4c1c0bd4907893a1bd218cc4730631230e10d92c891831d141a18fee916b119c7ed41338a120c04937405780ae0644099475387121d4a18cc5590712181418c4691863a1a423a9c5030ab212f239cc38919dd1c9e1a981d1050a09aa385c09125ad0c3608c830c8d1b27fc19b46338fc639121dcc5dd074d0c662868632826704cc02b814d823246c2099c133029a1c2c18c8b43166e2cfc2ae87111d0d0c660c68056829b053418c80568267053402b814b0d1a0c6438587270a4206345a18993132a2cdc2ae87430f12314c28187111282250c4a2894713fa183c20c88e71172211425e84c102d205ac3af83870076106c0848603104224a40ea8b2f02660ee405f91928e4f063458c470b876e015a346c14d00ae0c641db868d0a1a015c2ae8347236e2504307818d0e162cda346c18d16850ede2b5811b02dd0c660c68b0c85271ce439385ba80af053402b8a9f05260c640ca8aa50d1a15943a183470ea62a848aa8aab08d22d8405e80bf143e2304553855908d21a4c3a187c3128a22e464183b709a213644a1887b11ce250445984090ec21c1c83e915d0c9a2a74213842b05ce0e4405781cb10b3430c4084753868e1d0c552875315561a4c8ff90e08ea72a94232850d081215943e691d7154e15641c48797224e1c1c25e87b31186193445a842686331a34149819506322aac3cb8565082e1d0c1a38a1f154e140c42c8aa10ea6))) (q (q (ReplayFast.packedGroup 6 0x14ac231846b0f7e269c59a894708161a7c4228179017632fc39491d282ef14243a189ed11b223747519091258a239c45591c70f8602ec3b085390d120bf40bb8cbf02ce136403683df08d62cd21d1c5090e860d1c4f68b61163d04a602981d90eb215e40b8819902521f841d183e70d361424389852720d23f6c5df4527868e15bc46c88db11ba424430788e7238e1e1c28485790e76149c3028bbe8e270d1c3a185090e2615fc83485830a5a14ac5df8b9d08de1efc5d989470816450c42289268e270d1c3a1850911b2236c84892c50c1e1f0c05d87130e7746c489381030e0e4a5a389cbbf173a1a4c8458bb28d3733bc02945458a1227f4834871287cf14246778743068e27b43898bcd20d20f9c63a43a383b21d642bc81290fc2151425881710af207640cc80530a1233bc3a183470d3615fc2c1852d0a56118c3df8947108a05e405d873b1fb611ac4e389c5176e15d4889840b0746116c1e091e88e77014c284869b0b0633bc8c88ba108de2e6c41d8b748d370d1c46c9091238e1e1c6af4545825205c42bc81d90332014c2848cef0e860d1c4f68bcd07ce1f0c4a3910f0b063f6c23788ef137a2eea1f3c6890d2610145dd412982e215e40ec819900a604c4284869b13fa41a483d87131d0a19bc2a485450816125c21c85090afe14ac29690691b6a33bc3a1834713722ecc83b91c7141604a44a38b9d108a0e6c0bc80bb051649b41f992f907ce1bbc39d84fa8e2733bc5e1469b82e215e40ec8199092e014c2b788d911ba239c34d8e850cde153484885090f6a1c1c3a183470f861d7c344860312211a6e46c909102e215e40ec8199092e014c09887590fba314c34d909119de1d0c1a392c50f8602ec3448cbf177611ac8e6469b83b215bc02981710af2066424b894520f6237446c909111b636d43898c53212233bc3a18347258a272c3e1869b1f011c4e3ac857903b21f7489880531df2183c848856f082e14240b7810318ee314c5e192971c0e0d1c962871301424c624a2c87d11df33bc5d2487d91b24244629482b90562c1241bc6050d81129621e843908161292415c477161d0e761898c7a80a72304029436f83524db2029c13102820764284857902e206641b7907b00a641a42c18fdb149a293c680846308de343c889840b07764afc6a7839d004d149e3ac87430fc237d2029c1d9026205c42bc819906de41ec29388dd2262236c30788d920f61aac2b784170a121d642bc816f0fc2040c8c68553098212fc3838387224e444c5cc8d1308de014a293c56f233613162ab88db0c1e14248a3918c880b034423f83cd881611721b7c1d90262142483d836f13fa15fc834852d0a562e4468d812b21d21d0c1a0907686df076409881710af206641e6907b06de436c62b436f878e237489888db0c1e236420b8509092e44640818121231a478c2a9836f098212fc1c384390cde2e64689846b00a50f3646d860f03b205c42bc819920f615bc2848759079a340c68b816f0922154c1e5836f0fc215349448d24879b237489888db0c1e05c42bc81d9033204c428484972232040c8c6855306de130425f8707070e10e4337866b0ce6341c5cc8a5925460a9c8b082fd22b10dbe2a9860f0a120dba152c67b0f6904ce1e683010a1204d41a1912506ce04cc1528745080a15fc2c1852d0d7e20dc83544058e8a04d446c88dd1d4621e4473817b05ce1d8c19e80550bd64cec44443cd8a122cbc180834310fa1bf409a9125054a1d14262857f20d2160c296852720d620e447388cd0ec60f342e085e90809131646c88dd1d4621e44738944826349fc09841ed887210ec2629200826327340c681310ade07642848d4d2232040c09288ef03da387446d88dd0c1e44c463b8b8d170a19ec415855308c6471425f4d4d939a063409881d92232040c09288ef1a9a38768348d5999de2e126a6c8ef11ba44c45b88c77825635820f6c50903da0c1487042c385862e32477c4170a12334c5bf8ccf0aa641a446c88db11ba183c89884c1097e014c1c3846f22263332415c67b0ade48b470e854d21250ade2a984bc826349fc6a682b702620634742854d0cde15bc8fb87b502de1c1c0818cef11f22e1215ece85081e15343378497087236d42b791b10f6a011c63b853d02260af401383370666020412a8791851603da098c1710af207640cc8d4d056e15bc33787970f6a1c1c263814b0a121d0c1a3896f12d62bec2a9906911f2236446d88dd1d46424430788e7238e1f0c25e875f0a721e3c3c885e70076170c0bb88ef026220ac0844d4da4fe0adc337856f03b214246a684971d0a10e42a691b10f6a040c2628707022e333a6a6c1d915e50ade35581d9056e27340c690230ade35340f6c2a50a1227f446d860f0aae05bc7f8810303da2e126a6c56f082e2dfc09a87451d0e3fc45c849cd82e215e40ec81991183046488c475ba4fe2bca15bc1d9056d0dbe3889286856f1aac2b784170a123fc40b781030586155c4fe90e1056e236c18283030eb6183c9438cce85871424161913111ba15fc834852d1a36230467a42c3825635848b0830319ad0ade09585091d0e43841828303199d07662bc817106b6064c0c7836f0d560b0c0ec8aa3139a356415b49cd83b2063c0c992d28ef3443c2c142b78326063c0ec92d3069645fc2b7818f06120504153907b0666) (ReplayFast.packedGroup 6 0x36d424b9297097e0f2c38383870a921534207840d087214f4013866b0ce61a7c02e807f00c2070c41d82b506660cdc12b82df0de520ee164877d055e18442dd47798aae0ce45e090af07962e2c2a683a28e630ce441d850b025615bc7f8887d0ef21cc4995432b8ade05c42bc835b03323fc43ee888906562f0c27f855325a2221c5c6432b82e215e41ad819911121f7433a856f02de04840898ff11b6a1ddc443832a8eef125c28384ff13722e7434f87f70102009c2078769844a02b2195c28b0aae15bc0b781210226040c7f88db5092e27f446c88db2122183c4699297097e0f2c38383870a92153420784390a7a009c33586730d8e1a7c3fb807f00be018402e937d038609ac19582c90ed21ddc27d48d3a2822e12444c35b0af21f7441d887c895f20b48988ea311ba12ba43ec50b025615bc7f8877910fa221e187870e8ef315bc0b7810302ae055417e82ff0ef121f64169131212223748348e7519ea14ac74c483b8a1604ac2b7816f020627f487088dd05fa0bfc89881550ef301b42b7816f0242044c6da849705161a7c38781a5034608144f8476380da46ca34fc28b0d3d1d6e20592468e63155c2a98d428ca7443c42284af9cea14b48bb43098a1604ac1a4874b25a2317c965428185020ce4329819323620c2425784ff0aa64b448ae8b7e8613457409591b1020641ec3cb856f0e621cbc882907d0c9a1d6c296852b0aa60c24667475b8a1604ac73a92d111b6237446f8ccf19a6183c898890f097e45840aa838705fa01b48898ccd08de1a4c360860307ae3ca466447318a1604ac66a873125a1194e140856f02e215e40cc8653229641ec19c875b171648d45e0475b8a1604ac0b885790332452c83d83390e624b4458047318a5a14ac2a98cf306130d243a5907685030c2414044078a2e446a184c1930ade0ce40b781030612101c387c2a70ade05bc0908113105e0d4c9618dc922fe4954198440785fa0c3c5cb8d270a164382184c56f1fe2064c19c83090ade05bc3ad850b02063fc439888dd2262458417e8121022615e438787df0e62237c48788db0c1e236484888b71d4615bc8968cd7199e334c2ab8789252e12fc38383870efa444c3018ccd08de481434992f5088e101a387c4971b6a0a2c387475b973212bc8578b7e8e1f142c3878731a0d227f468d470f8256236446e8ea3212244c48968155145601b434fc7f701ed0c2666a8d27215e3462140c70f02e215e40cc828106960a9c199879b0a9a0cc418482f122fe05042b7882f03b6089411d911906ee04843ec80270e620e0464a843c85030ce434f84cb05022abc55390af15390a0619c869f0996142c14081768e7701c4083815482ef27f40bb428182e215e40cc88d91d4642448968acb05022b7c10d84208e1b1c3438a88d28e1f1c3c0b8857903320d2c15383330f320cc418482f1028245fc144882f21b6076c11286e1223241ec09080270b4e1cfc8ac470f82e215e40cc83390e1d1c4e095817a8e1f0a241a686e10d3f2ab45a4869f16011c2628589fc8dc31f54931469f8aae142c968469b8a1224aa328c12102dd167e095830522c20dd40bd8365005a013c03b833d110e20122a2c30516d113167f483d71fed12b605e869714210ce6161814d0586457419c857903b204cc161857100a614243ac84c50aaa15fc46d88dd0c1e44c42568103024a31dc6ac873b25361f84383907d0ce22dc2262ccef17010ce619c81192206076419c818d0eb50ce616181d900a615e40b88199095a0494081879722ba0ce2256d1b105850ce641d906911b6183c34f85710a121d642bc8d09243e4a5c17e92830d361c1c14c86e0858707640298339095a13140818119024a04cc16182a70a8a23648488347238e1e1c87f44c58a12167c46c81191732316c89c8f7e895b10642ab85090672040c4fe88db0c1e451c0ec84ad095f04640928b90895b142408189fd11ba44c40ec93850aae142408188db0c1e451c09284c5199d0e460da82c686730ce41c88133095a06342578b8d105e2df2257ccef067112b620c833983b20ce4881871286730e440ec8053031a0ce40ec902c867349fc34f85090b3e237446d8e51116623645bf913111ce12b417e8339250512b63a190910f121ef40958a29145a14243b187610bce1c1c38787110e12333c2578c290d350ce63c4874316fe04ac5148a2d0a1246ac41d84a90e2223242ab88e70a121d7c3d08c2f0bd2194432b833900de22240da88eb058e0a7425643918722440c2bc8b430833142443e89fc8723053c88181710af207640cc80530a12167c46d860f02961a7c38987790f0e20ec64f8ca10e220e4420c891d185d20ee93f8cce8ef31d0c284806f210e0d044f64713a4fe335a34fd27f19951a6e93f8cc88b3f27f42bf85551a19149e182859e8a4b11bc59644d9881e02b21f3c4b30a4904c62ab87a482531de44a3405380a64574098411ba3162cb2029c11b0262014c094818d0a121d0c1a389ed02ee0d1c46c9091238e1e1c1d1c2a721fd05de8348b3c823704c4094818d00a6046c26391630e0e2d842848743068e27b40bb8b1f1fb62d1a0bbc5090e860d1c4f688dd11ce1d7c0bb8605168d05de86d8c64823704a42638129031a014c0988d8f070e0e048b185e10e0e046c28c813d0a121d0c1a389ed074605dc2bf85830a5a)) (q (ReplayFast.packedGroup 6 0x2cdc2ab8afb24221d2c4a3910f13da16042858475154e2304591459f8ea20d6c35587df1322263c0bb813d062e45a44dd85d5054e0bdc57485f92136088c8834177967a1e2459b8aa70a1605dc46c90910f821a4c5968d2f033113f68ae808a85bf224c16f91092122134c8a7408b966e014c591855515f61d2c34d8b3901162a9c285812f05fe0c242bf8abf11b221e484882e30f7e0a743c3859e81172bec0298b230aaa15c40c08761157e495c238813325a22c5c59d84fd0f8e18843cb87b324e224a4045922a8d372bec59b8053164611d42aa869b0a162a9c3b0c1810b02472455f469b80a62c8c23a85550ae215f446e913102de040c9688a59193d014e0298ae88cdf0d1c632459f86ae0cca0abc12f0606055a249c185157d046e17f8e6880a7046c2cf8b3b09262cdc0298abf03022a9c0c28743166e2c2c65f869b137a1c1c337459f8f8e325208dc79d1672328459d811b166e065c0c8818716162a9c55f8c7b107232fc18289bf0a223dfc449882d0b3d046e59c8ca1167619ec2b880530a12046c55f8583030a060446e8761154d046e231846f023532fe1a0908899431e5c39782a4993f2afc0c08aa6992b19ec6ec4c6583022afa3b0cb0b18ca239c18285110eb21d0c3b0870718f6061c3f0912698f72c2c473874315aa0c1428887610e0e44c455f812b18ee0d1c0818fef07c62bea632c8e716160c1428887430ec21c1c632866f961615c4288814b166e06640d8907d15f619bc4938d69164531963e6892b0cde2c8c2bc8991131e061c55f8057167614743db4c578e66174c3be46878d0e08525e0c5cd178130be31c934a979b106c1e98392978312ec44090f30e392eee25d888121e61c625dcc5f900cd2ece339843880cf01a40f0806709f52e961fa8a4c974337fc82f401d845a1db200bc01d002e024a5cdc6b126e92e5e357937497230da402d818101c12e2e2e6905f09764b344234b858dfa0a8a2cbc0310b2e01da5c1c0a92202030c40e886096c3005c10e81c2839b0b540e64b4390ae218c597c1cb000e086252cc2ff251929362eb862e947f0d2497948f58e9623d251ec6dd0c6128ee74783d7201110462088460946b1094859480fa64201ea2cbd39b0335073686f886f039a165c151457b8a1218142bd880f0ebd28b65168fcd0d663f1a516c6b70d6a411a515c04f145300ac03b4a0b8b8613bc1c9889f109d27360b180928097145402549cb9fba0b547eb49c78ea20c5463d4451916e424422849c58e221d524dec511060a1d824ddc5230efd26e632d8d5d1201269e05080b2928b017c0f3809885cf1d2c173492b8ae214a63cb87b289a309fc4e786ec88a7243448988b7221e16042c1852909a21132228c45308a2135c8ed492791ba1d0c09783451fdd247601585bf084a23be1eb839291a723847044897868e05e23adc0dd0eb50a962b782a482f3424475181789113155c2c045ad89fe4a5a15bc4ff056d10be21785ac910f14047a6487d8d9a388241dc1a526ad1fde181917487c3143c1f047a58ae2479a3c2c5571bd91de6286920a8eef14048e547658c2a1dea398c6f308621bb232ec3990cba17fc28a8ca3020604543b292a702a91c3e27191de8dc30a24370469f868e1a4c195466ba2ba2c02292c58120d2149229ed1d90569004e460801289b704640b7444f868e3a2a0bcc17902f614e4846440f8ce6123c21d440d8ce6086c13f8234880b236422788b723250f2e311878286573a8c84887c10f8614e426d42df868e224c44b91252122443c94f908c857b0bf43c042b591b21602140d0d50b0104a610d827d046902763c487a4802705c42bc828106b6066415a8339057a15bc0b781211fe2101400982df068e027427f855320d24b4446c88b7212204a216fd15d110e2f3a094cb8917061a4c23787c309ae14d204ec56f17862f04397907d0cf62dda009c50b025615bc7f8816f0242101408183470612027462f84af05fa055416f81290aa641a447c90d311b2236c0b581691d464244307817b0f7e1f0425f804f0e921d1c1bd85cd00620cac38b8a350f0a004a16fd15d0e1d04a667882df19d21f042378128857b05c42bc828106b6066415a82bd0f3a15bc0b7812102263fc41e58887080a155c3c48ded0a6e1034857840e880b102c0688404881f2e2497a8b82881b26e45df89bb25ea1fdc5d9840b080b450c8f143cb8aae1e742b7816f02063fc4095850b1cea438446c88db11ba0bf417f8ea32122183c898870f02aa155c1a387891bda27b43e0817b02d605a43a487470d12013c20282df11f212fc38a837b00620cac6758a35247d0cae34986951476284216fccf10d2633a215ec55702e215e4140835b033215bc7f8816f056a0ce415e8bcb17821e246f684ff20d214dc46d92f50c1e2ee423f8778857b155c3ce856f02de040c7f8812b0a1639d487088d911b6237417e82ff1d46424430791310e1e28f451f815519fa33cc1a387891bda27b43e088f9097e05ec0b581690e921d1c3458715006248a215ac28102e215e41ad8199057a05c42bc835b033215bc7f8867506720cac39882df179e2f0c27f855320d2236c30782b485bf05c42bc835b03320cac39886750aae15bc0b7812102263fc46da84970eee27f446c88db2122183c3bc82b5110e234a15ac28b0ade05bc09081130206) (q (ReplayFast.packedGroup 6 0x24c627f893094ef0a6c2d985af0d561a4c35484a3209929d654089dd14c129a61c083850ade369252fc193132d292e1c0801b004a008c01089df25f6279a51bc19512f10db6059836d26ed286628088cc93bb12746c243df876611ac68483df0b86326a4dbc1870306265a4c5c19513550f9e2b9856507cd0a6e14d819513150a6e6898a4b13ba29f414d89b714ee142c4fe88d92122382451b882f143127766898a4b02a7054c6cb429b8536064453b429b853629ec0c0833913b910d61a081ac85370a6c53e8d13149610d451b893d82a635ea21ac3811b1e29d427f8d1314960d1495d429b853606044ee429b8702363c53a84351ed2236475190911a26292c8968347146e04f418b8d7b14be0d4c49e89c71c020a6c71a4a5f862e1f1c8b4935d0dd238ea08fc735023d14662b98d96822f142408b411f8a32047a21ac43514f211d423b8a6914be36344c54d138326262a684c50722cd28363368a0c90c722444314d078b820f5c4404cff84523252662c63925fd32a6654838125f5134e4fe84d3236932a628b8ca886cf1a4c1b347ad8f8e1eb2624c605127d2dee17f830116f50f2e0c38197079633142668191032a312267bc745068604d48154c4999ee2b7c67f806e912b312444a4cff8e8a0d0c09a902b153533de2b18aef0f92455a3f8c303025e1d141a287f0998b45742664c93832e01ba5f5c1870797065455943158ea20c541e54b7d8ea2188c18a878295e3040c63b44cd9062133486d8c92899b2bc40ca8cc519ee2fac67f830916f9047e08f84cc9a072fd47484cff831a2bc267ec13524b60b9a67bc18315e133d61a291d905fe44aa1e5c51d0fa60f2a679d0db1061081e0d281a3040d119627a874d23a901f6280838908ca0ecc03e4ae395ca11c45714ce98ab633a2678c74f0c221e0a675c4f920de02440e9909491df00c44774149804200940a4920e99d314042604ce5892210ea3d6c5710a2e4bec396913b229a1dec2eb918902461eb2654d2fb0e5a15a49739184994b3294235916c994b32a42338ca499bb44cc52c4cd38182207442a407982a200b403c4cbf91aa1a62440c03b1101073607d81cc994301448d24c9f809a072a0f5c1eb225113ce07d84f2993b15cc3f04b0b8bd62c2a64ac0411b3d323e0219230990713d43bd4c7b805610744774c65824a4eaa62bc41d162923ce479860c98931d147f7439d827a0e723fbc12f0fed2fd61a3832a97133a741eb9030967b46ec1d44b3b824e44ea337c66f1ed12ce62818b2f8e221d0c8c34b239bae1e7c6f545298ada19ec294412d809e04b40aa41178e22045a26ac30509aa3582203c735080d2bfe2b0847b086d26ee3138b228ed71d044dd41398272059e1ab817e811302240b347638e0e0ada111c22317ea060c57f42c38e5e164c8738c570ed61df2111c2c30ec633dc19c8cfd044632f467f42c38ec62cbc1118cff0fc20b0c0a68b8885872cbc66983470ec633dc25784cb19e241a42a988db0c1e312459c82c30026339259cc223236233fa3f2c12b060a1f923b1c19515fd12fe09290c68447088c57f42c3863e040c08c8b8902560b0a111c22316710b0e28584be84470b0c678818d1712142c4fe88dd2262236c30785571892060c5fa812b0672004c67e8ce5063e088c08184bf8982487c25f81550e0e33741c38762844731240c18bf5067233f418f879d0026323c0da828f046208e416782230bb619f2161c79d099633f40c182c317e92ce60ca8cf6966f147c8c04b2f83262bfa596c56d0cf647d2591c51f080523be2e188ee962f17bc31d8b2e842b437c86890a70b2a08520ffc1ff0c592c2e0e5931f0c0d2bee79e8f3307ae398a574cf9b07ae39e256ac03120b92afe19c8056954f174c33e49bf8e5e264618f9232931f18e4052898d816e25261b682189253017c9b947bf956e015c58347779aca291a09dc13b124119160d281a704cd17d61aa8e9a87e317d494c83f1075a145c3184617a0421d7480b44fd87121dda249c5cb26250d9e45b90911906135c3de434b8e8615ea0bbc50b13d9014e0298b0b0926022c59d805316160ce40bb408b80a62c2c4c8898f0636022c1a582a7228a0cc441781dd044e441c925408b95f6022c1b38aa686eb11d42c0436786ce2cdc0298b0b030a0c2455f436780a6065c5854177832e2cda045c053031e2c2a029c36702ee014c57d834501150d9e0bb93a302ee014c27e41ad8a1232720bbc05302ee2ce459e8789166e155c0d68abf0f7e2ba457d840d23b2191c9688b2311b202ec2838581162e118c85b9256835b06045538b3d00a62cdc2ab850b0afe23648488e090f7e2bea029c187157e26340298b3d068e0d9c59d874318a606444a18947154e44c4422851102560dd40d68d60876b121c1da436780a62cf40c38abf0f7e2bec8a089491132250c43d874b026a1e241a38991131e191c05d8191154e0bfc1b382e705c609bc0e2829d15d2086c19b82670c8a1e6456a831f036a185c10347bf905e2ba23c3c13524f21d8614e88f480a7014c59d869b8f92158c8ab40538d36014c591469b830e44f455f459f86ae4222292c47b079905de59e817715f60d1434d4177966e2cf42ab835b0a4a167c0bb4525868e2afc8d18d2f01762cb4292869308de19be22888d88b3f2cdc0c0866f157e167c1618b3a8d37) (ReplayFast.packedGroup 6 0x84011818913a6063c4eb82811a3227a2140c34513c2142495d4189823e022c18681891b2e452c33a41898eb20e042db85a71b1e1cfa08fc11f011602f414d80250036008401189e1135a06244f4828113a629f4141862502dd0a0e2ab85090afa236484882a723724522140c5570a1229f42be88dd11ce0e048d6906d13be1c1c684418983121f3c68c41899b2e4dc44e841798d26036a08fc11f053602f44f089e308de16cc04585090b5e1aa43498e431b2e27a42ab909723c1047e05e808b023e1d640c787e0823f0a6c05e89e301161d640bc87e10fb21a4c8a58d97135a006c01280230042274c181924f1c1d02f62b98c7514f2065c4eb808b13be140c3ce85b70eb2169c39f801b004a008c01080bd165e0d144e9882f13a102f600d802500460084180830513a60c344d6408b8116065408f80bd12b5047e04581950312047c4bc4189832e022a08fc189023e20bc4b44189811606240ca89708313022c0c485191315062604581911c12251c422894322620d0c09a89c905360de48af817b0a6605ac05f811f1296255c265805305fe14149178a5902b20ecc497411f832a022e045811f14be294a08fc08b017a272408f882f1445047e4f08a3923b220b42658997023e150c0b7818d0206270c6e88a58823f04d4511818d0436270c19b82ff0ec102f64db808b8116060c05e40e188a20ad205ec08b023e272414d80bd01c2062453783230d2611bc1c0869f1a062364535888925f629ca0c4c9c9023e022c05e829b01c216cc2d786a903120a040c98a548503119c2aa858111b2225c8ec80bb0446280c1418fa0831316cc2d786a9053603840c4828108ce15542c088d90d3e119c2aa858111b222dc95780bb23b228bc942806e85031a4c14d41898b6616bc35480e10536119c2aa85f50d2606242c088d9050e11448ec80bb148647fc51341898af20a6c233838107061f2c229903d209a03c424f8f010a3e1094937840081c30a6c2d985af13b6278c07086a90bea1a4c4f487cb01b50386012801b0042008c07089d313b60a6c4f184670bea28920bcc5b30b5e1aa2070c5b30b5e278c14d89db0d52119c2fa8693149619bc05d928513a1036e7218d96817b022c08f89c90536006c0128023004227746c98281062202f44ed89d908120ecc283828b01b6236446d88dd116e424445988ab1a6202ec07089d323fe2742070c9dd13b2141c2aa894f06f203844eb8e991c121e3c0bc8a4a81c30a2c1a68188817b0a6c4e4811f011627746c982810622064c05e80e1148e292451783b30a0e04d41a4874b01b6236475188c90a66419a070c11f1392022c4ee8d930d560a6c070832514ba28c42aa853c864b27746c992f711b247640c689b082f30e2432c40e1868e1a5434b83790a160c2462f86530b0628cc4a98a31128e236446d88dd081215541d99359112e113c45988ab0e8e02fc0b480e107bd02f64ee86ab02f2142c19280bd0b0623641a7889681c3038403883dd071612b21a7c0bb0e4d02f628583790d2e1a541a38c5f0b06194c46c88db11ba251c44b844f116622ac9ac80bf017a112c224852d02d21d1c4fd89f912a203841ef807114220e2c1ee43258256142c5238a490766036c46c8ea3116e464c05d872713ed05e60bc9137136505e64ee893d136a4bdc1a388d902f20a2c05d91ff135d0c464ee832503260c4452e8a470aaa0a242c04311a4120c44524432593ba0c92140c9dd1b260a6c3448281064b276c90489d8850327741408a5d0d12364c188832383262922188d2f705132fd446c428193ba364c14d819309961a244ee86ab05020a2445b88d901b63da42838a7485131a243558e2d1a0629d2140ca47149e38b49038f688117047c04589c884d709fc8ff40e19936170c2df8426811726141a7899d011606144c2829b08ce15541408985069e2674045829b08ce256c3ea855501c21a2413589710e960d248338539248a1f14192894712ae443c831426b88ce0c44904898081c30a241a68021004603840c4c26b0faa16bc010924524860c8c0f0408b8536119c011802112f206244ad80e1011626ac44488d912d209fc8ec8bf5240625c2045c46707024bec3e3808b224e1c1c4b24189853625e42bb84670aaa160446c90910312365c4d5434f853626141a789ab0beb15549c7434f85362614233857907024bec0458a77069e1f2c4bc434f8d26340c4b4859f12b5047e4e48a41023e004c4ad411f94820a6c1c284b31bbe26ac08f89570a16350c4bc89fd11b242443c4834f0bea25c45f086e11339350e1c284b31bbe047c4ab850b135627f446c9091031317d47048970823f26ac2bb8381031235ec4bc89710e960d144f684ff023e014a63acd9713d12f86349874b0f7929060c1829b07020e142d985af1b6a29a42b786a9086e004c07580f508c6278c4ec83b325ee236445b90910a6a27441a08be0944b1d2c4eb89e314960d143498c751ed127968488e08939326940c689a5032a2a2c0c189e5139228944178a409a3319d46cb4a4186122902633ca810e222a4a533c71114cd29f6233895b1b6a276a312c103024a319c4ef4499832a0e0400d83830042146c312849914f9344e4f0805714d934260928e469767125c5d945678ace36ba53ec09307f929ee3888a4e94f3144c264462587020e0c28d84990c49)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19e499a411da0020d847ef4089823a02220bcc79d02f20f2a43bc80910ed15de38391ae84c7086c2bb817f04d2098c27384f90d4229040334a5f8a9a0cca52ec6b31f59294e2a1854d086d26ee24780911375290e230808a82370d1428583651486046a51bca371822292e0c18052948714ac8fe4a41941a054a51bca41146e3382520c7a31a6a0c245d48a39831a014a3d1c19500a50bc61a9830f02820bc43d18c3521f928de4178cae90eb02ac196452f90ea14bc8fc4a338156153a518c47125ed28be20f866e944f01442f592b4944b1e5c19b49f9870a27e2511c5410159286e3f5827694230f5c4c64265939e0992505c81d10d511661c1838508b2022a245c383070a022c245913e94071a8430986f28eaf138c64147258ab21d5a2b4c5690f261c943d849fb994a32e46568471194d27e61c189f90115273e351808b139d27e6245845a85f31d4417c49f789da13ac17a462b8bb218aa400d2811002358a4f5cad908ea2b42178c2a703b60bc24f4c2af0e0927761a2926a93af47948a986c093a7156c3c483050e861c448bc90ca89a7424488784d286f344c41bc810302ad253e4a78b7b1921022618e808893a315c483e49cd852645cc87349c39b66394c45049b78d5a4dd24dac5c9006e0e4a4d9c9b316ca3a545b649b3936630f41818c5893670bfc74a8c4a9363375440240b387b202cc41e8a28935f1c7c382498d80563f824c5c5d903ea18b24b4c5d903ea18aa16ec2dd04e9175627385d522a1006600c80968bab17543c1496584be3e1a4a9cda9011525468758274929f0c145bd8b708cb71ac431b84250cb5252e21280b283ab1524258853f15521eac1f6843a833b01540ce90df03aa166499f4945902a21da49ec859266124c610a880c905317bc414492ba1a2084248fc7f3268923d631d898c91e301040fb89cc837f229c40b80b8837706fc0dd8830835706ac6ce88d38a964ca4259488b85aa30f2444c6df0cf92206021922a8fb317142f586088fab174c36d862c848717cc12144ad87ae12b2259c53f02dd06ae0d58dbb0a9614fc9b38336875f4d4c4278843075d06ae6de81ab1b720d8c48f87d8848712d425985d3249106ae0d58dad04861f523e8c6bf04e91d760278076835712c43ec8849101206ac2e885cf0b8a36fc6e58dc325f2359c6a8803500a201dc03983c702a249046cc41ab8faa06ac12487d91b7a211c445875c83571f646de8847111606ac3aed0e51b7106ae3ec81ab1b7e00f46c38ba11b8e092c3ea41ab9096235c4248809102a06ac2588d67006a1f443ae8d5100a201dc1e383a9082e02e23aec4b509624be46e185eb1112370444083c70c12182c35c87590eba37346e28dcb0f524ea2440c549096214fc44048899b7a152c258853f07de0ea491284311b96371411b87b50f3e13323e8c043008e35446cc80510fa1220638d83a88fb310fc6b347d58a960cd23e8c02f02a24e7c82f47cf8bde35e490986988f9735e43e2c855103a030a3c7c6eb094d1d862588c988eaf14045e84753912e236239dc5210122398234bc6971de640cc20f903a8e4f0f4c62b46e18a92116234bc6972096107477f46978836109477c466f9dba3b7c20d8eda8cb30f1c91846458c764d4c4008218865b0cb42a746258e221d4a2c3c3d70729158e1e58aed0caa2b9228cc6d725610b7e1a382de89cb00ec5e0403980722e2a256c03114150d562ad835482af14440ab44998f8e32a203ec55900f9114e2e48bcc88a346449ad444f8aaa24c2225c22d215111260c88498882b01b456a43e78b9a22021efc041128902ae055841487bb1a54256438b8c8a27aa1bcc12f274907b62b481ec86ab140c61d43518a0a1cea1a7c13511e90c962ac925e8647141c7ed43118a16458217dc12517d10ad62b7856b11450a1e143829ba54a124a143c035083e02ca140c5cd177508162338b3083b3417c2c6933e831f2064406415384f243ea06dc1b5063a081205ed04720961ab4826408b81b602f4045819705010526388805281b7063c06d8a3714a5036e0c780db017a05c40458149151e015c536856f0e86314c4a188e709b61d640cc89c31b6a29a46cd92948293063c05e808b00ae06440ca80bd02e2022c3ac8a790aca15cc2db85af02a620bc3ab8149130a161c1c08385086d054e06d80bd0116289c4d789c51435036e05e808b01b6054c28c81d90672294a0ecce9f03b22afc50b42838ce224aa0ecc79724f905e62b1879706a1036e0c7879701b60f9c54440db8b6616bc354817901160a6c34980db0eb232746cb4179817a022c0ec82830b6616bc3548179032e2a220bcc17905350a0e05e808b0fa20a060ec8a5e831f02f419c808a83131d0c46640bd817a06141408189017a15dc6cb8a8f0116063c4e1851114a60c141418a390e8a0a1c15a8a7f11a6432a15ac5771b2e2a3c1c0856b099e1c1c46988f0850f270c51c874514a60c14547810324e60a1a141c08b0312063c14089c314a60c1405e85771b2e2a3c0a2835523460a0c08188ff050f049453f42838506132427282a70662094417d42838eb2006c2db85a70e7e0a9c41790db03860b32140c1870179062605e8185031202f20c7c181017906260c485770116365c0c189ab035a0d144b090db12e106260c18978823f299c53040bd811602f408f80250036) (ReplayFast.packedGroup 6 0x1e74342861b0bb6177491e9021201202ac0cd854f10820cbc4378fd90dfa0d1415040838aca38c4719863f021e020c2ef8685144a449a041cf991eda0f2c3ce86850bba020a087c25504ae21d424391dc812700240c3810101120a147d9856511361aac0c8901d021e024c08e81391eda15440fb81e503f240247478f87202e17240288a3b16162dd445d8be282733bb480e82851f661aac9a68492821f40747d98f9905ba238a049ce311c6621d4220809281130a147d986ab04363e64044827310ca031686888231dd9022610d82851f6602248bf811d210e03143cc901d0cda09940f2823081130a142b2889b011104262a89008820300247198e3114d61e9434185632039024e12a82571e5e407c3588092818b3e6432688e3046621740f281f903ee430c7c3901709de3a3a049c257049e407c7c386370f9d022610d81b50ca20cfc7cc8f6d010740242e881af007a210417590d11e5e4184130863b203d00a6168804d028e075c1e18f8700d608040f990171eda469442788431c3100260048183005220bc57540298052002471881850112020c037408986ae40047188089010709fc0414089868a3232041c35722fe29bc53492ab11861e641568651242a098a014c0090052060c69784a2805300240c18c11094611040b88a6906ae04e406f821b0a8605fc7978f9902864a04054865110ba2184858881d018a000402780551d1e3e1c0f78093202e06d410b8f6c80130024014808305163ecc080810901120d4c187811c8113042408080290516043c14182f924663f7c0c6862309961ccc14c9311201202245cf42f9863e0a0a179d0d110450a0e656818d16623f7c1b2889305064764646428384364d94140c2bf040f0acc346410f8052304c5f98be7050604a46128a611935042608080291802042462a8b7d09ce271a084c28b031a2e4c3ac8fb30d5638bc66881350e9631543118277202e21a43f3860d078e143c10392590aa223347b685e90b8a181a080c10106a64004084810e840f402451d83d101e24042087c82f17cd04060808029021e3f7c0c68b87178e0bfc67c410f82020bf408782811949043e0148c23031a22545ac4101993a300204ec41f083a0ee2044c2ff0111020e0048193005338cc0878199158200a41a9900122fe042418b852322d235ec6788619186d00a6560810f033200a4656900118ea2b5c193921d244226ec1db8a8d2012020c044cce30e72336a041c3270c46081c91091d91266020c5368a7d1961020e90e8327244226ec3a684f509f2188c1038523197a0464080808916f6020c37986ed094219344ea809d151e009a140c1350e9639c2087c34d20022b04179834915f904261a38c9c805309fc57540099c6630440048eed043604a49b28f990bbe02944118861102a02bc0148033005600dc7a88e8f2012394c0e992a107e60ad48938b6c8013043c7d982f903322b5c5608009200232b41ce8313023a3272004cfb315ae304410d8f99094611040048f2f04c2096c80f8f870c76438c2f78b4310ba2244861828126a61adc65440098296128c22080a9250221744308825103a030c0008009009e3a3c0b081091ea10be60878c1104360d341bb833125924d9a09ecba91ed9043e608821b094609ec0cc84db200245fc9648caf01ae0374122810f195a0d1c09e8c9d062e0be2087c9e1021e05ba657cc1109b6421c2a6821b200209ec7cc84a308823cbc9d080a92502091c4308f87103a0154062882f195b0d1c88b44db8946092412593a10a82136a654d0111d1e02442534c119c6238cc3d28c10994f4c1c7c34be9a0122fa47764bbd88e62c92251cb3f094640448b58b24917704ac18288ba973f2eac5de8b9e98d331a463e4ca599c6015c67c4c9d9a16015c68f4c9b8c9a19c404e8c2499333db421f8eec990739145564c759682316655f8b2498231a0c608901c877340741dc9008813b157404e4c119822133262bc2552001313e068884926be3cba48fd2ef0bbe3e6497e80a5123e407a61dc0a5129202ba61acbab16b2015c5e34c11998219546584a75869241d2297c46d0a1e1d2c34983b30a5d1fde3fb8942912b2fcc53a8894841306d41488208912b04bc182889506c9289615d8a2497d3109480e4bd1905e088a5e6c34919f90a062f78698807700ec1404bc188b237a24dbc5bf136d161e2e18586850f0284143451981da14625ddc6b320e528561b98a1494df0e0c5374ba9805e085a4dac425136927a63cc89e8935f1d344d745d589f21752229c03108a50f7605f83dc972303945c843f18b420fc2232c74f08c90b0e18f82c297430c041828b4e97170ab465a4a6f8b4e16dc5374a4387060e145214b6b8a0e15fa598cb3116d52dee10389cf04ba49424dfc7c7137d2dce3a7912121322dca5b6c4b1222242b25b2c45b01152cc617f8c468e171844379430b8616313a290c5210e152cbe33892b695db11c48b24ad5a2424c8a53ec15314ef1d3c3a68a0c94eb0d141a38bf2937713d431189bb19d529be4e78385249a022a474c60d256601ea17ac35905ea0aa490b47178b9a030c38b88e91035046e17f811a873b1d441ce42c7836a354c8ad82c6884309e42104a6b836a49ea2b0c561046e10f421d848d0f5529a61ab90868273037c09c4a67847e3e62530c9e51265231646284c09483)) (q (ReplayFast.packedGroup 6 0x229c40b90bd016e3cbc0528a66813b3a3c77680371eda174408680af102242c498a409b883a4c62026c2451e5d00a6776809d005240242a88c9700864bc47b691bb202e00d419d8849102a42f404d8f2f2022039c8f74029813a00a47d98eed009a042409c814684c7028499880550f8904e6355813920221b6c3649017203e2544131429581ce025a147c2bb1fb1098e2f38041006e42f4797805b01ce025c0f38f87015e356c13a4139806e04e404d8811101a42fc8688263202e170c1e8839284c71b1400e901f03fb3e640529344828f04243558eed00523ecc9a6813b9eda174401b905e82130134776809d001215e408492ef1f3204ec80880f1094d04ee052803701360844406901721a203cc9a2901e82133bb401b80090af23db40cd8849102a42f4797809b25ca404204dc13901710136776809d00520134808809b021203c480e85c91f6600dc0048579094204ec79790bd102e240c32d86a3203d04ee020805b25aa07ec04b4109809a40447768029013a08e4078901d084a2b9204dc04d20223bb480e84250b9200a47d98037013a00242bc84a701ce02e47978811101a205c85890d1120630bc32d8f99203e026c07990170d764c1c1298f8681e717cc079409ba0be3db2026ceed203a10942e480291f6600dc04e80090af238c471986bd042e02e480f8811101a42fc40c89b508d60f4480b85f30212026c09d804103f6063404c804d00b6051c797413b84721a8c4fd409b88c628545718985164208e402081fb0bb2026c31780970a46119409d4109996608e4079c1fb22f902767768e8f005602740799011021240242a880eb1e5e4e4c0fe410981e6404474780291f663bb4131901d051e1aac36d86c9202e042480f428f9dda00a47d98e8f01e6098c80e9011013a00ac0048579093e110414792ef1f320294057880d21a220649a2901f08ae3cbc148c04f01850a3e7768e8f00563db42e88c4f20bd0996776802b1eda174496d80b884c7404401580090af2172421280b91022203440b90bf1032240c477865b202e407c367849f0882115c797804f028f028406140f3813a3bb4747802b0052002423180f7030603cc0a390090aa207f44248815101202e40578471000e28a20fec43f1ed9051e35583d3083a302419c8d2d028e405c4798c7a828f188c62e40f381a234a204ec0291f663bb474780090af202740799011094e1b6c36486ab202e407c08490090aa23db40a1d34d067504269868f9900560f5c2e19343144e23dc7c388091456094479740f39f663bb439390090aa23db407686ab04ea4dbc43440ed828611d499e409d9dda3a3c0148fb3001240740a386ab013a404407690090aa23db49a6926881db0024747814700560e1c21285c9162a02e451d8817202e240c367865b203d0276776901d083e2b8c58a823907a60422014c09d0052323c804809d1dda03b401486e3202204e436e9017021a00dc1e885c3262d00a607686ab013a3bb40048579203a098c80880f30dae128480f8637051e3db4132900900862cf4619809b23de47c4148829703fa00a40378fdf2466253a147c1f30082026c04b806100b611842a0828582c205ba132ca351dd9098e80e813904ca039479780a104c6405c10890090aa20a1c7b6421187a20842132c139203a099480b8b1507a240240218b3d01360a445724283849a3cba132c13904c71b44978901f201200dc2e48217817243345cb40ed813a3bb40048579027a404409c80ec827b03cc25340ed81de050a04eceed013a03b480e828b0279084620e81d78b864c6209ece8f0dc6404436e901707b20a1456740ed8d563a3c004857901da404437486d7203e04f422084a103930a549ca413d8c6e405c2f38e8f027a40242a88f6d24d232fc420413d8bce16fc1eb891d114a23dc30440ed883e03b41458b1481db107c355802b07b20f4c80b90090da2154480f8f6d0c6e172c4dc409d801215e404e901101ea129a04eceed03ae043407690171d1e04f420e809d201215ac2ee8e5302dd04f601580b1102242c485f8c7b2012154409e410d814a028408640ed9d1e00ac00485790ba635d40f58f991f0e029402882112022129c24f80ed08823cbc06181c910350846004821108ea11c458d8c63051e32aa108ce8f0ba607ac7c38d751f3202940158009016220340a1821501d23cba0ebce8f1dda002480e814703ae03d480841d7a03a107c01580b9102242c485f8453201215442498f6c828f15e42539011083e050e5938477162904e620f841d203a323c804410f85e62032086ca671e5d040620f8425202203161f7900881130964797408382a20432004c009032a00240418089106209fc10d8fb31f321aac0628d48811320c42b2821b01124adc0809127264a08c2080ce311c6642b42ef8230812717e48be408984363e64044822f1dda3db405280350fe60842044cf9903224074471885d10c242c485f881501120f1c11b85651dda05bc4da82c52012410c554408981363a3c04492691ed902262a88eed20120294015894a810700240808197011201bc0048101011215947188e33012618fc041810f1f320cd43cb86850bba177c8048f6d251e0314420410f850a3ecc041811d0aca38c4719863f021e177c0fc8685247a1e5c519410f810640042b28f6d1c6238cc31f82850796) (ReplayFast.packedGroup 6 0x1ac403c808903f61764020800907ee025c7c385ef037e4c1479741bf80b60a5204bc3f700be17e404b84970c5904f61fb813c833b18e48678b42828f097c1298f2f1f3218e48558c2e811340747768f6d006a3ecc2e58009082e417c42088491096434440a89030fde42f45cd8088818300ac05089b1145501e603c81bf1d1e3ecc004841701824044776802b0172204440690c3100e43440ce81cb202e0f64514818b028d072e00481bf00f23ecc74780c11dda00ac20b80b91022430c40690d1033a073c7cc92ff0b2a074c7c380510395074e36285f30c7a097c0f4888f21161aa20e7c079001206fc7d98e8f01823bb40158417202202e440890c3101a43440ce86c5103208b412c844b1e5e03dc3ce804f01420f2c575818b08d6030a0ceceed1d1e407c9a98f8703fa407c808822d04a23cbc07b83cd088a2b9a060c009082e10c48048eed006202e4408880d102a430c85f880721a221ac4779017033a3e1c0289353203e03047cc81cda5fe16540e5419d8db63bb421890090346105c2fc81e90faa073c1e384790726022c2c785cd25fe40847cc8643220d01e60df8e8f1f66002420b901d1dda00ac05c8811101a205c40a88732186201c868890310d633147cc819d0872179403c8eed0056002420b80b9102e240c40688112186201c40a886b21a233147cc819d20221af498181cc80f3404480e901f0de22e5c9a989b70b22171c7c39017204217e40f482c1058a0aec3168fdf1ea23f641e3890500f1067620b81d3203e030640c802b04b23cbc02780a104a63e1c0e3819d00e609c4060812f02d20bfc1a187fa83a72e6c9a989b70b92171c7c39017201240842fc81e900920fb45268735244904767d9811d06ee01ba0dfce8f1f66002420b8f6d005e06fc7768265201202e42188811101a205480890b12186434443593150b1a163c9a0901f062e073612c82531e5e4cfc7c341bf9d1e3db40178009082e40749338849102a02e477641438f3a07d44c58969038642d41e387590e5e0114804902109ca3d420a0c02f26c22ea209ec6cf01e504264038074813b00c42e1875d25664d0a04dc6e907ee04f2041c205164d01369a187eb04e900a60a0802680133bb401483c70136402402685dd001222041f792f12022405c041809d1f3202941798fb30d7e09d443488650fce434410c858f0b2a1822041cf6d0136402400492f1202e3bb401483ef2022020c7d986bf0285020e2e28eed006a04349c340099dda00a4026809b201217740848049155202747cc80a51d1e020c7d982b500560f1c004901107da405c0578811037e170481081d302dd0276321822d23221a12004ce8f1dda020c7d9809b20120424554802b00520f1c004809d10d60bac05c847504e9020e04d900902122aa40248eed1d1e00ac02685dd045e070c63281e303e2020a084ceed1d1e00ac01483c70212326204ec02b0139062e0158101a17a20f43ae404d8136402401483c71dda40740c583ef00864bc408081cd202e407480886b91dda3db41978f87009a08e437a8cb2809b0a1c026432f8fb24b04249418b831640720e6c5e5065d020e09280831f0e3f7c15d8f51104207347ec418b81364024776802903160cfe2f28049065f0ad47f88aa885d72044412808389720bec0928fdf01063d420c5ce8f00560f1c7b692690213212404ec815101235fc057409b8052026c1e3809d02123bb47d98313203a0cbc1fb90170b8600242bc818b1f32029419a8f2f01ce0bac80f934510ba1f9c9a14335806e42f440690d12501062e1fb83e90bbe01040d1864325de08b434284830d92070c8c889bf011602440fb89cd1fbe47cc4a7818a865f3bb48088327883a00dc16e80b90b1e170c406901721a2007418bd2ff1f310c4e1e381388213027404d8109203a0be62ef82f3845e3252084c09b00520f1c7768101021240441fb9017136a229448085c9001215e498c89b70142407c28c8f2e842302841084109936a229448085c926322e5c05280a10113407c0448f98813b026c776803700520f1c00485791eda174404e901d02123ecc16e901107ee405c19d88491096205446b90bd26863cbc80f80e705d71b2495842dd806e0a5e20e923b0171042677680290136027480e810d1eda17441e380090af238c47199319083a404437181091f320a5c80f863b21b2066a14bc519048e3cbc7c382151082066a084c22b0f4a3b3204ec037078e0404084409b9dda00a41e3809b1f663a3c01b809d202e170c0df8811217a02bc7978007014a01dc7cc880b04b2235c9a1901e837f1f9c403934300ee1d7480f814780a22594797409d9dda00a41e38e8f013a051c2318139203a177c0d18037001238c471986030db64bbc48f8f990ae202940578811101a42fc86892ff268a163c80f8393072a17cc2aa84ff1ed2236c46f860f121e1b040b7810309821c1c3d89173213a12144ce4147878e04e480e85df034600dc1c3901107fe107405c8811101a42fc86883930b1e173481092ff1f32190c977822d0d0a184c50b8292827300dc2128109837e26d204eceed006e3db40cd85971092001c715409b9dda00a47188e33013a042411785df01361b8c1c786810ae218fa04dc22f021a0e1c1e3901107fe026c36e81f50b9a0e3c8de872f20410426776803700520f1c80e8425136a))) (q (q (ReplayFast.packedGroup 6 0xa1e7de841d1db10a0e71c8e3f084a360203ec6030e0e01f2138ce971cae10947544265884a3ef2058cffd1aee02c2102c205179d087610e917a80c3017403090a084931efc588423f8a1a312211dc4a91431085e3a29182842b0d6411142059762015c5af41ff8e9647b470441fd91c226f20fac5030e22156c46241f199062a5a0f5c02f07b24e745d441db88ea2c1a0ecc22d2169020e0418b3e83af16ac0f041d38062161a0e7c36f220d072e8b9870520e1070e1c1838516c9025e04b8600837f07a41fb8041115106764318bba82cb13e4930415f80ba24820aec0511451051e2a183e482870b143be413b8bb243e208ec79324a631b2086c16502be13ea084c2b30e0903ee390865e8173176487a40b7827e05fa05ac3d70eb902ce02084e08163242c17b4003816a000c05c409d85f62aa204bc4e30ef502260be819880f3434458b402983b600a200ec3c7075500561eb809c8013007400a80790d96022411785df0c7a19fc04b901705f23a3c00484171dda043401582471f0e0144058843101664042058c009082e007400a8079011208bc17c8e8f0d96177c31e867f012e405c12381091f0d025e2f9814281133db403c8015003a002420b80891d1e03ec7cc8eed006a04ec40890b120be066c2e29009202e08041fa888e81133db400a801d00f21b2c004841701123e1c02880fb1f323bb409d80b71022203480b90c3100e08542e985f314523cbc1e3809703fe3f7a03cc01d002a407403c80b1202d042625690088163091c7c385eb04823e6431c8687050501e680e8015003a002436885f31dda01e44c580b1003a00541208f99014a002420b802b06d903ee00e8241002902c6747813d07ea10e204bc0510492400416b81c681130054123801c802b00740048417203e022404b82f91d1e00547c38eed021a00ac7029352802b005480b801d0112025c17c822f0012105c0f190b51dda402451d810d03ad005600e8089012e0be474785df045e407c004841703ea3bb40e190b5021a00ac02290091ea204747cc80151f0e0144058884f26a502c60cf837b113e1fa41cb80fb051e408200ac0970112007411785df03ea070c0228f51002a0be47478eed0056043436e8009082e091487681eb27023cbc18783c7009e3f7c05881510212204208ec097011200740fa8eed0dba0be47478009082e08fc2258f2f0ada455c51e83c7018102de00484171752047442440979eda407c00e8009082e02dc04b411d902a04ec77640b7803a02247b6901f0012105c11f8f2f04763e1c02a8eed021a00d405b8811101a206408e90090862404422280c2823b42c41d040979dda3e64086863b129204ea044d01f203a18dc00e8009082e022480b85e70d5a26dc47d90d111aa04740a38e8f03e6010404b8f9922024d1434c8f2f013e11045c8409783e6025a0a3d01f0012105c4db8901102a23ec86f814709de3e1a0a3c01d0012105c11d8f991dda029401580b6823b047480f413b806a42ea08ec009082e26dc47e90b11eda124c7764089a03a407c00e8009082e01e42ec8eed01123a3c67f8f99014a04ec9a24089803a3bb40048417005602240fa8097845220c203cd01d0012105c7b68eed006a01e4044c98f1f3101e67b68009003a40747768035082e08fc79780a1053602da00ecfb3012e40440a390170d7e047400e808900f2002420b8eed02ba3e64052810f016905762ef8041045a09640e18f2f03ce329a0a3c11d003a025c808808900f207ec4478eed078e0fd41939008823b3db40048417023a3e6477680350172204440690b121a2417c2c792fe823b007400484171dda00d405c88112162430c12c8f2f04a607647c3401da03e002420b8147012e407c08e801d0de602242ef80790082068c8088fb30d6e1164116844b03860b0c0fb8cc71fbe185c16291b0803b022403c8009082e00740a3cf990c763bb497f80a502770574430411d9eda025c8088fb3203e1adc00484171dda00d44a880b8812f02240048eed0862402401b8417012e3e64052810f016d025e03c8097023a407c09e90170112177c02080091dda10c48048037045a09640e18f2f03ce42f449e8f86823b022404b85df00f201040048eed0862402401b8433085a105c7188e33018a3e6411681c303ee0cb408e40c5814a23d204bc08900123bb42189009012e2044858813a812f025c80f808900123bb42189009006e105c85e80b71e5e02940a34097811200247768431201200dc20b813b1082212486f8815217a02dc7978007014a3e6412893391f0d02267d98009082e407404b90170d7616fc04490111dda06fc80f80c5033906fe2df89b7042e2404001815d902a02d20a3c2591f3103160a3901c8113407404b90170b7e3ecc35d808900f2002420b80c5203e05740cecf870bd606747cc8259260e3cba0aec1e71062094c11a40c5a03a002403c8089012e3bb40628fb3202e1aec20b89b711f6240448190df21a22054436815d1f0e4cc458b882904e63cbc7cc834518ad05760208009082e079c0df8f2f014202d2062c0790626031204bc089034601e400485d90eda07ec11a80970be604f4324843907024be45d285bb0e42101c28b9121057e1dfa04bc08900f207ec2ec8041001238c4719901f012e1bc421c92f907ea18b431883f102ba101a04bd01d1f66) (ReplayFast.packedGroup 6 0x1a1413d8776818b1124011c9530386022c1c2838b019e03140118a5b14ae293c5248711089e291c88f81288047033c0118129065e09e41648419023d0b26045838322aa112a13cc0cf018a008c094832f0592022c351845908c60c4446d8e5109fa09e48e142c9838629c420c89da84f3070c4a9838b0b6e169c39f87dd070240fc2128f02825301bc4a985a7018a16cc33e815302522582012c27900dd008e4a980c50046169c2d9867d12a601bc4d5912f1409008e4a980c514e6070c54a801b004a008c010832f157e279a08fc71113bd03161648dab0c9a105c045838100360e14889856f08fa1c6c23180c5089616dc0e185a712a61cfc2d7862907161f8c82b80cf09fa14242be88db0c1e047c5498a8114ca466c674411f8c0a2602062c4630b4e16bc0e186290716254c3f180cf09fa0e04266844b0a1213e408f901720723bec01b857d1bca237c48788370d1203145218f9f04aa40a41af8a7b14b513f64a985530aae2a0a225c1c31349033e4a98a7f151e265c0e18a8b01160e14225827d14da033c88e89f914c60c6454444f992a6181408f44cd92a6070c6338a908587022c24382c284fb070c6898a8a847b09f403741c38386112c11e85b30b4e13344a9867c899b070c260c12900dd08f624581c3847a070c04583b5132d08f60e1823d071625e4260832f12b5130628583470ca6317c4a387c10d121164521846301761d4c2c1423d847a255a1dac5650769070e11e89570982061c1c5897912b6254c04584c1068e04ac0e1847b00de16cc2d3867d02a625820e1c1c308b20e9405d8689135605ec3c48a008983265c1a6838b12f2128408d8970894320bc037447d81160e041c2856f252110a612c8234871709ec037423d83020644460823c846b08d4037436f81160e041c28afe847b022c2ba83811b1e35ec11e431187ca1602164c08b08fa0b0e3518458846f08dc037429986a643f20c9ccdd20d10446161834706c901be03791ab094101be088806f030206340c98ab3067244dc577411180de06040c6819309fe154c1b78ade80df064c27f855319e601bc5b892d1169a060c54d406f99e6064c260806f0236044456f411b89fe154c2bf88dd226223648488879068a1d2c08d87c28223060c4188cf3032613fc2a9857f11ba22ac46c90911d4613040378a09140e2f7c19c83470026225c164935922ee321c3a084d70a6e05ac0b4831f06220e2c0a88111190a11c48cc4111832613fc2a9857f11b2130403784b902220a64644869f04450e2e0c988f9243e1c1c8778c84862313fc2a9857f11ba44c446d88b306220e2c083804f125e1fb42388389102202bc21441119a06225c3448110898312e41ad89f48797237447388db1ca22364848919c86df4b4455941938326324c260836f03260654577436f832606541e5836f03250f2e2668193079620c44b389630996128427090db15bd13de84588b901761a245008712899b2fac0c944c1899a064c1e584c1138a2faa266c193032a0dbe0c88a9a83270dbc0c98aea86df06345754193899a2f9c1b7819300dd13360c18aea86df20c486d835b02e213e42668b79191a33dc66184f716f21cbc2828831063e0dbc17f84fc86df4574646834f06de0b9227ed15d191913e60378be716f228745108cf3191a138467b84a10996330a27bc4cb094113863c4850509520bfc5e681ff05ca30b432380590be20414083816b1ff64cfa26dcf7f105a31da173d0fd054e0c3c61c411b8a164aec09782ff02360b9c0ac833d255a4d4a260c18709821282269cc530eaa250c383913115e22282260c191032a065c5598a9b00de12b682187070ea9128e3fb8e08894312843d18cba894312845258be4894333cc645830914722dda202c3b308d6141c095840525ed11e613784790905124e5168fd320aa1afc826437786ee3efc7e486af1f950dde1bb86b90d663f3a1bbc3771f81120e6d386b70d7a414223cc6b50d7e4122232c0f50b121e3a230c78910b5115e2ab878905be1e82229c46906ce1a4c48686c088970e04889808a887f12146d844338caa47ec39240ed81da2c645de8b3e847b265c4b8895b00a60f9411e440788c619721f6c52b14e90d362658052822f040c092811700a509ee13d834d04364aac46183e9a6fe05ba0bfc3e909ee05fa1f4d08f016d0f962aa8553146d0f0e332907122421d921dccc5915810ede47f805287431414260439d98d22f6a1cbc7430f121c4449a90ca872b04d41a4913522810e3e55a805715ed0e2e285812b106a39d2151c9a7128a0a8a18dc6050ef22372167c63d0d510b269688c90842708e411a81c10425006600f8018844f0b3c48a823283bb0d3418d9145105e43f40ee8253249609441138a43220d063e0c780c2835306a40d182c886ef1ab47e142f386ee11d41794377975a11bc5d342cd8c42241a165c2cd0ff20b2a1b7c10324ed0d9e234836686db156427e431389d60c4a10bc303042d0d6601590bc868709fc59740b383ce02ca07dc74d01f50cbe2dc8a6e865b1e4c4d7432789d62dca17acffd05e90c5e521838a8627137c8f542fb81be022c90a42f98f3643da179c467176d0b0e1a382c285d717f437942df9266134c49d42c391260b7c75190910a5a14ac438429ba0d22efa14ac31f0e66187a147c4ff26c5099676c82651fa1)) (q (ReplayFast.packedGroup 6 0x84a102c543066d07f63a181fd236d07d60c88187081a128c51b87cd0fa607d460a8c1716aa0c1459c83450c4907d620684a3146e1f343e98579095a07d41a38205138a2ce41808b80840b081467b8ce683eb06541a382a7165607d459c810305fa0e442a244ad881a1f4c0ca8b2889471f4c2068195165206440c387cd0fa610342bc84a3182e12b410244a38322061c289855f081a134c5aa84a30c4b12845f744d3832206540c387d3081a15e426981f0890f121c35186248cb7061c0c88b1d15722a844be897b12fe132c02984e10c970bc457a41f59c9e07d41ae928a8c73436c579462f836a08e2316c51708710bae2fc82ea8c570a641944019a10600645e041b7836e08e2090c3451671044e0908113004d18a615781668bfb177c2fe462588be117427192368b370e7c21c429fa1a221bc14f82a1001e166c10c462180a209b49a943c38be60f0a30fc0550f95186e30d86b70d7a416230dd04b0d62413204cc3c7013118667b883d71ce5185e0298b0507122c1a309ce430d6a38f2241c0eb03311166586846f16110b363e38b7c85170a2c28f8621093a0b3450186690cc21162230c50908c111e61ab92a886ef0ddc23c86bb0905181e12b80b68bfb176437745f18c02059a2f4c5c307ae289a15bccb7056d172e1a7829d0b0d0a6e8cd88f88267128411185cb16b6476446c838b172a0f8c099829a8b97060c55545c7928621ec266429b9796132c14d45bf9a960ce461345bb8af20f8a2dcc74d0e9e09f40e187b48913249c834401b8f92006a037c48900dd087610e806e881f103c03743e987d201ba113c22700dd0b2e165806e8397072c0374209841201ba1a1c34300dd09ae135806e87230e4403745b794d601ba210c42100dd15862b0806e88931124037443f887e01ba185c30b00dd16ce534806e8b5f46a403740db81b601ba1c1c38300dd169e5d9806e8b3f2cb403745298a5201ba197c32f00dd16565ab806e881b10340374591a6ca01ba2c7c8c300dd1636955806e82a7054c0374317862e01ba2c3d27900dd15b6637806e8ad3354c0374567907601ba2b1d0a300dd1566844806e8387070c03745278cce01ba117c22f00dd06de0db806e845b08b40374229845201ba115c22b00dd087e10f806e836b06d403745198cc601ba13fc27f00dd145e339806e847308e403745158cf201ba218c67700dd06e60dc806e838307040374231846201ba110c22100dd0b1e163806e854b0a94037439f8cf601ba00dc9190abe144c89d872d25f615a428a910b0b26011c3ca84312462006c1cf4515a5ce1cdc6d9450d8e5a4bec97389c287c70e2c26883e3032a0644555899b13322c3c265869b00a62d1c0c38ac309c2088c86d8ad887c70e2c2868b0f168a13440c3819115862aac1a387551efe2b64383882d18ee040c1f18cf7044514360ca84d08427084c0374503a2ba088a27ec9c509a6014a268c38b09a22f1427e8c2100de34742818bd105fe1e1a281c4d1178a13f46108d1d150a2a1c6a384a1044633dc6a284cb09c234f227ec183167d13e62cf806e89a3063459f44cd868a4ae2264c38b1805122e1df8780891304643978690890317e4315447d8ae21ed203cd0df00f10f0e32481668037006c1e142138036084a0bfc01b02fd035600d80d48163006c05841cb8036072a08ec01b0239073e00d81ce88b3006c8b84029803600a205bc01b016d112e00d8ad48893006c53b443f8036290217ac01b05e90c9e00d832685e3006c17843bf803644821c2c01b242d0e0e00d8a0c8703006c8b7437380361eb2149c01b052504fe00d813e86df006c59d432f8036134218cc01b077d0c4600d910c8593006c48542c3803631b213ec01b22e509ee00d87b684f3006c883423380362132093c01b024d086e00d9098842f006c84d41c3803641c20b3c01b0b75009e00d8026829346dc93a82168253086c037411f878e18b206fc82b1619020e041916b01be11bc59240dfa2d62c82067c67100dd03161b9806e812b08cc037408b9eea3de43d48f7a80470bfc1a74021a10e01ba00dc95300360cbc1c580230702363c0108a7903310086245801b819e0e2c06281c3011616cc2d785a70cfa006c010862901be291c52d8a4914aa11cc30286552082025482940df8036008406780c500460e046c7856b14f2060c13e8339135a276429389e2812b12243f140218046070c21f808a8037008c1c08d8f004629e4067838b0046070c3f184c90046070c1c0801b0b5e169c0108515012a03b431484a7208e40cc0948ea0819f0e2c011808b0702159c53c91130332037c01183810116444c1c5856714f2066426484e702cd03160e189c880470314011819512a6047c4d540c58116008c06281950322006c01085650c9602542d385af019e070c31485b712a61cfc1c090571d5640fc094c3d713010316062835b12a6070c06787da823f070c0a489a4818b254c062838b14b503161c580c5038629ec52b40cf8586008a062c0c5019e0e2c52440cf86de008a062c417018a047c1c580ce823f169c4a985b30cfa008c04583850902420422c824d0851033e0e18a57149e291c18c8a54818b008c0e1808b090e116434480c5019e1f5c52b8a4f148e474448b8624819f03140458023090e105c2db81c30b4e254c39f83810b6640fc827841b20b6) (q (ReplayFast.packedGroup 6 0x2c42588aa9057e4462073c0b101ce12c415c81c1a2322aa2073c54b041e039c0e0429f849e08d20e0c4b101622aa42a582a5071612c40588aa90a9213ac29f84df03aa10ec2078781091a0702073c4b101622aa42a582a50716039c2a484eb0a7e137c0ea8ce50876103c3c0848d0fc600241b18b1281cf039c2a583971bce083e116833681cf12c40588aa90a961524275853f09be19343da80e71ba60e2c11481d5081e15843c081c18fc6384a073c53f02de06d41c5853f0c9a02c402484b11552152427584df01ce08a40ea8ce50ac21e0408c839504120662073c38b0a9614fc3da84b101622aa42a484eb09be37bc0ea843b081e1e0424687e281630de425982c5036a0f0c07380b1038237745918c6b084a35aa0e0c20f01ce02c40da838b09660b141bc81c1072231420e0c20f078e12cc15f82c50786039c05881c10c9a0d8c1b08e1b1c2e172411a839107024c6405082551b21083e1e384b3057e06d407380b103820e2c1e38c5b06c6386c09c8d728383380c09c8d6e81cf12cc16282bf0a9614fc3ce87b5045a06ac0738dfd1ade029419e892b1109039e2a584b305720b1429f87b5034612d40e181b5057e039c27584ed05ee0e2c0e08615072907061c584eb09be1e041ca40e78a9612cc162853f0f6a08b40d184b50386011427484df0bf210fa058c4b305720afc27584ed091627dc17b80b1049e06aa058c4eb09da12cc15f82b909160bdc16883c3038206d4162804506f20f1c0d1820f053e02c47088e0b1be61bf407382a104861bec706885f21c50a7e6f58ddd1b9e379c37e85cd053e0a846b5889d0df6029401b839310be107410c8def1bc218d444440b189660ae410784eb09da0afc24582f7036a0b1402283c7034613a426f84871c4a10fc10784eb09da0bdc4fb8549096e090c12d80ad0162112a243c4eb05a20e2c0d184b109be0d8c2478dfb1bee121c3c086d8890f13ac27682f713ee090c6fc825b0c76121a247c363053e1ff2245c8d3078607040da838b09660ae415f8045045a38946f38e0b1bee0d8c245888b1b6d122e25a84b70acd039e27484df08020fec073805f1c3d121e9858d8a8897386c6b98d571c52364401b80a5268a35543ae443d857210f221fc40107f6039c08c80b2887b152c1078336878712cc15c83978a9608a419b4395823226ca1c8c381084a38dc3cf8e1a870335cc3cf8d7c81cf152425b808101ce02b4013437986f2123424784910346152425a84e909d613b429f84df071610f41cf843f223206d408c82bf058a0ae41c884010f0202cc1c0439189d613b42fc861507030bdc3f189b31c250de62a4853f086d0dd602f811283bf077c30042eb88c6020c84180ec83eb27ac56b41f189c6139c035409783e207d430886a105d6025a0f8c71f0e5607c44e7870a83eb1ec40fa859286ab142c66e87088667214423c432f8caa18dc32b88d10d310c9e2aa8374862b25644b78d2f131108ee09a823a8627141c57640978e9e025a0d4c1a909150a2e3e3828a85eb00c42f442e786a60b9a166c55b072d0ac60d383c2843b035c10e429586a645fc10d833305f20ac40b341cb8862072a13ec4f1064d00a60d280288413051417a41fd86be3f1a0d0c50504120bfc1ca837d034213820fac793070107c61c0817984fa1eca090c1fd03ea04842b2889b032a061c206857903e205e45958ac7163e015c095850f16920ed418a8b3516060ecc11dc23b0a6614c453a427ba356014a11dc74b119a49620f8c565113606540c38191081a15e455781f115422a5c1da851d059a14345528a9d00a60ecc3a58135047649620fec1fd032a07d4206857915ba2b444ae805715b6147413d41fd832a061c55841f583fa15940fa8121032a226c3ac865b0a3a0ed40c38191052a2a5c55e850f07660c4c03e8ab4862707fc254834c852b07f42b281f50242065444d87590cb614741da8191052a2a941d9807d153a30b429984cb245e1404029429583fa15940fa8121032a226c3ac865b0a3a0ed42b9829516fa2b4c03ec75109960c3c029877f00fa1e0a14ac295130e262457c84e106990a5628783b3041225b45658623052a264418f844b06261c8c31f832e83fb15940fa8121032a226c3ac865b0a3a0ed40c38191081a2aec5518b210a1e0ecc0fe8af7041330b429981fe83fb2df456841f583fa1d2c0fa819509422c020fec1fd068e04840ca8565113607d432d91b5128e06540c38191081a15e40f88845068e04840ca850f02561c4c8bb80bb0a66121c46583b3166507f60ca838303eb04842b2889b032a061c0c8840d0af21d0c0f8830509fa2aec55c90a50293287c0294121825206442bc81f50722015c0ca87cd030e2b1c2bc81950fa6061c20681f102421e241c8857903ea015c1ad87d3030e144418284a3236e24fc4a18603226207f41aa837902921bfc31581c500da08220fec391094641e40fe44a3872204840fa857900ae061c1a28a1f06ab0a645f8412183ea15741c887430af2015c0c387110b12048418289d303fa0d541cb835f0c9a106c13f92df012a0b047e2412185322e840908b4e8723064414c87d30f9a061c0ca8391081a15e44d089a3133e2d240f88b010f1233d427082ff179a191c1378053038a02ec289873d2086099c39489ce872306543e98383830e2b12153c38304fe) (ReplayFast.packedGroup 6 0x2c4a03ec0d500b20ed4587851d00fa2bcc0c380e080fb03544ba82f080b32c241a6851d00b22c1c2b284a9028a2c4c05f81870fa6064455b889b01ae2c1428283b3245e01f457941458322037a02cc975081a051458480bf003601620a2c47b0322012c1d28b130f3a103405f8b0901aa14740c38b0f01c22bcc0a2830f0532094496141458f3a103405f8b0905ce1492070c19101ae2adc3c48c2d0692191c29980bb01c213dc84f8b050762143c91740e1956e30b429691d9126622f4416819101ae04ac2b28789160e19543d08707097e014c2828a1300a614141c384bb0c2e20fc0aa40bf817e2c3c349844116261e2458684590aae160407092f50bea236405d8447160e22dc8488be10a6a2bcc1a0814518622ada05fcb0f01aa128426580530882061c05f414580262c3205fcaf3156e2c4c616816b02d214dc299852d0f12191c2b2851d23b224cc92c9131026a1d2c4ba8973001a2c2434980bf0322035c282852f23f22c141d88443028a2c1c246814f0c9a054c566414f8f121e844eb87070c060fec201839b00da09f415e8158828b22c432a842b084e00dc85c90bc81ab0644025c05900962c4c3c480d716222adc0a28b0f030a1f6c2bc824920fe2c14566863906060d2411f404b9622035c0c38b0d009603543ee8157029e014a0abcb13162214444fe88dd11ce236484891d10d12236c72885570f121d0c38887a10ebe1934301827f0dd90166588811702ad006e00d819100b2014a0c2c04b02af016413d41458eb206140cc405981be2c4406b8145156e06640c28b0f0bda141418182e5069e2f348ec823b020e0164491882d20da24b437f807710ee13ca0a2c0df1622035c0c38b0d20d2237489881b115e64b740ab41178302064455b83391619037e34d87970b66066206acb13022e2c32025cb0d16262c3c02580530aae14241e5906880972c34025818106722ada025c56b01be1c1c5878b0d1626155c284897501ae04940e08af306960664582857f028a468c2ff804b11b2465c05d80d503b6481458441c18aae1d14181857b13262c142ff81da81bf0704029916301bd07065878b0d1626155c28488bf02060f2c2be8b0f161a44640ed40df8382035c28881250ad62c3c5898b0d1852133c06f8b05070e0c6c96741c196261c4413d41ab959e11c456b41898672301a0c2c187081a15e4090824882eb0694695831082e7090411b411981ae0bfc56540e781ae04bc0958ab481af16dc54c40118022035c25080e7156a0d1495d81ad09fe0d3456240e7823244641ad834708321e140b4816b02e62c04265805320d2340c46c889715ee2c04265805320d2237445588db0c1e13fc4f687490e8e135c3a083210a460b7c2ab80e702ea2bd42278577062505d605d868912d61e2400691a121ba1c1c57c87a1097a1a5405f865723ad05ce857827a81cf1e742bc87df01ce088c5a290af0699039e16f85570f12195419384750f42236429e870721222c048da83210ed5035e008857906b60662008c4a103022a741a292bb035a13fc1a68aac801b039c0c2800d06f600444d184cb00a6154c27f906925a2236c4b7860f0ec60c32008c1850672039a006c0e712aa07044c480d7017600349a88983141e422c4cd832312fd00364aa81c10022003406b80c3103e224405d818501ce0c244b785790b3a16641bd84ab06fe236446d88b322ba26a42ab8789119e05cc19586890d321aac009898305d6242206bc1c1131215d40c280e7061225bc4a684ab06fa035c0ba87410e86268c0c488d9112e07744bb418981ce142c4a6935120d227f42c1898300a626a4231831906e625fc23b899a82eb04ac28588cb1192251c46c87bd0a5639d206bc1c11312061409580e70a162534255837d0d1206ac46c93511cea41a44fe8583130614b402989a908c60f343ad817501ae0dbc41c8189134507060c280e70382075405d830912de0764344869304d6266a0e0c0e70a1623640e0858308d625fa0ecc18501ce0c244b7812b0a1612ac1be837f116e2fd4464844d12ee1d0c23789a32486266a0eac0e7030a142c255837d06fe10144bf81c1116e06ac22a41c1830a04ac073850b129a20b446c935120d2160c4c1840700a506ae0958ea311921eec389418581ce12ac1be837f12b206144c4838b12ee07044d485570f124bd44cd81ab12aa142c38481ff11b225bc45b91a3017622d42068982838313e44ac41ab830225620c2c959035606144bb41ab888225640d589a9038207540c0895483ab039c28584ab06fa34bc4b7874b05fe04bc26e887f066507061a28314835711044ac80e709560df40c089550a1607fc18a40e7932a06ac4ca80e71346070434d89a8838325344ca838b12ee039c4d1819112aa132c02981a105e225ba073c38b12ee07044aa80e71352265427e81aa838306444ca40e7932a07041c5897701ce25bc3a2830109560df4097851109ba21fc266829d19ee11e44ac40e7932a039c0e0c19112a9039e4ca838b12ee039c0d5c18712b1039e3aa87070616257a058c20f036a02c407381d9035612c4554843d2231039e058838b01ce1e742588aa90bca1524275853f09be075421d840f091a070416287810fc60bdc1508008838302c425881c085ef12d4258873f0c650a863cf8e3e81cf039c05884b1058a0702073c0e7041f))))) (q (q (q (ReplayFast.packedGroup 6 0xbf4231801915ae016c06b850b0b06236c4728e5111320d943dc82c10262274456e405b800a0e2c56682fd03020444558404d812608d400c8ee9009a3e142f7809b00b63cb499f80a1109e1ebc039405b800a016c478404d803201040498faf0d1200140f388a9037e0f1c1f7901303b240142e1804c81373ba404d884f0f5e03a479680a100e503a604980190136437c4328faf1fba0104344800500b609547ff836104e607640fd938c813717bc7ee934f1af23ffc12a8f2c8127006411480191f2e024c0f98e8d03c602347c240938c763ba4052821910ba2184861881501263a3407490d70716001480e80931d1a18ec00c8ee9014a086442e87e70b121bac987878f013640141e390130b86179c30587590fc103a60028001006600dc99c8f4f200a3e141f7892880e701cc00c40938c763ba4052821910c220540468f85048a0d64796408d8c8a02947744073815e000c01b8417261e401201dd10110c220541ac4019825208da00ac01915a5001611e8239002a3e140748f2d00aa3ebc00290191af2213c42a87af1012207401d86b7201a03c4746900d01d23cb407c8ee9014200ac51592e101860f1c22090d7093d00ee0748f2d000a40642f793051f5d00560748f2d1f5e03e477480a101e601cc00a8c630126404c01d8e8d031a0f7a01dc02b07ae40142a88417261100560798235049e3ffc0748f2d1f5e001480c80f91c4607940f481e703a23f748098e8d01ee088c00a846305b60b6401d900507b60f3c02485e5041e232491184d080e703cc04681e900e5023607480051eae0f1c7748f2d203203e46388445201a03c404640f39dd203a47968faf000a406407c86b703b240340f48093078e0fdc046c18b1d1901ce1e3800503b2404c7d780f9011e07940e88e8d1fba088c01dc03b06020c0c4078276807723a430682ff1435001600282e51f0900160748f2d00aa08e411a80051006437c0e382571ffe0b8416b8fd705663f72002c159007608d411c8ee901e23a340158faf0be603a4796805501f21d7403983c7027607e47ee81511e9e06c4002403b82b217cc03e80e901f2389471380f7047208d402080f303f6176432483c7011a02041f583f907ea02e41588759077e09e437b84fb0076088409f82c901f900162ec80e91e5a015407c82c50572406c7eb82d5038e213c4298855218a220c4048b85060e00143ac92e90eb907be13a8fae82b3404c0ac8e8d1f5e03a4796933121be219407887d1201906c61b082571ffd05660748f2d26622154404884f0f5e3ba411c802b014228ac50883c7200a435c2a840e981d6038c7468ee9005603a411a900d02b240141e981b082b3038c7468ee9005603a411a8159078e07bc80c862104f507be074842882b303a411a815901d208d411c8551082e3ba40718e8d201a3ebc13d86b700560a820d8c25104b23e14310901882b3096480c40f9849209bc0f780f9036205620f7c1ef200a03e474682e7203a404c37586d31f5e406400a80eb1e5907be07c815904fa07bc80982eb036306c411a427d84fa127480e855105f507be301815903de3cb412f891083df03e405d879081f309fc07882f502b2069413e900d0dde17e497881ef200a0b447748239046a107401b80410bfa093c128821f02ce0c5c1548f2d0dee03e41518fd685eb0564172c2530469056613e8f8502b23a3417a900525e209fc8098faf0bd61aac98282e485eb3e1417a901302b23a3417285c30bd6056474686ab2662215c46b860907a203c480642f585ce3e140e48faf1dd24034355841d006e4074366901905434c2413a8007153e21a20acc27d054205641e382f5200a154417b901307b2403480e82fb8dd608e217bc27d0aa24074373823885eb1aac17a83d320260b9c80642a180563ba20acc0510d5601dc40588d70542404c3ec8a2702b23dac2e0901b05820aec4e542eb8dce4072150c62105410b9e372901c85cb038c79642df83f207948098f850532057215ec25f1e590a8680c86cd20390a661e383d70756401213ec5a704fa0a64809907b25f10a660e48faf046a125c35586030dde0964796930704d909f60e48faf046a125c80e8e8d24ca486c35586cd04a240647c2921926a509ee1288f8484db094c7c2426b898e014a0bfc4eb02fd06ae0d58ad0849309fc7d7403b9e9e406c01d9004839b01440e6423f814a4e420cec19d220108ee7d58a5d1f6108962d485b50cfa01f2107c49b092a0eaa0ffc9e902cd077681d86bb2071076e5cc8c0719ae0c2469041d99f5e404c35a901883ab3c8c78e84bb1e09070635c86bf1f5d06260c48d208363094407b41858cde10745178fe482ff13a425a85f082b301441368ca082af055c35c86b31ef9055e7ba86ad1eed055629e852d07d9053e61a8baf06722d52018c627239d00b601680311d7105160158072822f07a424040e18f12195422940df827e0e1206cc61b1fa23f4c3578fc681ab001c2cb40bf8b9e174481b407d8346069c04a405983ce4de2025c05900a6132c58881170095016600d8b0d09fe154c2508af325a22adc0c0801b161a13fc2a984a115e64b4455b874b20d22364848804b01be2c4c95d91e506821a2402c858f0ca101664ba805901a6036417d8113171501664ba817f016e2c2411280bf04fe09a200dc97501aa01641da807d0036) (ReplayFast.packedGroup 6 0x2e8c60683090942337a05bc4a1044502ce025809b03222a84025809b0af2025c55c8b1d00ae02348df8b1481370e2c04b80170331025e1c5809703062c1204bc38b17f2026c265838b012e02246808553051e291496882f11991026e1c5809701120ce468240978716065458240178112053404d84ff20d2236475190910302025c2508bed068e063400b409ba35628e2039c073031a022404d83391571026e0c08073871601cc025819880e7022419c807303062d4a039c089013601cc0448cef0306303a04dc08919de060c8ae91ab17da1224605404b86ae45fc1ab85b30b1a163c2a682ad0ca2012c06f40979c1244b46074095863e0b1a049ce0905fe04bc2e34091a0223bb420e9008811b0d1c26d408982521084630408383fa409a03dc70913ca2362039c07b235601ca03dc711035a14242ab846106ba20ca039cb9d0e861c240bb89270682336409490fc80b709e43be4055878a077a026c2210461012e069876880632b2c026838b1596012c62380550672312c61e82230062313400991b11882040c19388d917ea225c34f86890176310c7ab8c3f243e311439692fb024648c44e840559596012c6238031189a15c44f8827f03062f4c19c8c4b0f8e12641458097188a30fc24b8c41241a113a026c18317a500c60188c4700970654565403195960e2c0268c3d00b62f4c20c8c4b006201545b181770e8e1d0438488d917ea3a8c38984cb188a448c0b486531276317c25785570252012c1408590809b0e2c1118c3d00b62f4c20c8c4b0aae27bc4f9801318820c9c32a8475068e4d5446c88db11ba115c02a853702d205ac5fa8897116644c45b1868b0d1e10ac213850b009a1c3401b84bb025a1fd202dc183159501560c68aca809b132c622404b8d12072405d812b13de27cc26081290c9a099c3d080690e0e1c5447691a1188630fc1a883dc80630e2c1a38c3c80373f8c7f684250cdd005e58f8b1925762bd200ac38b002d000600a804b06b600c4000400587161f6a000c005002a065c0268fff22fe006c2bc83e300024064094858d00423e5c38192e100aa09341238f2d1f0a0d1440040558002406404a81c120261764161404d8002406412582570469012e00280458716012a018c005002f048400d40158716013480e80012032001400a8017201a1b4c0188acd15ae2ac45688ad905120c9a018c0050002406480e8017201a1b4c00a81990fbe01bc3f04017800a00540cc804d203a118c00b80ed03ea020c018873a802f001400a8199009a407400090190daa1b348098017035606dc59e91bb200a014c30b83d11572340c58c40178002406480e86cd20261aac002819902960f1c00b804515ae0ee404888e91d1901161e3814b000a4c740488e8d11d20ce455e84671575005e0cc814b0a42012c56b8ab10672004456d87c715b900560c08005008a005411c80b31f0a010411a807d1dd205c40009019002e07ec809805504b23cb202ac0a100aa334c998401786d2005c3034015800240640028015034601040f98369002e092c05b4045800240640398e8d000a035c02680451e9e05bc0a8856b1fba014c554900509760b0480d40459dd23a340158001203201144088359015e3cb405282591f2d01160009019000a3a34774804d203a201c02286d5048e3e140ae83c708ca0222022c807008a040c7468ee9000a035c80e8001203208d402d90130d9a0afc7ee807b03d23e140ae83c7094e0226076900c80f71b3456680b902321d9c104405b900e430c74680012032001402d8acd15ae2b442aa850b0afe23748988a59194209b202dc6031d1a000480c81b905320b7c51582bd041501360009019000a105c02683c700b615bc7748003102242c4861880706763dac03d819901123a34060815d1e5a097c7c24089800a02cc7c285eb193e00144788fdd267e4d3c796817d1ffd01ee1e3814b00f60a14746405b8002406480e9013009a00142b780310d9a2b6456b887d222a014c83488df121e1b04231846f23162b4a026d01d00024064002856f00b61294026807382e608e202dc6d50da608e4316804da0f61eaa00cc0351592000a00ac00102e64062000c0150002016c7c24001803201cc7468041002a3ba4026900d000a000411481f31f2e0da403c880d000609fc0c8841703e90006774804d201a3ebc35b827510d2219c86187af2672000400380ae80e73ba4026900d003200ac0398f8501123ebc35b862105420f1c1e984170aa24012044c019045202347cb4073802a016e02d82451f5d016e00a826f00e50056774804d201a006434480051e5a0284222861f1f0a0054746804f17063e5c1148faf0d6e09d45058290802b068c02081e7002901360268e8d1dd200ac04982351f5e016c7ee838b000a022456683611ffe093c12a8f851e5a4d4c42c90bc81130e2c002804b00b63f741c5804d1d1a024c7d7846300321a241b092e11ffe026c0ec81e91f0a4d4c028884f10aa1ebc4048ee9000a0d640a28f2d0296022204dc0931f5e016c7ee83611ffe118c970901d071601347468019000a026c37281e91f0a4d4c028885510123ba40a2814b05fe08540cc409b81263ebc02d8fdd06c23ffc026829f041501ce128823480b70134746809300321a2402d81f903ca07647c2935321be21940f7405b88c64b84002838b159a)) (q (ReplayFast.packedGroup 6 0x32078c0f100190216042800c81a30344006407f80fe0032066c0cd00190326064800c818f031c00640e381c60032072c0e5001902c62a480b0830f13fc0c3402d805600b205fc5c5017d09ee13f823084ef0f1c1d34275878e0eb2139c3c7075109be1e38630802f100c00b426d87f6005a111c3fd002d084e1cc801683e3124400b41bf890a005a043c087002d023e04780168267185400b411b8c3a005a088c3f5002d03e61f980168103020400b40c1877a005a05bc51f002d01f603e8212816716ec26880c10222142c4fe88d9212202cc70480b68167134405980f88223063409940f989920ce408840c18166046c2df84d08167134407c80b30236309c2658c1f20d223648488e09018102ce268818d026602cc1848222829b384c6f783631c6103e6268811b037e132c07c84c9215e030208dc14d04da046c13784d10f92128411181f10b9509be0a6813302360c24281426da24e0f8c8d5811b067215c4383872f0536350208dc4c9029a04cc8d58c1f07c6046c281423d847a0032135c129066d043e1b18ee31d12043c7ca4205855a0812126c4e91ea909263138016848f005c24d800c831b0634006420f84a203de07b800c813b0274107800d01de08e2113c2ef05d9083e4409191191d07fe353816683e3088c09982ff060604420f7cae907a20f6473b410787fe005c0f781f1020e39f20f8c3d107b239ea0f7c3ff002e3efc73f83d31f6d0276554809d08a107b68298ea907ae40ea0e2c1f102ca1e020d6c21f046106767618ead26623aea0c4c18903590666997823081db059c10d80ec832f09e41df81fe832b3e3478d8fa51f4e06747d141918bee17cc22f40b189d202c46ed41878aa647020bdc1bb005105de2a381590e5a0a920b4ce671e6a0f5c79f4161822605ba0a4c4c51d1101ae35485fb00d5041e7da83d71f7d039e5ee8b4b06aa065a06dc401002d035e2b8854e8197098419840bb832a003204ac2390bb6092a049c0cb001901be36f8158800b0efc00240538bd64af2022c49d002d0056803841d1dd5004e77c8f3b20663dec05085d11ae1003600680150af2004c0224015802a0524006869b001a13e40cc8015029200340378ad6808b13e40cc4015801a1e5c049819101ae011428880150a520e7c88c82a50b1210e408181ed0e0e0e1c02984c3118e183c3ff892509a90056049819101ae003402283050a2215e400a83e3030e1e5c3a18095004245742c3834101ce0e3c14e82e310f221ec4918943233d025600687970fca1fc41d18ab48127024c27c800c81270664009c14d001900461cf8238801b00442508045009605840498ab5001a052420c81c4801b1284049896b00962ad4008814b01ce01140b0800d012a2bf438488d911b63a8c30780bb224605ec0b4817717ea1d243a384cb01b6014c38385ad08ae0adc08380130b920f741978af681771284049804b048e2ad204ac4a10126012c55a80110296039c02281610af200541f182470f12132c06d80530e0e156c04a8ea317ea1a7c0bd868915f202ec8428525002e10cc57b409582c2156c0498011094222f449983a10f42040c32a911915ed024e0088045009605841a28e090e96024c4a0894302ee0a7430788e7044e2b04107805303de156c28280951561089e008804502c238244a188e701260a740d0822681b700440a5804b0492410c0cc4011808a058400884a101ae064457e816100962b0406d8ad6849708e41b882308493092425085b7159509260298045034205820e2c38f060a071488c4247868e0112113c053041f052c16884cb024a0524327820e8013056400441c5820604941db41618b6e2b720a9c3bb002d036e0da831d185a14b43c491d9126604a40128153044e19340b087a101b61c1c0e282e90ad107ce59b801683df061c029819101ae00540a48ac303de0c1416688bf0caa040c88c8aba8303146c00b414983020e0c0c0819101ae07cc2508b0105fe0d3c14e8587169206840a4424588c611cc04d4181968207cc12280d700222d241358b4103e609140088b4901ae0604562855309fe4b4433542458296012c0cc418584b20934118410f821e08fa00dc185003506261c5818883b70e2c0ed4233871626ca10ac38b0905083e1c582ca841b0e2c656420b871629420ccc38b033108261c58bfa83fb0e2c66541f58716342a0f9c38b162107be1c58ab683c70e2c68741df87162ff20ecc38b199907461c58d1083930e2c66741c7871634520e0c38b0fc506fe1c58d24836f0e2c69041b18716346a0d6c38b1a4d06ae1c58d0c832f0e2c5ea418b87162e3a0c1c38b172505f61c58b7e82e70e2c3ee415987161f7a0a2c38b0fc104fe1c58c0482770e2c600413187162ffa097c38b180d04ae1c58b5082430e2c194411987163352088c38b1a4503f61c58d1e81f30e2c68b40f387163342076c2af066d037606e811281d312c405887aa81bf0e2c33a40d387fe005a05cc2330f61026e913801680470a740114097836a0832044c235046201ce2ef867c802f02240ca809700e61a6c58f84cb0172005c4be80530342192a044c0890096026a060c0b3044502260c18089002e03042db803106122f5a060c0b300e5005e04b80c10322005a060c5b716cd02e60ca8187157102ce1a9917f05e101ce04b804b016606540c6808900e6) (ReplayFast.packedGroup 6 0x2fc9c4401d801a09fc00e84a1025203142db91ab019608d41188aa90376024c06780f7008a056c092804102de0afc16281490efa06e2020c129046206ec0628543040a288c02082c28127031c0498161040a009a067c15f01ed032e10f817504690156006805503e902ce0c6818280d302ec0db405b96be0ce45e7405580ae03f2020c0271a56059402a401f8ae205e200ec01d04fe0314178827f018a03c400e80e3003e02cc0948221046a10841078175008204cc0e0814500b60afc4ff80ca803f09fc00f827f01e2007407181590252088413381e70083017413f80c5041e0884133937d0082016403482b72636037c088810d0549007607180f101da050c06784a1037204840d4801d1fe63b8c0b18fe8835301240d441639e56028413f8fa9006e1074984412182c604820dcc18d0465050e13f801e81db06a407880e303720a44099814304fe03140fd81bd046a177c07641bd801a080413f80c5045a02ac15481730ae616140de8310837309fc0d481fb03ce0a8c1168266835309fc10c41a38826058203ec04900fa16840dc85e3126e09b203ec04900fa06a449b87810b5613d402c80da80fb1cbc024807d01a6036c27a80c10e1e1e040e7821f002208d203ec04900fa03c4088407d83ce010402f81d70e460aec02481a300b209e4109875100fa087c3c180e9048e0604615825b0159075e0d4893703ad09b6034937901b506060c0826c84f71aac16742758d560ab20a3c6ab028d09be35582ca823f1aac08f42618d564daa059c2bd0165097635592e884ab1aac13740958d560252125c6ab04950226355808881631aac05840738d5601ca08bc6ab022d08963558224844309ec0594213854e02ca107c449016508061a180b2819f033c05941c58d560bca0e0c9cf016506b635586a8834b1aac85641958d562a9a0c2c6ab06d505fe355842e82ef1aac2d841758a3202ca0afc6df0165056e36480b282b31b1c05941458d8a02ca0a1c69d016504ce35080b2824b1b6c05940e98d560562035c6ab028901360fd8201047100a672e8f1d07ae3c82010c11b077d00462c4806e801b008407a800d01d20042006c02101ea0864010800d01ea007e0948234801b0084117818d0ade03d406280eb01e20134140827d050a003421685df0a4e08b426c81590b5e06d40b0801f00520b240358266803f007c06f816f02ea0b1415f81c504660522089cfbd1d060f5c7e640e9804208bc2cf82c52231013602681b5009a176411e8021050a003408f82ad01d617e40948266809b08f410c4021847a15bc02684370816446409980e9081a049431e802102b60314069808d8102044a010c04d14a6008420b80e9081a02ec092839f0a2a013488c8a530ade10dc205808d04ae098411880f7057e051c0ac8142828f17cc0fd811e811b040c05980bb031a0704010825d04ae09840468f891df23e7479d8931000504ce651804d809a4462092c061087103a60929119053a03a40268ca281d3049405980d9043208b4099937d01d104ce0628113223103e69be811280c7018c07c8194824b02ec02e859b0c5a0562032c15f00ca03da088c0b70265042681a8fbb0d7e40c207cc6bf0f19018e14c8ff4809b017403080490bba03142b78185009a03dc023812500c50186024823880bb08f400240438de6044200ec0bb02e500160d28595034a00740248231044206b410780490462069c117829f00864be415a827511460a8c0bf80f90022145c02e85730b1600140af816080bb05640a3401d841e010c2b58049009a08bc14f81ad018a463c013805d003a020202ec0c5009208e4117829f0022145c02e8919000a018202ec0490472145c02e8043045e01fc084814709960512084c0b3042612c4117829f023e09bc1f881770211083e11780490462095407b41a5809208bc0d28043041e08c20d2c22f053e0ad40b7804904620944117804d034a0dd407b429f8bba175c151423b8c7a1042073c0e717b508be02480f5043304a411841e185a208ec35f86b72029051e3988111892602ca084ce3b1be21adc721404980920cfa074c09301ed032e16081088093012488c82b904d5018e13a808102c1012605d8219001a051c11781e10bca068c10d8543036a037c02480e901960fc408880f700c6031c0b040cb8f2e07840ac8219001a051c117822d0166150c249829f01ee0fa4065429f8346020407184d902c1086602485e520f609d20f0c285053d059e31a8218815b06942ef81e1005202b4511854d0c8205bc0b382c505550b4611d900b0d6a403a166c2b904610b2e1968144811b11dc236804b1832074469c808d17690b1e12c80f6858703142b6862904d50af62d085a5054d0ade25b85490ed2009a159cea70d723a92156c5f3023d0aa637a80b2854b057c04c42a386ee1bbc059422382a606fc111428f8d262b82099c133051d0a862a0816e853f145c0a3401784da027400b429d8a2e1bc214dc04304e50a667d286b71fd500263558008812f009404b4045808a02ca148c6a30165064e27f819284ff09fc059428f818209b2145c15308bd0a2606880f68167012c05941f182a6116a006c1f1001906fe0df800c810f021c0064045808a0032047c08f00190206040800c850b125c0064281892a003213ec47f001903ae075800c81eb03d400640ef81de))) (q (q (ReplayFast.packedGroup 6 0x3dc77c8ea10056004400c8f7b0462000c3219047032a1e7400e903304620964002401d851a404200ccea1045a3e74052823f1022203486190d1039a4d147c4825f2099004600380f7046a096406c400781de03c4003400f8c06000c02182310c7a0afc8d88072800f3f1c77c800704720364825804903ae40cc82381390bb2051a003c00701c63cea003cef9000e41947bd40079df201241169033066a3e72001c05d0b8a00a40019389040200740038eeb1dce08bc772819b1082437c99882531d8d001e001802900ba171400e9389035e210442190df10ce4cc4003934704ae094c76440078b8a06bc42488092712080477b822f1de200f407880b51ca9000e00180f1000608bc014805d040203ac007800700220f5c5d4884121be094c2778f148023000c003822b01d608bc3018169045a0184086805d0b8a392472f8e650676211c00c90f107121c743ce8010800f00a4100805d000608bc075800f0b8a094c0178e491cb600d46b8800700a500be2e28ba9005e2124404817f00ee0144757400f8c06398c7998afb1d6a03540a04003805201742e28201003a000c01c833b006a2124404800f02fe030474e400f80520804115801d001e0b1c5c4400f8052017410080390676211c41385c51ae2003c01a801d0bba024c13b8047097203040858f52807300740608ef6800701741168643045600740d3809d007e01fc047808501c604342e2864d1d663cec798833b1ae201844238849013e003c0538f3921e22054013803900063c1c19280ff0e321bf4793403f8c86027402e85c5045a08ac326801d01c6012c05d818d1d663cec6ca8f31067635c40308841108e212404f8007001e029c0518f3921be43c440a803900063c1c211803f00de043404c83c907aa0c9402f87190e3a3c5c3c586f90f3a469429d813501cd01be0d3808c80bb190c02e809d00520804116801d00de3ddc7608f6f04a63d6c07280ab1e1d0396071805c80df03c402ec029040208b402e806f045e1864075825301c90406027818e81cb02ec006844101ca0f5c72c8e4b04c639aa072cf591d7e098c786406f80520804116801d00dd01760148201045a007402e806f81823dda02ec029045a08bc075805d04a601bc72c8e6f1c9639ac055c037127a42f2037c603082a01bc7568f0914223c32037c75d1006201486f87af217a067202ec2011ee239cc7888ec5006e0402014c22d045600740148f5f045e3d7402e8e6d07ae06fc05580eb045e3d7473683d7048e3d9c0308f651d7a36846d18f0b06b2204485f8d071e8a01bc0b6854e80df3d9c3d3806e80bb08ac014822d003a03c47af4029805208ac00e8ed100ba03c4726405d845600a400e8ed1045e3b3c1eb8597009e03ac75840298456180c0928029020e030402e402981ca08ac11780a1005203ac78e40298142001c301822b024a08bc09380eb0051049e115859701d63972092c22b006a007407280070142014c0788f1f04a23e0a072c5c51ae101863d48094803b04cc00e80610456190c11680e5013a3b3c7ae85c52712038c78e40e580c208b41158133024a118c0608ed71ec63a040a0800703d5030611582c680c304cc00e8127018201847dc40c184520904092812708c6180c77e81570b8a4e246b88f41000e03940f5829c803b180c1c3846307a2034c077801d024e04cc2e183d105ba3b5200ec3d10b8604cc092822b05ba3b5c099822d0456170c1e88181070e118c30180c10039060676c8f67006a0a5a00ec22b07a20e1c231860304b208440c08185003908460998ed904223c920c0c1530302032a060c0c1002e060405b806a818303040a9801c813b02742ee81bc82ff35fc6b8409b8bba05fc104809a803b09ec00e426f84ea00720a3c1470039018e031801c8213042400e40bd817a007206cc0d900390986137801c823f047c00e400d803a003413041e183c20072147c28f003909ce00682728537003414d4277801a09da14ec2b30039005e006801684bb097400e425584aa007204ec00d0139025600e800d01290916122801c84970074006824a81130034044801c8013002400e40b1801a02c400e4073803a0034039415782ae00720eec1dd0039045e08b801c829f00340a74225803a003411240e181c2007214cc32700390a46309801c850b00341f24281801a0e7213fc00d1869071600681c5003909f61b3801c84f328fc00e41ad835a0072136c5f50039069600e800d034906560068195003902ae00680aa84b71a7c00e4233801a48aa0c2c01d001a06120bfc17f003905de00681770039088649c801c84274bd400e420fa32a0072104c01d001a4cda102c68b0039080635a801c83fb1a4c00e41f5801a339a0ebc6bb0039073e358801c8383195400e41bd801a246c00e41bb801a31aa0dcc00d175506ae0068d328353003469b418b801a2fba0bcc00d146d05d6006820882cb00346094163801a2e020b0c00d03f9057e0068ce282b700340fa41598d7a00720a4c6b700390516234801c828711cc00e41338d7e0072093c6b900390496359801c824311d400e41118d820072086c605003903f623b801c81db00340d540e9801a2da206fc00d0315033e0068bb0819b00345aa40cb81d20072035c06b0039031e361801c817f003460b4093801a196202ac0550275011606681268083) (ReplayFast.packedGroup 6 0x3a82000c04900020a84028802301762afc00082a113fe12cc2ba81b501ae008c005814300360e246408d8318f1006e0659032802b064408f4001800a008c05d8031007a05b406282bf007e05640a4800106c6006c00a841d00563f9a00ac02b1dc10006011816d017600040158014807f008c05d8031007a050c0b680c500863b3c20f803f1f71010e01180bb006200f40a1816d018a106c20e8ed5007f00ac122828b0826037201ec0050046024415f803d06c60a1a01ec9c1004500c6011800500623f1c0488363057e3fca018c017045a02ec0b680c50aea00c406587a70066153c20980d101f203da019c4e90dc100c60b680bb002e0314015c5df04121ea403585b905721a9c0e54017802e0014011802b06c60afc00d402b8062000200bc0171da1002e05d800b0f3a0022005c0230f3a032c0218129047a08c404480490c6a002c7f48ee31f2a00dc61d400b804600143ce80430016032c094823d046a4d7411882250bbe061410b82bb0efa053401c804906c63f5401585b7023d00c60118ee7084a400a00fc2990045005e01192931f81001605d818d0096001400b8007030604ac11e815500a605f200bc023024202ca002c023000a050c09080bb028a07440a9804b00aa02dc105846301a20a2c0f886a50a82007c02e8016803f008c05d8005028604840258055027605140e8846301a207c414586a70062007c4a3884522ee14e42968689065624cc352820b019606dc0e087a10e0e065c08d803f0ef900c62a481530aea02dc1a0820d0ab2297c3a88295044e032c2ea81f2803f008c0028121017605140e884630286034414586890f860b4c3a5806f00d100160028007a36208f409482cd0b0d001600391ab0009001e01980bb0196001c025803d003e04bc018805e8067008c00f80bb009600f405b80cb000e06dc0e0804703a206fc111809b2095001605d80cb000e012c01e801f029608f402b800503b606fc02381d103c642bc0ec401f8176012c00f803300e204c40e3830900ae0722038c0bb009600cc265803d8046002c0c44033803e46ac02580bb0262071c184915d0391007e01180bb09720e2400f80f101c6001c14d8f310196400c77780a10f3a01cc019888c803f02ec00f80710011007e0118389009602ec0a5803d042a08bc006844100e2032c79a8e97003e3bca038d2dd00e500f60118389097202ec01e8e9320663bbc03880cb00d61e74039810302a227fc7f1888d0eea1dbc052902f08fa000c0f7407380460e2402580bb110e381c45e813b23b201be8ae80f2807b012413b803d0bae17742f089ff046e08e423e8241019602f202fc04703bd01763cb85f3052641f413582af0385014606881f0808f008c3c4855d038202dc20480e104fa180c4588933084e1e841c387070eae036a018c023016e06fc111809b041d008e018802301da012c0ba80bb02b6063406f830922ba0582011c04b0046011c05d81648047011c01180bb031a06e2011c047006202ec0d4915d0b0e008c0af4047808e00c4028805d068e0c2462f865303ea251c3e0868903fa06ac06881bb004a3e8202ec051008e142c018834719de317c2578653128e4d643e0874703fa46ac0bc828520d2434c8d888d902d6040c44b818711f204b438b4051808e00c405f91ab02f201448ae818a80a34b740c9404780a2011c0c6915d02c501462bc8047031a03340a7815508c6071407e80e902a6092405b8016808f00c40c680ce806300c4025805100621284025818b0176059403d804680af08f402940318942011c02b91ab02f206842db803080af06340b880bb029e06e4265855702f213fc25092d102c5014e094835305f20222028c18d0199011e2508161009605d405d818d01be0c240ad400b8f3a07040b980510016011c70a8e131ff2014c77191ab1a7e05dc2b182331fd23d2c20e80391fe603d42b640538f3a0144005804702e607047fc80531c2638540da8057032a174c3cd864100721d8438040578f3a0144005804702e6014c7fb810d011e025a029c04b0501011e029804700161e74025818d04fe0bfc67c8c7d004a06d404a830a80a7011c005830500ae012c0c68b58808f011c005c053157e002c02e84a102310176029812102a9002e02983470532236c45988d9212204842ae81c104da1e1444b91b517ea115c29b816b0e921be4102842708560dec01b85cd015e204440688eb1032002c061405380a61e74094823d011210d417c405382421e740b9855d0096063409f8b5d025208f4285801101121e244ee81850b460a545fb40518f3a010a023c04b00a9010e065803f847a04a411280110ada06640c2821a807b011c139403982da0692017c109040240ba015ced91f263d247de80a507ce430440940218bb606f200ec5d30c7a08242f98571023a02e412e4011846a08e402482650d2e00440ee8ef32076073c81e8259027a007479a82710882007e050810106b1004611c804917d21a5c1328235018a004477f81d7039e070477d8f010bb217cc158801f003a06fc1c4826f04ba07e409b80fb06c606c200ec5f30c9206b2008c23900920a0c34b8235018a00dc212862f01d603c47a1827106b2013c40890c3100e00440f68076802339042ec80111f1617e408b8b61023e087c05b802102f62ee2008d33902ba09bc82c4005800e)) (q (ReplayFast.packedGroup 5 0x2c42ef8029006e35b47588ecf1c9a3b2c01c80a906f600b4027819f02ce3adc42e90bf100e1fb40e9810500e900de01a80eb01e200441178021011218f401482310162177c01d8f251b123c7472e8f1902e600e401b898d014a02dc0578f13102201f485f876f03aa074a01dc011006a08bc07580f100420224050803b101a43440b380cb1f2500ee0508359015e00dc73d40299f223c847698e7f00763f2a010c643045a00a40ca80211e423b4c0208f60806b004400180231f8e05cc01a8643005206547df40358eb2378c6f08185044a08c402485df1f6a00e410b8f47057601747e2401181960042011c035007e00c2008c0110045002e005805a80cb002c5b74005821e0012031c28f00450186041800480bf09e4011405d8016139202bc25b0009015690f802280a31024011404d8aaa008a023c363000901160058cec8087002c67d403f828a008a01ec143004500d609080228067002c6394031801634ea017c00b18fd00ae0058bc2804f002c5af401d80162e3200dc00b1791005e1a38004802b002c612401380162f72007c00b1835000e0df8001847a031400082890ae2000c04080e3034607c2000c00b0006012c0008289011e2f72001c23d0002012c0018239002615c400740138046050c11e80030472012400b816e801f002c0da8bdc8007008c00980010096050c11e801d001e005400d82770512009c0308002804f008c0a1822d004e3f0c7688fb51f1e0e341c480a517b202bc0f3880d00f23e0a013c005004607840a18363005e0e240718bd903ee018a007c0051f8e40448238363001e3fca00ac23d003a0052001c0230026050c11e823100063bd48228f730b9e00aa00ec4310bbe00c200ac0230c7a050c11e8013017603141048571002a09840ff401587d20014001825720163efc1af90248027008c11e80010096050c05d80c50aea180c01a80130d1217cc12e80150c9a18f4121801d041204441df87731226019488781b3115e08740688a31031a0dbc07b8c1d16b201b41f0836c802b08f40098015046a01341634013847a004c00dc0c5003604540918bc101920112009c01300370a84068845c8027008c0a1823d006a09dc01980150c0603142ba816d01a203dc03f804d03f602140d282310036004c3d38026802b08f401a80d1002900d62e985d90471000611e80008063008c0a182390462190c001824b032a16f47b98ef500574e240688f368003000410c40278aea00cc456845f09ea009c07f83c10395006e0118005028608e43268231018a1c1c0308095011640447e38ef9208e020c1b18035003a3fcc8268771049e09547c48203075e) (q (ReplayFast.packedGroup 3 0xc0268b6b11b222dc008400f8006003c008c3b300c5002e005818d0035002e0c68003001600ac02a81030096009c4ff8003007a0e8c0aa801c8017012c265800a800702ec11e81290022061411880890c7a000c04780e3010e0204056826680070044044863d0462177c024801f0006034c07580b10196002414880470072081c1104003802208c40c6804b0006008c00982150196006477c40138022022431e8231031a012c001826704d207a41a08065002600bc019804d18be0144109401f8096004432680030046008430180c7121a244c887801f002a015c0184021802200d411780eb01e2008411880890c7a) (ReplayFast.packedGroup 2 0x380bb047a00041178003001a15d406880530252032c11a823101120614352823b049a099c27184f500b2019c0f4800903ca001408940018096002c00a80010062000c01e80cb00be005c8e6804280170004005804b000600f40268b6b11b222dc0659011001e00440198025061201841a980448023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31749 : (runProg 6 (evenMask 217) (s31749,get4 s31749 0) p31749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h29 h63 h64 h70 h78 h80 h87 h90 h93 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s31749 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,(R (R Z7775 u64 64) u94 94),(R u1 Z3 1)⟩,⟨Z1034,(R Z4296 u20 20),Z1034,Z1034⟩,⟨Z1887,Z5272,Z1887,Z1887⟩,⟨Z2626,Z6540,Z2626,Z2626⟩⟩,⟨⟨Z174,Z3582,Z174,Z174⟩,⟨(R u87 Z1232 87),Z4680,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2080,(R Z5415 u20 20),Z2080,Z2080⟩,⟨Z2783,Z6826,Z2783,Z2783⟩⟩,⟨⟨(R Z455 u77 77),Z3816,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1420,(R Z4846 u8 8),Z1420,Z1420⟩,⟨(R u43 Z2244 43),Z5755,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2928 113),(R (R Z7035 u64 64) u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z4016 u8 8),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z4994,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z6098 u64 64) u70 70),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3102,(R Z7488 u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3412,(R (R Z7796 u64 64) u94 94),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),(R Z4351 u22 22),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1960,Z5303,Z1960,Z1960⟩,⟨Z2671,(R Z6584 u94 94),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z195 1),Z3635,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z4742 u8 8),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨Z2097,(R Z5470 u22 22),Z2097,Z2097⟩,⟨(R u87 Z2820 87),(R Z6873 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3854,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1455 90),(R Z4876 u8 8),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2277 107),Z5781,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2975,Z7113,Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4038 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,Z5025,Z1772,Z1772⟩,⟨(R u113 Z2506 113),Z6302,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3179 u64 64),(R Z7632 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,Z7833,(R u65 Z64 65)⟩,⟨(R u87 Z1178 87),Z4504,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1996,(R Z5355 u20 20),Z1996,Z1996⟩,⟨(R u113 Z2713 113),(R Z6700 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3710,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u90 Z1348 90),(R Z4779 u8 8),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2178,(R Z5499 u22 22),Z2178,Z2178⟩,⟨(R Z2861 u64 64),(R Z6940 u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z3882,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1572,(R Z4895 u8 8),Z1572,Z1572⟩,⟨(R u109 Z2315 109),Z5857,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2999,Z7167,Z2999,Z2999⟩⟩,⟨⟨(R u90 Z927 90),Z4103,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u107 Z1827 107),Z5044,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),Z6426,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),Z7674,(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3524,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1194 87),Z4600,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2048,(R Z5385 u20 20),Z2048,Z2048⟩,⟨Z2762,Z6742,Z2762,Z2762⟩⟩,⟨⟨Z348,Z3762,Z348,Z348⟩,⟨Z1371,(R (R Z4803 u8 8) u22 22),Z1371,Z1371⟩,⟨(R u107 Z2227 107),Z5681,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2881,(R Z6998 u70 70),Z2881,Z2881⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z3988 u8 8) u20 20),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1630,(R (R Z4937 u20 20) u22 22),Z1630,Z1630⟩,⟨(R u109 Z2357 109),(R Z6032 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3075 u64 64),Z7429,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z986,Z4236,Z986,Z986⟩,⟨Z1862,(R Z5212 u22 22),Z1862,Z1862⟩,⟨(R u113 Z2556 113),Z6470,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3315 u127 127),(R Z7747 u64 64),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R (R Z7781 u64 64) u94 94),(R u1 Z9 1)⟩,⟨Z1038,(R Z4323 u22 22),Z1038,Z1038⟩,⟨(R u45 Z1892 45),Z5277,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2651 u20 20),Z6552,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z181,Z3601,Z181,Z181⟩,⟨(R u87 Z1236 87),Z4696,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2084,(R Z5447 u22 22),Z2084,Z2084⟩,⟨Z2787,(R Z6847 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3823,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1440 90),(R Z4861 u8 8),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2248 43),Z5762,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2947,Z7068,Z2947,Z2947⟩⟩,⟨⟨(R u80 Z809 80),(R Z4023 u8 8),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1742,Z4998,Z1742,Z1742⟩,⟨(R u80 Z2481 80),Z6124,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z7556 u64 64),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3418,(R Z7811 u64 64),Z35⟩,⟨Z1122,Z4473,Z1122,Z1122⟩,⟨Z1965,(R (R Z5315 u20 20) u22 22),Z1965,Z1965⟩,⟨Z2675,(R Z6590 u94 94),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z206 1),Z3653,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1283 90),(R Z4746 u8 8),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5476 u22 22),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2834 u127 127),(R Z6880 u64 64),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z512,Z3861,Z512,Z512⟩,⟨Z1464,(R Z4880 u8 8),Z1464,Z1464⟩,⟨(R u45 Z2299 45),Z5789,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2982 90),Z7130,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4043 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1779,Z5030,Z1779,Z1779⟩,⟨(R u113 Z2510 113),Z6340,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3195,(R Z7651 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,Z7837,(R u65 Z71 65)⟩,⟨(R u87 Z1182 87),Z4560,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2012,(R Z5359 u20 20),Z2012,Z2012⟩,⟨(R u113 Z2720 113),(R Z6713 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z330,Z3716,Z330,Z330⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R (R Z4784 u8 8) u20 20) u22 22),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2203,Z5663,Z2203,Z2203⟩,⟨Z2869,(R Z6951 u70 70),Z2869,Z2869⟩⟩,⟨⟨Z559,Z3886,Z559,Z559⟩,⟨(R u63 Z1591 63),(R Z4901 u8 8),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u109 Z2322 109),Z5866,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7237 u64 64),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z4112,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1840,Z5049,Z1840,Z1840⟩,⟨(R u49 Z2528 49),Z6440,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3302,Z7678,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3547,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1198 87),Z4624,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2052,(R Z5392 u20 20),Z2052,Z2052⟩,⟨Z2771,Z6758,Z2771,Z2771⟩⟩,⟨⟨(R u80 Z387 80),Z3767,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1386,(R (R Z4807 u8 8) u22 22),Z1386,Z1386⟩,⟨(R u107 Z2232 107),Z5687,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2885,(R (R Z7005 u70 70) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z3992 u8 8) u22 22),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u80 Z1657 80),(R Z4944 u20 20),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 Z2361 109),(R Z6052 u70 70),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3085,(R Z7455 u94 94),Z3085,Z3085⟩⟩,⟨⟨Z1019,Z4248,Z1019,Z1019⟩,⟨Z1870,(R Z5219 u22 22),Z1870,Z1870⟩,⟨(R u49 Z2578 49),Z6484,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3319,(R Z7753 u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3375,(R (R Z7786 u64 64) u94 94),(R u1 Z14 1)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z4331 u22 22),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨(R u109 Z1930 109),Z5286,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2659,Z6562,Z2659,Z2659⟩⟩,⟨⟨Z187,Z3613,Z187,Z187⟩,⟨Z1240,Z4712,Z1240,Z1240⟩,⟨Z2088,(R Z5451 u22 22),Z2088,Z2088⟩,⟨Z2793,Z6857,Z2793,Z2793⟩⟩,⟨⟨(R u90 Z488 90),Z3830,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1446,(R Z4865 u8 8),Z1446,Z1446⟩,⟨(R u43 Z2252 43),Z5769,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2958,Z7079,Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4028 u8 8),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1749,Z5015,Z1749,Z1749⟩,⟨(R u49 Z2492 49),(R Z6134 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u63 (R u45 Z3119 45) 63),Z7573,(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,Z7820,(R u1 Z39 1)⟩,⟨(R (R Z1142 u70 70) u94 94),Z4480,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1981,(R (R Z5320 u20 20) u22 22),Z1981,Z1981⟩,⟨Z2679,(R (R Z6598 u64 64) u94 94),Z2679,Z2679⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3671,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u93 Z1293 93),(R (R Z4768 u8 8) u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5483 u22 22),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2844,(R Z6889 u70 70),Z2844,Z2844⟩⟩,⟨⟨(R u43 Z525 43),Z3868,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R u93 (R Z1513 u77 77) 93) u94 94),(R Z4885 u8 8),(R (R u93 (R Z1513 u77 77) 93) u94 94),(R (R u93 (R Z1513 u77 77) 93) u94 94)⟩,⟨(R u45 Z2307 45),Z5819,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2986,Z7152,Z2986,Z2986⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4076,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1784,Z5034,Z1784,Z1784⟩,⟨(R u113 Z2515 113),Z6356,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3207 u94 94),(R Z7657 u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3501,Z7843,(R u1 Z91 1)⟩,⟨(R u87 Z1186 87),Z4570,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2020 u47 47),(R Z5374 u20 20),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2742,(R Z6725 u70 70),Z2742,Z2742⟩⟩,⟨⟨(R u87 Z336 87),Z3724,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1360,(R (R Z4791 u8 8) u20 20),Z1360,Z1360⟩,⟨(R u43 Z2212 43),Z5667,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2873,(R Z6976 u70 70),Z2873,Z2873⟩⟩,⟨⟨Z579,(R Z3910 u20 20),Z579,Z579⟩,⟨(R u87 Z1603 87),Z4927,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨Z2329,Z5978,Z2329,Z2329⟩,⟨(R u107 Z3035 107),(R (R Z7264 u64 64) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u87 Z967 87),(R Z4196 u22 22),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1849,(R (R Z5193 u20 20) u22 22),Z1849,Z1849⟩,⟨(R u49 Z2532 49),Z6452,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3306,(R Z7684 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z156,Z3555,Z156,Z156⟩,⟨(R (R (R (R Z1222 u8 8) u20 20) u22 22) u23 23),Z4640,(R (R (R (R Z1222 u8 8) u20 20) u22 22) u23 23),(R (R (R (R Z1222 u8 8) u20 20) u22 22) u23 23)⟩,⟨Z2060,(R Z5399 u20 20),Z2060,Z2060⟩,⟨Z2775,Z6787,Z2775,Z2775⟩⟩,⟨⟨(R u80 Z397 80),Z3793,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1407,(R (R Z4811 u8 8) u22 22),Z1407,Z1407⟩,⟨(R u107 Z2236 107),Z5694,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2890,(R Z7019 u70 70),Z2890,Z2890⟩⟩,⟨⟨Z724,(R Z4004 u8 8),Z724,Z724⟩,⟨(R u80 Z1668 80),(R Z4954 u22 22),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6064 u70 70),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3093,Z7471,Z3093,Z3093⟩⟩,⟨⟨Z1026,(R Z4266 u20 20),Z1026,Z1026⟩,⟨Z1877,Z5252,Z1877,Z1877⟩,⟨(R u49 Z2591 49),(R Z6492 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3323,Z7757,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R Z7791 u94 94),(R u65 Z21 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z4344 u22 22),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1949,Z5293,Z1949,Z1949⟩,⟨Z2665,(R Z6572 u94 94),Z2665,Z2665⟩⟩,⟨⟨Z191,Z3619,Z191,Z191⟩,⟨Z1246,(R (R Z4735 u8 8) u20 20),Z1246,Z1246⟩,⟨Z2092,(R Z5466 u22 22),Z2092,Z2092⟩,⟨(R Z2810 u23 23),Z6869,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3843,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1450 90),(R Z4871 u8 8),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2272 107),Z5776,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2970 u26 26),Z7095,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u80 Z828 80),(R Z4033 u8 8),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1768,Z5019,Z1768,Z1768⟩,⟨(R u49 Z2497 49),Z6182,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7604 u64 64) u94 94),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,(R Z7826 u64 64),(R u1 Z43 1)⟩,⟨(R (R Z1147 u70 70) u94 94),Z4496,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R Z1992 u70 70),(R (R Z5324 u20 20) u22 22),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u49 Z2688 49),(R Z6650 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3684,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1341 90),(R Z4775 u8 8),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2155,(R Z5489 u22 22),Z2155,Z2155⟩,⟨Z2852,(R Z6910 u70 70),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z545 107),Z3876,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R Z4890 u8 8),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u45 Z2311 45),Z5844,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u90 Z2990 90),Z7161,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z922,Z4098,Z922,Z922⟩,⟨(R u43 Z1802 43),Z5039,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2520 113),Z6402,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u63 Z3226 63),Z7669,(R u63 Z3226 63),(R u63 Z3226 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,(R Z7850 u64 64),(R u1 Z104 1)⟩,⟨(R u87 Z1190 87),Z4582,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2043,(R Z5379 u20 20),Z2043,Z2043⟩,⟨(R Z2756 u22 22),Z6733,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u87 Z343 87),Z3758,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1366,(R (R Z4795 u8 8) u20 20),Z1366,Z1366⟩,⟨(R u43 Z2223 43),Z5674,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2877,(R (R Z6981 u64 64) u70 70),Z2877,Z2877⟩⟩,⟨⟨(R Z590 u16 16),(R Z3983 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1615 87),Z4932,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2334 45),(R Z5996 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3052,Z7404,Z3052,Z3052⟩⟩,⟨⟨Z971,Z4220,Z971,Z971⟩,⟨Z1856,(R Z5202 u20 20),Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R Z6460 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3311 u127 127),(R (R Z7704 u64 64) u94 94),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3572,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z1228 87),Z4660,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2076,(R Z5406 u20 20),Z2076,Z2076⟩,⟨Z2779,Z6812,Z2779,Z2779⟩⟩,⟨⟨Z406,Z3800,Z406,Z406⟩,⟨Z1411,(R Z4842 u8 8),Z1411,Z1411⟩,⟨(R u107 Z2240 107),Z5699,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u49 Z2895 49),(R (R Z7026 u64 64) u70 70),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4012 u8 8),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1678,(R Z4961 u22 22),Z1678,Z1678⟩,⟨Z2435,(R Z6084 u70 70),Z2435,Z2435⟩,⟨Z3098,Z7477,Z3098,Z3098⟩⟩,⟨⟨Z1030,(R Z4280 u20 20),Z1030,Z1030⟩,⟨Z1883,Z5268,Z1883,Z1883⟩,⟨(R u113 Z2605 113),Z6522,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3327,(R Z7765 u64 64),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R Z7776 u94 94),(R u1 Z4 1)⟩,⟨Z1035,(R Z4300 u20 20),Z1035,Z1035⟩,⟨Z1888,Z5273,Z1888,Z1888⟩,⟨Z2628,Z6542,Z2628,Z2628⟩⟩,⟨⟨Z175,Z3585,Z175,Z175⟩,⟨(R u87 Z1233 87),Z4688,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2081,(R Z5444 u22 22),Z2081,Z2081⟩,⟨Z2784,(R Z6828 u64 64),Z2784,Z2784⟩⟩,⟨⟨Z459,Z3817,Z459,Z459⟩,⟨Z1423,(R Z4847 u8 8),Z1423,Z1423⟩,⟨(R u43 Z2245 43),Z5757,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2937 113),(R (R Z7036 u64 64) u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z4019 u8 8),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z4995,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6100 u64 64) u70 70),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3103,Z7506,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3413,(R Z7802 u64 64),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),(R Z4352 u22 22),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1961,Z5304,Z1961,Z1961⟩,⟨Z2672,(R Z6585 u94 94),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z199 1),Z3637,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1278 u26 26),(R Z4743 u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2099,(R Z5471 u22 22),Z2099,Z2099⟩,⟨(R u87 Z2823 87),Z6874,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 Z503 78),Z3858,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1457,(R Z4877 u8 8),Z1457,Z1457⟩,⟨(R u107 Z2278 107),Z5783,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2976 90),Z7116,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4039 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1774,Z5026,Z1774,Z1774⟩,⟨(R u113 Z2507 113),Z6304,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3181 u64 64),Z7646,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,Z7834,(R u65 Z65 65)⟩,⟨(R u87 Z1179 87),Z4508,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2003,(R Z5356 u20 20),Z2003,Z2003⟩,⟨(R u113 Z2714 113),(R Z6708 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3712,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u90 Z1349 90),(R Z4780 u8 8),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2179,(R Z5500 u22 22),Z2179,Z2179⟩,⟨(R Z2866 u64 64),(R Z6941 u70 70),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z3883,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1578,(R Z4896 u8 8),Z1578,Z1578⟩,⟨(R u109 Z2316 109),Z5860,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z7169 u64 64),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z932,Z4104,Z932,Z932⟩,⟨(R u107 Z1828 107),Z5045,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),Z6430,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),Z7675,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3525,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1195 87),Z4604,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2049,(R Z5386 u20 20),Z2049,Z2049⟩,⟨Z2764,Z6745,Z2764,Z2764⟩⟩,⟨⟨(R u80 Z384 80),Z3763,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1383,(R (R Z4804 u8 8) u22 22),Z1383,Z1383⟩,⟨(R u107 Z2228 107),Z5682,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2882,(R (R Z7000 u64 64) u70 70),Z2882,Z2882⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z3989 u8 8) u22 22),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1636,(R Z4940 u20 20),Z1636,Z1636⟩,⟨(R u109 Z2358 109),(R Z6036 u70 70),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3077 u64 64),Z7431,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1016,Z4240,Z1016,Z1016⟩,⟨Z1863,(R Z5213 u22 22),Z1863,Z1863⟩,⟨(R u113 Z2557 113),Z6472,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3316,Z7748,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3359,(R Z7782 u94 94),(R u1 Z10 1)⟩,⟨Z1040,(R Z4324 u22 22),Z1040,Z1040⟩,⟨(R u109 Z1918 109),Z5279,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2652 u20 20),Z6554,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z182,Z3602,Z182,Z182⟩,⟨(R u87 Z1237 87),Z4700,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2085,(R Z5448 u22 22),Z2085,Z2085⟩,⟨(R u63 Z2789 63),(R Z6850 u94 94),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3825,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1441 90),(R Z4862 u8 8),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2249 43),Z5763,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2949,Z7070,Z2949,Z2949⟩⟩,⟨⟨(R u80 Z811 80),(R Z4024 u8 8),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1743,Z4999,Z1743,Z1743⟩,⟨Z2482,Z6126,Z2482,Z2482⟩,⟨(R u45 Z3111 45),(R Z7563 u64 64),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3420,(R Z7814 u64 64),(R u1 Z36 1)⟩,⟨Z1125,Z4474,Z1125,Z1125⟩,⟨Z1967,(R (R Z5317 u20 20) u22 22),Z1967,Z1967⟩,⟨Z2676,(R Z6592 u94 94),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z239 65),Z3654,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1284 90),(R Z4747 u8 8),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5477 u22 22),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2840,(R Z6883 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u43 Z519 43),Z3863,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1503 93),(R Z4881 u8 8),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2300 45),Z5792,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2983,(R Z7136 u64 64),Z2983,Z2983⟩⟩,⟨⟨Z883,(R Z4044 u8 8),Z883,Z883⟩,⟨Z1780,Z5031,Z1780,Z1780⟩,⟨(R u113 Z2511 113),(R Z6348 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3198,(R Z7654 u94 94),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3496,(R Z7839 u64 64),(R Z87 u70 70)⟩,⟨(R u87 Z1183 87),Z4564,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2015,(R Z5360 u20 20),Z2015,Z2015⟩,⟨(R u113 Z2726 113),(R Z6716 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3718,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z4787 u8 8) u20 20),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2204,Z5664,Z2204,Z2204⟩,⟨Z2870,(R Z6959 u70 70),Z2870,Z2870⟩⟩,⟨⟨Z565,(R Z3894 u8 8),Z565,Z565⟩,⟨(R u93 Z1599 93),(R Z4921 u20 20),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 Z2323 109),Z5869,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7256 u64 64),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z4114,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1841,Z5051,Z1841,Z1841⟩,⟨(R u49 Z2529 49),Z6442,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3303,Z7679,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z139,Z3550,Z139,Z139⟩,⟨(R u87 Z1199 87),Z4628,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2054,(R Z5395 u20 20),Z2054,Z2054⟩,⟨Z2772,Z6779,Z2772,Z2772⟩⟩,⟨⟨(R u80 Z388 80),Z3769,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1388,(R (R Z4808 u8 8) u22 22),Z1388,Z1388⟩,⟨(R u107 Z2233 107),Z5689,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2886,(R (R Z7006 u70 70) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u45 Z633 45),(R Z4001 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u80 Z1659 80),(R Z4947 u20 20),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6054 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3087,(R Z7457 u94 94),Z3087,Z3087⟩⟩,⟨⟨Z1022,(R (R Z4254 u20 20) u22 22),Z1022,Z1022⟩,⟨Z1873,(R Z5220 u22 22),Z1873,Z1873⟩,⟨(R u49 Z2579 49),Z6486,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3320,Z7754,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3376,(R Z7787 u94 94),(R u1 Z18 1)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z4332 u22 22),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨(R u109 Z1931 109),Z5287,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2660,(R Z6566 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z188,Z3614,Z188,Z188⟩,⟨Z1242,Z4716,Z1242,Z1242⟩,⟨Z2089,(R Z5452 u22 22),Z2089,Z2089⟩,⟨(R u63 Z2795 63),Z6863,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3831,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1447,(R Z4866 u8 8),Z1447,Z1447⟩,⟨(R u107 Z2269 107),Z5772,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2960,Z7083,Z2960,Z2960⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4029 u8 8),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1754,Z5016,Z1754,Z1754⟩,⟨(R u49 Z2494 49),(R Z6136 u94 94),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u109 Z3137 109),(R Z7577 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3437,(R Z7822 u64 64),(R u1 Z40 1)⟩,⟨(R Z1143 u94 94),Z4484,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1983,(R (R Z5321 u20 20) u22 22),Z1983,Z1983⟩,⟨Z2680,(R (R Z6600 u64 64) u94 94),Z2680,Z2680⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3672,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u90 Z1335 90),(R (R Z4769 u8 8) u22 22),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5484 u22 22),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2846,(R Z6895 u70 70),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z530 43),Z3873,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R u93 (R Z1515 u77 77) 93) u94 94),(R Z4886 u8 8),(R (R u93 (R Z1515 u77 77) 93) u94 94),(R (R u93 (R Z1515 u77 77) 93) u94 94)⟩,⟨(R u45 Z2308 45),Z5821,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u90 Z2987 90),Z7155,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4084,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u43 Z1789 43),Z5036,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2516 113),Z6364,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3208 u94 94),(R (R Z7659 u64 64) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3503,(R Z7845 u64 64),(R u1 Z92 1)⟩,⟨(R u87 Z1187 87),Z4572,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2021 u47 47),(R Z5376 u20 20),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2745,(R Z6726 u70 70),Z2745,Z2745⟩⟩,⟨⟨(R u87 Z340 87),Z3735,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1361,(R (R Z4792 u8 8) u20 20),Z1361,Z1361⟩,⟨(R u43 Z2213 43),Z5668,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2874,(R Z6977 u70 70),Z2874,Z2874⟩⟩,⟨⟨(R Z586 u16 16),Z3926,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 (R u87 Z1609 87) 93),Z4928,(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R u45 Z2330 45),Z5980,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3041 107),Z7280,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u87 Z968 87),Z4206,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1850,(R Z5196 u20 20),Z1850,Z1850⟩,⟨(R u113 Z2549 113),Z6454,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3307,(R Z7686 u64 64),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3557,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),Z4644,(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z2061,(R Z5401 u20 20),Z2061,Z2061⟩,⟨Z2776,Z6790,Z2776,Z2776⟩⟩,⟨⟨Z398,Z3794,Z398,Z398⟩,⟨Z1408,(R Z4839 u8 8),Z1408,Z1408⟩,⟨(R u107 Z2237 107),Z5695,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2891,(R (R Z7021 u64 64) u70 70),Z2891,Z2891⟩⟩,⟨⟨Z738,(R Z4009 u8 8),Z738,Z738⟩,⟨(R u80 Z1670 80),(R Z4956 u22 22),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6066 u70 70) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3095,Z7474,Z3095,Z3095⟩⟩,⟨⟨Z1027,(R Z4267 u20 20),Z1027,Z1027⟩,⟨Z1878,Z5253,Z1878,Z1878⟩,⟨(R u113 Z2602 113),Z6494,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3324,(R Z7758 u64 64),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R Z7792 u94 94),(R u65 Z23 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z4348 u22 22),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1955,Z5296,Z1955,Z1955⟩,⟨Z2667,(R Z6574 u94 94),Z2667,Z2667⟩⟩,⟨⟨Z192,Z3620,Z192,Z192⟩,⟨Z1253,(R (R Z4736 u8 8) u22 22),Z1253,Z1253⟩,⟨Z2093,(R Z5467 u22 22),Z2093,Z2093⟩,⟨Z2816,Z6870,Z2816,Z2816⟩⟩,⟨⟨(R u78 Z498 78),Z3845,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1452 90),(R Z4872 u8 8),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2273 107),Z5777,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2971 u26 26),Z7108,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4035 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1769,Z5022,Z1769,Z1769⟩,⟨(R u49 Z2499 49),Z6296,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7612,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3464,(R Z7829 u64 64),(R u1 Z44 1)⟩,⟨(R u87 Z1175 87),Z4497,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1993 u70 70),(R (R Z5325 u20 20) u22 22),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u49 Z2694 49),(R Z6672 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z300,Z3688,Z300,Z300⟩,⟨(R u90 Z1342 90),(R Z4776 u8 8),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2175,(R Z5494 u22 22),Z2175,Z2175⟩,⟨Z2853,(R Z6932 u70 70),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z547 107),Z3878,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R Z4891 u8 8),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R (R u45 Z2312 45) u47 47),Z5845,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u90 Z2991 90),(R Z7162 u64 64),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u90 Z923 90),Z4100,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u107 Z1815 107),Z5040,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),Z6410,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u63 Z3229 63),Z7670,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3519,(R Z7851 u64 64),(R u65 Z115 65)⟩,⟨(R u87 Z1191 87),Z4584,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2044,(R Z5380 u20 20),Z2044,Z2044⟩,⟨(R Z2757 u22 22),Z6734,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z344,Z3759,Z344,Z344⟩,⟨Z1367,(R (R Z4796 u8 8) u20 20),Z1367,Z1367⟩,⟨(R u43 Z2224 43),Z5675,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2878,(R Z6994 u70 70),Z2878,Z2878⟩⟩,⟨⟨(R Z591 u16 16),(R Z3984 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1625,Z4933,Z1625,Z1625⟩,⟨(R u45 Z2335 45),Z6005,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3056,Z7405,Z3056,Z3056⟩⟩,⟨⟨(R u87 Z979 87),Z4224,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1857,(R Z5203 u20 20),Z1857,Z1857⟩,⟨(R u113 Z2553 113),Z6464,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3312 u127 127),(R Z7735 u94 94),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3575,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u87 Z1229 87),Z4664,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2077,(R Z5408 u20 20),Z2077,Z2077⟩,⟨Z2780,Z6822,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z414 1),Z3810,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,(R Z4843 u8 8),Z1412,Z1412⟩,⟨(R u107 Z2241 107),Z5700,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u49 Z2898 49),(R (R Z7030 u64 64) u70 70),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4013 u8 8),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z4963 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6092 u70 70),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3099,(R Z7478 u64 64),Z3099,Z3099⟩⟩,⟨⟨Z1031,(R Z4284 u20 20),Z1031,Z1031⟩,⟨Z1884,Z5269,Z1884,Z1884⟩,⟨(R u113 Z2613 113),Z6526,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3328,(R Z7767 u64 64),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R Z7778 u94 94),(R u1 Z5 1)⟩,⟨Z1036,(R Z4308 u20 20),Z1036,Z1036⟩,⟨Z1889,Z5274,Z1889,Z1889⟩,⟨Z2645,Z6544,Z2645,Z2645⟩⟩,⟨⟨Z179,Z3598,Z179,Z179⟩,⟨(R u87 Z1234 87),Z4693,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2082,(R Z5445 u22 22),Z2082,Z2082⟩,⟨Z2785,Z6833,Z2785,Z2785⟩⟩,⟨⟨Z463,Z3818,Z463,Z463⟩,⟨Z1432,(R Z4859 u8 8),Z1432,Z1432⟩,⟨(R u43 Z2246 43),Z5758,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2942,Z7041,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4020 u8 8),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z4996,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u80 Z2477 80),Z6112,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3104,(R Z7535 u94 94),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,Z7803,(R u65 Z32 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z4360 u22 22),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1962,Z5305,Z1962,Z1962⟩,⟨Z2673,(R Z6586 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z200 1),Z3639,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z4744 u8 8),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2100,(R Z5473 u22 22),Z2100,Z2100⟩,⟨(R u87 Z2829 87),Z6875,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3859,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1458,(R Z4878 u8 8),Z1458,Z1458⟩,⟨Z2294,Z5784,Z2294,Z2294⟩,⟨Z2978,(R Z7117 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4040 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1775,Z5027,Z1775,Z1775⟩,⟨(R u113 Z2508 113),Z6312,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3182 u64 64),Z7647,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,Z7835,(R u65 Z69 65)⟩,⟨(R u87 Z1180 87),Z4554,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2006,(R Z5357 u20 20),Z2006,Z2006⟩,⟨(R u113 Z2718 113),(R Z6710 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3713,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u90 Z1353 90),(R Z4781 u8 8),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2201,(R Z5501 u22 22),Z2201,Z2201⟩,⟨Z2867,(R Z6943 u70 70),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z557 107),Z3884,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u63 Z1579 63),(R Z4898 u8 8),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2319 109),Z5863,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 Z3009 43),Z7190,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z936,Z4106,Z936,Z936⟩,⟨(R u107 Z1830 107),Z5047,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),Z6434,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u63 (R Z3237 u47 47) 63),Z7676,(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3545,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1196 87),Z4608,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2050,(R Z5388 u20 20),Z2050,Z2050⟩,⟨Z2769,Z6746,Z2769,Z2769⟩⟩,⟨⟨Z385,Z3764,Z385,Z385⟩,⟨Z1384,(R (R Z4805 u8 8) u22 22),Z1384,Z1384⟩,⟨(R u107 Z2229 107),Z5683,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2883,(R (R Z7002 u70 70) u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u80 Z609 80),(R (R Z3990 u8 8) u22 22),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z4942 u20 20),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6044 u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3078 u64 64),Z7432,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1017,Z4244,Z1017,Z1017⟩,⟨Z1866,(R Z5216 u22 22),Z1866,Z1866⟩,⟨(R u113 Z2558 113),Z6476,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3317,Z7750,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3372,(R Z7783 u94 94),(R u1 Z11 1)⟩,⟨Z1041,(R Z4329 u22 22),Z1041,Z1041⟩,⟨(R u109 Z1924 109),Z5282,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2653 u20 20),Z6558,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z185,Z3603,Z185,Z185⟩,⟨Z1238,Z4702,Z1238,Z1238⟩,⟨Z2086,(R Z5449 u22 22),Z2086,Z2086⟩,⟨Z2790,(R Z6852 u94 94),Z2790,Z2790⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3826,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1442 90),(R Z4863 u8 8),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2250 43),Z5766,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2952,Z7075,Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z4025 u8 8),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1744,Z5000,Z1744,Z1744⟩,⟨(R u49 Z2490 49),Z6128,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 Z3113 45),Z7568,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,(R Z7817 u64 64),(R u1 Z37 1)⟩,⟨Z1128,Z4475,Z1128,Z1128⟩,⟨Z1972,(R (R Z5318 u20 20) u22 22),Z1972,Z1972⟩,⟨Z2677,(R Z6596 u94 94),Z2677,Z2677⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z3656,(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R Z4748 u8 8),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5481 u22 22),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2841,(R Z6886 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u43 Z521 43),Z3864,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u93 Z1507 93),(R Z4883 u8 8),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2301 45),Z5793,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2984,(R Z7141 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z4056,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1781,Z5032,Z1781,Z1781⟩,⟨(R u113 Z2512 113),Z6350,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3205,(R Z7655 u94 94),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z88,Z3498,(R Z7841 u64 64),Z88⟩,⟨(R u87 Z1184 87),Z4566,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2017 u47 47),(R Z5361 u20 20),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2734,(R Z6719 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z333,Z3719,Z333,Z333⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z4789 u8 8) u20 20),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2205,Z5665,Z2205,Z2205⟩,⟨Z2871,(R Z6972 u70 70),Z2871,Z2871⟩⟩,⟨⟨Z567,(R Z3895 u8 8),Z567,Z567⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z4922 u22 22),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u109 Z2325 109),(R Z5956 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3028 107),(R Z7259 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z960 u20 20),Z4116,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1843,Z5052,Z1843,Z1843⟩,⟨(R u49 Z2530 49),(R Z6446 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3304,(R Z7681 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z141,Z3551,Z141,Z141⟩,⟨(R u87 Z1200 87),Z4632,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2055,(R Z5397 u20 20),Z2055,Z2055⟩,⟨Z2773,Z6781,Z2773,Z2773⟩⟩,⟨⟨Z389,Z3773,Z389,Z389⟩,⟨Z1389,(R (R Z4809 u8 8) u22 22),Z1389,Z1389⟩,⟨(R u107 Z2234 107),Z5691,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2888,(R (R (R Z7008 u64 64) u70 70) u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4002 u8 8),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1660,(R Z4949 u20 20),Z1660,Z1660⟩,⟨(R u109 Z2363 109),(R Z6056 u70 70),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3089,(R (R Z7460 u64 64) u94 94),Z3089,Z3089⟩⟩,⟨⟨Z1024,(R (R Z4256 u20 20) u22 22),Z1024,Z1024⟩,⟨Z1875,Z5249,Z1875,Z1875⟩,⟨(R u49 Z2587 49),Z6488,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3321,Z7755,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R Z7788 u94 94),(R u65 Z19 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4338 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1939,Z5289,Z1939,Z1939⟩,⟨Z2662,(R Z6568 u64 64),Z2662,Z2662⟩⟩,⟨⟨Z189,Z3616,Z189,Z189⟩,⟨Z1243,Z4724,Z1243,Z1243⟩,⟨Z2090,(R Z5464 u22 22),Z2090,Z2090⟩,⟨(R u63 Z2801 63),Z6864,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u78 Z492 78),Z3837,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1448,(R Z4868 u8 8),Z1448,Z1448⟩,⟨(R u107 Z2270 107),Z5774,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2963,Z7088,Z2963,Z2963⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z4031 u8 8),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1755,Z5017,Z1755,Z1755⟩,⟨(R u49 Z2495 49),Z6145,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 Z3139 109),(R Z7596 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3439,Z7824,(R u1 Z41 1)⟩,⟨(R (R Z1145 u70 70) u94 94),Z4485,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1990,(R (R Z5322 u20 20) u22 22),Z1990,Z1990⟩,⟨Z2681,Z6608,Z2681,Z2681⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3675,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1336 90),(R Z4772 u8 8),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5485 u22 22),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2847,(R Z6898 u70 70),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z531 43),Z3874,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R u93 (R Z1516 u77 77) 93) u94 94),(R Z4887 u8 8),(R (R u93 (R Z1516 u77 77) 93) u94 94),(R (R u93 (R Z1516 u77 77) 93) u94 94)⟩,⟨(R u45 Z2309 45),Z5823,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2988 90),(R Z7157 u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u90 Z920 90),Z4088,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u43 Z1793 43),Z5037,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2517 113),(R Z6368 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3209 u94 94),Z7667,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,(R Z7847 u64 64),(R u1 Z100 1)⟩,⟨(R u87 Z1188 87),Z4576,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2022 u47 47),(R Z5377 u20 20),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2748,(R Z6728 u70 70),Z2748,Z2748⟩⟩,⟨⟨Z341,Z3737,Z341,Z341⟩,⟨Z1362,(R (R Z4793 u8 8) u20 20),Z1362,Z1362⟩,⟨(R u43 Z2214 43),Z5669,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2875,(R Z6978 u70 70),Z2875,Z2875⟩⟩,⟨⟨(R Z587 u16 16),(R Z3975 u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1610 93),Z4929,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 Z2331 45),Z5992,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3045 107),(R Z7289 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u87 Z969 87),Z4208,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1851,(R Z5198 u20 20),Z1851,Z1851⟩,⟨(R u113 Z2550 113),Z6456,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3308,(R Z7687 u64 64),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3559,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R (R (R Z1224 u8 8) u20 20) u22 22) u23 23),Z4652,(R (R (R (R Z1224 u8 8) u20 20) u22 22) u23 23),(R (R (R (R Z1224 u8 8) u20 20) u22 22) u23 23)⟩,⟨Z2063,(R Z5403 u20 20),Z2063,Z2063⟩,⟨Z2777,Z6800,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z399 80),Z3795,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1409,(R Z4840 u8 8),Z1409,Z1409⟩,⟨(R u107 Z2238 107),Z5696,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2892,(R Z7022 u70 70),Z2892,Z2892⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4010 u8 8),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u80 Z1671 80),(R Z4957 u22 22),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6068 u70 70) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3096,Z7475,Z3096,Z3096⟩⟩,⟨⟨Z1028,(R Z4268 u20 20),Z1028,Z1028⟩,⟨Z1879,Z5254,Z1879,Z1879⟩,⟨(R u113 Z2603 113),(R Z6500 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3325,Z7760,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3388,(R (R Z7793 u64 64) u94 94),(R u65 Z24 65)⟩,⟨(R u87 Z1071 87),(R Z4349 u22 22),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1956,Z5298,Z1956,Z1956⟩,⟨Z2668,(R Z6576 u94 94),Z2668,Z2668⟩⟩,⟨⟨Z193,Z3632,Z193,Z193⟩,⟨Z1254,(R Z4739 u8 8),Z1254,Z1254⟩,⟨Z2094,(R Z5468 u22 22),Z2094,Z2094⟩,⟨(R u87 Z2817 87),Z6871,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u90 Z499 90),Z3847,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1453 90),(R Z4873 u8 8),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2274 107),Z5779,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2972 u26 26),Z7111,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4036 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1770,Z5023,Z1770,Z1770⟩,⟨(R u49 Z2500 49),Z6298,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3158,(R Z7622 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R Z7831 u64 64),(R u1 Z45 1)⟩,⟨(R u87 Z1176 87),Z4501,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z1994 u70 70),(R Z5353 u20 20),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2708 113),(R Z6688 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z315,Z3707,Z315,Z315⟩,⟨(R u90 Z1343 90),(R Z4777 u8 8),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2176,(R Z5496 u22 22),Z2176,Z2176⟩,⟨Z2856,(R Z6934 u70 70),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z548 107),Z3880,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R Z4892 u8 8),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u109 Z2313 109),Z5853,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u90 Z2992 90),Z7164,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u90 Z924 90),Z4101,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u107 Z1818 107),Z5042,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,(R Z6414 u94 94),Z2522,Z2522⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7672 u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3521,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1192 87),Z4592,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2046,(R Z5382 u20 20),Z2046,Z2046⟩,⟨(R Z2759 u22 22),Z6736,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u87 Z345 87),Z3760,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1368,(R (R Z4797 u8 8) u20 20),Z1368,Z1368⟩,⟨(R (R u43 Z2225 43) u47 47),Z5676,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2879,(R Z6995 u70 70),Z2879,Z2879⟩⟩,⟨⟨Z593,(R (R Z3986 u8 8) u20 20),Z593,Z593⟩,⟨Z1626,Z4934,Z1626,Z1626⟩,⟨(R u45 Z2337 45),Z6006,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3067,Z7427,Z3067,Z3067⟩⟩,⟨⟨(R u87 Z980 87),Z4228,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1858,(R Z5206 u20 20),Z1858,Z1858⟩,⟨(R u113 Z2554 113),Z6466,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3313 u127 127),(R Z7737 u94 94),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3578,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u87 Z1230 87),Z4668,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2078,(R Z5409 u20 20),Z2078,Z2078⟩,⟨Z2781,Z6823,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R Z4844 u8 8),Z1413,Z1413⟩,⟨Z2242,Z5702,Z2242,Z2242⟩,⟨(R u49 Z2902 49),(R Z7031 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4014 u8 8),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z4964 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6094 u70 70),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3100,Z7483,Z3100,Z3100⟩⟩,⟨⟨Z1032,(R Z4292 u20 20),Z1032,Z1032⟩,⟨Z1885,Z5270,Z1885,Z1885⟩,⟨(R u113 Z2614 113),(R Z6534 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3333,(R Z7768 u64 64),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3353,(R Z7779 u94 94),(R u1 Z8 1)⟩,⟨Z1037,(R Z4321 u22 22),Z1037,Z1037⟩,⟨Z1890,Z5275,Z1890,Z1890⟩,⟨(R Z2650 u20 20),Z6548,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z180,Z3599,Z180,Z180⟩,⟨(R u87 Z1235 87),Z4695,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2083,(R Z5446 u22 22),Z2083,Z2083⟩,⟨Z2786,Z6842,Z2786,Z2786⟩⟩,⟨⟨Z474,Z3820,Z474,Z474⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z4860 u8 8),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u43 Z2247 43),Z5759,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2946,Z7047,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4021 u8 8),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1731,Z4997,Z1731,Z1731⟩,⟨(R u80 Z2479 80),Z6118,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3105,(R (R Z7538 u64 64) u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,(R Z7807 u64 64),(R u65 Z34 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z4364 u22 22),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1964,Z5308,Z1964,Z1964⟩,⟨Z2674,(R Z6588 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z201 1),Z3641,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 (R u90 Z1281 90) 93),(R Z4745 u8 8),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨Z2101,(R Z5474 u22 22),Z2101,Z2101⟩,⟨(R u87 Z2832 87),Z6878,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u90 Z505 90),Z3860,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1459,(R Z4879 u8 8),Z1459,Z1459⟩,⟨(R u45 Z2298 45),Z5786,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u90 Z2979 90),Z7122,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4042 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,Z5029,Z1778,Z1778⟩,⟨(R u113 Z2509 113),(R Z6316 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3186,Z7649,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,(R Z7836 u64 64),(R u65 Z70 65)⟩,⟨(R u87 Z1181 87),Z4556,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2009,(R Z5358 u20 20),Z2009,Z2009⟩,⟨(R u113 Z2719 113),(R Z6712 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3715,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4782 u8 8),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2202,(R Z5503 u22 22),Z2202,Z2202⟩,⟨Z2868,(R (R Z6950 u70 70) u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u107 Z558 107),Z3885,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u63 Z1582 63),(R Z4899 u8 8),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 Z2320 109),Z5864,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u63 (R u43 Z3011 43) 63),Z7232,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z4108,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1837,Z5048,Z1837,Z1837⟩,⟨(R u49 Z2527 49),Z6438,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3301,(R Z7677 u64 64),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3546,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1197 87),Z4616,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2051,(R Z5391 u20 20),Z2051,Z2051⟩,⟨Z2770,(R Z6747 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z386,Z3765,Z386,Z386⟩,⟨Z1385,(R (R Z4806 u8 8) u22 22),Z1385,Z1385⟩,⟨(R u107 Z2230 107),Z5685,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2884,(R (R Z7003 u70 70) u94 94),Z2884,Z2884⟩⟩,⟨⟨Z615,(R (R Z3991 u8 8) u22 22),Z615,Z615⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z4943 u20 20),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2360 109),(R Z6050 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3083,(R Z7433 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z1018,Z4246,Z1018,Z1018⟩,⟨Z1867,(R Z5217 u22 22),Z1867,Z1867⟩,⟨(R u49 Z2576 49),Z6478,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3318,Z7751,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3373,(R Z7784 u94 94),(R u1 Z12 1)⟩,⟨Z1042,(R Z4330 u22 22),Z1042,Z1042⟩,⟨(R u109 Z1925 109),Z5283,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2654 u20 20),Z6560,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z186,Z3604,Z186,Z186⟩,⟨Z1239,Z4704,Z1239,Z1239⟩,⟨Z2087,(R Z5450 u22 22),Z2087,Z2087⟩,⟨(R u63 Z2792 63),(R (R Z6855 u64 64) u94 94),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u78 Z486 78),Z3829,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1443 90),(R Z4864 u8 8),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2251 43),Z5768,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2957,Z7076,Z2957,Z2957⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4026 u8 8),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1748,Z5013,Z1748,Z1748⟩,⟨(R u49 Z2491 49),Z6132,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u63 (R u45 Z3117 45) 63),Z7572,(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,Z7818,(R u1 Z38 1)⟩,⟨Z1134,Z4476,Z1134,Z1134⟩,⟨Z1975,(R (R Z5319 u20 20) u22 22),Z1975,Z1975⟩,⟨Z2678,(R (R Z6597 u64 64) u94 94),Z2678,Z2678⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3658,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R Z4749 u8 8),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5482 u22 22),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2843,(R Z6887 u70 70),Z2843,Z2843⟩⟩,⟨⟨(R u43 Z522 43),Z3866,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1510 93),(R Z4884 u8 8),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2306 45),Z5798,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u90 Z2985 90),(R (R Z7144 u64 64) u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z4064 u22 22),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1782,Z5033,Z1782,Z1782⟩,⟨(R u113 Z2513 113),Z6352,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3206 u94 94),(R Z7656 u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,(R Z7842 u64 64),(R u1 Z89 1)⟩,⟨(R u87 Z1185 87),Z4568,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2018 u47 47),(R Z5373 u20 20),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2737,(R Z6724 u70 70),Z2737,Z2737⟩⟩,⟨⟨Z335,Z3722,Z335,Z335⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z4790 u8 8) u20 20),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2206,Z5666,Z2206,Z2206⟩,⟨Z2872,(R Z6975 u70 70),Z2872,Z2872⟩⟩,⟨⟨Z568,Z3906,Z568,Z568⟩,⟨(R u93 Z1601 93),Z4925,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5972,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u107 Z3033 107),(R Z7261 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z962 u23 23),(R Z4192 u20 20),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1847,Z5054,Z1847,Z1847⟩,⟨(R u49 Z2531 49),Z6450,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3305,Z7682,Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z150,Z3553,Z150,Z150⟩,⟨Z1201,Z4636,Z1201,Z1201⟩,⟨Z2057,(R Z5398 u20 20),Z2057,Z2057⟩,⟨Z2774,Z6786,Z2774,Z2774⟩⟩,⟨⟨(R u80 Z396 80),Z3774,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1390,(R (R Z4810 u8 8) u22 22),Z1390,Z1390⟩,⟨(R u107 Z2235 107),Z5693,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2889,(R Z7016 u70 70),Z2889,Z2889⟩⟩,⟨⟨(R (R u78 (R (R Z722 u70 70) u77 77) 78) u94 94),(R Z4003 u8 8),(R (R u78 (R (R Z722 u70 70) u77 77) 78) u94 94),(R (R u78 (R (R Z722 u70 70) u77 77) 78) u94 94)⟩,⟨(R u80 Z1661 80),(R Z4950 u20 20),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6062 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3091,Z7468,Z3091,Z3091⟩⟩,⟨⟨Z1025,(R Z4265 u20 20),Z1025,Z1025⟩,⟨Z1876,Z5250,Z1876,Z1876⟩,⟨(R u49 Z2588 49),(R Z6490 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3322,Z7756,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,(R (R Z7790 u64 64) u94 94),(R u65 Z20 65)⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z4340 u22 22),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1943,Z5290,Z1943,Z1943⟩,⟨Z2663,(R Z6570 u94 94),Z2663,Z2663⟩⟩,⟨⟨Z190,Z3618,Z190,Z190⟩,⟨Z1245,(R Z4734 u8 8),Z1245,Z1245⟩,⟨Z2091,(R Z5465 u22 22),Z2091,Z2091⟩,⟨(R u63 Z2804 63),(R Z6868 u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u78 Z496 78),Z3842,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1449,(R Z4870 u8 8),Z1449,Z1449⟩,⟨(R u107 Z2271 107),Z5775,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2968 u26 26),Z7089,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4032 u8 8),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1756,Z5018,Z1756,Z1756⟩,⟨(R u49 Z2496 49),Z6164,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7601 u94 94),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,Z7825,(R u1 Z42 1)⟩,⟨(R (R Z1146 u70 70) u94 94),Z4488,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R Z1991 u70 70),(R (R Z5323 u20 20) u22 22),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u49 Z2682 49),Z6646,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3680,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1337 90),(R Z4774 u8 8),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5486 u22 22),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2850,(R Z6905 u70 70),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z542 107),Z3875,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u93 (R Z1517 u77 77) 93) u94 94),(R Z4889 u8 8),(R (R u93 (R Z1517 u77 77) 93) u94 94),(R (R u93 (R Z1517 u77 77) 93) u94 94)⟩,⟨(R u45 Z2310 45),Z5830,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2989,Z7158,Z2989,Z2989⟩⟩,⟨⟨Z921,Z4096,Z921,Z921⟩,⟨(R u43 Z1801 43),Z5038,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2518 113),Z6386,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3210 u94 94),Z7668,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3506,(R Z7848 u64 64),(R u1 Z101 1)⟩,⟨(R u87 Z1189 87),Z4580,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2032,(R Z5378 u20 20),Z2032,Z2032⟩,⟨Z2751,(R (R Z6730 u64 64) u70 70),Z2751,Z2751⟩⟩,⟨⟨(R u87 Z342 87),Z3756,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1365,(R (R Z4794 u8 8) u20 20),Z1365,Z1365⟩,⟨(R u43 Z2222 43),Z5670,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2876,(R Z6979 u70 70),Z2876,Z2876⟩⟩,⟨⟨(R Z588 u16 16),(R Z3976 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z4931,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u45 Z2332 45),(R Z5994 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3047 u127 127),(R Z7292 u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z970,Z4216,Z970,Z970⟩,⟨Z1853,(R Z5199 u20 20),Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R Z6458 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3310,(R Z7701 u94 94),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3560,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u23 23),Z4656,(R (R (R Z1226 u8 8) u20 20) u23 23),(R (R (R Z1226 u8 8) u20 20) u23 23)⟩,⟨Z2066,(R Z5404 u20 20),Z2066,Z2066⟩,⟨Z2778,Z6811,Z2778,Z2778⟩⟩,⟨⟨(R Z402 u70 70),Z3799,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1410,(R Z4841 u8 8),Z1410,Z1410⟩,⟨(R u107 Z2239 107),Z5698,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2893,(R Z7024 u70 70),Z2893,Z2893⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4011 u8 8),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1673 u94 94),(R Z4960 u22 22),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6076 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3097,Z7476,Z3097,Z3097⟩⟩,⟨⟨Z1029,(R Z4276 u20 20),Z1029,Z1029⟩,⟨Z1882,Z5255,Z1882,Z1882⟩,⟨(R u113 Z2604 113),Z6518,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3326,(R Z7762 u64 64),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3390,(R (R Z7795 u64 64) u94 94),(R u65 Z25 65)⟩,⟨(R u87 Z1072 87),(R Z4350 u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1959,Z5299,Z1959,Z1959⟩,⟨Z2669,(R Z6580 u94 94),Z2669,Z2669⟩⟩,⟨⟨Z194,Z3633,Z194,Z194⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z4741 u8 8),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2096,(R Z5469 u22 22),Z2096,Z2096⟩,⟨Z2819,Z6872,Z2819,Z2819⟩⟩,⟨⟨(R u90 Z501 90),Z3849,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1454 90),(R Z4874 u8 8),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2276 107),Z5780,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2973,Z7112,Z2973,Z2973⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4037 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1771,Z5024,Z1771,Z1771⟩,⟨(R u49 Z2505 49),Z6300,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3176,(R Z7626 u64 64),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R Z7832 u64 64),(R u65 Z63 65)⟩,⟨(R u87 Z1177 87),Z4503,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1995 u70 70),(R Z5354 u20 20),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2712 113),(R Z6698 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z318,Z3708,Z318,Z318⟩,⟨(R u90 Z1347 90),(R Z4778 u8 8),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2177,(R Z5497 u22 22),Z2177,Z2177⟩,⟨Z2859,(R Z6939 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z551 107),Z3881,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z4894 u8 8),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2314 109),Z5854,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2993,(R Z7166 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R u90 Z926 90),Z4102,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u107 Z1819 107),Z5043,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),Z6422,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),Z7673,(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3522,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1193 87),Z4596,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2047,(R Z5384 u20 20),Z2047,Z2047⟩,⟨(R Z2760 u22 22),Z6741,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u87 Z346 87),Z3761,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1369,(R (R Z4801 u8 8) u22 22),Z1369,Z1369⟩,⟨(R u107 Z2226 107),Z5677,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2880,(R Z6997 u70 70),Z2880,Z2880⟩⟩,⟨⟨(R u80 Z596 80),(R (R Z3987 u8 8) u20 20),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1627,Z4935,Z1627,Z1627⟩,⟨(R u109 Z2356 109),Z6008,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3073 u64 64),Z7428,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u87 Z981 87),Z4232,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1859,(R Z5210 u22 22),Z1859,Z1859⟩,⟨(R u113 Z2555 113),Z6468,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3314 u127 127),(R (R Z7740 u64 64) u94 94),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨Z173,Z3579,Z173,Z173⟩,⟨(R u87 Z1231 87),Z4676,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2079,(R Z5410 u20 20),Z2079,Z2079⟩,⟨Z2782,Z6824,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z440 65),Z3814,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1419,(R Z4845 u8 8),Z1419,Z1419⟩,⟨(R u43 Z2243 43),Z5703,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2916,(R (R Z7033 u64 64) u70 70),Z2916,Z2916⟩⟩,⟨⟨(R Z776 u77 77),(R Z4015 u8 8),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z4992,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6096 u70 70),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3101,(R Z7485 u64 64),Z3101,Z3101⟩⟩,⟨⟨Z1033,(R Z4293 u20 20),Z1033,Z1033⟩,⟨Z1886,Z5271,Z1886,Z1886⟩,⟨(R u113 Z2617 113),(R Z6536 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3339,(R Z7772 u94 94),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31749 ok31749)
