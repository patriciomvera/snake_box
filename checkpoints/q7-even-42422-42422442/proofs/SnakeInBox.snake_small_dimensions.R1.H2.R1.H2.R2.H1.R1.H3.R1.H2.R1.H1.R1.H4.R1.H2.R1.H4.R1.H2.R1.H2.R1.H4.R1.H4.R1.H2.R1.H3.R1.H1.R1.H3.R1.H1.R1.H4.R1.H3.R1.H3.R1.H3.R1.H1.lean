import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s34106 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (node (lf 105014166282395) (lf 7527172381168909221904) (lf 105014166282395) (lf 105014166282395)) (node (lf 128107132035271) (lf 7600959380553625829434) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257833) (lf 97867541135396) (lf 15638257833) (lf 15638257833))) (node (node (lf 92919001325703) (lf 83567178965016) (lf 92919001325703) (lf 92919001325703)) (node (lf 7181131819) (lf 1143997876692058136) (lf 7181131819) (lf 7181131819)) (node (lf 131405666967695) (lf 129757338665068) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980549875) (lf 134153572876356) (lf 16980549875) (lf 16980549875))) (node (node (lf 113810124972175) (lf 837768497676632116) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702859460757) (lf 927851479636181020) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038938879508502) (lf 1044923083876270092) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16980484285)) (node (node (lf 954862087250813060) (lf 138546787385379) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4228341791) (lf 927828391100006430) (lf 4228341791) (lf 4228341791)) (node (lf 778319) (lf 9002812830075578630164) (lf 778319) (lf 778319)) (lf 3490079))) (node (node (node (lf 7158066364012550996100) (lf 3309941) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319523) (lf 756688302966538264) (lf 319523) (lf 319523)) (node (lf 7181295691) (lf 109957605818432) (lf 7181295691) (lf 7181295691)) (node (lf 9224444023324234301610) (lf 1062952877159186468) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7379454317793297612932) (lf 107213658325020) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040419471) (lf 1134990677303361560) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412305) (lf 15570985064) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523800679) (lf 1044938479589195826) (lf 8523800679) (lf 8523800679))) (node (node (lf 1225023080250851336) (lf 900827140340645946) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 11437512781245633052694) (lf 1144030862041055260) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 5973385289) (lf 134149814779916) (lf 5973385289) (lf 5973385289)) (lf 17114718399)) (node (node (lf 10330573011789929414664) (lf 9297843639466133225488) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1614019) (lf 900812289283194920) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 1062939682751217700) (lf 1876163) (lf 1876163)) (lf 3391803))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 7526983234382605828120) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827885064449117683724) (lf 139646433230912) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 138554371768524) (lf 8781505954281794551846) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 13624500363) (lf 13087014940) (lf 13624500363) (lf 13624500363)) (node (lf 837768498751226002) (lf 900812289282998300) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 114912791199944) (lf 103364831543304) (lf 114912791199944) (lf 114912791199944)) (node (lf 1908921) (lf 1071961177536184382) (lf 1908921) (lf 1908921))) (node (node (lf 936836693155233928) (lf 113260637044800) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 101716906541208) (lf 7527082316872943042590) (lf 101716906541208) (lf 101716906541208)) (node (lf 1007691) (lf 134149948997646) (lf 1007691) (lf 1007691)) (lf 3293449)) (node (node (lf 6789122479188201341064) (lf 711647910256951312) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 125907840311429) (lf 7600896326860307644468) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852630117) (lf 15570567272) (lf 7852630117) (lf 7852630117)) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 79169334018064) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 9297969744653746339864) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886822541) (lf 1144026463994642508) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317522337872) (lf 134152364916786) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 918813498284261508) (lf 918841536971112478) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11363716797751741530132) (lf 102258876825628) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 119311307415701) (lf 8560090965708674318344) (lf 119311307415701) (lf 119311307415701)) (lf 17114816747)) (node (node (lf 46731190542357) (lf 927853686511222860) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029082) (lf 954849988058808350) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 6789140490831622602772) (lf 1810525) (lf 1810525)) (lf 3326229)) (node (node (lf 12550627467) (lf 9297969740255699828752) (lf 12550627467) (lf 12550627467)) (node (lf 13893165191) (lf 7822338320538517733428) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 114361827065936) (lf 7449944167) (lf 7449944167)) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 8191075032088930599054) (lf 7822338300747308433424) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128107668906181) (lf 7822338323837052616762) (lf 128107668906181) (lf 128107668906181)) (node (lf 1049465172316979368) (lf 114360215797796) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 92918464454789) (lf 900827138058944536) (lf 92918464454789) (lf 92918464454789)) (node (lf 2885984269) (lf 9371846792941266337816) (lf 2885984269) (lf 2885984269)) (node (lf 8781650092566125297806) (lf 122608164306980) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 134706483601589) (lf 129757942218856) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 13892706443) (lf 107214463828020) (lf 13892706443) (lf 13892706443)) (node (lf 9002857885867424759956) (lf 1144024264971190300) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2023641) (lf 6789140486433576091660) (lf 2023641) (lf 2023641)) (lf 9335178535360133824700)) (node (node (lf 204823) (lf 139648916504672) (lf 204823) (lf 204823)) (node (lf 12819325087) (lf 9298113863140357341214) (lf 12819325087) (lf 12819325087)) (node (lf 2089183) (lf 9002839851673342902292) (lf 2089183) (lf 2089183)) (lf 3162407))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 900803493189877784) (lf 1368227) (lf 1368227)) (node (lf 15772262603) (lf 954875276826345536) (lf 15772262603) (lf 15772262603)) (node (lf 893029) (lf 97867675353126) (lf 893029) (lf 893029))) (node (node (lf 1812062219) (lf 107214866432028) (lf 1812062219) (lf 1812062219)) (node (lf 130854635782310) (lf 810734797835190300) (lf 130854635782310) (lf 130854635782310)) (node (lf 44535388905489) (lf 1099000916571226162) (lf 44535388905489) (lf 44535388905489)) (node (lf 2089207) (lf 882808893406216248) (lf 2089207) (lf 2089207))) (node (node (lf 114908697059469) (lf 954870335869190202) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825639465) (lf 6641584558137745408030) (lf 3825639465) (lf 3825639465)) (node (lf 5973286937) (lf 8707691942095406694412) (lf 5973286937) (lf 5973286937)) (lf 3162371)) (node (node (lf 10330573028832560971784) (lf 837748699420655632) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 46734412161093) (lf 92365419708456) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 103365234393126) (lf 1892547) (lf 1892547)) (lf 3375425))) (node (node (node (lf 1006706695) (lf 878285499884830736) (lf 1006706695) (lf 1006706695)) (node (lf 11342766215) (lf 9297870665461944008728) (lf 11342766215) (lf 11342766215)) (node (lf 130306155323595) (lf 918844281589432392) (lf 130306155323595) (lf 130306155323595)) (node (lf 17114718439) (lf 107763548586026) (lf 17114718439) (lf 17114718439))) (node (node (lf 1946263563) (lf 139651063988252) (lf 1946263563) (lf 1946263563)) (node (lf 1089973376418857106) (lf 92365419511836) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 696403) (lf 6789140484234552836104) (lf 696403) (lf 696403)) (node (lf 8523849851) (lf 1062963873886077008) (lf 8523849851) (lf 8523849851))) (node (node (lf 10134659219) (lf 6442975267) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559987) (lf 9297969747952281223198) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810635) (lf 738678309751390228) (lf 1810635) (lf 1810635)) (lf 3162383)) (node (node (lf 7969822190145161576584) (lf 7822131135164449013776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8412634141899923931268) (lf 9371783757939645825076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 828760198708920370) (lf 6778560549) (lf 6778560549)) (lf 3244363))) (node (node (node (lf 13745036271621) (lf 107212048171024) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104447402149) (lf 7527109335172172431384) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707800064226900869260) (lf 1144027563506270286) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662515) (lf 129754720993336) (lf 16443662515) (lf 16443662515))) (node (node (lf 112159850864772) (lf 954870333990141982) (lf 112159850864772) (lf 112159850864772)) (node (lf 103915996995749) (lf 954865381221548060) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834406036) (lf 936852085713534984) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9372081034555501134010)) (node (node (lf 83418980840616371454885892) (lf 1135019269370642508) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 139100906021045) (lf 7527172388865490616350) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321693) (lf 846767999343181844) (lf 6510321693) (lf 6510321693)) (lf 3473689)) (node (node (lf 1279072873654468628) (lf 7600896307069098344464) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 40136939708425) (lf 954862083492184116) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 936853186835775550) (lf 16577798375) (lf 16577798375)) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 8191210140077751713934) (lf 9298086833846011674640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7969930299079227113608) (lf 954865382027067450) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846266603) (lf 6789203550022498926628) (lf 16846266603) (lf 16846266603))) (node (node (lf 110512261111941) (lf 89620398997528) (lf 110512261111941) (lf 110512261111941)) (node (lf 164933992267812) (lf 9298077831044803428376) (lf 164933992267812) (lf 164933992267812)) (node (lf 44535523156041) (lf 1099000916034355242) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443547829) (lf 134156257230956) (lf 16443547829) (lf 16443547829))) (node (node (lf 7600770206283894702214) (lf 954870335466537012) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228325427) (lf 1135019264605519900) (lf 4228325427) (lf 4228325427)) (node (lf 1728663) (lf 6789167508031340363788) (lf 1728663) (lf 1728663)) (lf 14093884496544902398014)) (node (node (lf 10671562903) (lf 5829855753602429288464) (lf 10671562903) (lf 10671562903)) (node (lf 139650796044446) (lf 6862999535715749363752) (lf 139650796044446) (lf 139650796044446)) (node (lf 1585320401457348696) (lf 1098981673104474132) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391789))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 3557105701) (lf 83569326391320) (lf 3557105701) (lf 3557105701)) (node (lf 8634004080183119200394) (lf 954876376337989696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8389501005) (lf 127554489745446) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597722763) (lf 112163272884252) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 918821190502694940) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 134155385405556) (lf 6510223433) (lf 6510223433)) (node (lf 2023669) (lf 8707718987882426777656) (lf 2023669) (lf 2023669))) (node (node (lf 88520417976457) (lf 1135009371618508858) (lf 88520417976457) (lf 88520417976457)) (node (lf 3825541145) (lf 7600815249972386922526) (lf 3825541145) (lf 3825541145)) (node (lf 1777865) (lf 8781587004781436207116) (lf 1777865) (lf 1777865)) (lf 3293443)) (node (node (lf 101715094462601) (lf 927820693310242832) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926681115943859833552900) (lf 918826689403387944) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 11409817642) (lf 1925283) (lf 1925283)) (lf 3506497))) (node (node (node (lf 10134560903) (lf 107212047613968) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 7822176175558769311768) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886871693) (lf 9298113886230101524552) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976937) (lf 8707691958588081111082) (lf 7449976937) (lf 7449976937))) (node (node (lf 42333143965709) (lf 810737553727979550) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864371) (lf 98960341893148) (lf 64325255864371) (lf 64325255864371)) (node (lf 1990867) (lf 97865662087176) (lf 1990867) (lf 1990867)) (lf 8523833403)) (node (node (lf 12013723795) (lf 138549404860480) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 7600896314765679738910) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056415) (lf 828750302298963988) (lf 2056415) (lf 2056415)) (lf 3408145)) (node (node (lf 3959660571) (lf 6641584550441164013584) (lf 3959660571) (lf 3959660571)) (node (lf 5302198343) (lf 954862082686713908) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 1062947379332612146) (lf 15638241445) (lf 15638241445)) (lf 3490125))) (node (node (node (lf 40134926016521) (lf 1144021517400522768) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160357) (lf 9297996766251510611992) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028197556239) (lf 1144052852273938528) (lf 61028197556239) (lf 61028197556239)) (node (lf 2007157) (lf 13154877508) (lf 2007157) (lf 2007157))) (node (node (lf 9961593097067773902854) (lf 1135014319085289502) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 134702322573477) (lf 109955995140124) (lf 134702322573477) (lf 134702322573477)) (node (lf 729159) (lf 846758103201513484) (lf 729159) (lf 729159)) (lf 1711436586065690716)) (node (node (lf 99516071190661) (lf 113262784675918) (lf 99516071190661) (lf 99516071190661)) (node (lf 16912982196) (lf 9298059819944828796958) (lf 16912982196) (lf 16912982196)) (node (lf 8389369933) (lf 12617678868) (lf 8389369933) (lf 8389369933)) (lf 3440925)) (node (node (lf 1302559) (lf 9371783738148436525072) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 9372080995515052818484) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1062963872007028816) (lf 16040911015) (lf 16040911015)) (lf 3490139)))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 10805821592) (lf 1134986279256850448) (lf 10805821592) (lf 10805821592)) (node (lf 8560262142083443753096) (lf 1144016568389992506) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 846777896021721124) (lf 16040943819) (lf 16040943819))) (node (node (lf 110512261243017) (lf 1144021517937393688) (lf 110512261243017) (lf 110512261243017)) (node (lf 11476983951) (lf 9298086838244058185752) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412361) (lf 14966833214) (lf 53331750412361) (lf 53331750412361)) (node (lf 134705544077493) (lf 9002839868166017318962) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 44531361898505) (lf 1144013272338382900) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228325399) (lf 1135020364117164060) (lf 4228325399) (lf 4228325399)) (node (lf 2023575) (lf 12617613324) (lf 2023575) (lf 2023575)) (lf 17114816759)) (node (node (lf 711652314142883974) (lf 7526956208386795044880) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 175926223028280) (lf 837761893963087912) (lf 175926223028280) (lf 175926223028280)) (node (lf 106994141370981130044981282) (lf 828752502127525924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 6641539518842936737816) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928820162573) (lf 116554675683392) (lf 59928820162573) (lf 59928820162573)) (node (lf 138554371817700) (lf 8560090982201348735014) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10403045515) (lf 116559171977244) (lf 10403045515) (lf 10403045515)) (node (lf 7718002739) (lf 1134993975837704220) (lf 7718002739) (lf 7718002739)) (node (lf 114912858317001) (lf 76974940848136) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007257) (lf 8707800052675719594040) (lf 2007257) (lf 2007257))) (node (node (lf 720655664502898824) (lf 109962102112320) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101716973658265) (lf 9371702681051725103134) (lf 101716973658265) (lf 101716973658265)) (node (lf 1007709) (lf 936836692953399310) (lf 1007709) (lf 1007709)) (lf 3514795)) (node (node (lf 119307280490633) (lf 1143993478645252112) (lf 119307280490633) (lf 119307280490633)) (node (lf 125908377215173) (lf 1134999473396383784) (lf 125908377215173) (lf 125908377215173)) (node (lf 8929278100447367282850) (lf 1540256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195205))) (node (node (node (lf 11208351879) (lf 878300893047848976) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 810731500105793560) (lf 57728185999399) (lf 57728185999399)) (node (lf 121510062301325) (lf 954875277631717452) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657385143260479568) (lf 107764085456946) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 81000833945388945089052676) (lf 89620801388574) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 954862082686615580) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 127552476479496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980599027)) (node (node (lf 15944596496403) (lf 954873085252239432) (lf 15944596496403) (lf 15944596496403)) (node (lf 102816351084699) (lf 9371783745845017919518) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056395) (lf 1071944682177413140) (lf 2056395) (lf 2056395)) (lf 3522835)) (node (node (lf 10671579283) (lf 6862999522521609830416) (lf 10671579283) (lf 10671579283)) (node (lf 13893181639) (lf 7600959377255090946100) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 1044936279357980728) (lf 16443547845) (lf 16443547845)) (lf 3490127))) (node (node (node (lf 79791760605869320014209028) (lf 878288798956634136) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1044928033423917192) (lf 927825091357048856) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465358) (lf 116009483894820) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724936101522781798452) (lf 15973449838) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 87420906365063) (lf 92369916002344) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973625493) (lf 6442975260) (lf 101716973625493) (lf 101716973625493)) (node (lf 778263) (lf 801728703997820940) (lf 778263) (lf 778263)) (lf 16980549869)) (node (node (lf 810731505810817156) (lf 116561319559252) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823350956091) (lf 918821191845249054) (lf 69823350956091) (lf 69823350956091)) (node (lf 16980353237) (lf 130851816718356) (lf 16980353237) (lf 16980353237)) (lf 3359007)) (node (node (lf 10551960982613777367054) (lf 954842291477413904) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135754527527676485877768) (lf 954865381221597242) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 6567788577942053109796) (lf 1908841) (lf 1908841)) (lf 3440993))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357582479) (lf 7822320286348798918672) (lf 88521357582479) (lf 88521357582479)) (node (lf 128106595147913) (lf 7822320309438543102010) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241481) (lf 101166076067876) (lf 15638241481) (lf 15638241481))) (node (node (lf 110511187370119) (lf 89620398735384) (lf 110511187370119) (lf 110511187370119)) (node (lf 12550758539) (lf 7600959361861928157208) (lf 12550758539) (lf 12550758539)) (node (lf 131405532684431) (lf 14161313828) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662549) (lf 127557308317776) (lf 16443662549) (lf 16443662549))) (node (node (lf 13892722831) (lf 98960341893155) (lf 13892722831) (lf 13892722831)) (node (lf 134702322458773) (lf 954873077803057180) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777875) (lf 1062937482385784844) (lf 1777875) (lf 1777875)) (lf 16980353213)) (node (node (lf 1237015) (lf 138549404860512) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 9298086841542593069086) (lf 8523341883) (lf 8523341883)) (node (lf 1040479) (lf 846777894947979284) (lf 1040479) (lf 1040479)) (lf 3522847))) (node (node (node (lf 1089541) (lf 3342709) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 810731499300290584) (lf 352291) (lf 352291)) (node (lf 5302214667) (lf 1135017065582231616) (lf 5302214667) (lf 5302214667)) (node (lf 1941613) (lf 1098981674178215972) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793767399558) (lf 98966985670684) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040583335) (lf 1143997876692320280) (lf 16040583335) (lf 16040583335)) (node (lf 5436465169) (lf 15571083368) (lf 5436465169) (lf 5436465169)) (node (lf 1040503) (lf 1071960077353467954) (lf 1040503) (lf 1040503))) (node (node (lf 1225023080250834952) (lf 918841538850160698) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11437512784544570589206) (lf 138546787385372) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 5973385241) (lf 846777894411108364) (lf 5973385241) (lf 5973385241)) (lf 9408965512754617893054)) (node (node (lf 10330573028832560988180) (lf 711647907975233552) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1630403) (lf 918826688061112360) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 1098968479770247204) (lf 1876131) (lf 1876131)) (lf 3506491))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682161262724) (lf 7600770210677578252312) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344827939109294114947084) (lf 1144052852273938496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 97867943788586) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 138549404860444) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089973376486105250) (lf 918826688060915740) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 114912791199888) (lf 1062937482117349384) (lf 114912791199888) (lf 114912791199888)) (node (lf 1777849) (lf 936856487249707076) (lf 1777849) (lf 1777849))) (node (node (lf 936836693155217544) (lf 113262784528448) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1531963) (lf 7600869293167915466782) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 846777894545326094) (lf 614427) (lf 614427)) (lf 3326217)) (node (node (lf 7969714099905612644488) (lf 7379409277394614468624) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 125908377182341) (lf 7822257255745224917044) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693637) (lf 15839002732) (lf 7315693637) (lf 7315693637)) (lf 3424585))) (node (node (node (lf 1122313) (lf 107212047908880) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 9371756720948718764056) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306960629901) (lf 954876377143345230) (lf 130306960629901) (lf 130306960629901)) (node (lf 202317388120144) (lf 12617973816) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 918813498284261508) (lf 927831144039825438) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916265447603) (lf 900822184887795740) (lf 103916265447603) (lf 103916265447603)) (node (lf 134704470204565) (lf 846777894142672904) (lf 134704470204565) (lf 134704470204565)) (lf 17114816699)) (node (node (lf 46732801155093) (lf 954875282128011340) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150619963546) (lf 86867861569566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321749) (lf 846766899831537684) (lf 6510321749) (lf 6510321749)) (lf 3375385)) (node (node (lf 837756402512576650) (lf 9371756716550672252944) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15503777927) (lf 9371864822732938641460) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 127555966599272) (lf 7047274535) (lf 7047274535)) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104918) (lf 918813495263854608) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128106595131529) (lf 918836585008037946) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 127554355527716) (lf 7449976939) (lf 7449976939))) (node (node (lf 110510650499205) (lf 918841536568459288) (lf 110510650499205) (lf 110510650499205)) (node (lf 7315218469) (lf 7600977376260437671960) (lf 7315218469) (lf 7315218469)) (node (lf 8781650092566125265038) (lf 1062972118612672548) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980549845) (lf 130857453863016) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671480967) (lf 918833290969448500) (lf 10671480967) (lf 10671480967)) (node (lf 9002839869819446395028) (lf 927853678659469340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777815) (lf 846766899294666764) (lf 1777815) (lf 1777815)) (lf 2089087)) (node (node (lf 253975) (lf 139651063988320) (lf 253975) (lf 253975)) (node (lf 17114325179) (lf 9371900839435329765406) (lf 17114325179) (lf 17114325179)) (node (lf 1826975) (lf 855787293226024980) (lf 1826975) (lf 1826975)) (lf 3211559))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 918817891967795224) (lf 1400995) (lf 1400995)) (node (lf 13758980235) (lf 112156629106752) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 101166210285606) (lf 8389501005) (lf 8389501005))) (node (node (lf 2885804043) (lf 10939269148) (lf 2885804043) (lf 2885804043)) (node (lf 130853293572238) (lf 837756396002066460) (lf 130853293572238) (lf 130853293572238)) (node (lf 6510223437) (lf 950373882933149752) (lf 6510223437) (lf 6510223437)) (node (lf 2023655) (lf 936852088934760504) (lf 2023655) (lf 2023655))) (node (node (lf 88520417992841) (lf 102265520914490) (lf 88520417992841) (lf 88520417992841)) (node (lf 3825639449) (lf 6862945487022662680606) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 855787292689154060) (lf 14564368585) (lf 14564368585)) (lf 3227907)) (node (node (lf 88520954929301) (lf 79169132396560) (lf 88520954929301) (lf 88520954929301)) (node (lf 46734412128261) (lf 1134999473396121640) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892515) (lf 936839992696242214) (lf 1892515) (lf 1892515)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 79167186239504) (lf 2617319431) (lf 2617319431)) (node (lf 15503532199) (lf 9371657641756916432920) (lf 15503532199) (lf 15503532199)) (node (lf 114912724082829) (lf 9298077857433082495048) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 127554758180906) (lf 16040911055) (lf 16040911055))) (node (node (lf 42333143932939) (lf 756694358199435294) (lf 42333143932939) (lf 42333143932939)) (node (lf 1482805) (lf 1134999473395925020) (lf 1482805) (lf 1482805)) (node (lf 679955) (lf 91268592222216) (lf 679955) (lf 679955)) (node (lf 8389615731) (lf 1098992670905106512) (lf 8389615731) (lf 8389615731))) (node (node (lf 10403094675) (lf 10939531328) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559979) (lf 9371756724247253647390) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056413) (lf 747685509006147604) (lf 2056413) (lf 2056413)) (lf 3244303)) (node (node (lf 7969822190145161560200) (lf 711647912404434960) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8412670170696942895236) (lf 900818886352961588) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 103366039699506) (lf 15906709733) (lf 15906709733)) (lf 3342667))) (node (node (node (lf 40133315338245) (lf 1134996725959720976) (lf 40133315338245) (lf 40133315338245)) (node (lf 128105521160359) (lf 7600896311467144855576) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707854109071898132620) (lf 1135023662652194900) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880243) (lf 130854232637496) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 89620801650718) (lf 1171471) (lf 1171471)) (node (lf 103915996995733) (lf 102261024309276) (lf 103915996995733) (lf 103915996995733)) (node (lf 9002984002601856041108) (lf 1044938476770623496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2072701)) (node (node (lf 99516071190675) (lf 1144026468625399884) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685099188) (lf 7600959365160463040542) (lf 12685099188) (lf 12685099188)) (node (lf 6241820749) (lf 93468420816916) (lf 6241820749) (lf 6241820749)) (lf 3522841)) (node (node (lf 1279072873654468620) (lf 7822257235954015617040) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 57729796874309) (lf 9371900851529957670964) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 936856485370658884) (lf 15638257863) (lf 15638257863)) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (node (lf 88521357598865) (lf 954842292282884112) (lf 88521357598865) (lf 88521357598865)) (node (lf 8560226109437932765320) (lf 9298113878533520130106) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 846774597486788644) (lf 15906726091) (lf 15906726091))) (node (node (lf 92919001391241) (lf 107212585041944) (lf 92919001391241) (lf 92919001391241)) (node (lf 1351139264657915916) (lf 9371864807339775852568) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 53331750412365) (lf 14161428530) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443416757) (lf 134156391448686) (lf 16443416757) (lf 16443416757))) (node (node (lf 1187857) (lf 98966986031156) (lf 1187857) (lf 1187857)) (node (lf 3825623079) (lf 1144026463994478620) (lf 3825623079) (lf 3825623079)) (node (lf 1826967) (lf 846770197829599244) (lf 1826967) (lf 1826967)) (lf 14093884496544365527102)) (node (node (lf 10268893319) (lf 6641512492847125954576) (lf 10268893319) (lf 10268893319)) (node (lf 175926223028280) (lf 810740296198815784) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348688) (lf 747687708834709540) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457325))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 1134990677302804504) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679437) (lf 113256140750912) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 129753513033766) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10403029131) (lf 113260637044764) (lf 10403029131) (lf 10403029131)) (node (lf 3959857203) (lf 927828389891653660) (lf 3959857203) (lf 3959857203)) (node (lf 53331750363153) (lf 950373883335802942) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023657) (lf 8781505964177399201848) (lf 2023657) (lf 2023657))) (node (node (lf 114908697043081) (lf 1135009369000796218) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953542185) (lf 7822176178857304195102) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564270233) (lf 720657313769357326) (lf 14564270233) (lf 14564270233)) (lf 3318163)) (node (node (lf 88520954912905) (lf 954842291477118992) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111747322053) (lf 9298077839840896450600) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 1062942981286101034) (lf 1990851) (lf 1990851)) (lf 3522881))) (node (node (node (lf 11208302727) (lf 734173610343907344) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 756688306724732952) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323589) (lf 1144024264971386952) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976913) (lf 1062952877561839658) (lf 7449976913) (lf 7449976913))) (node (node (lf 5167521805) (lf 878300893987373086) (lf 5167521805) (lf 5167521805)) (node (lf 29140480991253) (lf 900818886352863260) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728659) (lf 101164197019656) (lf 1728659) (lf 1728659)) (lf 8255332411)) (node (node (lf 12013756563) (lf 138551552344128) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 7822257243650597011486) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826971) (lf 103364831641620) (lf 1826971) (lf 1826971)) (lf 3457297)) (node (node (lf 2080595987) (lf 6862945479326081286160) (lf 2080595987) (lf 2080595987)) (node (lf 6912811079) (lf 98962489475124) (lf 6912811079) (lf 6912811079)) (node (lf 16443613413) (lf 1098976176351641650) (lf 16443613413) (lf 16443613413)) (lf 3359055))) (node (node (node (lf 40134926082057) (lf 89620398440472) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 9371783742546483036184) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028197523471) (lf 122606285127700) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329415253) (lf 13960183888) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 87420906365067) (lf 1144021518340046878) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322573461) (lf 112155286831132) (lf 134702322573461) (lf 134702322573461)) (node (lf 974937) (lf 738678309214519308) (lf 974937) (lf 974937)) (lf 1711436585663037532)) (node (node (lf 117108257235077) (lf 1135020368882270286) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564735) (lf 9371846796239801221150) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 107762072190996) (lf 6241755165) (lf 6241755165)) (lf 3473693)) (node (node (lf 10551960965571011592206) (lf 900799095143661584) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729796874249) (lf 900822184887844922) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 1062977066146562152) (lf 16577781927) (lf 16577781927)) (lf 3318163)))) (node (node (node (node (lf 1597579) (lf 3506545) (lf 1597579) (lf 1597579)) (node (lf 10805821584) (lf 1143993478645809168) (lf 10805821584) (lf 10805821584)) (node (lf 1663051) (lf 918844280247222336) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 8707691955289546227748) (lf 16040943787) (lf 16040943787))) (node (node (lf 6198790635083801870468) (lf 89620801110044) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040419495) (lf 954846690329395224) (lf 16040419495) (lf 16040419495)) (node (lf 5436465225) (lf 14161576004) (lf 5436465225) (lf 5436465225)) (node (lf 9298262528114529304756) (lf 855787295239290930) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 44531361882121) (lf 1144021519816441908) (lf 44531361882121) (lf 44531361882121)) (node (lf 7986470969) (lf 1144027563506122780) (lf 7986470969) (lf 7986470969)) (node (lf 9076798002143725928598) (lf 107761535320076) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114816751)) (node (node (lf 1253401) (lf 7600743184681767469072) (lf 1253401) (lf 1253401)) (node (lf 21475369016) (lf 7527109343968265453608) (lf 21475369016) (lf 21475369016)) (node (lf 1892581) (lf 103365100175396) (lf 1892581) (lf 1892581)) (lf 3424567))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 810740302977712260) (lf 6862900447727854010392) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 59928551661581) (lf 1135023662652096576) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233612) (lf 846777896155938854) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 11476787339) (lf 116553870237724) (lf 11476787339) (lf 11476787339)) (node (lf 102816485367955) (lf 810740295393411100) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858316945) (lf 720657313366704136) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007225) (lf 9003074058645175894072) (lf 2007225) (lf 2007225))) (node (node (lf 7674566190327676371080) (lf 109964249595968) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416622761) (lf 6862999530218191224862) (lf 12416622761) (lf 12416622761)) (node (lf 761883) (lf 1098966279539032078) (lf 761883) (lf 761883)) (lf 3547567)) (node (node (lf 101715631349897) (lf 6198817656675055681552) (lf 101715631349897) (lf 101715631349897)) (node (lf 117111478853765) (lf 1144006672785342504) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 12751994942) (lf 7315726437) (lf 7315726437)) (lf 3227973))) (node (node (node (lf 13355835527) (lf 837759150552727568) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 7600869289869380583448) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323533) (lf 9298113888429124780108) (lf 130306155323533) (lf 130306155323533)) (node (lf 202317522370664) (lf 127555295051826) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 112709673787531) (lf 107212987432990) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864357) (lf 98962489376796) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 129751499767816) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16980599019)) (node (node (lf 29139004465171) (lf 1135017070347386952) (lf 29139004465171) (lf 29139004465171)) (node (lf 138001260109995) (lf 900806791725056030) (lf 138001260109995) (lf 138001260109995)) (node (lf 1663131) (lf 1098966279941685268) (lf 1663131) (lf 1663131)) (lf 3178773)) (node (node (lf 10671579275) (lf 810727102059282448) (lf 10671579275) (lf 10671579275)) (node (lf 15503794375) (lf 900818887963639860) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 1062950677867495480) (lf 16443547813) (lf 16443547813)) (lf 3539279))) (node (node (node (lf 84122371432583) (lf 810737553325326360) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044936279962468488) (lf 954846689523925016) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929432590) (lf 122606553661476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724904574675183108148) (lf 16376103028) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9731956871) (lf 107213658521640) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025317) (lf 138546787123228) (lf 134702591025317) (lf 134702591025317)) (node (lf 974919) (lf 103364831576076) (lf 974919) (lf 974919)) (lf 16980549853)) (node (node (lf 954846693886673028) (lf 1135023667417153620) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362592287) (lf 9298077834343338311710) (lf 4362592287) (lf 4362592287)) (node (lf 16980353229) (lf 134150351650836) (lf 16980353229) (lf 16980353229)) (lf 3408159)) (node (node (lf 86441664369572064459407374) (lf 79171280175120) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135754527527676485861384) (lf 102261024358458) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047028777) (lf 93469494558756) (lf 7047028777) (lf 7047028777)) (lf 3473761))))) (node (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (node (lf 105014166282383) (lf 900799096754339856) (lf 105014166282383) (lf 105014166282383)) (node (lf 128107132035269) (lf 900822186498523194) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241449) (lf 12617809956) (lf 15638241449) (lf 15638241449))) (node (node (lf 110512261111943) (lf 83567380529176) (lf 110512261111943) (lf 110512261111943)) (node (lf 15772115115) (lf 7822320290746845429784) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125297862) (lf 14966620196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662517) (lf 129756331606096) (lf 16443662517) (lf 16443662517))) (node (node (lf 10671480971) (lf 98966985769012) (lf 10671480971) (lf 10671480971)) (node (lf 6936804533563976614036) (lf 109957605818396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827033) (lf 1098966279404814348) (lf 1827033) (lf 1827033)) (lf 139104664527037)) (node (node (lf 2080579607) (lf 138546787385411) (lf 2080579607) (lf 2080579607)) (node (lf 69823216705567) (lf 9371873817837565493278) (lf 69823216705567) (lf 69823216705567)) (node (lf 778271) (lf 8707691946493453205524) (lf 778271) (lf 778271)) (lf 3227941))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 837753097467166744) (lf 417827) (lf 417827)) (node (lf 99740291179273090748661770) (lf 1144024264971190336) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389501029) (lf 9003074047650059616292) (lf 8389501029) (lf 8389501029))) (node (node (lf 7379454317793767399556) (lf 107214463729692) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040386703) (lf 9372080980121890029592) (lf 16040386703) (lf 16040386703)) (node (lf 53331750395977) (lf 16376291444) (lf 53331750395977) (lf 53331750395977)) (node (lf 974951) (lf 1098981675117740082) (lf 974951) (lf 974951))) (node (node (lf 79724190736521) (lf 927848738104918074) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 139646433230876) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 7231952416195958210572) (lf 6510288969) (lf 6510288969)) (lf 2089213)) (node (node (lf 84628054252196339615170568) (lf 756683904920027152) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1663171) (lf 927833887450071080) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 11141382182) (lf 1925351) (lf 1925351)) (lf 3522875))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 7822131139562495524888) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114897932) (lf 7600977402648716738632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735119) (lf 101166478721066) (lf 8523735119) (lf 8523735119))) (node (node (lf 1155085) (lf 138551552344092) (lf 1155085) (lf 1155085)) (node (lf 1089970077883973778) (lf 927833887449874460) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 114912791167120) (lf 90169080578056) (lf 114912791167120) (lf 114912791167120)) (node (lf 1108019664322756792) (lf 1044942878306795588) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 3422724115) (lf 116559171977280) (lf 3422724115) (lf 3422724115)) (node (lf 11585104751532957909018) (lf 7822230222052832739358) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1007643) (lf 8707800029585975410702) (lf 1007643) (lf 1007643)) (lf 3195149)) (node (node (lf 7969822190145161576596) (lf 7526983229984559317008) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8412670172896167502018) (lf 837768493180338228) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 15973220462) (lf 7315693605) (lf 7315693605)) (lf 3457353))) (node (node (node (lf 40133315338247) (lf 918841536031588368) (lf 40133315338247) (lf 40133315338247)) (node (lf 101716168335525) (lf 837753097870065688) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854109071898132676) (lf 9298113889528636407886) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852679219) (lf 114361557975096) (lf 7852679219) (lf 7852679219))) (node (node (lf 112159850864778) (lf 927848736225869854) (lf 112159850864778) (lf 112159850864778)) (node (lf 101716973740197) (lf 918836583665713180) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406084) (lf 8560117987306438590472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846315707)) (node (node (lf 46732801187861) (lf 954875284275494988) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224218816401005428890) (lf 1134993975837982750) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321741) (lf 9002749779680795328532) (lf 6510321741) (lf 6510321741)) (lf 3408153)) (node (node (lf 1279038238836817932) (lf 837748699823554576) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8486430125394151096454) (lf 927840485727911988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 129754989854828) (lf 7449927719) (lf 7449927719)) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843104910) (lf 7822347307946563190800) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107668971721) (lf 7822347331036307374138) (lf 128107668971721) (lf 128107668971721)) (node (lf 7181262891) (lf 129753378816036) (lf 7181262891) (lf 7181262891))) (node (node (lf 92919001325701) (lf 927848735823216664) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315218445) (lf 7822338305145354944536) (lf 7315218445) (lf 7315218445)) (node (lf 8781650092016033906830) (lf 1099000915631702052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549813) (lf 134155988795496) (lf 16980549813) (lf 16980549813))) (node (node (lf 13892706439) (lf 927848737702264884) (lf 13892706439) (lf 13892706439)) (node (lf 9002857884217955877012) (lf 954875276826345500) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728711) (lf 91268860657676) (lf 1728711) (lf 1728711)) (lf 69827243663423)) (node (node (lf 188423) (lf 1144052856904466556) (lf 188423) (lf 188423)) (node (lf 140200551866527) (lf 1134993975838244894) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738600517712) (lf 882808890990297108) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309863))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 927825091356753944) (lf 1466531) (lf 1466531)) (node (lf 13893197963) (lf 1135019264605519936) (lf 13893197963) (lf 13893197963)) (node (lf 1024109) (lf 12617826342) (lf 1024109) (lf 1024109))) (node (node (lf 5033287691) (lf 13086752796) (lf 5033287691) (lf 5033287691)) (node (lf 130854635782286) (lf 86865713807388) (lf 130854635782286) (lf 130854635782286)) (node (lf 53331750395921) (lf 1062965522885083192) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114783987) (lf 1062952878501363768) (lf 17114783987) (lf 17114783987))) (node (node (lf 114908697059465) (lf 107214866743354) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362543145) (lf 756691603112132638) (lf 4362543145) (lf 4362543145)) (node (lf 1777877) (lf 1062952875548573708) (lf 1777877) (lf 1777877)) (lf 3252619)) (node (node (lf 101715094462613) (lf 900799095143366672) (lf 101715094462613) (lf 101715094462613)) (node (lf 97926681079912863791333380) (lf 1144006672785080360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1044926383753330726) (lf 1990891) (lf 1990891)) (lf 3440961))) (node (node (node (lf 2617368583) (lf 89619861569552) (lf 2617368583) (lf 2617368583)) (node (lf 1035920284480454790) (lf 6862945483724127797272) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886871749) (lf 927851480844189768) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718415) (lf 129753781469226) (lf 17114718415) (lf 17114718415))) (node (node (lf 15944059559941) (lf 878294296917508126) (lf 15944059559941) (lf 15944059559941)) (node (lf 31339638579237) (lf 1144006672784883740) (lf 31339638579237) (lf 31339638579237)) (node (lf 1745107) (lf 6567788562548890320904) (lf 1745107) (lf 1745107)) (node (lf 8389615723) (lf 9003074065242245660740) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013707411) (lf 6442999872) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648939) (lf 837756396404949022) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810587) (lf 10738630676) (lf 1810587) (lf 1810587)) (lf 3293455)) (node (node (lf 1269787) (lf 9297870661063897497616) (lf 1269787) (lf 1269787)) (node (lf 8412670172895966150788) (lf 918833285130879028) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 936846589766008882) (lf 16443580645) (lf 16443580645)) (lf 3391821))) (node (node (node (lf 22541666230281) (lf 1135014318145765392) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402121) (lf 7822257240352062128152) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854107422429315212) (lf 1144030862041153620) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846315699) (lf 134152767569976) (lf 16846315699) (lf 16846315699))) (node (node (lf 43432789811215) (lf 107212987695134) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702859460787) (lf 1135009369000722460) (lf 134702859460787) (lf 134702859460787)) (node (lf 9003002017000365523092) (lf 720657313635139596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1711436586065756268)) (node (node (lf 117108257235091) (lf 954876383787122766) (lf 117108257235091) (lf 117108257235091)) (node (lf 138551150198964) (lf 7822320294045380313118) (lf 138551150198964) (lf 138551150198964)) (node (lf 8389369941) (lf 97866467393556) (lf 8389369941) (lf 8389369941)) (lf 3375389)) (node (node (lf 10478164980977407000588) (lf 837748701971038224) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535120437257) (lf 1135006070466150452) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 1062957274937262148) (lf 15638257831) (lf 15638257831)) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3441009) (lf 1597575) (lf 1597575)) (node (lf 88521290481808) (lf 9298113855443775946768) (lf 88521290481808) (lf 88521290481808)) (node (lf 8560262138234951729288) (lf 9371900854828492554298) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 8560090981101837107236) (lf 15906726059) (lf 15906726059))) (node (node (lf 110511187435657) (lf 1134996726496591896) (lf 110511187435657) (lf 110511187435657)) (node (lf 164933992218636) (lf 7822347312344609701912) (lf 164933992218636) (lf 164933992218636)) (node (lf 5436465229) (lf 1728700) (lf 5436465229) (lf 5436465229)) (node (lf 139104664461493) (lf 846777896961245234) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9346855575561) (lf 107214464090164) (lf 9346855575561) (lf 9346855575561)) (node (lf 7986421811) (lf 954876376337989660) (lf 7986421811) (lf 7986421811)) (node (lf 2023623) (lf 97865930522636) (lf 2023623) (lf 2023623)) (lf 14093884494345342271550)) (node (node (lf 10671546515) (lf 6862873421732043227152) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028280) (lf 810740298346299432) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457315920) (lf 11007164452) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (node (lf 99517145063557) (lf 1143997876691763224) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928820162629) (lf 1135020364117164096) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 134151559610406) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476770955) (lf 113262784528412) (lf 11476770955) (lf 11476770955)) (node (lf 3557187603) (lf 954849988058529820) (lf 3557187603) (lf 3557187603)) (node (lf 5436416017) (lf 1099008066416705644) (lf 5436416017) (lf 5436416017)) (node (lf 2023609) (lf 7674728341350577111096) (lf 2023609) (lf 2023609))) (node (node (lf 114909770817677) (lf 1135014320964337722) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737953542169) (lf 756691605259616286) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777817) (lf 10738581518) (lf 1777817) (lf 1777817)) (lf 3326211)) (node (node (lf 101715631349909) (lf 79171279880208) (lf 101715631349909) (lf 101715631349909)) (node (lf 125907840344261) (lf 954855486422417448) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 11946688562) (lf 1990819) (lf 1990819)) (lf 3547567))) (node (node (node (lf 13355786375) (lf 878288798419763216) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 9371702677753190219800) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724033677) (lf 7822347340931912024140) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449944145) (lf 101167015591986) (lf 7449944145) (lf 7449944145))) (node (node (lf 42333143932933) (lf 837759151492251678) (lf 42333143932933) (lf 42333143932933)) (node (lf 64324987412517) (lf 918833285130780700) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 12617580552) (lf 1744981) (lf 1744981)) (lf 8255266875)) (node (node (lf 7748434236364146507923) (lf 139648916504640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 837756398552432670) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056403) (lf 855771900063236116) (lf 2056403) (lf 2056403)) (lf 3522833)) (node (node (lf 2080595979) (lf 756683906530738192) (lf 2080595979) (lf 2080595979)) (node (lf 6912860231) (lf 1135006070465888308) (lf 6912860231) (lf 6912860231)) (node (lf 15906676933) (lf 103366442352696) (lf 15906676933) (lf 15906676933)) (lf 3408207))) (node (node (node (lf 79791760605864921497911300) (lf 107212584484888) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 828755251310133384) (lf 900803493190172696) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929465414) (lf 14161182740) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727329300565) (lf 15570796648) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 9731956875) (lf 837761900606865448) (lf 9731956875) (lf 9731956875)) (node (lf 103916265447589) (lf 113254932676636) (lf 103916265447589) (lf 103916265447589)) (node (lf 729111) (lf 747685508469276684) (lf 729111) (lf 729111)) (lf 16980599021)) (node (node (lf 117110136316053) (lf 1144027568137027662) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362592315) (lf 7600977379558972555294) (lf 4362592315) (lf 4362592315)) (node (lf 8389369885) (lf 127553281785876) (lf 8389369885) (lf 8389369885)) (lf 3490077)) (node (node (lf 10551960982613777399830) (lf 918813493921579024) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 99135754527527676485877828) (lf 918836583665762362) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 1099008062188847212) (lf 15503777959) (lf 15503777959)) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3178869) (lf 1335443) (lf 1335443)) (node (lf 10805772432) (lf 9372080975723843518480) (lf 10805772432) (lf 10805772432)) (node (lf 5302231115) (lf 927851479636181056) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 9002839860469435924516) (lf 16846250155) (lf 16846250155))) (node (node (lf 7379382255801213173892) (lf 107212987154460) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819193999) (lf 9298113859841822457880) (lf 12819193999) (lf 12819193999)) (node (lf 44535523123217) (lf 14161674320) (lf 44535523123217) (lf 44535523123217)) (node (lf 2023543) (lf 882808893003563058) (lf 2023543) (lf 2023543))) (node (node (lf 10035389073414974177288) (lf 102265520652346) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4228276263) (lf 116554675683356) (lf 4228276263) (lf 4228276263)) (node (lf 1777753) (lf 127552744914956) (lf 1777753) (lf 1777753)) (lf 17114816703)) (node (node (lf 31337759285257) (lf 7822104113566684741648) (lf 31337759285257) (lf 31337759285257)) (node (lf 565315) (lf 7822257249148155150376) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 936838893184614436) (lf 1925349) (lf 1925349)) (lf 3506487))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682362613922) (lf 711652308303462424) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 100344827939109294114947140) (lf 1144030862041055296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 138554371817676) (lf 936852087726800934) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 13624270987) (lf 116561319460892) (lf 13624270987) (lf 13624270987)) (node (lf 133603213615283) (lf 837761893560287260) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858284177) (lf 81372987424776) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443580601) (lf 936853188714823742) (lf 16443580601) (lf 16443580601))) (node (node (lf 936828446616682632) (lf 112161125400640) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416622745) (lf 810734798640676894) (lf 12416622745) (lf 12416622745)) (node (lf 680011) (lf 101164599672846) (lf 680011) (lf 680011)) (lf 3178761)) (node (node (lf 119307817394313) (lf 6641539514444890226704) (lf 119307817394313) (lf 119307817394313)) (node (lf 125908377247941) (lf 837768491032854580) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 13154648132) (lf 7852597349) (lf 7852597349)) (lf 3260741))) (node (node (node (lf 11208417415) (lf 878304191582781456) (lf 11208417415) (lf 11208417415)) (node (lf 31338833158153) (lf 7822230218754297856024) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306960629957) (lf 9371900864724097204300) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657385143260479568) (lf 129754318340146) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 112709673787525) (lf 900827138461597726) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864341) (lf 1135006070465789980) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 134149546344456) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980598971)) (node (node (lf 46731190509587) (lf 1144024267454660680) (lf 46731190509587) (lf 46731190509587)) (node (lf 7010609527555859234970) (lf 918821190502973470) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056347) (lf 90169885884436) (lf 2056347) (lf 2056347)) (lf 3277077)) (node (node (lf 12550660251) (lf 7600869285471334072336) (lf 12550660251) (lf 12550660251)) (node (lf 13490512007) (lf 9371846808334429126708) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 104466222415934) (lf 15369543845) (lf 15369543845)) (lf 3391829))) (node (node (node (lf 92918464454791) (lf 837759151089598488) (lf 92918464454791) (lf 92918464454791)) (node (lf 1044936279962452104) (lf 83569326686232) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100949364644899552838074382) (lf 114359947386960) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 112434676543674628493180980) (lf 114361960628286) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 113809185431687) (lf 954870334661230632) (lf 113809185431687) (lf 113809185431687)) (node (lf 103915996881045) (lf 139646432968732) (lf 103915996881045) (lf 103915996881045)) (node (lf 581655) (lf 882793497290637324) (lf 581655) (lf 581655)) (lf 16980549821)) (node (node (lf 954862087250813074) (lf 1144030864524427348) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8523358271) (lf 9371864810638310735902) (lf 8523358271) (lf 8523358271)) (node (lf 138553297895628) (lf 6789203541226405904404) (lf 138553297895628) (lf 138553297895628)) (lf 3440927)) (node (node (lf 88521357615255) (lf 1134986279256588304) (lf 88521357615255) (lf 88521357615255)) (node (lf 114912455614661) (lf 1135009369000771642) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282128667113555558440) (lf 6789167521225479897124) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490145))))) (node (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 105014032031887) (lf 7600977371862391160848) (lf 105014032031887) (lf 105014032031887)) (node (lf 114912455598217) (lf 9298059835337991585850) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638012073) (lf 107763145932836) (lf 15638012073) (lf 15638012073))) (node (node (lf 84122371432581) (lf 107212584779800) (lf 84122371432581) (lf 84122371432581)) (node (lf 1053944578863022218) (lf 900803494800850968) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8191291231262545068174) (lf 1004400584444756004) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664576181) (lf 130855843250256) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 113810124955787) (lf 98960543318068) (lf 113810124955787) (lf 113810124955787)) (node (lf 9002857885867424759972) (lf 1135017065582231580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777863) (lf 90169349013516) (lf 1777863) (lf 1777863)) (lf 139104127525053)) (node (node (lf 1677910023) (lf 138551552344160) (lf 1677910023) (lf 1677910023)) (node (lf 8523341855) (lf 954849988864278558) (lf 8523341855) (lf 8523341855)) (node (lf 1827023) (lf 8781478922788425629716) (lf 1827023) (lf 1827023)) (lf 3309861))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 83567178907672) (lf 1351843) (lf 1351843)) (node (lf 13893214411) (lf 927853678659469376) (lf 13893214411) (lf 13893214411)) (node (lf 7315693645) (lf 93469628776486) (lf 7315693645) (lf 7315693645))) (node (node (lf 1006739467) (lf 102265520603164) (lf 1006739467) (lf 1006739467)) (node (lf 104465014505614) (lf 756691601501437980) (lf 104465014505614) (lf 104465014505614)) (node (lf 5436448841) (lf 122608164421682) (lf 5436448841) (lf 5436448841)) (node (lf 2023667) (lf 855787295641944120) (lf 2023667) (lf 2023667))) (node (node (lf 88520417992845) (lf 954865386523361338) (lf 88520417992845) (lf 88520417992845)) (node (lf 4362543157) (lf 1144052852273938460) (lf 4362543157) (lf 4362543157)) (node (lf 6510288921) (lf 7674674273965792755724) (lf 6510288921) (lf 6510288921)) (lf 2081020)) (node (node (lf 10330573028832560988168) (lf 810727101253779472) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1613893) (lf 954855485616947240) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 828753601639153702) (lf 1990887) (lf 1990887)) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 3539327) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144904496058220550) (lf 711652310450946072) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082885) (lf 7822338331533634011208) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718443) (lf 12617859114) (lf 17114718443) (lf 17114718443))) (node (node (lf 15944059559947) (lf 139648916504604) (lf 15944059559947) (lf 15944059559947)) (node (lf 8929061900174174208146) (lf 954855485616750620) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912656949392) (lf 6567779555349635563528) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056315) (lf 1044949475376562256) (lf 2056315) (lf 2056315))) (node (node (lf 82814444134824463330082835) (lf 116561319460928) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11585104751532957843482) (lf 810734800788160542) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608356753915930) (lf 8781587005880947834894) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3244301)) (node (node (lf 7969822186296669536392) (lf 7600770206279531741200) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7822338331541218279556) (lf 9297996781644673400884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 16375873652) (lf 7852564549) (lf 7852564549)) (lf 3539273))) (node (node (node (lf 40133852209159) (lf 89619862126608) (lf 40133852209159) (lf 40133852209159)) (node (lf 92919941079177) (lf 7379535382582227583000) (lf 92919941079177) (lf 92919941079177)) (node (lf 8117504253868195217548) (lf 1135020364117311566) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846332147) (lf 127555697705016) (lf 16846332147) (lf 16846332147))) (node (node (lf 112159649513604) (lf 954852741804097566) (lf 112159649513604) (lf 112159649513604)) (node (lf 101716973740181) (lf 927843783054671900) (lf 101716973740181) (lf 101716973740181)) (node (lf 8117540287063797563540) (lf 882808890184990728) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16846250171)) (node (node (lf 83418980840614172431630340) (lf 112163273048140) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227823600260169882) (lf 1144001175226941470) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389402717) (lf 91269397528596) (lf 8389402717) (lf 8389402717)) (lf 3424537)) (node (node (lf 10478164980977407000588) (lf 7527109330774125920272) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1646665) (lf 9298086853637220974644) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 134153036365940) (lf 16040927463) (lf 16040927463)) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843072142) (lf 927820694518611984) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262142083443769540) (lf 927843784262795322) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960235) (lf 134151425392676) (lf 16040960235) (lf 16040960235))) (node (node (lf 110511187370117) (lf 954870333587488792) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315169293) (lf 918817893310365720) (lf 7315169293) (lf 7315169293)) (node (lf 1712209) (lf 950373881725190182) (lf 1712209) (lf 1712209)) (node (lf 16443547861) (lf 130857722298476) (lf 16443547861) (lf 16443547861))) (node (node (lf 13892837519) (lf 954862087988478004) (lf 13892837519) (lf 13892837519)) (node (lf 9002857885867424645268) (lf 112156629106716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2023635) (lf 93467883945996) (lf 2023635) (lf 2023635)) (lf 14093884496544902529118)) (node (node (lf 10268893331) (lf 684626310076760080) (lf 10268893331) (lf 10268893331)) (node (lf 17114325151) (lf 1144001175227203614) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 936852086518841364) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326247))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 954846689523630104) (lf 1351717) (lf 1351717)) (node (lf 15772246155) (lf 1144026463994478656) (lf 15772246155) (lf 15772246155)) (node (lf 893005) (lf 114360350015526) (lf 893005) (lf 893005))) (node (node (lf 5033517067) (lf 109964249595932) (lf 5033517067) (lf 5033517067)) (node (lf 130854635749518) (lf 900806791724777500) (lf 130854635749518) (lf 130854635749518)) (node (lf 5436448785) (lf 1062972119954849848) (lf 5436448785) (lf 5436448785)) (node (lf 17114783975) (lf 1098981675520393272) (lf 17114783975) (lf 17114783975))) (node (node (lf 114909770817679) (lf 1135009369000722467) (lf 114909770817679) (lf 114909770817679)) (node (lf 4362543129) (lf 7527028273677414498334) (lf 4362543129) (lf 4362543129)) (node (lf 14564368537) (lf 7674701295563557027852) (lf 14564368537) (lf 14564368537)) (lf 3285391)) (node (node (lf 88520954929289) (lf 918813493921284112) (lf 88520954929289) (lf 88520954929289)) (node (lf 97926681115941660810297348) (lf 7822338313941447966760) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 1062940782262845478) (lf 1925315) (lf 1925315)) (lf 3473729))) (node (node (node (lf 9597689991) (lf 79169333723152) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 756688304577249304) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 954873078608461896) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712696983758) (lf 134151828045866) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1946296333) (lf 810734797835231262) (lf 1946296333) (lf 1946296333)) (node (lf 31339638579221) (lf 837768490630152220) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728707) (lf 93467615510536) (lf 1728707) (lf 1728707)) (lf 8389615675)) (node (node (lf 10403111059) (lf 13087014976) (lf 10403111059) (lf 10403111059)) (node (lf 103916399648923) (lf 7527109338470707314718) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827019) (lf 801728704534691860) (lf 1827019) (lf 1827019)) (lf 3375377)) (node (node (lf 2080612379) (lf 9371657637358869921808) (lf 2080612379) (lf 2080612379)) (node (lf 1630279) (lf 927840484519837748) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 1044932980823097394) (lf 15638241477) (lf 15638241477)) (lf 3457357))) (node (node (node (lf 40133852274697) (lf 1144003925214478352) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168319113) (lf 837753100017549336) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854109071898083468) (lf 9372081013107238862932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224480056519836713138) (lf 12752224318) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9961376916589078724614) (lf 1134996726899245086) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 99517816152213) (lf 1144016568389681180) (lf 99517816152213) (lf 99517816152213)) (node (lf 729171) (lf 81373255860236) (lf 729171) (lf 729171)) (lf 1711436586065756252)) (node (node (lf 117110136283283) (lf 113260637192270) (lf 117110136283283) (lf 117110136283283)) (node (lf 16912982202) (lf 900806793335734302) (lf 16912982202) (lf 16912982202)) (node (lf 6241820701) (lf 101165002326036) (lf 6241820701) (lf 6241820701)) (lf 3391773)) (node (node (lf 1279072873654419468) (lf 9297996761853464100880) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 48933166948361) (lf 1144013269855109172) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 1044949473497514064) (lf 16040911047) (lf 16040911047)) (lf 3440987)))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 88521290481808) (lf 9371900831738748370960) (lf 88521290481808) (lf 88521290481808)) (node (lf 8560262142083443769480) (lf 1135009369001033786) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846282987) (lf 9002812838871671652388) (lf 16846282987) (lf 16846282987))) (node (node (lf 110512261177481) (lf 1135014318682636312) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819194023) (lf 927825092565123096) (lf 12819194023) (lf 12819194023)) (node (lf 44535523155985) (lf 1827004) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104664330421) (lf 8707691962986127622194) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44531361898509) (lf 1135014320561684532) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228325415) (lf 113256140750876) (lf 4228325415) (lf 4228325415)) (node (lf 1630359) (lf 101164465455116) (lf 1630359) (lf 1630359)) (lf 115457101795695841518534718)) (node (node (lf 10671546503) (lf 684626312492679184) (lf 10671546503) (lf 10671546503)) (node (lf 21475369022) (lf 9297969753449839362088) (lf 21475369022) (lf 21475369022)) (node (lf 942183) (lf 801730904363253796) (lf 942183) (lf 942183)) (lf 3424565))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (node (lf 125906229469349) (lf 6198817661073102192664) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535388872717) (lf 1144027563506122816) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598604) (lf 846774597621006374) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13624254603) (lf 116553869975580) (lf 13624254603) (lf 13624254603)) (node (lf 3959840787) (lf 86867861291036) (lf 3959840787) (lf 3959840787)) (node (lf 6510223377) (lf 720652915320127496) (lf 6510223377) (lf 6510223377)) (node (lf 2007273) (lf 8707746009480191049784) (lf 2007273) (lf 2007273))) (node (node (lf 114909770817673) (lf 1144021520219095098) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737953443865) (lf 9297915704756752678942) (lf 35737953443865) (lf 35737953443865)) (node (lf 761931) (lf 882793497424855054) (lf 761931) (lf 761931)) (lf 3350935)) (node (node (lf 101715094446217) (lf 1134986279256293392) (lf 101715094446217) (lf 101715094446217)) (node (lf 112713432342661) (lf 9298113868637915480104) (lf 112713432342661) (lf 112713432342661)) (node (lf 1597603) (lf 12349341752) (lf 1597603) (lf 1597603)) (lf 3178821))) (node (node (node (lf 10134610055) (lf 810737552788455440) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174537) (lf 6862999526919656341528) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306960662733) (lf 927853679867445324) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315726417) (lf 12617924658) (lf 7315726417) (lf 7315726417))) (node (node (lf 5167620109) (lf 878304192522305566) (lf 5167620109) (lf 5167620109)) (node (lf 64324987412501) (lf 927840484519739420) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 114358336749576) (lf 64327135043605) (lf 64327135043605)) (lf 17114833147)) (node (node (lf 1220629) (lf 139651063988288) (lf 1220629) (lf 1220629)) (node (lf 138001528610987) (lf 9297996769550045495326) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728667) (lf 1062937482922655764) (lf 1728667) (lf 1728667)) (lf 3391763)) (node (node (lf 3959676955) (lf 9297915697060171284496) (lf 3959676955) (lf 3959676955)) (node (lf 5302181895) (lf 1144013269854847028) (lf 5302181895) (lf 5302181895)) (node (lf 15906676901) (lf 936849888300892216) (lf 15906676901) (lf 15906676901)) (lf 3457359))) (node (node (node (lf 79791760605869320014209030) (lf 734173610880778264) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1044936279962468516) (lf 918817891968090136) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100948774286038799349235726) (lf 950360686377500692) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727329169461) (lf 15839232108) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113809185431691) (lf 878304193193394216) (lf 113809185431691) (lf 113809185431691)) (node (lf 103916265447573) (lf 116553870213148) (lf 103916265447573) (lf 103916265447573)) (node (lf 680007) (lf 10738565132) (lf 680007) (lf 680007)) (lf 16980598973)) (node (node (lf 117110136283269) (lf 116559172075604) (lf 117110136283269) (lf 117110136283269)) (node (lf 35738356244511) (lf 7822338308443889827870) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832804045) (lf 129752305074196) (lf 14832804045) (lf 14832804045)) (lf 3522845)) (node (node (lf 10551960982613777399822) (lf 927820693310537744) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 99135164195684672269221896) (lf 927843783054721082) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 91270471270436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3277173) (lf 1597587) (lf 1597587)) (node (lf 303139) (lf 711652306021744664) (lf 303139) (lf 303139)) (node (lf 5167996939) (lf 954873077803057216) (lf 5167996939) (lf 5167996939)) (node (lf 15772246187) (lf 936852087592583204) (lf 15772246187) (lf 15772246187))) (node (node (lf 7379454313395251101828) (lf 92369915805724) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040583339) (lf 9371900836136794882072) (lf 16040583339) (lf 16040583339)) (node (lf 6510223439) (lf 14966980688) (lf 6510223439) (lf 6510223439)) (node (lf 8523800691) (lf 936852088532107314) (lf 8523800691) (lf 8523800691))) (node (node (lf 1225023080250851340) (lf 107214866481210) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11437512784544570687510) (lf 1135023662652096540) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 6510288981) (lf 129751768203276) (lf 6510288981) (lf 6510288981)) (lf 17114783983)) (node (node (lf 10330428896601853558792) (lf 684626314640162832) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 614467) (lf 837761896110571560) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 1044925284241702948) (lf 1990885) (lf 1990885)) (lf 3359035))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 1026913085091496068) (lf 7379409281792660979736) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100344237589254090412032012) (lf 138546787385408) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930598604) (lf 1062952877293404198) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11476885643) (lf 10939531292) (lf 11476885643) (lf 11476885643)) (node (lf 133602810945683) (lf 92363272028188) (lf 133602810945683) (lf 133602810945683)) (node (lf 114912724066449) (lf 10738532360) (lf 114912724066449) (lf 114912724066449)) (node (lf 1908953) (lf 1062953978281427006) (lf 1908953) (lf 1908953))) (node (node (lf 936836693155233932) (lf 112163272884288) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12416524441) (lf 7379508364282998194206) (lf 12416524441) (lf 12416524441)) (node (lf 1007699) (lf 12617629710) (lf 1007699) (lf 1007699)) (lf 3211529)) (node (node (lf 119309428072601) (lf 6862900443329807499280) (lf 119309428072601) (lf 119309428072601)) (node (lf 117111747289221) (lf 7527109350565335220276) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 13959954512) (lf 7047258181) (lf 7047258181)) (lf 3293509))) (node (node (node (lf 13356032135) (lf 89619861864464) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999397) (lf 810731502253277208) (lf 57728185999397) (lf 57728185999397)) (node (lf 121509793800333) (lf 1135019264605683788) (lf 121509793800333) (lf 121509793800333)) (node (lf 202317522370640) (lf 130853829984306) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 79174300680324) (lf 918823944785068062) (lf 79174300680324) (lf 79174300680324)) (node (lf 64324987297813) (lf 1144013269854748700) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 846774595607740424) (lf 134704738771141) (lf 134704738771141)) (lf 17114816755)) (node (node (lf 29139004497941) (lf 1144024269602144328) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029098) (lf 927828389891932190) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956932425629850) (lf 6567779561946705330196) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293461)) (node (node (lf 12550627475) (lf 810727104206766096) (lf 12550627475) (lf 12550627475)) (node (lf 15503843527) (lf 7600977391653600460852) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 107764757299268) (lf 1892455) (lf 1892455)) (lf 3424597))) (node (node (node (lf 110510650499207) (lf 878304192119652376) (lf 110510650499207) (lf 110510650499207)) (node (lf 1400875) (lf 1134990677303099416) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 129756533358700) (lf 114912858267791) (lf 114912858267791)) (node (lf 13724936101521842143284) (lf 129755526299716) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10671497359) (lf 92369916264488) (lf 10671497359) (lf 10671497359)) (node (lf 134702859460773) (lf 918844280247222300) (lf 134702859460773) (lf 134702859460773)) (node (lf 974871) (lf 936836692819181580) (lf 974871) (lf 974871)) (lf 16980484317)) (node (node (lf 954862087049461892) (lf 1144030866671910996) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956063) (lf 7822347315643144585246) (lf 69823350956063) (lf 69823350956063)) (node (lf 794719) (lf 846774596413046804) (lf 794719) (lf 794719)) (lf 3473695)) (node (node (lf 88521357615247) (lf 1143993478645547024) (lf 88521357615247) (lf 88521357615247)) (node (lf 128106595147973) (lf 1144016568389730362) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 846770199440212004) (lf 15638257865) (lf 15638257865)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p34106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x416e2a5854d06c141667b68396a0af055c0f450558a5e3fe2829c8310ede07a2828c0951e0d413e043807b0041413636787e08f4320c43d04799907a1e62825c3d10fc720f43f18500a0931ab435785b89edf0dec7b78ff0a08f15147d050458a8a3e72274c52f09d11ece3da87b2a087210c3ebc8190fad410676b854303d540fe0b081a2a02716141c39012a07b1c447d48590a0770dd41ca50398b160e34770503782ea13a22c6c5250962163281ac1011de540ce2f68608a06301bc66b502f9da60082816c15f03d140ae03781a0a053174411e50138d92404c76c50278a4a12cc2c750258af213a2811c1031de5408641e883b1f413e662b48f989f9303fc10e47798f521ec441e87ff0ef21ff47e481f4a03f3e640c2880103ea1e0e3da8782a03b37546f382db1b351e6e413879aa03715a42938f99034640663fc9017904e1d9a80ac6ab0d4e16e2809c35f1f394046418882f0de1403e18f838905620d82806c7a90f6220f43ff87790ffa07d429d8590a0173dbc0fa500986fa3e547d04f6d9eda20ea802c58b2009401e1be8fdea00b0e247704fdf8b0615a47ef4f638b160e247b14fb59f6a1de2801c6e10dbe16e2800c4d10dbe19ba3afc4cd0ebd3ffe41e87791dc53ff62c486e3071a1c8a7fdc101090d3fe6266857709d13fde75582d91c3d3fd626684e889cb0ecc2724ff38976109c2334ff183163e2a7f7c5cb0c713fb606281ea9fd7031409c4fe9899a13927f3c7ff0ff93f961928f709fc7183c7ad4fe1829a0b027efc5271f5a16427eec18903453f6e0e881e89fb307a47ebcf730ec93f560e781851ece07d2775ceeb03453f4e192839a9fa30dd41cb4fcf832e02961ee851a8147028c00280a49f9b1de441e8fcb8f520e5a7e4c4f50b213f1e341868f1f8b191c32485b89f871a1434885b89f8305847bcc4c91ef13efe36786ee9f7b0acc74d4fbb8566372a7dcc57f1db61fd441e87791db13ede29a81c49ef7160c7bd4fb5907a1fd27bdc5910fea20f43bc883b1ef53dae2c18f6a9f67076c07982089f630acc0e547dd8a4613243ee4faf9db63eb61ca8fab8ffa1ffc3d84f9f8ac63e7a7d4c7f51f4f20f441d4fa58d923b6c3fa883d10763e727d1c6c91f43160c351837d0e213e7e0b18f809f3b160c35183870e213e6e29d86ee9f33149c2c84f978e223e5641d883d1f271ea41ca4f6b8ace3dac7be882f09e620c43fb85909f23075c367858503160acc1c083450f4220c43bd81f49f1f1a8c1be8f7c9f1b20c44174f8b8b0a0ddc0eb81f49f1320cc3ef84dc9f0f1fdc76d47e18fc21ffc41b86ee9f0b1bbc7c1cefd1db51f7e41387de9f03132428f84dd1eff3c1476d4f7d8b061b247b58711105e20c441f47dd89ba068c3ee88310ec93dee0fa84ff0e213de626e8f778fbe209c3b881e89dfb3bf44174619899a1a3c30c85b88f031ffc3c04f759dfe07a27b9c8310edd3dc61bd8ee31edf0e543bc8f6d907a1ea27b5c6c90ddd3da60e78ee31ecf07a47b2c779107a1db27b1c1911dc110be0f0842f0abd1e262bb83b309cd17d603a878910521cf22f9c5f50be6146a02fc2290bea017a7b0c5ad0b62054c1634f5f8076039a7aec0b501bd1e163c2874a9eb7172c31d40e9845603a27acc61501d302d414340bf817e157a072c0e5000e03a27abc5350d521b127aac22d029a0bcc78b4f538a62181c3624f518abe3b4c22780e68f7f1fcc3df4f4f81ce3d3622884630abd3d2e1ed84169e9305347a3c03b02f13d16227855e9e870f740104f41873a135c1d74ecf845a3b3a411c52b0a35017e02f824c8e6f1cdc4114f3f8c1e18e279ec1e103be00823a2c82b0e891ca639480029e77077c1b04f398bae18e21e6c3a108c20f3279bc39d0b8e135c1d84f35844e010417e82429e6714ac2744f3188ba11342af476b834e1cee39d876a8e671ccc4104f2f87420f32796c05f0a353cae2f386089e531ef440fc80f103d1cbe33287bd0e5e207c33d4f27844e00f411d4f2590521e22791c227008a17741204f218746016c24185ef07c93c7e30886130abd3c7611386690bb6090c00482c49e370e8402285dd07913c661d080450bba0f2a3afc52d09d51cce399875e88df142c362446988de152423447478e8e1eee41287ba9e2f19a41634805844e01142ee823e8f0b20943c2472d8c3e030414346418e5a20142cc463d8c7a16743204223844601341234f15907a1de2789c04b0bc6091a788c0c10abd1f1640c87c49de3161c77844099c1a10d470443ff88120ffc28d4f0f8c32193a786c6e70dca16e2785cee7042210660ed80208827106428384128c33186430b855e9e1314cc0e34f078a660722782c7f71e0720c43ee4f0183b6030a77fc76f1dfb20c43fb4efb883a10fa77cc42d09191f662c4851b0e32157a39cc7390fb13bde1c78c149deb0ce40ba81c689f313fc27c87109de7161c1ec84270972121a778c3d909153bbe36e87089ddb0a841b14eeb8ef220f43b14ee98e220d7e3c087ff1089072e0e883448383072c28581c086bb0d7c2ae835c9dcf06540ec82109dcb18cc31a85b89dc716140e78edc9dc307741054edf864e0dd4159831e85c30acc1704edd86f63b6276dc57f0a3e158c2c84ed9831607d276bc565095a10fa76ac5270b193b4e05980b70abd3b462d8859d0082090a767c14d0589) (ReplayFast.packedGroup 6 0xf4423c51178a8611da88ac58f1e0b3c1426e5113832a0552888c6bb1fe91fa61b982108e631cc43f4510f8a563fd2886c5751f7d442e1a1836ea21304ac04487fea20f18ac32c475b8e521d6a882c61b050d440e02285dd0485440620e8474a1ff15a487d50f58c0e105c871c5150d8942e636283a70bf20fd2853c43d205b15043785027884e121a80dc4490abd40362a181e89fab03fc09e4fcf8c0e104a7e0c3d9081d3e1635b840e9f03055c7fc4ed586623b52789c5890e4d3c2e01a803909cd015602a851a9deb0ef47f44c9f82ae13aa41ec04109d520c6351870e90571bac8754829993e42e230cc6830c31209e2c090f4904b14bc8714819866a429a407c5671f0920362bf901a900f15fc80645858b0a3f52401c56f1f811de62bf87788e5f0b4439747ff8b163c2a3f9c5631f011fc62ba902c8fdf0c9c17047ed8afe409a3f3c58b1f9d1ed612d8f128e2f14bc77a41f78b0a07da2cac57f0b29091e1108246875b0e741d643af873a0eba1d8c39d076111de2c0847689bb132426e44d9899213622c9c57f0b251c462c1871083f716140fd41f38b0a07ca0fcc58503f11c4e2c187128e1f160c387447d8b061c5a23dc58108f911e62c0847a88eb160423a42338b0211e210fc21f0465051e3da81468f4b1ed43d247e58ffe1f9a3e4c7ff0f911dd63ff87748e57209439547b990561ee23e7c8190f9d1e4e40c87928ea720643a94501904e14023cbc8270f2d1f2e41887ca8e6b20c439a47cd90621f323c8c8310f211e9e41e87e48f3f20f43cf47578f4e1d5a3f5c7a710191f063d387c08e9b1fcc3a647418fe61d023aec80f0eb9166641485988e5320a4394474990521d222ccc8030b311fa640385988a8f1fbc2a347e78fe2151a3f2c7eb0a8d1f2e3f685468a031f9c28047c98fd214023acc7e50a0110963e484248eaf1f2c21241478eb2051a39ac757028d000e39a80028e571cac001458d8afe163287ec18b03eb16140fa50fb8a4e163e2bf858ea1f3005c16350f782a20b12272c52b0aee139285fc19104151c562c187149dbb161476e50018a6642fa7f0c22d1fc13cde0178f369e2f08b478b4f1d85e23c7277cc5871df1090e11382428483089c12043c587420f121e5c3a1079519be268866e82ab134c0aa423d844e08f211fc227047d08ee113823a849b08a412644ed899a13b2273c4cd09cd13ae26684ea88630e9421843c787420f1a1e4c3a10791121e2c3848687cb0e8c1f2428784560a1a244c587091112162c384848917161c245448d8b0e1232391c5890e450b1e11682c6859308b416442c5845a0b12160c22d05810b0e11682c2841f162c10742098b160822770c58b1dc1082e2c5820a841b162c10646ad8d5a40027acc22b1eb11cb6115872c9dcf162c77342118b16084287ac1f30a8611da879c3d9097a105a76ac1890a4e15fc0d390191da943c67d98020a1df12fc20850ed8b0e0f6428d50eb8e161c9a874c5f907f5439e1e784b10bf60fe2872c2dd05be3862871c1c5039205b48274fb38b163eca870c4030a353e2633b8f88a1bf058483dc57f066241ea86ec5751fb53de633b8f78a1b7073c80948158cc21f0e40a87c28fa320dc3ff87d09f1313242ba8f88a1b3073c0f44f898dde05947c44f998afe3e6286bc0f301f200827bcc5751ef143560c890388b2315fc2c8482f906220bc37750d385ee0d02868c585030a07d2867c56f02c23f6a866c499213940a61139028a197055c7fa50c98db61b642dc50c789761192862c54d0aba1c22861c8270f85420684081a6a18320047ed87778f6a1dda85fc191042602540e150bd839e3b6241dc83d0b0620ec38850bb8afe42dc7cc50b9993a38bc02f851aa16f1fd485ac83d107642be3688583070642ba7bdc5690da207441c28f7b216713d4858c4f31dd142be3518710a15b1b441c18fb0a15706442c580ff0282082403d808703b210627fdc58b07b212f47fd50378a5e40da854c0dd0041136e26484daa14f057c83cd08307351d9e83c8766a14b05843ee50a380e2048a850cf730f55427e2b7906ea13b0f441fc509b8fa61d3a830c57320c120564138814a133055c812c52d2049425e1138306a12b05940f45089860e42241844f7982ca3de2398c0030fe61cc2849c569039e407e2c2901ea06f1a5c81b5091830a068a274c4cd0af213a2847c37f072942360f0842b0abd422e7ff87f49db316141c38ed88edf1fdc418876f03d54226020823e8ea33dcc3a847698f8a1da283cc82720f11d563da87548fa720f43e950878bce193a0d4c03301bd067e0d484f5033d42162a2853903d1420e0d19081a02e1eb2812c4cd204941fe25085690afe107483e874f0ea620f440c87d30ff611dc278858e89cb1334272507d81a2125c08f4789899a1e2240bc819102d41ee0c4901aa0f31eb41cd4f33899a15e434b8f32a0ef055c0e681e8a04b1a2c8125075865a0e5281fc523207d40de2668579206d41c60c8858b042608240e481c501e641c2839c6450cc141c60b5904e8ffb1ff43ff87b1073541be0b081e8a0171614805506d899a40da835cf8d0f5541a62ba815f205a3f5c0d14ee98b063ba27cbc5831f2d419e0bb816f004141960e8902ca0c715e4384506181a2079a82fc4270abd40f62bf85670d9240f282ec7750ffe20da774cee903e9)) (q (ReplayFast.packedGroup 6 0x35c06789e6a57b26a40698ae49bff0a3c6ff52bb9da6457a95cc25b1bed3a667218e5d0516380270bc01702fd3606769928f01bd35f67f4817e9abf35f46c08e1705ba357a6c0c2db05b236026bece991afa0b7c70852b78bae08f295ac03b02fd4ace2b980d703d907be06789ec83cb079429d81eea56312dc2558998a55f08cc956c5370b1d4aae2b2858ea5531594255858ea0831fdc3e68f730ad24102953c04109d94a96020804509cd4a8e9018590a543205c32f523ba4761fda94fc5670b1d46068c0877aa53b150423a529b874e0fea94bcfe9252e3fd294ccff51fd2053494bc04302f147ee1c391fb21794a56262878909854a4e24584890a2e156c10847898a561e22948c61308614a3e01d803f09cd4a3603e80fb0271435e93790d6a517172c13c528984920a9a86bd0d7250f49bc107820d032e1062942c0f501f60082941c08900fa0082940c5270b2149fe24f883aa4fb062c0e7838723fa07d293dc55908c949e60ee820ca4ef142c28b8414a4eb12fc20940fd87c203f424352739f6a43ea938c6a3207949be0ec8195041549b633b87f2a25b158c896511383b2444a935c1852455000e0668002a4d31fdc7cc5267831248aa932c1d90abd120624084c2a4c7124c930c41d0465497e36e8360a4bb191438a5129832e44a2676c0d119d93bae0e78eeaa4b742b43d0883f215d496607f820ea097160482550a58ade06248525257839e4342929c62b24a54956068857303d5494e36786f08fbb058c3ee52518b5a18ea927c2b307023a6a3f2c7e5106d1f863f084dca49b0a1c15091718dc21c8a826c5230ada19dc8269170a49718c437852499c0a391c1448d18a48f0a2c73b52458082490e2ed82429dd7061477590d0a23f0f4488f52418a7216427d4c6a3081b1c547d4858e88031034200851a8bd317ac2f4851aa47f158c26e523d8a3e148c2908a86a4771f342214ca7994e379a91cc6a3107720ec2c752378bae090a91ac3a909b532c67f3858e8fbb15b43ee4ca79b960b546cd4c899962322416a8ca6a46714ec29c8ee8a46307442ba81eaa45f12dc2c950d98ad24362916c37b0316201c1ca5069865641a2915c15f101948a60e881eaa40f057c9035227a02e40fa912cfd9034120ee41d87f4a4471dd43d14f879f6a47fa0c0cf731f0d05f60c0800902f948860b0880ca43f3c5485e521d821e3bca90dd19708f11f760c486770fb948660c4880ca41315bc9048edaa42f443490acf8d0ef5031e338882e8007034406383ad0f82000a909c03d01bd190605d8020884b19042125211884e043c246520f8c2a3ce27bac1610ade3dd2906d0dd24173bfc7cc52098fee3dcc86c4f759eea3e623eec32b0fb9481e19581a2a40b3b6c901d0450fe948061d2855ea3ff158c2c751fd9f6a3b6a8fdc35f0e2947e68d1918ea3ef17e433051f59e2a463a8f9c519042147c61c081d70fea3c5487e4ed98f3a1e6c3c088411db147be2eb91ed807a090a8f5c64d055d47a63718360a31703b48c58232a3cf0a141b151e581da07ca8bdc1d722f5478e002824ca3c317541e4410783b6041c10451df839e07d28eec3e50a35476e35185011081464e8c981f2a3b3135c1fd51d7831607ca3d2c3450f4a20e28eac42b08d9474e86c91d19dfe16428e7cfe70b2147360768d38a39702c406f51c98dc61c8a8e3c3d9090945f68be87f6a38b1fdc891cf731f1a448a8e1c54108854706049827ca37f20dc8decfe70b2546ee0408193233946e620e87a6a36f1a9c33751b58a3207128d9c3d1220146c62b1851f094a0ea489551af81fa0082896d12d09b946b61e585d508d546ae10891a9820a042c01051a78dba0da438451a5849201828d1cfb50b1d468608782108a0f141c28b81c68eaf1d5c00148318c8a20c28cfc6050b71467629a833f038d466e2ee8f2e9bdf37bc6d582551b39466628c81c8a32f1f5c3fd5195832207228c9c4fd08ed46462499100a31f0e040eb90fca31b191423c823309fa462e2a181f2a3130f6426151879f4e1f4c36486450e1e13ec23c51858c861c8a8c1c60f0c7546067b981e6a2ff1454246517d81a210fa8bdc38521a145e601f83c88f93160c0c486a30f922114387517788ea410c387473b8e7620e28bac3730e2145ce86183f6a2e315b40b1867709b945be3458fe8a2db1564236516b81d608428b4c44322cf1f3c3b951658c0e18141e440a58fae1dfa02bc0570149458e36285f907f1458601c803308d110fe2b98f730f9a079c2a1843ea2bf00ec06f515d8a821c3a8adc5450e2145661418362a2af3b4c071409181220eec20850459e2a3e9c76cd0451db145567c6910ca2a70d6c2af515186e6453e0ee8210a29b005c0bc51398c9a12227cec38722723e728a5c52d204a1a2c0ab8fe903420e9c27e83f6a293188c32f50cb8ce2432a8a3c3d9090d45162158466a2870f4423b514180720f1a89fc38f042144f62e98638a27710a42af5139908a1e040fc51378206122289ac185039e07ca899c5690b22073c898c7f51e2a07ca879c09721e544be7d48590a1e714c430390f2a25b3c0c3fb8590a257136c78187f70b1d1ce623a86590e72206a894c1950041449e3648710a24b156c2465123a10a1bba890c62b0cbd438e298860721c6105288fc501108211f288ec5f90d89446e2138484a233) (ReplayFast.packedGroup 6 0x4a9402353e39f9a07d29f0c62b0aea034425781eb270b1dcc3bb87cf10724e128d9c0c5027d124624891b2a4eb0ecc04a927480ff0ecc2958f4300fe10429efc6cf27121bba9eec36d1bb945ce8b987f88c4310a41428620a7b7159c2c852e187a2126497053d98c864ce29ebc18503e5429e2b890a6a2d303448b492549047064c411461f8c3e157a9eacc6d206e2fba788c57124951a5634a86870b71187e3718f1106c610c630f84309df7125c77d53d39e2a3b729e8c64323913d0e1d18f428e8b17542e5840e8e7f1d1439f53cf895e034c31784428fc3058c3f053cd8ce20c9418445f58442012c2fa53cb8f561514808528d81f609249468f5905554f2634a86871f894f1e25e8ef089ef10743e987a709ee44021c2c38517f60dfc60c438586ee0e1462053c580e6069a9e1ce191d2a0b4c6c147a58f4a3efa9e0c5f304994efe151848ca77b026413d53bb9f4e1c529dcc06d197d4ede022919a8a8f14042a353b585f24ece0208240a76318bc3314d2d9a5a0c1a9d7c14d058d4eb631780d31a3d208e1ee8822a4a3167c92844458c2a0a1a220c4410a6e11129d5c24b0b714ea62eb8240a74f03b423b45058a0a157a9d2c59f274716b431b53a1a5be1c528d7c4932555038e05a80e281ef03dc8d7539f8bb609029cec3e109194e6e2c383d9104504360868020a73317748f653979dfa3efa8c4c4152312104a216c3d9085945c697791710c6d3c462c486e31e220d8a182c22706094e5603f8412a7270fc409153919e16070a9c7c661271b205c3d7538b86fa0dd45ac5389a0d60e5a9c3c37f201615147cb53858de2470e29c91c2a70718ac3765381850e1674121537f8746133c28d537d8c5e197a9bdc5650b194de615d8154a6ef383c748828b1c9d392673f828d1c9105560c78154a36b14248da5375832601829b9c0fb234b0f748d248b99ce239ec26b8d7080f312bc2558495141d01de45c88bd0041000603b800100f13be60848ef8a6e323bc4788020a6df0e2493c536d8206451e25e9146a6d7040c326848aa46b191424a865e8ad715ac91a53698b5608a411585b10c9e0aa297ec5692545494e2b89252a49b02ec92652078312481a7cec18b1f39203e33b880ea5e3127c9784cd384be334a88ac5632229132e16e92fc812314ac04841478996051a39ac4cb0e694d5e2c49356a57302d495c512b8a3e158c8955245860649129b3c2bd0d594a76322929d0e2548260b29208a6cb163425887fb102e198a411c4cd10454d8e24c936187a211d238bc0990e2d4d7e7bc85451f114d760ee858b0dba15ec2af535b8d461c429acc213032207247d9904ea6af133c1d185350d52146a971c6d125c54d56316862f12d14d4e04986088fc319dc3f04cb1996220da9a8c4bf2685362636886c9126935966af8d89059a35929a7c3a1074614cc20a534d870a4d2e388934989fe07d29a3c3550abd4d161458e68a6870e841d180950a661042665cccb19b2382c1298e308edf158c3b791fea6830744379533f8a5a139a832d0ff1dfe41927c3cf8703e94cf606b81e4a67705942b78f68a33f353c16a8d488f87126c84e87c30cc510b607b842d090d44862579120900718048cf46f38a46200a30bc5e70c2e16e2376c6ed0a721bca99cc62d0cbd4cde98386c4a3af03b48eb53358fea3c548eb5333a406164a998c5390a8a407a997c6f90c714cb65d6838716590f3601f85d507994cae2298f1a8f6b08b41158364844308843da53298016039a993c03b08c245bc0bd5325807a4b12991c51f25454c862e8803d047d4c76098821aa62b1c043934c9999324c5464b53078ba24c1a98ac5890b164c74393530784e63c4e01b823e84db09b498a4c999932325c7898369260d4c7e2d2863aa63b0da41c845f18be2093298dc41d0d924b8a98cc1b504314c5e2f6824ca617014c02782aaa60f16242c5930b0bcb4c1c2f28b66a62b17b4989c05304994c46024807486bf0d7c23e530f87ce1302986c525183d4c2e1be85890b160dd41bd8b58a61315a429292a2a60f0e1c1c18b4c848f012c12345e587022ffa123c5e5048d4c160e7856903cd4c062c985950a6e4c02981c7f523fd4c062788476a3ff147c8ff52ff8ede164a3c7c7eb0f1d4bf616c8e2299a709846694747805a0eb43a380d8a5f7101c78d52f98f821d0a97bc3d1093211da97ac49f04654bce2e685e70c361a0c2dc4c4589563112978c49509363122622c49f09623112977c60f0c6d45be296857922dd102e20585cf00720f2a976c5250932163a975c14b01720082974c525253d4b9e2928594a5cb29d42728a76a5c7127c32292df0e1e13cc27d858f25c3465c23a52df908621143eb8fe708ea13c42c752dd8a5e021c0b981c2a5b715a47d68590a5b31494258883aa5af3464702828f1ced4b5630286c4a5a71b140e392d18072173c20583c8a59f1854966c5d70c754ae601e80e69ca7205c3fd4e39a5421fea6ffc00b0032037a670c5150a12105420781370985332e670826104aa332a670d2b919893336670826104aa3332670ce3904a63382696c30f029a0b22689cd2d1bfe344c1458d0a9bff0a346ff4d2d9a5a38841448e52a5970014008817aa593095470252c7806e4b162eb823ea22b147c88a52c38eaa20027c3c51f1f0d4b060688122a57f176c11e52bda57a))) (q (q (ReplayFast.packedGroup 6 0xdca82c5d10481540e26984cd02fd4e4629781732721540633482c283f7075c0c5838103f54ece18193b2a9ff0124012811500e953f62df8221075a1ee43c554fb8942534230fc38d03ba1b8c2c4861ea9f313d427e83f89ddb07743718eed1ff941b6297906ca9ef187414354f59d4a388c1668eaea9e71f4c7d3904281434cfc34d405380a6099c0504d619ac20b5c70e54f18be64772a77c6a3064553b60af85849f8312e47e051499de603ac8a454eb8aca12b42c954cd9022206c3e98fe70b26165429b945789e211d284dc5810aca46e283ed09b20f950160a58178a08711e411984fb22b911ee25094570fea5334a0241f983f207dc27e84ff0a86151423d904308f953a60048007069a0a1c2d682c6a9cf0fc41d654e5822651c425a8c20a9c70dec0c581cf27c5538619e9071a0e207649ac54df8ffa48baa6ec5690b21536e79e905ea9b305842c244f986fe13e2a6bc6030bfe400a859c1d70da242cc2ca44f99f4e3c5427c54d58c8a2ffaa2bc7d31e2a515a957c77f255e534e3eb84f108f150162c985950a6e5012a68c5670b25445e25080a5a22e1fd405254cf8fee3e348d2c56728c13bd6347852d1de9021604291a4a6e7025c9b9538b86f64e2a91fc51f247d136628f84d88ad714842b5514b8af2452a6c0c4cd1b014bce11592f2a0d3062483446198c321392a01d40308cd1976321865ca72f159c9cb93daa97b1a2c272548985e219a434d54658ace51929a6c1d71f4e3c54368934ca6930dfc3229348a293047c0629148a74f062ca4440a581da1284a5e85950a7614dc27881f7014a4e9aa02c4f52809533629d8592a80b03b4a028232a9971aa4a5c547d8b263b6ca3e54c98d52531e32694b8a31703b425094bd0b260dcc3fa87231e2a1f4c321918aa98b0c9c1ca53e9a7d22002a61c40b00720f2c2ec86c4a46716542c984f509e648caa60c4a1222d13e60fb81f90a8a13e2a5fc4b325cd52f62508593222e1fd29c3c327270d43ee2ff83db081d192e325848c904f128407685250fda0f443fa90fb0fa6209a916c327245952ee32194b987164722a5bc49f0b2552d6192911c905f20bc3d553499e2a3e9c38987150a8a4d22a59c37f0f521ec44038fa71fce52c692084f8a95f1b24a56c327201152ae2fd9364a9533ed42c954a78082090aa52c24b04f5528e80c81a0a943185431c549f8ba61a6a1ded243077a090aa4ec6c90de1526e26984d105895266326946aa8f31914a3c54978ba209a481954958e2a13ec94e54938a4e0cbc91654918856030e14180c2a1a31d8c80b8f150ff24342a47c06321c551462589450a91b200c13e548b8c5a51e2a40c06d29014346940853b21a13ba62938185070e1a8c95193310a763ba2a44c6a31dd1521e2968ff8a90b46f4422548380e63b52a3ad3db28e9520619881a6a8ff09fc15651178fa63c5407681f903ee13f488b4fab9f5616529b5c4bd26d5517619c945c885b12f4216547d893e2832a3dc42b018551e624f865ea403133c9005477836609eaa3acedb0b2a12dc50a5473896e16529ddd3bb0fe951c625884b713e551be28d801307c90c161168304a8db27f481b89f89e13020c784546b820612ec244c427091151a615091c8a8cf159c9ed94659dfa1bc23aec75d0f7913662b184d8a8c7134c26882c8a8c31b3ca2fc62d0de1517604c8f08a8ab018c0e3505f8b0e417a8c9c4a101da1f4c78a85450a82464a8c6c3bf09cd266e076918c821b127c4cd4109821204328c5d4552315516e3dc8808a31712848c5545781da515aa2cd1970b29452621384b9255a11ac3219148a8af462ca2ac4fd08f1514e32692ad884e12e48e350fb8efe3c543eb87f5255a11da0f9c1f3231614ec3e987f521f54abe3bf8f150fae1fd49575173893245cc97651d18ad247449825451893e3072817c511032640baa27c6430555474e0e790fca33315a48e945098a124662a26c6430c8a4f1c61951599e7a4564010544b8c8a2bd226ec16109b95126005801d02f1511e94c86aca88b3b4c073544381ae2fd2a20c161236150fe25884ab1835171625f8c20805300a42e2821ea87b3e5ca1dd41d072950e60a69437808205faa1ac7b3073550ce1478dc2a85b12c4a1654318ef20e5aa17c4b10b2950b63fa92e6a857055c7ed542987a24b9c3fa87d32321509e8e787b0a84b010411d54239dca1c229bcc16b26f150860c5837b03f14a3e2998173251d507e82b8ff49e8b15e426686dd0dfa0d3c7a28fe8a83b1eac7b99084a837394c3305419a1163b6aa0bcfad0b293f662b7903f02c23f62390c7211bd150560758ef2a6d70f649b55413845a08ac1ae50638d2e418aa08c16315a51f163e287faa81f055c86e540d81fa3cf2a05d36314f150262ea85d31fd11da60ab90d8834b06943b4909ca80f00ec0bd54058fb61e0c0f954038baa18e28b3d40127de459c8e154018aea18c49f793ffa0ba1bc2813c4bb204d4ff61c0901ea7f7169431c4c018962127c6004d179a2e0a3472247e18ada1f829fcc4bf0766119a80fc567203d4fde29984bf082d4fd61cb93f3a14207aa9bcc1df26f146b68d68466a7e307a48508396903b0dec0c5900a8b33166440e53ef8ae6035c0f553ed8d320ef61de84eca7d7109c25d846aa7d31ecc1cb53e7819e07aa9f2c62d0dd94a3e1dd8f0b251e) (ReplayFast.packedGroup 6 0x4a9e12785c30bf91e2e2e192a70f1556fe6ca8cf71a6a00dcadf55c387e200ac31794fca21f00bc3168f408cf3170c015910f0f7a207c31686788ec31ee401583f1075e539c26a843302fe005c7af47378e6e1d82ae0c5d123d956fe09291caab730a2c6d853a38bb647b4adc8cf6a54f1ee4887c62f07593cbe2d6869a89bf137c586478f8f1e17f24ccc73d0e0f3c9411047058e0a034c06b898e8e0b26640678a2a89bf034c4ce40a181ca56f46d88db901421c1c31e40a199ee0a246ca85d71b72137c38293a30141137e2eb8f351a9a137c91b82e905ea36d46db92a71e5e443c78d52a79b8e35346de84ed2b7d137e6e392a7008a36f426b899d019e034c58640a19e6a0bfcadd869b0142137c95255bf89ae171c397899d01a63cdaaded5b901ca33daaddc2ff248556e66e1828d1b6156de04995a6ab6b0e543d695b3a02e3f72ad8d1a90ffd56be19a922aab5b073c2b49430a5ff201427550438ad2074406792fe8eff1e0c423877f0fae03b43229042a54f011495355ab843a086c0c8914eab5344a428d55a78a6a569a39ac3d1093a11e2394c7350e5152cea5991feab4f0cfc0e455a5839e4f8c1cb84ff0f521eac7d38f73210a1c42925c575249545768ae9362aaf315a4067957889b7058426d55a386fe424aad0d3bb1f3102a605380a92b291cae395874b01dd061e024818703411f463e886f09e234fbc2a28f10ab3f07742af515386b2454a26ec56f09b956762a281eaab371a4ca435599839e4952acbc09d19ad56562b7816103cd564e3039570ab231aa47a9558f8ea207928a1c49d22853bee2b980d11df556360b085690a4e43042c7558ba0ce3fd2ac4c5790abd45f6a7584ad22f9561e3b68f731f4e1fdc38884f30b2156160ee81910426082aac1c535067a071aac0c1910712453aa70c53529c155fe04681c6aafb1a4c836557b8bd21822abcd2c30b2551561cd8121064a5152abbc0ff26dd43b629890eca7f3063c7db407faaea156c2a684bf0f124fe4399814b280a036c03f9066aaeb156c2a684bf076e03742335573876e022c20855718a62105a9d9c5db2765539e2df94e6aadf0774371838d06c541f620e907d08ed55b62e58636aad70e3c08787230ab215742468517042155a60c7816b2a79559e9ab8956817f1cb430a80bf050d559613e827b046a09248ac4fad9f5a3e62ab1c5272ac33e643fc9017240d557e08a81a0aa93130c27284c4a8fb08b41158366858f134416343f5887a19441fa545b99ee045465f53fb87e21d1a955c19300a937ee1468dfaa48f166c9fd520d88b618f2817c18f205d46de29683caa34338149238e46a1cb063c1644eaf83b6082270cceaf1b05384e70c82d105b6384a70cce1905aa3a52757d0e51d5d446e1938f70a12b15bc84a4efd8426435250bc5691ed128562dc8f0d0d0a0af48db4a13804e16f41f884d7075e516c2fe4a0d8fa63e9c88084fb0e1d2826293903c940715d4a2f49f98956164a4cec99d13f127ae77e92aa9393057c90649b38aea53b20e5c6cf0395267650a8a1706fa1a8caaf899d13661fd47d39045215e1c544e489eb0c8a06440ee8389234228324d9ca15142e0df44d986a32a92284c2c9858d28fa123c2558a0307b2282488d8ef30c86043c38a89c9108a1e04771555f942a285c1be89b3142655761978fde942b1c9450a5549942615a44d95293a84e0e5a8e7c4f3239d166619a85990cf5285650a9293142e51d67d1837d20b14a4e50a954914264a4c4ce852728ea556e40087b32aaf0cbc1cd5293942a555c4e48a13071606448a7810f141a127c2b392930ff6205c3549559a7b23ff2aabc38b1426159c35491c9136619347718fb528f95526aa489eaaaab44340ab82b10ce20c2aaa9c6c92699554689d85b8aa9f0cd40af954d8d460df4a1e554b8da24d32aa4c37514260e5c2b387a90f623c547d38fe7231e42bc4e49293142d551e2b38527284e549a949c59328fa123c949554586660e6a3d2c6cf05661e92aa1c33f1ea555067e6918eaa7f533432f553d867a3edaa59d4f30fe9456e3d494b30ef23e9c279915aaa77064c0418f06a69b0cbc8044f6d9eda42ba859d0b3269a1fd2a0bc527282d47ce8f987229fff3ffc3b655398a4e481a8b9c52507a245ca7e4c20b1f920842a9bcd531bce0b746ea4f418b8e3d02a6bd4d70e4554d62e783caaa6710d41f683ac878b10141e24f4189ae3d04794cf290cfd368e16982d71b4554c62d28608aa5f17b402e47378e6e19ea02ec05f049a017428d552d81be02cc1044e23aa5a358c71182d71c2554b6a968d7f05aa3642a96c2df05a63a92a95c00f000e026a0b3c14502cd54a6003823ea5270e3c326810f2525549e197903aaa4b0dfc2c24fdd865e3f72a91c5331e8600840418410aa4306440e49359025a547e0ec8208a28b064c10980f904111cce04a85330aee0ecc3c484bf251e10440b68f4301b6451233ec14509ae19940b387330cf91d760b3875d076154761ed841485e70bcc767551b8296078aa8cc7f52a2f1914a7955158ac615942b48b0ca263073c8988592a66b15a40e793350b25544e0e78fb8aa2315cc2ba8c5eaa1f3dcc3fb8592aa1b15c491dc41d092618ac91d8592aa1753ac961d2c3023d4be62df83f100024be41d655099dfe4372027c1c9038a013c01a92eaaa0f)) (q (ReplayFast.packedGroup 6 0x84c4ce48bd8ace0e8446488bd1f1e19c470e94af11491dd63ba898d215e21147f38d599ab23df62b48563122d3566a5b888c92eb127c4464775911a0e848b7800d003e006c00a877500ee25c42b490af108a3f9ca5b477586ea5362170c2e10ee925ce0c491db215d25b636886450e251fae4c58fb912fd1dd64b687eb122e2324857877510891fae4b687eb2a9625c61d0897f22de2632492c3a1124925b6aa9954713152586ad98770928719146ac4925930e45bc4bc49178742003400f801b002a01dc8b788c4921b075c7dc47759fce1dd48678edb11810b861708189065e1ef448682e103120cbc3de872511890b8617088bd03a20cbc1ba903b0f521eac3cf8f731f1a1c944bd86cf0aea48c41a3828d0de11e5619b839a85c31aa42c483a122de14b49bf81830f2a139c27589250ac219c434989170d9e3efc170883702be3f9c7cc8914922f245c195922b130d1e56354852d0b124dfc0c181570a5a0e848b7819b001a007c0bc86931fd215841978795130e20344624795aa8e0cbc4608fdb214240ea170d547065e0dd448a82e105661e543cb879f10663e6c1a24925918a2436aa388c091cb1a4c0bc48b58dba4802446c961111a250c4b88527121a25d445a8f7d12e522d6486897512c222344a189710a4e22d47cc95a30fee1fe44728f73202e4b0c49286dd240215e44b6931182c23f72961c961111a0e848679310921b25c4ae892c311ca22d44b0888d0a4e4f6c3fb8f730742073c86c87f102ae0584486896d29cf14b4a7355d192e2574449286e312c222344a1852724021584aad8590aba3258444689430e4a551c4b955cf83224d5a4b0c96112e13df61be927092c314d44a188b50ad20e9426795cf11ca162c0c8935726fe25d434e837d1efa25b428f8edb24e21fd43fb89731f4e3dcc7d090af0a8a24949ae93ef12c13df64a1837d074245bc4b98f7d295e19c470e890cab9f250c45a83a1039e446c1bd890d1f7225b4ae6c6931c394c468b7896ca403162c0ee92009c3b14bc9884d659abe359416782d31c39541e1399506a5871c944b950b5a16a1db2866c5211ef115462aa85510a35344629290cc9a133424688828b1a5145ae961858e823b07ac08e81cd22d5572e2bc8fe88edf035c3b755c99e3e3fba17ec04105fa08ea8e2cf9902be4712a44c5db2911571e174834d2701109625b904287a70f441e98424ab8b3f9ca685127a7b613cc89350978656057c6a85089a12e4222adfc5e90d8956f60c895b6ab7715ec82f54b3893e1914a5954b18a4e0e543d487ad0f623e9c80b8fe72962068a7fdc2090ab63feaadcd38d0cbd53c682c90ae9f270df48568f92882f105c20983b71e8553be1288e66a00f0cbc80354e78d2613aa94ad067252953669f48eda9b5b36b4a755495864e537aa40c569245d4e8e06894eb1dfe07929ccc56929bd4c460ba84eaa5f705d4acd52a78322084c8025265893e466e84585929db3062c76c94eea21f0cec13d41f9894607e2856cfa70fa619142519494a05712bc6df41f986fe07e23f2c7e524a520b64169252a03306443bfc0ff041107e6322877f01da07e27dec52920553d9695292429ea33cb4a7846f3839e1bca76fc1cf21b23d940fa4db189a649926d6ceff24a90bce33482f29b2736b412f8d9299af0bfc95f4a13a60e335a410cfd70341207e3cc8ede8fd70cbc0c487bda19e3f5c81f478f8056539a3c5c015003e06649bf475d897e11aa3a6c5270312520233ec781231d19ee00d801f03c6480233cd0ad03a21e8c3ba90948ccb15bca6c459786ea3ef2111d0191fb90136026822301de1d343c64133ab7204cc6ca41b9807e3d420a2c5cf22f104ce0998dbd1b7205146d8828d0bba01144028f35048656ec1748cf71b6e371c6a68db50b8219940dc8dbf0cae370413483131b4906e602285dd04860b2c402824f08aa3c6c8cd92fb01420f9c26a8cbf022619ec0ce80010e8220820a2c1331b620a34adc8db91b2a0bd46de939919ed04ce6d8828d2b7236e409981451b2a0bd467b95c11b810516adc8d95026637040dc8db91b620a3467b85d11e6a00ac2e1803d23da56ec16582e91b6e35346e38db5033a135c0a2867d0c621d720dcc133037232fc9838dc0837356e46ca41339b720e9c6d8828d2b72165c1f383f107d604cc33c8d9505ea06e4793823b006e32da0dcc26f197d04ce6ca8041248a0bf467b8cbf1b7e04cc07280df08b2003c00b809d02fe06e47f4472f82fe05e433fc52f1fd119e66a695b91b2a165c1f583f10b8636c414686230cf24e8c6e384d719ee32fc6df8db702660b74ade84331e6e1ef440f862d0cfd19e66dc82ff1b8e36dc6dc82e909ae00bc2cb83eb07e2170c6d8828d0c4633dc65f8dbf1b6a04cc39795bd08660ec22cbcdb91b620a34adc85971b2a33dc01e8f272b760b2c17e8dc7221e35322cbcdb12b72165c01586788ec31fac2fe4679849e170c1468d95197e099cadf8da50bc61e3c11145979b7236c414695b90ec2165c2f18d9519ee369401e826504ce56ec6db8cbf1b8e19e416582dd05a247b46a68db50b3e3b3a3b0c24f1b72170c6d8828d2b721e2c6ca8cf72b7e00f465f95bb1b8e284c2fe8d4d10120bf43b0478b849e1e2c2e18db104464a9c404880b0f721d041d68433049e56e46ca8da50142099c0899311197d) (q (ReplayFast.packedGroup 6 0x5ec10b8015013a21740c291e5104e073c457485d91ba2274474806f197519ee41d82e1111a217425084f912424bdc3fc90170cf621fc293853107420e8c0c4874d11ee181c20a80630342055c9e9892902c222a233dc88d05c220ec42e84a125ee1fd46c4857b0cf624dc856837d123d19ee7be870b0b121aa4ae786d7231619ea6c4c8a909424bdc3fa8d8926e21fda6c4cd8923264d4449b5371926a4c8e7c68a02a5ef0e848ff892922de534449a44f985c2223442e83e7098a4c8c43f84f90fea52fa27cc3d109421f4c9b8847925ee191429b8937123e13e49a853719f4e1f4c07688d72b9e24dc84e891ea6470f9c42e84a1001a00540cd806f2b2d13e699187f501da209c27c818326ae24da991c4a1074253ec9914cbb82c232ea9a8d5cf11ad4c8e8ff893522de24a293fd00d26c520ee41d82e124fe247a8aec64522b949fe41d82e1115220ec170927f10fe0cbc0c488e5244224a293fc83b05c222349a8892107a2149424c88a91efa247c2c787f51e2a1f4c7d38ee311ae573c84e8936a3bf0dcc8ef509d86fa4a724a1c8f3111a16bc2d4864f12853b762fd909c92f71a8c46d909b06fa19149dd91fe90774dc44468f7d12f63b7424f88c9070e1a8c99186c91076149493f53239efa4c8c48b4edd92f63df49b8888d1dba503c0e789711f7252161bd8956a81f41143fa94b69dbb25ec0e78f7d26e2223480981cf093e164c3fa8f151dba255a4bdd37112f6223447988db1efa0df4a07935111ba0f4424c92ed0fea1f4c7d3929ca6e325ec446858107420e9426785890dc63df49b8889d11b6127c2c987f50fee20047b987b3281e4d5c9a8818311ba0f44292948511d215dc9e990770abd521626487e307360c6c1cb540f913a21e44728189065e488447448e58742003400f852d0aee3fa447293d38aee4cfa9b8c6a92972190c392888d093e53349b8933911894dc67be888d12f6127c2c987f51e2a1aa42c491d326e21e2c28e852d0a623b8c2c0893b110e251c0c583d10992488418d87e2a6e33df44468725093e164c3fb8f8d0fea1f4c78a86a92972190c9a88ee31276254c9a7d3630a82280a9a1c49f295125ee4bd9576a4ff22bc293935110e925ee1d284cf26ba0774446821312fe1aa4371838d1ffa480432185771f92142c0c1927f2586225c462897b26070cbc91052c3893e4abea669338a4ff22b44438953128e127c0b091152442533433883250d8a17e4316865892ff0e94267935d0e4d088e29382229237057c4bf891a83e7061407684a1255e07ca837c56920dd49660ab86710eed19ee33d88f28d2f15e41d0800d003e1a5c27351cd892e47326b2c2130322359291cc21320a30644828490d86ea4fd241cc37512191dde2ba90dd0eee20e47df46978d2e3fa2832c37929613ace9549197092135961c792589ac3084c92c43f5893e47fc3fc90c30fee1f342b1852507a210741d483f528511a5e34b81788fcb1b3c2c0841d0fc919ee36b867a9abf5334330497f8742055c0b094e712fd20b66b28d5f05a20b546b042e1a4720b844ab882d05c2221c4a7888d115a3df4759893b0a623e643fb8f731f1a41943928952a0cb0e8486e910d02ae058433884eb128d3ace1d0849924fe43fc832916f0a5a1fdc48489531ee61a4c7595239905a0b8444686d1129e221c29386a3070648e293fd58d128d48e67be927e9d67503c2754e419c820c4c75951db9c2653d2416c2e1111a20b443191db11b60644ab3894f09423df48fcd485215d476e4a784a1070202928d1c0990c0e4d3a859d1a323bd372616c8dc8a1370e84006801f00360054474916f26e13df67be88c10aea15bc4924fcd8aea51827bec5671ef920b644682e10742253c416895322de251c2b18fcd12764d4449f841d25c61c944ab4fcd874220b44a9916f1f9a3c547d3909b231e236a84dc191215e559a7e6c94f09324c0c4a3482d929e20b449f93511276149424c8fcd11b6159c8fc4fcd8ace1b3c859482d929e22b40e88fcd0d9e253c277909b10593f3624985670d9e3f3446d90b38322559c1c192389f9b47c48d74f8f9212496c4ab4d5987061c4a3f5c6a90f150b861708f9b0fd51dd60c593e285c30dd43ba82e111261dd4ae794f11315222610995bc8fd723b43bac88d0eea22247c783a10fd623c48b788e91db61fd47d3898d0e4a23ca4c6c37912d91fae446877511123e3c4c687eb26ae060c7c58f150fea35624c6c377111a127c85947eb83ae0ddc1d0898d22de1faa7c7cf8f1f37062c7c34f8f86ea4fa42b392ed0b2653ec46e848f268621527c3c3771c3b3f347c548898eea0b84446887903ae22242b394b7117b4f4c3fa488985c21dd443c81d706ee0e8444b897522de223c0c58f868eeb0b8444687752b9e222439288969113573c1ba888927d24f6a444c8750a3e223c292888909de1b3c006801f03a222f4445878911ca139245ec49321361fd4a68477585c222341d087750ace22f444c837910ea3dac33890af24e220fc28e851f1ee6223c64f8fda917b22f44afc8010f663f4245ec5670d9e0e8476d895f0eda1ddc3cf8fa710721bbc1ba90af0ce225fc70e88bd1f62246a4afc535117a159c976858b03224dfc34e86cf07423f6c2c994fb02ae123c4af83791f1d257e438934312bd3e3e0c88f8f1f2e19c419284eb038a) (ReplayFast.packedGroup 6 0x1aa47fe936f054218e4413c1331b851eee460819b10d200341d284cf003e006c492898709aa05849ae817b12ce038467647ad8a461d9e19787671fb91d2e1978f928b5304444a741a38222253c0d182e1022216a20d1c88d0222068c109889311821a8c1be832f03121d2caa989248e9740fc3b186379f4e49722d4d5771259068e08881a31316044417095cf125a1b8c90088c11126259c2bb832f03120e6c4bc92270f59068e08882e1034624b4ae786a9022222347fe864311261254197937d271a0e6a0d1c98b0223068c08885a9104e18dc41d888d0926159420e81f10226216435487251ffa1b8c321920126aa50a4a66857d0b2613543fa87f70fa61f349309191087a110c1eb80a7005a03bc3a587bb075e16fc32c485990b220ec953889911920cbc0c4891b101921664ab8565111a1c944a988ad01ae48ea41dc2e1111a24dc48f95cf10fe149c24985652ab6163a413c88d034604442d486371076217432284930aca107496f882710b12176170891e9077068c08885a90c6e22342498565083a20ec3518645274120ee24981dd2aee0dcc385837d0aca0e841098593115a221c3fb87f91f923c0c80b85191076251c8b7872690770624293816109ba40fc8d8907b0ce20c9449d8f5311f5209e249856509e613ec2c79197220118de4ba82e11246223431b896b0d521c947fe89690fd7190c957463785c2248c4468645127e4a9c44588b10d460df4ad045a98222068c44685a90c6e127c3f5896b2406164c2b488b08fd7223424f8725127e25a4a6887f51e2a3b8c4584637834604442d482e1111a18dc48f87eb039e22a23f5c4930aca22f42c946378346044431b86a9111a16a439294b90c861fac24992ae8fd7124c2b289530b261fd478a8ee3118918de44685a9092615942c987f51e2a1fac9a486368fd7124c2b2867b8b261fd482289568b530b8446b88e1111a16a433d94cb11e519ee24987eb12f516a62d785a9111a2384321864f0b121aa4392885d09260e841d19429299a237432c85310bf21e2c04a84148c6f3b8c46444f984be331223dc5251d6504460d184f902210fd62b2841d25be283438787f509e6163a088c88d0cf612841d083a3098611ec375811101da238484d872507ea47fc47988dd0ff61914298840f102e47da088c47b0986005400d8111111a19ec25085af0b521c943278d470c8a23cc4b5821b239911ee261801500360444446867b09420b842d785a10c6e209c39386a910763514250885d014a11ec1b993d090bb238431588f09077128407688e111e252e432194cd2241209e2d085af0c6e248c49a88d701da18ac6a244f9834620ec446867b0942003400d84f9127e038445680d1104d2126ad5936e904f255c44685af0b52130c32786451a6113e60d1883b09f2223433d84a1074221248b79515098621742c988270fe92176006801b01c212844b588c901a241fc67f80eb071256aa42cc37d0e2921260d18727107713e441d888d0cf612841d083a30d521c94ae78ffd098625a444b86430a4e3acca66866112b617e4298840e89f3223433d84a105c20e8400683a3002a130c27c92f712421fec2988411081e205c2fc86070136573c839893690771bac2d085af0c6e130c446867b094220ec3168df09077087437595cf0e4d19ee4468865092616bc2d084c30cf621b431b862b0fd621c46f8821b2b9e08723f5c565263519ee4468865074245bc4ce872510e2124c8ff86450ff6205c9be41a3911a0e8441d81a30cf621543f5886d22de26742b1851f10c6127c2c787f526921c9443847eb907619ec446886310aa0dec428849f23a63ed4a68467b8cf620ec43183a5099e4d743f588490a4e21b41d093db0ff2405c0c48fdd065e055c9e9899d207e21423f5c86d0742573c43888630d460df4a57903d10b2147cae6899c8347068c41d87eb04361fac446867b10ba03b447488dd10f2128463e852507a21604a3987f50fa63e9c47b88f326ae0e2c44781831bd223343f1833f0636375a47bc6a322b923a6446885d01da1fac8d188cd111f236c7be832d29bd21e641d84c490bb223433d885d10f21aa43718f7d231521e642e888d094202941c3948490bb005441d801b0fd6044444684a11a72236c7be84c52346537c19688cc8fd71fac33d482786fa42b23f5d5cf12fd068e44684a11076068c472888f0fd608741d284cf0cf64d7444b91ff0ff6205c3fa888d26de03ac80285192ab2461c44c47eb911a1284472888f23fe1fd478a887510f207ce0e791d68347068c293888d09423df42c7800d11ca20ec00a809d098a1fac0f99031115d1fae818895883e706243fc901702c23ef47ee893a8347068c41d821c834707cc298867b0a4e223425083a1001a007c1d18f7d11ca163c0bd87f9202e068c3f581890e9a2284303841500c6069c19788ac8fd714c429383a1074605840c4874d11fa181c20a8063034e0cbc4a341a38a620e841d18389200a35540c181a10346018c20a86070b5200541268217862e352a0f9c67b10762234006801f003600540888f7d11ca085c0bd88270a6207cc44e88e902c2250c63987ea83e7149c2508f7d0b1e1fd478a83a1001a007c00d801501da07cc0c294c123ca34dc699864306e6073c03b84d70c8a34ec46486b12391209e29384a10b1e1fd478a800d003e))))) (q (q (q (ReplayFast.packedGroup 6 0xf3ca2a847711ab055c80647dd8dc6008c38c871d0dc6008c36b836d0d8e1c6c76087dd043623542ba94e3167607447e5880f0f3e3af41a3812f28fd23563718023159e5504554480f8ca64e2437847dd8dae1b8c9ee40c78dc6008c36b836d0aba1b1c2a580c7180e08641c78e6e818f0dcc1bd8375159e2cec52b8bc50aea0cbc0c48fc91f32488428581950fee2f0c06392968e330dd41bd8b3a89c719543288d3880471b5c371836d00461c74737439da1ba488c0e542b5a09e070a112c1631461080e36295070995008e1b986d70dc60db436f82c30b2e008a0aac15511fa46a2011c2b51a460c9c1bd86e306e61b5c1b6855d0a96235410182111dce064494b87190a96157410881911dce4a5c28b83270dc61b7c16186d706da1b842ac871b0d76123471d80e104521f741938e95044a055c2718023073a3aa238cc6e30dbe0b0c12286bb194d080e1938d23056a235446b86e30dbe0b0c1b986d706da15741018719048a329c7e4854b0ad91c661938d23056a235446b820306e61b5c371836d0dbe1b842ae85590aaa152c2c487190fb2203c2b68fc8901f4dfc71d82290be6017c40785b891af1b8c1b986d706da15742a5820b24de064446b9296994f3a5418e8e3a91af1aec6ea48d5856a348c193837b0dc61b7c16186d706da152c46b88d51ad237546e586bb063a3fa46538da904ca3c8a6b4c6a90dc61b7c16186d706da1b842ae85590aaa152c2c482190ada3a5418e8e3b0fba06ac3ec85f300be400c407c68f25a91f7699f8ff5278617649d58f228adb06d488842b586f60ad437186c70ada2d4c4078b548adb0dcc2ae856d0416060c0c883270dc61f745748c11245629b22b6c327056a1b1c6b4856d0cee20be417839a9ad31b8c2ae8ae9182215d4a6f899d04263f24536818324551f760be8327056a1b5c371836d0cee1f7451281651b22350e35d8d829a4715741b98d230a1614d47e44d238dc60ad41bd852d0a3a1b1c5558f8916a5338e2ba86c70a963dcc7c681e921961bba3d1c6df0dc60b0a15ac7a30e3a446c15a4c078e3a377215ac6d7056a1b8c5ab836d0dbe0b0c2cb493586f624ce1ba8b569263175c945492f8bd20f92395d4030c790ad61c786e30dbe0b0c36b836d0b2e1b8c49887a30dae0ad41098c1713de0c9c9cc42b5856a15747e442b58f461b5c3718a7102be24cc49786df058624c40f8836d032a080c01189350681008e1938d431d2a360c15a8179004600ec01a8d2319c6029c08a80490e5524d63d186d70dc629c40af83270dbe0b0c1b6893502fa304c6c58d7f214a0c743388d6904ca388a49ac1950a16152c35d929692631e8c37186d706da1b7c370855d0a963a6c49a8931064e0e3c105926f0a16145c0c88a7102be37546a9834102fa05e44018f0b0086378c6608ddf082a0fc46034e9b8dc61b7c16186d706da3eea3d1c6e30dae0db436f8aed05860dd41598e9b0f460e3c55c4eed8f3e1ea23d1c6d70dc62bb415983750d8e075c1a2867d8cfa1e8a163c4d3058d3ace1598e949c8f0e248d54e318da20de41ca8f97239e1ec270cc2791c131b0413a4205840a04bc10d4df786764b521e2c5cf078937c620391409bd718547ad4dc98ba64cba6e2c205043136262e890329ac709c48144d61899a134ca1b4d5f8bb61b1266bc3f119ad351e1c483669a8b00eca8145058a061412694c5ed0ba209a48f1823e9a4f39dc68c828d1c8d345e68b8e689893312425784ab1409312650084b7189110d669384351a51132e70c84cb1ac60b6c6c84d2598460ea461d4435886a34921abc357268d34ee0a6817a9a7351942ca4d3783ba47a2699c0e1074214c43038fc0875f0fc41d74d3186fe456a017c02f1e8134be2b794ec99db0e347764cd7805653f2662c02b25f132ee2b491308b53147c2d444db8a46136a2e1c5c32a6500c62e4803098fb2834ae34c738c1e3fba26ec52309b9014e01b8052941b0ba4a74499b8ad25442218c0c10861261e2bb8ef492ff14a48a541a58a520692001c39d000525ee251899a89ef160427b43bd8aee0ef24bac525285d00c601883b092d7127c6af4969a42e463a4b3c5692165256e256950a906b15cc41a85430a824ffc92a48358ae6034422191690f9e151441a86f092b3075c2b39430903b20741cc853b0f623f9c917494383224b7486b492da04a055c492c18b1dbd248e01991ca9243335c97f491b80820be411d48fd8aee4632478ce2f1c12095474148e991e223a470182591c1523c66fb8e2b04be38c2474c25529dd23862c5855f0a22082a46ec59d1e5d2336958899f095e2a3a45ec23d047616740038286916b37c421d8dea912f12b4821488f9b8a370c3288dc0911b13ac2be488b85a6372243fc0ff055d21e681c85191ff921c6326956a90db024c8ce4869871e1934087956b0e3247ca432c64d03220e3c087956b04221454892485d8a2a55c242cc51f1f1120ee0ab92b28f77033c08f45a982c244b2267c1911ac107de2bc88b48223073c0fb40e18222253c07088ed29c623021afc3870d460d7c85e42e1a17a1dec7b9909483470f4484e40e182220b84446800d074a133c00d81a30b5224b443487bb1126573c4c5837d118251d44c3935d12ce038424b80d10712130c69747bb8222068c170892d0b5216bc2d0819b043a1eec37595531316) (ReplayFast.packedGroup 6 0xa3c6fd4d079a0e0a2c6874f4f8012054c7a7500da1b23f0690f876c8be717cc2f488e89f7b005c00480de9c2f001c70b4f5b836600d40bc4f558b3a167c87c82869e6b174479a4f178bb647b26f3c2692051376601b823a9b4f0b0c16085ad002e0a1a6cdc28b1aed364e9a28e449aff00440a791dc9aa70bec95f46af8c921abca5c425184a2364c6d342519aa637641288d9e9aa7095412c8d988483354c120901d1eaa35fa120c2411aa737546e582cd05a20b3c6f38d9b2766354a6bfcdd51b360b646a94241848254dc78b80091afd090602093af0b3e09025cbcb2b1eb62e5a784c1931e113eee36e836922b119be15e866e9f1315dc2968fe89c17399c12e8e0a973704c47db439d86e60e72595cb9b16562cd23d2c3730f492cae5958aa71f1228dc3678b2d1dda2ca47d88b2f25f62ccc7dad4cf1db53ec62b39253095646fa776c3751f623bb4a624f89aa8e2cb27c3c2b117cf1e840e54b9b8dd607c41b78be703162e6c55e8f87157d2e6e5cd8b9f17523dbe1c08ee30ef61e840e582b11f1a15d47b481571f123dc25cdc1cf0aea3dbc5cc837b1ed23b8c0ab8f151f721fd45ce94d12b3612ac5cd4f6f839e15d40c586cf0702463c76f877b02ae1e847c6834505623dbc0aa8fbf149e19c419e83089edf3dbc7c4d3cd1f7d2f9e5f38b911f362e4a5f3cf8917ce2af27c4d11b1f222e627adcacb166e446c5d54f418aee4752797c4af0c5617da09dc55b0a9a037425d810108ce00e409d4f0b819e428a77ac427218d3b0625591069d670cec04b90e28fd315a49f383972af2073407587e89d53071c0e0819104353a963fb94ea9c9b1b8c1b34e0d9c1a39341448d1e9d470e5c3d487b11f4e3f9c8934393a7e60e4a74dc33906113a562b490c11db538ee0a5951b06d205fa6fecd09051a0a3c6fe4e139da63d7a6c8cd911bc7378c73082cd1c1d378e16d82d11c0136a668a82d11a4136467368e0305aa39526c5c3392afd360e2ba91229a6f0e3469b4d7f85e24e7a6b4c59b263d17d612d85f49a471a043374cff8af611aa2fac0250be90ffe2e783ff236e146a15fc2bf0cdd329e0998d031b660a246d049eb8aee417a4e4c52d0a3522d629884108fa322d467f47a38ad2543c0f245f78a8615143e8844289c74a5c0be447f845208ac15443fd9ee6415a105c4bb0909031e25589eb24a5008e10586df0dae1b8c1b6802305660b0c72b4023804617dc36b86e306da138c063820b13922f4c29a86a903a2162438e83fd167a463c1c08fb90ef6338c5e843fd97a615d42ae85590d8e15542a58213032208444ed851b096e1e8ca688bcd0fee3dcc7c681eb0de20314311846d08d60ff423f84c49393157438e90bf1bba0e0459e48598a3e3de22fbc20b194e1b8c36f82c30d521b5c1b684e3018e008c370855d0d8e152c38d871d249e17dc53e8b63209a301c7e48c390d761b0c0ca92968bef0acc92789c910b2221c4418a3d14f63f242968517032a4a5c35d86b70d1e3a542dc83290bee092c5274ca789c6031c10581d1004629645e98f7517a214b467192688fe305940af8a7a8fc3001c8a647d9a28a43c23d1c57524aa18ac06893848417008c3718bbd09c6031c011820b0dc61e8c5328535039e15d42ac871b17f648245fc8ce30fee1634a688bf3091e127c8e38bf68f47073c37187f11ee61fdc7cc8bfa8417082c01186e317f5082e06384e30d5215d401186df0dc21b5c37186c70aaa152c2c4836d123a247c5a6820b0f46064429a821313ca12dc2c987f71f1a1bbc37886710cee18ac5fc8bf51fea261c0da95bf0b711e8e27180230dc6558c532420b8dbe1b8c2ae871d058642fc6ee820b1b9629940c183112455138e01187d9157e138c513853515a2031c3718ae10dae0db42ae854b0e3a1e8c1598329249e3a5455686bb217e3a942b6867715ed1f6601184e3144e14d43548ad1115a1b8c57088ab0dae0db406386df0dc20cfc40186c50ce21c6c57c85671f7e20dc7f382c30ace0acc7508ea30caa164a271c0c700461b7c37086d70dc61b1c0cd87d906da22ac57088ad0fc20b0c1a082b310063a8457c85270e36138c75147e180461f6436b86e306da031c5708af90a4e22b445586a903361b7c37086c70a964e5c3f0867115ee14b43628fe92532200c7918e12980f0cac7594be79f222a9a46bc4b129051f660118ad08cfb058c57b415583ae4ff2063c6d7018e008c57d40c78fb219f40c880c700461b5c371855d0a962ff40e8871d0416084c4fe8c3f0ad214d425b85930fee3dcc0f4909524aa055c61d8c2d1fea54040c8855d04221b5c4a9895102a919f636b867d00462d9233ec0c700461b5c37186c70cfa2ff23ecc7d9018e008c36b9563187d1f6601186d714fd19f61c0867d1f61031e36b8bd500471b5c01180c715ba1f644f08bed11ae2d2436b86e3178e0ddc5f68bc18ad20744a1848d78dae1b8c5e3838f099e29843eec527065e0dd496d47d98e3a1b5c01180c702261b8c5e3836d0fb22d241bb821b1bb91f6636b8023018e2b743718bc70aba21a45f38bed0ad212844af8592818f1c7437186d706da031c1ba8e6e88ef127ca678592818f15743ee8869018e064438e821101d642fc10980230dc62b3c5e289d9178215d4a7d84a10fea1fdc40087d31ee61ecc3aa855d0ab215542a585350fb2)) (q (ReplayFast.packedGroup 6 0x30a45dc60b004e22ec76a8f63254e0e24ad58f6b13393b562b48b611fbe267425b922f0fea1fec7d388171daa2e247d18f9517153b562b4922f10021ecc76a500786fa0e5a7efc5691a561fd440087fb1f4e1ecc40b8ed517123e8c5c5949916fe127c7cac6a927b252e276ac39706fa1c945c54ea3896e55e26afd5190b2534ae2c6859316da127c8118b7e98cb0c9c1cd4c5d8c06285262dcb8b168a52bc5c44c29aa8a127c5bbd1bd0f61258e2e88d5e9177258c30581cf16ee22ec35494b90c861934618849f299a30a262ccfc318a347dc3624c29a67230ea5bbcb770ad21a8c95191fb0a4a190c60f92ad0c8a30c25dbc1cf0ad21de40f88c5920ea3c545db87f50b2648bc2c6849f133a31448798c64917730f48098c3a916f1234070482b884e19348bf94b88eb717ec68846a1ab8a20da1dbc49f29e50ed625b849f150a26748118a94804f0edc350882b004e2ba45fc81d3aab63e620a0c6a90e45009e3058527004e07740a08b1f15ee4f6c3fa87fb1f4e205c7d18b21071a3f244348519162a3ff40b4c49f27b1050601381dd0ad23e643fc88012186405c3d9814107123f240b4955703a5075606d90a883a707741c48fc90a32145c2858945128e30f435788691ffa30c43238fc326ce3f140e98df7174d074e24f874d1dba3b544ce8c1f00c612fc1da841082d3145c7cc87f51f4e1a8c7d186c90e1e190c4189211186105067cc88010f66555c61d40278312149c1658219028222dc45d8b1f15ee2ad49ed832f06f643443fa9091034e407c78a802703a60754a10816900921d6a0a0cf990fea200478a8fa70f66316462d8c2902823174aab8b6098bb3e643fb8f8d0fea1f4c78a8ee3187a1abc3718947128a1aa419d87230c8619343238c311f863d4c9a78c1e82833e6440087b302822d843ca8b3282833e643fc90170fea3c540c485271dc644cc5d380eb06621d340d3899d00c601cc60f84bf028130a61b9838b1851316e7748fa316c131665c48ee31875315628b914e988f4f9c2a28a029853424c5c5482b953a29b45f081dd07123f2428c882b153e21a47fe8a951813190c9614be1945e29ec522896386f656b2350c3b712c6149c5f08ad9163e0cac3508af697c3258c7cc88010f661fe480b95392aae2f42586c6c91405258e1db8a2f153a29b452e8a7b2236291453d8a5d295e2a7c3548ffd0c86077443492c315290ede3058b0d12c60edc57b881f18110ede4b18f9910021ecc1db955717f1207e197881e876f3e6440087b32aae0da41db8b778e4a30f21dbcf9910021ecc3fa8ee9076e0cbc546c37d07310ede35186dd1f4e1f4c2bd8945128e2d840ee83891f92142c2888517032e06549ae905f22b2106c6188a8d22ba03ac60f8849076e022c877496392c629ec351837d072e1ea43d88fa71fce1c5492e89750c862a149568a94961b182c5868b7715b22bdc5f08c098e4a2c825f0c32b103f0df4293881e96ef182c5868f990ff2405ca9c8bd11f321fe480b9539200e1c945f54b0d945e29ec52e89630ad20c9ca6f899d0d460df4a6287a90f623e9c7f3925d12ea2a548118a84951b191497a4965819e07924b1c725153d207e7ca83990a72509a305cc290c162c3234fc32706ea4b6c81d84f509e6207c3d4460b8c1630241ba8c5529e23172305cc590ad2182c5f08327188e537c4ce460b98b21a7c62e8ea318b60df43058b7712ca258c69594e12aba2a32695c3690c162ddc4ce80e5019e0e246954ea398b20df4751469f8c162ddc62c838d0e4a316c34f899d10923dae25b80eb2af1315662c860b16ee1aa4392887118b6315424f93e929a1311e34f8c5b188e1c9462e4c47961a0c9c62c860b16ee0df492d8fdf18124a9c546469f988e1a7c62e4c4798b2182c5bb8c4717c22c347b58f99151a084c86a8c09207b1b3c7764f6b961a0c9c3058b770ff2200480b87b32a72531481d8a8d06e656146044c4798b2182c5bb896512c653845468baf865e149c350c7fd27b51a7ea578be10c162ddc4b289632aa65384546460b961a31643058c5d0ad234c41bf86a320ea411497e91fb175e1fd42928645245e311c62a90f31339182e305872518b5182e1bd860b2a823022305c6a918b252e43268c55093e53443fa8f151dc62c322ccc6c90ace149c7b593db207a1fd43fb88010d3e1a847d38f8d0f661c4ca4e83950b82182c2cc4f959f420cbc7ca50b388620d5a3e4d1770a7a1f2276ec52900e63b72852c58b058a0b04a4d866d2b3d428e01e95049cdb0cd49e147f195a229645e68bd3179651045e8467d8fe219f45134e55aa2a1642728c3270656293a6fec439086935be07e84272145351e6b78e6d05ae3952684c6dd1a8d0a266fe8e511a120a2470d4d1da0e64ad268dc2df1cc134362f882a6997332e46868d1b2b863472851c005001e039a1b2c6dd06c917d61f885f4890b0e8c1d2848501c142761389320a1370aec79d4f55816a3d5200cc0192651259e2528966a0ff398c6b882cf1cad41ce00b800901cd41362669588a087002c00e817ea06705940af8a6ca06346a49434d939b26380a80ec52f1a1d3c9625383a90881091e79282469eab00cc0734db3826636ca706cd95286633da6fdc033124654b2687c57922063d94ae544ed8af213b2683ccef051a35da506cf55141a090a147ce0d1a0e) (q (ReplayFast.packedGroup 6 0x1fec40b87f51e2a3b8c521948b14910f06a718a46815313f405490a10782147c2b787250b2220043d986a910e208747e8851f0ade164440087b30ff215fc2648a71132a29ac9af94df1daa43e452b832506220c6418d8a4d0a020f446dc8db514ce0bb4ac850a18782147c2b7859110021ecc354838f043a3ff493c82a51b4a0e6c18b83969803425485094c487830f045378375043a0e3c6dd43c1843a1aa41c68ffd24f20a941c6821d0d523ff4371927903ba0a841e08da51b7636e47268165062e297c1718db6950730046028c010936303a1e0c6a9071e1c8c39281dd24f20a84ab78e4d06e20bac6a640a9815213f41e08a830a3e15bc2c888010f661aa41c7872510e2433c7e88a70a19f15bc354851f0b221fdc7c687fb102e433a87cc32d0735438e1ba90e2a19f51845018a6b0d8e4614a454a838d523ff4321838d0dc60774a3e87250a3e15bc2c887fb102e20043d988710d5e3f2432380e10a16433c0b28a83153229847ffc49f1f863ffa541c38d0d5221c47fe86430dc6147c2b785910ff6205c3fb81dd01c251f4a4593391e222a2c25890c71505433e35488711ffa190c392851f0ade16443fd881710021ecc3f98671150e2a6424f8fff873652d43304a878a3e15bc2c887f71f1a3dcc478d08514050f0627e83c111e21c9455048f194de0dd42b78893a71251822f8c6a90d221a147e28723055e092c80143c1815213f43928aa10d523ff43218871152e0f0454784950be24cf487c8813267117c624a862b25421dca1e0c38d03ba3f240cb86a910e22a5cabb8ffd0c8e1abc3928aa10c861b8c44888930ade431c061923d150e44a49af849b07a2037452f8fc30cde3f141e08239219e3ffc0ab8047011204dc52985f122c2172c47850cf8ee6409e40b93389fff42140f4854308ea4c8c3ea4edd8202409a4b0c235291905a624d8edc81531c9405484fd0ade538c5248a41148e147c2c887f70ff63e3440b8169234a28ea0b4c6a9293252e40b48a428f5b446c52f474986f63ee239dc189260513f60b087ac81531c940544187865e56d2054c0a9030e291c0b0852312c24cf21d5c73b0de1061e0e78fff27dd03be33893828153044c35490cf09aa10cc28f8e550ff2405c3fb8f031ee61fd43e991110926448407794bb0ade136c1d481610926147c9309191030e13f405440ef89aa10cc28f8e550fee3dcc524862b21f2441a054c56f09b6058481f83ab03420cdc03a873d0e9202a407750f99f1a1f3431590f8a22312ac88850f9a1f24e0a888c4d50866147c72a87f71ee652e43269121148644445c1512189aa10cc28f908b1ca944460b0862b220f421469c50f989ae429a867c4d50866147c72a87f71ee61fd478a90f9219e3b8c7d88a48a1f31354219851f1caa1fe480b87f51e2a43c677193111475438e0e5955521b90e4e0688392a1af073c1bb93f4a1ab0dcc075884880c303e4030490d83a22432868c38d1091432e1978f7082b7056c39850c7897e07747e480c30a16145cab99128a18315d462350a9aaa631b2816c65f1022204c3e98f8d205a08ca835c57528c21f1e835839a8ed73b74039876b0f8d4246338911ca0bb064c0e44ea59ee63a925f3cbe7107d407e075895aa013035c3d1470f8e1e035c31791c29fbf3c443fb48358c5612bc41a4fcd8ab2156c1b04f119f1a3dcc7884f95894e1254627936b18c53ab631e8eac9def42bc5904ed983a24fba3e4c52907a2191435187c89783195473a4bb7a4b62fa2488c1e50ea31d44091490f8aea280c82e93e68dab47c4a39459986f216621dac37927e9009e5db83b5004e15a436a8375121e35947ca490f86ea15a47ca869f06ea06442b4821301fe08240ec890f042606440e8953d02ae4fc2487cbeb121e244436890090a6a0c949ac46d5884a26746b28947128a30f492d94e117a1063629f86d50e6206341eb87e2976f182c01381d10ad20d0c5e0836f1db20dd434f8ef7176e2e241cb86cf20d6280a5dbc3751ede2eda77bd43116893b665b08c3b231e1b3c90a8a0297831c945e04be18a9615642334bc18ad23b645e08b8b06f210941cb899d17c21ec25e0c37717813b665b08f7b187934ae77f858c97c33f9c69547eb812a4d4a1dac027076a1fac7cc87dd0fee3e343928fcd18751fae1da802721761f7461e43b5804e182c53d856906ea0ed454f86a90e4a2a745f0887108ee2a521dac6d10d4647e496c83b481eb3dcc052c1d127cd009e305802701ea2ba40528ab503ba0644953838915ee08444ce80eb021e2c5425081e116421aa439291c90fd62c7a0f0c4a10d460df4856925d0c8a1fd442194d328e5029657b837b03c2267425b80a5162a3b6482294c916413b6625b874f0fea2044a5f922f160622ee2b0914883c30784590838b0d524724a4c87250c862c549618b1e83c32bdc1bd85350e1641143d487f520ea25d45638b03067e024c303827b097e55c412285151db21b1419387270d1a2b6207ac0270c1622ec5fc856901ea07844ce84b7245e1fd43fb88011e2a3dcc3d98ee316a606443f441e1982a15a4a4c8c0d093e164c3fa8f151dc62d4c77b84ce81eb15a41be80f503c23e564ce8ed5a7d248ba07ac6a30ad247ec38a8b53108a03d48de41e18c861914a358c0c81eb12dc258849f133a300c81a8c0c8187036c21581e101ea) (ReplayFast.packedGroup 6 0xc6c18c83270d8a14045a488cf168619c437783d107ae1fcc26c854502ba000c0f542f38a3e15bc2c887f51e2a1c9477189cd26be26f208ec51f0ade16443fd88170fea3c5408e851f0ade16443fa8f1510021ecc179856f0a3e16443fa8f150fee3dcc7c687251dc63b541ba90c116ad0bce1cb8ee306ea26fa08ec33d0a6a1aa4a5c86430c9a038408e84b707b6197c1158132823b1aa4a5c8ee30c9a038442989c7093e0f6a02dc3c1126602a402d80230322147c2b785910ff6205c40087550f661fdc7818f730a6a1aa42c4872510ca0e3c39186430c920bcc20584b729be197c33083250c4617e436286710fe613640ab8165074e51540e380eb00c63b9c108811d258215342ab855b03b6031428d92ab08da0f94485808f1e85102e28f856f0b2220043d98fd113b2295c4f742f38d52008c1c787230c861c940c8851f0ade16443fd881710021d543d985350b12077442480eb05420d9c2058551096e537ca2a8661064a0bcc88e4551a1f2275c9af89d080b702a41e089330b560e3c432833d2b9e064428f856f0b221fec40b88010eaa1ecc29a86a910d625bc25b88f507b61c8c2ae85510422016c0758759024219c403187f302ae560a47ac39721f20dd447a496f872e43e41ba89d290d70cf4ae781910a3e15bc2c887fb102e20043d987f71f1a1fd42bf8535099225bc321886b096e0f6c3308229044e17e413b496f871e1aa43918551079e0e6c1cb88d586360c643f1486b90ca1c94ae781910d521624324864712de27bc435837511a925be321833d0a6a1aa4535490f98e60a3a1e0c93301520f04487896f0e4a538c867496f8e4a25bc5f6933b171925bea719106921f1c94487836d071e2cc44b786bb1cde39ec1ba86771789203e196880e9663305c5f68a4d83a20dd4600496f871e398c737832706ea2f12497c9ed207a277a487c6a900460e3c391872510920a84433c3712add203e1938b9488170a940c88535067e526c28d8f210c0e4ef21e0c93301520f042b7880f0e4a102c4338c17171a07443ba4867a9c62d54417c1d10d9e243a407d4e321e11fae03195828eb31aa439185510aaa16243ac43db8d52190c324864718b10f061c788650e4a16acae78191067a14d4354856f07821c8c363855d0dc21b7c2a8821100b603ac1ed805f08161fac0e88375072e1ea43d587af0f3e3dcc3a983451fb639040ab958300c60484251880f18cd1fae35487230aa21b1c2aa85891256305c5cf832d105e19c43acc6c5149a24ba1edc56f08160f6c1cb87a90f561e7c7b98f8d0eb2089c49590e313051d6640186c50ce20e5c3d58f731f1a1bbc0528c1687b70f3c2b784c906ea24ac60b8c0f1006160436286711f861bbc41783db1f1a0c6c18c8c050a421d62205c9ed06ea219a1e0c8652b9e0644392833d0a6a1aa42b786430c92191c3f583c106ea219c1ba833d0a6a15bc26a890d072e031406887ab0f5e3dcc7c688171fb6055cac1840b0d8a19c47e18fbf1305102e2fc840b0cc2196c24784a30c4611a462b4867912628621e0c9ed1256303c5cf8fc3094643e41e086c48fd7191c3248643071e2194ae781910e4a1aa42c487eb06ea219c46a898312de4f7c25186712a862ca62628e7c91ab0cf429a8fc30d8a550c401839709a21eac28d8f7307ca3f6c0ab91ba90cf191c324838f10ca573c0c8833d0a6a1aa42c48867141e3f0c36295431006131450284d10d5a126c28d8ebd07ca0bac8dd47eb867a14d44f6892b181e3f0c25186c52a8617e44018c050cc213441e888111026146c3e98f7307ca11d446a91ba8b570e3437181dd28fa4de442486a91ffa573c0c88725067a14d4357864723560a847e181712ade0d9c362958305d200cc7f7828e84a3084c44481910a6a0cf4838953d232a168c2d58229044e055c3f582511fb623d247fc33d0a6a222410995cf20e248e42d185ab0452089c47f860904a124ce054856f2246147c2c887f51e2a3b8c4994a6b8c5a1bb4848865a9267147c2b7859110021ecc1cd83971aca24cc53583270e3129ae354851f0ade164440087b3072e0dcc49980230e4619343928d650c86147c2b7859110021ecc1cd8325072e0dcc3fd88170ff215fc26a84c921f20c6418d832714d614045a1849f07a2198459f85f9165124ce28f856f0b2220043d983970ff6205c3fc87251aca132459889330992147c2b785910ff220043d987fb102e2cc43fb8f8d07360c941cb83730e4a14d4354862d14060dbc37686c71cee19c4892872296631c946b285350d5252e435786430c9a191c0708b3111de3ffc5c14b318d5252e4326864307360e5c2bf8d6521f20c6418d8501079e522c99c8b31091e12c4049959316d5448e05494e32245449663986c48eeb0dec3ba51238e4a35942b78b8d220e2d54890c375112544467c69460a20f43c45a38165064e19dc1cd8d830f5543c635494b90c9a2e0432386430d5e23b44758535067a3f0c9b386c51f8a17e4301880316de2cd424d938f21f1433e5c68b55207a2d1a850cb2b166d2ca6594954294d72cd45358b369653024c13d91c1053652241b8835c94d72ca452bc16524d90f062fc938e815313f405483c0949b1aa429894d70d890f062b78a4d0782147c2c887f50ff2200478a90170f663f448784a4d8d5252e439286430c9a0f0428f856f0b22)))) (q (q (ReplayFast.packedGroup 6 0x15ae2b7856a93a7038494249d182ae3da24c9c581237124de1b78f6e91e7554c5c647e9865a28da3a8c213032214d40e29195010e05fc00f90428e9f155c10847498322084c07f820920ee54f239dc19104221ffc0e69057237519e61be93f520420e5a27ec33524cd112e22580e488e71a8c8fd43b582ae54f218cca550d1a15ec8d386351dca18cc80a86010d89094619a839a83df1d4405240a9a9c62d2a001c0a9000607bc12883b521e20c621dac319220e24da18cc56f06323b54a6f832706ea2f2218ccc19149a2fba128c1ef063202a40018251076a43c4a718472876b15bcac0810f21c60ed21e2c4a309f90ed61be8fc5072e2f9485687a884a30f14ac080eb021e3a8c5f78c69019e0594251958f023d07be18c80a900060cf412881ef0cf2000c2b7873b0226086c7ff83b516a919e62b786790e774e2c76a467998322e3c06790d683df000c054831904a207bc33c43b5819e07441da41ef822615bc1be89d106fa0e5c3d487ab1f4e3dcc7d090af0a8a07bc0f54679832215bc33c8edb096e1fdc4008f730f661fa233ccc19019e2432128c3191c8202a408581130436094227ec7bb0c8a53cc3a743198152000c18c84fd0cf21d2428f84d502fa044c10e856f25261cec1bf8a3902ca35323a4c003148e1cec8918a5e8cf313f400191110e7513f600180a9063213f4089821d26de40141c480eb03063a8c26a817d0cf22a8c7e28a5e8cf3058429188191802355218cce410152044c10e84fd04a30da46dc40a98152000c18c82510cf23b6c3fa87f71f4e3dcc3a488f293172764aa289d291e723cc0e89095215e278a479c9d91f8a27c23a4c0030cf2262c76d87f71ee61fd478a88f316b2074484a8749169523cea0c88f2931713540c884cf042603fc1b9820903b2262c1928fae8cf3264c4f689df0cf2286a4c9cb8513262fbc99d8b8e970b13540c884cf042603fc1b98209039a076449b898b064a0e543d487ab1f4e3dcc84a90af17dd262e10981910a6a410c0e2800d02fd24de5e28fc51831226650d898913164d645c7425181520c6400188991db620043d9900711323b6c40087b304a23f444f842519db620043d987f71ee615bc128938b072d09460c88251042654f4a158936913315bca71889916aa441c5c74899913227b48838a1a91330644267821301fe0dcca9e820902ae07349f841c9832601ec0e443198006390405488990632000c1e28993a9c623ce239851f0ade4492239cfc5168d0f161e281cf26761d221e2cb4b13262e3a18cc0031c8202a444c8319078a11cca7189ca878b286c8fe90aa8633390405480031132000c18c83c508e623ca59cc4ab26f9295636e86a7057a348a479d4e30d460df41cb87a90f563e9c7b98fa10e2a151432193ef28d62de21e2c3c508e73b6c40087b3200d0f16a718b810d460df482c925c86330da452a831908e636e218ccedb10021ecc3fa8f150ff2147c26a84c916724de419e83690dba024c8798f770afe3b8c4798b73072e0e6c2588cd506e60c6418d8e732aca140425d83c507d239c2239cedb0ff6205c40087b30fea3c543fc851f09920cf42398b399dc643e459c4473a6f20da436e80931eee03842bf8ee3170a127c1cb839b1ce60dcc18c831b025e55942808d3f0bf211cc3304a55a9c62e3a44cd2a72b0203ac087810b11323f1450d89939db60c9c3fe489993be278ca5989dc8217560408780e102161b741c481dd28fa06441b4833d26f21a347dd8171061e00dcac140a9815213f600184fd11323b6c40087b3200e3b6c40087b31fa229ca44cca6f220e2a8a3dec57b1fe513f60018189065e2e543de922106fa3062054ce41000622640548a55043a0e241be91111f8a37741b489928153301427e856f29c602a4523912586fa4a4a602cb310a2e13f41be86a3072e1ea43d587b11f4e3dcc7f38fa124ba3b6c2a28a9727de3b745474a5594aa267c93e899094ab15bc0b09525103e272a44cc73b0dba07741c48b3128fa142c28c84fd1546226476d88010f6643e41cd8a55064a0c9c53183690d1a19bc1b186c5050a200a39dcc05171e1cec525512386fe0594ad250218f521514810511da02a1b12888c37d1729294e0b28a52a20f0df4a7850f18ade438e1be8ed4a183043cac050ab9dc6273a7b6cf6d20e9414e1968b36a087064429a8fb7208654848555031a16e3b6a5accee316b13dde114822704e915ae7bb856a9fff0dfc0e795a527c6055c0c18fb69f8b05946c547c78f8e280a720c0030e4d362e193954c98b33e9c7b990851f411d263a48bee980b073c3a4837b0cca2a8a600c37d17dd2e560b08523030d2cc60ee83891f9129ae1ba8ed494a719dc6c149d7865a3dc2343c68726cd274628f929292df05c46c549338f560734829490b9dc644443bd48f59ee63e3486048cf9dce0b12435c38f0eb249bc07090308eb30e3c438810f0a32083a2a8c5511ff916ae1c782ac8aa30e3428c914e88170e340ee83668783112c22c855e85e700440c791dc82bb0cb47d7411d865a294a054c51f0a46291a02dc64d01c23f12001c3c1126602a402d821b023a0bcc39280230d5215bc001872306e63b52001c4b70a3e15bc2c887fb102e14d435486430c9a197c33085f90b76147c2b785910fee3e347818f730fea3c543fc857f09923b8ca6f8ed5064a) (ReplayFast.packedGroup 6 0x3f1a23bcd650d5221c40ac80e103a63ec443e8fc6889f29bc2cb8a5e82b3266c0c68a8e81df14b44cd8159089e3e6429387f71ee61f347c680ef1f321fe480b87dd2a722f1a077c0ef1769113e35480230e460db42278c170b2e2fb2227c64301c214b4197844f1f8e2a643d587650faa40ec5e28c0f240e107424a945682b3203c7cc87f9202e54e43ee8bbe81ab1aa44388d650d2603540ac81d39336063429684ab0b261fdc7b987cd1f1a20f476c8a70831b29a45488477151505664cd8a6f22422a8206ac6a910e20e3c0e9880f0d2614b44cd86a91032305c4c0898518ce07441ba832f0b02107424a83950f521eac3e98f730f9a48a47ed80cb01aa055c0ac8ff509d6152c1d38723087a190c313910109ee13c427d83d50da6063240cc6930a5a266c3158a990f560cbc40c8a8295333dcc3e68f8d107a494c24a8c0e950743e481d8b9e90331aa419d8df71ea645c42608eb11d720dd4541480f98162e5462f411d8afa0ef408e8819101d219e9c18671107b18ac54c86f0901f3bf43548ffd0c861b8c0ee838d28fa14b44cd8b3110e2191c070883d1f8e0d0436285f92ada203c43384ab18022e72433c96b1515203e1a0880f15422a3c3158e689033219c7cc87fb102e1aa47fe86430dc607741c6947d1dfa14b459888710306038441e8fc706821b142fc8819173b12ac33048199f321fec40b85271032198424f8bde9513121c070486795121aa47fe86431dfa2cc44388b9d107b1b8c0ee838d28fa1aa47fe887101c23f1c41e829b10cd20f607f8ee70a5a0a9c141928322523864881883c9513317c31e83710c5a39da08ec99b15120472600ce530b252ed6255862b1a722a668539085074e327a544c6a91ffa190c77e887103a62a245da8a99095618bca9f4bb58c5612ac71c859295132a449618a8a823b3bf434993670d523ff432186e303ba0e34a3e852d10e2016c5448df7173a2a8408e8aa4973b0cbc5528c67177212543ca862f2b712a961cd8f110f552a264cd8a8f18be315c197839b0f8e1eac3d785451ee6205c0f4933902ae4bc447fc3b909d515f61de80030c1615f447f8a890e362a943ee822320662f0a544cbe918d640f460848ff800615f454488fe954b2a9454e4a898afa1aa407f8d6510e22a2454e87dd18252a263058a89154b3ec45364a898c163e643ee8527065e06243fb87f9100230343e68f8d202e1ecc31584ab2a1a429c9c181a70f2a03141d3867100c62e7475984c1027923fe0018c6b182223fc5ca8a9a8afb2a242be8efd03ba21a4598851106e2187a544c6a91ffa0e340ee86e328fa15f49008efd0b1603fc43486491662191c2858511032e3f0c2af861f26ce10c402d840b05c61b1496a9317054d298e3c4925909c92266114822b054d0ef600183bd0e3635942198961206e14d444486eb12e252f4109902502da4a9c0ab811303e2133c80c83731fc2073444c856903d23dcc3d587f7072a1644192852512bb25749ac48998a6a4f5460c8bbb18a622642fd82b30d82373a43dceed17d11c6e6b28726877b000c1de871b08661c944b09025297a055c43d8aa314e62a242b48d2b1fb521ee0ab887b0447088c7cc487b82ae30646298529030f0dd40c3471b8af610cc2c5872503ba1b744b084cd0d1640948b7852d1e62469c0a4d29702922cc22a8c5691f3216442928a8880ff15dc4c388e50a5a13343c483b30aa251242dc807f2275154625f90fa889f260c835892a877b15442198003077a25842278aa314e62a940e886cf0e363bb4531471b8ad2566c349815709ca07a46958a88889f15441de80030866258422785271f321fe480b8fdd02ae057cacd87dd1791113e60c8b9518e10ef62198003077a2d6407f85770a5a0e3c773949901c21aa4227871b0aba076c3918647050e2ed443d9296976b14b42668c048e3714b422780ff0aee0e3c773949901c2162c7e481970e36008c94b91f310f73f1c43e869f10f51c6e2bb84cd130e2e141b7949901c2566c34981771f122ed437086df0e3630025dac577099a157c0dc842b0e5a419c1138d12889f29bc550857522410ef60018433176a261c296836f071e1aa422785691f321fdc7b98c4f039a15740ed81e903d61c8c0ab80c50c8e566c47e83bd0c720a1c6894c4f81fe113c7cc87f9202e149c1c78ee70d52162c6348723189e008a634c577099a14b4a4c80e10e36157c3968c4f252e3f1c11482a6989f566c0ab8fdc92271394304444f889e15dc296836f01fe0e3c773949901c21aa42ae81db0e46191c14389130a5a13341c794990d52301607f959b0d2605dc27282a701c2162c11491291ea1113e2bb8987099a0dbc07f838f1dce526407086a90b163f245c28197089e1c8c37086df0046566c0bb8c0188fe0abc0ea85b9049608fc96b444f8aee14b4266871b0abe1cb4227891385824a5c35d8f651f8e51247368912889f10acacd869320ce3e24113844f1a252ed60138a4d18222e56197906a8aa3000c2a84b859e3e18e25acc027153529360138c6a93bf040462a8edc8aa315443934961804e31b22a8cb310a2e3b740708195032e060c1c480c301fe077421986e30d5e1544a3e8647218e00841df802718d6313c54d8c63065e126c294876b176a4a0c4ef906917d23f0c19d936712c1277e19785450f8d0efe1df8fc71f11)) (q (ReplayFast.packedGroup 6 0x120406a80030e6e1aa40c883932b9e21941c780cd182e260c6338375094615b21c9c52d0d2605d4ae6833d0725189696886c48adb1aa41b680231d7a1c8c7e39548819b066c2b68375019915b62ba838f10ca573c354852d1256303c3a484a30c4a302c2bb92fb06da008c5e287230ada0c9c7e395491d551cde06a821d09021aa41c7887101c21cdc60b898318ce0dd443584a31bba00140038de9252a0db239bc57509021d243548871071e035410e84810c4a0dd46ee836d0d2655246f484a3172a2a5a312c6a910e203841c7852d1256302c4358005000e0efc47e872320ce008a240c0d514321aa406a89ed0a5a2e54497899f0d2605d4ae6833d03220e4e97d92d282cf03bc00180d5133a059c0e5c02701a215a4a7587f71ee648a40f58f2f1825059e0018c11000603544ce8c6b0aea07441ba816715361204197839282cf000c06a899d03360dd40018c6b019b15d43678eed27be24341cb80cd0f521eac3cf8f731f1a072c7ed86f10572059c31287368903000c5ac8003172a31aa077c0d5000603bc437848090f751f48d5486f91ea0644812816d124e15a443780c103ee1c94296958101d621ea437d16f204a010c0fb872503ba21bc7234927a04a23d40b6819122de010c0fb872503ba262472348f5a2de409402180c103ee51243f091291661238626689870aee3c34aa8486782da05cc8d447518d564054786913a8903000c06a80ef0a5a1d442b9848110ce238406894eb27461fdc0ab8f730f9a3e3492a85430a8a3b5c1d384eb0ce21a4c377949517e123862b9811d1439219e2b98a1b0e9231c2240c52d099a03542c586a921a23ff4075864311c212040c8851b0906246443344f7892613dc93148678ae612ac2c987f50fee1f4c7b987cd1f1a498c4338a10890310cc86886a91ffa120415280eb0a5a087447a891981a2256a47ad039030615cc25585930e4237846d587f7063a0c5c7b987cd1f1a37346eb886705c62684ad789e091c31aa406a90d101d63ff42b9852d099a162c47081910a360f3c24188f50ae612bc3a4907d18cd23d629684cd0b16064428d84830c8603ac50c8a0f00f218ac81648e181aa10cc86886a91ffa120410e902b133e28641978aa48ea303bc3a8872690f706440ee922f096e537c40083270f661d5448c945502da05cc723480f899a150c20d8ce30abd1d4629684cd03ba162c35490d1071a1b8c7fe80eb28fa190c152880f0ea20644ae7851b079e120c2f78f210c32266c240887b1daa12dca6f83171c5d21ee62b8c5f094611e447a87d48ea3203c3548ffd21a208743a8899b090221ec466c481043a22544668dbe912b0cbca6f487b8d5221c462b84a31b7d1d461c68ee103ba1b8ca3e86a91ffa23943a8480f8d523ff4321838d03ba1b8ca3e90d101d614b4266858b101e0644ae7851b079e120c2f78f210c32266c5058a071033127c90d85928c3315dc30c480fa1a208741c681dd0dc651f43548ffd10e221ac15080e1077e02823a8c57711c210ac1df912881df2674077872512c203442b98c6d133a3b5486a895a81df2674077899b0c1603443a48c6f18d6407c868474981a23cbc9f040ef8866009c4b08a4d0d5203bc3548ffd0c864344075899d0aea128c316902c81df21c463140d581aa000c077867921d51b4e1bc86d28cf340940ab837d0cf20e5a369c5690da2561c7ed46798f5231643d54581a06e441c537457d9ee613fe2a681cd283d13ce1be8365865e0d920a4c149204903060fb836901810d96a1d8364877b15e4345929681831a4c0ee84cd0b161b74060857922de3cc477743659f2e0e5427f84f3210503be1b2857d0b020df435183bd01de14d40c8821320321d447d981d9064a15a4718943d124e24a40ab82b4877b009c219856906fa0ef41098749067a3dccac390510fee1b4460185251ca90ef653691f91c621294249832d077916062be836512f225dc54d8c1129c21b4443d457d86fa0cbc7d683652a9630421b2c3650c1615cc06b8678877b2a5452890f315090d96219836503ba0ef45ac844f842640621dec433004e553c5f443658866009c1b28c6b0dba25dc4bc81dd29c20da454d86a306fa0cbc0c4839b0f521e6480743658866009c3858365295e2fa21b2c97712f253848548a9a81ab0ef400180d5089e1bac4b883650afa14b481281570b0205b410985692032133c0e6837303d23dcc3d587f7072a1644192852520a225722c0c5810c4f40940ab8569044615445498f730fee27e22c0d0250d1615e4296814901831b740ee83690f6a03022bec6eb12e225f42c094e1254e15f22c0ca9f1f3220043d99557153d0d96375897118da2624630902522de15cc0ab804306ca0644444821327aa05b45dd8fb312860ccc0108373228a24cc1ca4365a04a055c630857315460d9460c8fdb1ee61eaca934365a04a1a2c2bc852d13120524060c58b0af2077426686dd0abe40948b780430d1614b41b48a55234e05bc8f08f1f281240542dc87e70bfe008436280c105ce0d922becc6d17d61a7c60a455184463f6c53944f7a32e164a23bc7f70aa1113e06a8726823b12ac08e859283a712ac433411d8fee3dcc3e68f8d10cd035639280d481df297434f8a6c81ab04741de857d01aa0db401186a901fe35941c788711dce1c8c07082c101de113c0e98477112a) (q (ReplayFast.packedGroup 6 0x215c3ea462791d61aa429689870aee4a64356873683a70d9406686270f2a1c9c34992fb0ad21aa41c9818303a6073c437837b03ea3c543fa94dd0b2614940e785690ef241d42558bb32a86312a437c1d32b9a14b419e86930d521b142e7906d25f605d4437887b10f9225eaa18f1b04e9224625585930fee215e7b987cd1f1a20f20e9d5cd0a5a0cf434986a90d8a173c97d81750ad2074c4778b7b0956164c40087b30e7621ec5ab90532075074e97d869320da152c354833d0a5a1b142fc856902ea573442b889110f6428487c87ab11263dcc3e68f8d03a62d3a448c37306ea1c8c5a786430c9a12ac76094cd16a1215e2e786a910dd1e5639380cd0c4e0d94a71879482b3524c3ee84e507b64dac0ac47dd8ad23b8c4858f15285a299a3cac01309231f74349849114763ec452084e50f291f7652487dd16ad1e562b48491147628fc1ba852525251246349852d0a4e3e643fb8f730f9a3e345da86930a5a066611187dd02ae3fe45a740138d521a4c29694b90c8619340098a49170623bc7cc82230e761fd40ab89870fa613ac5bd849107722dc2009c6a9297219341c586af0a5a32643c5869326ce1b8c009833b0ad206645218a3707ff127c5bb90f880271aa4a5c864d0c860e2c357852d19321e2c34993670dc61b142fc8013033225ac52141998ad214b42938f990fee20047b987cd1f1a1ecc27f8bb50f2a51f44708b2e802714b435486930d8a52e432686470d5e1e2c9b384cd1bee5644401886f0026002c00e8fe903320f941ff462786ca033431388570e4e1a4c83692fb2b9a0cf40ba852d0d521b142e7886f10f621f44eb8bb890fb275c595487b8d520cf4aa18f1b06de0c3a437c54d0a960e2ca3e873a90af1c9c42b886f21962a82437c57512163dc41978a6e90af073c42b8aa103160dec197900a90b737dc39d48578d521a4c29688571fca1b1242bc8570aea1aa4349852d0e76173c4e884ea90af432c448462786ca189c39386932b9a033497d8b79067a2e34475852d0d521b142e7873b16aa074436794008e774d9c39bc05b2971189e1b2857d819a291c10c8b8d0aea1a4c29688f3172a0cbc5c78b550d5215f419d8b3521f21eac7b984ff0d264d9c47688eb19321abc4708aa516f115f65c685750d26326429684cd0d8a2a94316839b16f2376c3d585770afa57221b2c00306ca03342b6c5510aea160401386270ada446c4858bc28c4f160401385510aea0eac31346378d52009c2a885752972190c255862b0b261fdc3fd8f8d102e4e0c84886588c4f160401385510aea2d1462d84ab0d5252e42c986430c9a1fdc3fc880116fe3e3480b87b308f64e0ca9c954516da19c45229543166516065c3911b17d10d96066800306c915b63138b8886cb0d942a885750b02009c3138ee321b63c543fa89370b2615b460a46279f622d4a2c0c575170e242c6084551971231ac52683db8ad20eae255919a86cb1c9c35494b906ca0cf429a83db0ada538c32680e10c86239c5c383ab16fd0f6e01394e3170d0d961b28187148a2a6c54e84ab211653421b2c7270d5252e4321818704320f6c2b683651fa615422b6c4ab1f2915461978dd687b71c9c35494b90c86123c1b29556875753341ed43658f5e1ec440b8fe70cbe3e643158c6a830f009c5ac90cb170d0436354887082170e240878c55090d03560af857520d23f742a283aa819b035400180cd021604340c383650aa240940ab86d30ada40940ab90371b1627622a8c187133a009ca7587f51f4e411c6d64365830e0d9481281570da615442b6c37d0ad23b522a8c22313290d960c3899d0ad2009c06894eb0fee3dcc914881f14d9061e0c38679176e30420c3c187206e441c608418786fa061c812858102ae0d920c3cc112a962a6a0b3c52d0d26562a085c0cd01aa000c086816703221b7408581f7204a05b40b980ee8217059c4ce90c10216560407581871232009a0c3c37d0d462fa463194c50c6e1ea20b3c21d06fa0e246dd410da1d60332077c1dd071221ea066c0d5000603bc06681670e4a061c2a890370ad245bc1d3902502ae189c2b6810d1fb61a7c7b98be30fee52f43f68bdc8c4f27c434f89e28aa3059c392818718324f54812815708ef0dd4776941d2989061e0c385690e4a40940ab85510c4e3dcca5e8476830f1c9460c8aa3143607448128157030e549c29487ab18a63dcca5e925518c1059e4ce872512c231b444b8c14819b03bc0b380cd0e4d15b6068904129d50436a4a8bc8819b035408680cc877f261c39b8ff8821b1aa408681910726573c2b48865071e15b4535810d2b9e1aa40c8839310ca0e3c2b68569077e52545e343bf8d5206441c9838f00461c8cae785690a5a537c9178749064e0cb43fb8901177e2e447b98fc71ff20efc433873a8adb1aa4011872310b60dd434f89dd10ae127c2b6485b86da27a44f7885b13b2127c7e3832729a255244008eab0f660cfc4c5410d8ad20434535810d043a0e3c937856910de0db41608ddd1b960c44a6f486f8d520e3c10e852d0d2621bcacd8ff50a961534391820d0ad22332437c15702ee088c43e886a821b1aa4438838f043a21bc1ba8ddd06da1a4caa48de90fba0432437c52d132a27bc42d81890a4e3e64111886b2b5e1fdc0ab89d91ee61f347c688fd0d262ed44f347379fc21206356805a819b) (ReplayFast.packedGroup 6 0x12467bb948c88ef15c49c2443f893e53321d5c513205d02ae35494d6809b02ac0264365a8b634d2191c78906021392124c1df1e7a4a1412482ae863344a407742bb8576444a173c17711f90ad60ea813c833f0cd40cf42458fee5342111c19104263ecc15a411d83121a8c36887990f3e3e9c1918347023a11f20e5d0030e4506b6255950f27dd0476122827f289d03561be8f6c819b025c7e740139b6a371c16a8d9480070334009800301aa04740d682e7039503de07b93c6839719e40e541d3895640220e5c72516960c9c812815707361eac3d88f731fce07944ba80d716e652f45be41ad8e4a40940ab81ad0e4a074c1bd902502ae56920d6cb471b162e3a08ec0d50e4a16042b4802707562e2c1be80270ad22d142558b772989035606a8725023a088c173902502ae40dc0e583190d4606b4a1e4319a06e40940ab837d0395088e11182e7a04a055c50b4223a04a055c81b81cb204a055c369833b22de0e9c0bb90370a5a1a5c2bc84cd0ad21a3464c822310ee28ec18c91a722ca478452094090d8a12ac28c90150b263c7c3fb8f3d087e4dcc38241cb8446292a08ec0d50e4a04742b483ab004d04760138569171612ac1be93e90b25035639280d529c640dc8128157171e13cc52340d58e4a2e1c1bd8c6d208a3f2a054c1cb133901fe3388f808027004c066807f000603542b694e305ce04742b483651daa537c1be832701510d964e789cd295e26f208ec02305ce15a429a811d292a1aa446988d11daa48bca6f84b706e61fec1928723102e190c7e38c50823b008c354858905ce15a429a821b139a26f408e83270d3e27144df847710021ecc1b2839488ef15dc4298855099a164c4ba849f1386271c411928f29b50d964c3885310aa1aa42c484cd0a6a0dcc39186af0c9a3f1caa489c71ff2127c6eb833f0d824ed44dd805d1bdd0b9e29a821b13962d1c4758b8d08ee433c19385750e921aa4011839b16f21ea43d589870fa63dcc173836507ff1a0c39b43658aee272c26684e509fe2dbc82f84b52a921c84a5c42e79ee615d43a48b790aee1aa42c488ed11d60dcc39186430c9a3f1c5c084e509fe128c5b7880f26c1035606a856c82b30dec40e40d5a9c603540ac856905ce525451c42e78ad222520acc99109fa26f206ac0d502b1072e6d68026802743ac066807f0436000c0098535067a0704a7181ca83830cf429a869302ea4becae681c1236a18920e5c99d17162e1c31b81ca8027538c009418785ce1b12009c0cd00fe000c0c3857d0922004c3934187933a154441a818683a7446c5f741ad865e1fa20ccc1570a4a466203fc0cd06ca074c03f819929c606b4393411d8ad204720d6c1ad16921a7c5ab86a90ad252e4313864d166e30a45c143db82e623f20d6c3db0ad206b41b685a3172e55143d88fe70b2625d4255849f07fe52649b58b6887ff2dac1ff88e30e65168e01186a901260cfc7bb85a30ce21a0c347950100b61c8c1b9865902ae41fa32ccd830f5653122d1c52d0ef2168ca4c869f169d168e266852d0d520cfc0498f772a861b14300858901c20bcc16086ad23b6200c1348ed1290e225c27541ad87b61aa42c485690a5a133435794b90c86193431385a3064a1aec360877907fe49d47fc81ad28de19621ffcb7507fe2cba32cc56902ae19641cd87ab0f623dcc7c68fe7210a1bc432b85928b47162429684cd0d5e1aa402e94b90c9a038432183db0b463f1c35b822711d2232a2d1c52d0ef21b142fc86590b46244c46f465998ca1ebc3d888171fce19844ba849f16d61ccc5ba46278d5252e432680e10b1214b4049833f1eee3f1caa192d50c4e521c27584c122f2225c152813c8c4f024c26681730c4e3d4412182748c4f06ac1b88db887b71aa42b483db29722cec38c889287b7234446985690a5a190c3268fc716861de424f8b410b261ccc7fc87f50fee2cfc0ab87d31ee649fa0ccc0cd03a6066423b83db2236436c5f74477968e2e34a578b8e833303341b281d300fe538c0cc43dba2362fb20ccd0cf171a2d1c193857511da23ac354852d297219347e38b8103322cd487c87ab1ee61f347c687c7210a055ca438b79092a20f20ccc6a9297219345c088eb11da3f1c321852d067e550c3628b6f0bf20f4424d862d031b196439c88130a82404203fc07f0e4d056652388f3171d01fe06681d306ca11dc0cc862700fe1e2c0c290932b5e0ddc5e3407f819a0d940e984770332189c0ac8683292615a401185890fba0f6c9b5807f031905661b281d3019a11dc0cc862702b11e2e88d8a608c4f524c31347798ad22242313c6a92972193488d856924ca296a0ccc4770332292427e8b488333189c29685690ef23e640cc87f70ce23e348e2910d16751de651d869f147106662938f990fee3dcc3e68f8d176a0662313c2190a5a1aa42c4878b2972189c35d8fc710ee2344a2490968c4f1aa4a5c864d0d5e14b42c4878b0ad21de443b8a43093e164c3fb8f730f9a3e3427f883d0c4e29023bcc6af071614b435485890f1615a401185271f321fdc3fc8f730f9a3e3480b8bb509fe51f431395391681189e2c4852d0aee511c470447781aa432c3d640d5968e291c0af8b8d11d61aa423b8b5501aa13c6341868f0e6d03565a38a4702be11dc5aa85750d5214b43138b790c56035427894b90c8619345c084952202)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x299444185410d0a1a4439b4541944e159c354833b1ea6286c53a92e90a4a18b43f287f50fee27cc4cb87d31f1a29dc378854129725264321940a946f1aa41b78a370ce21a1434886930e6e25142d488aa946f0dbc354833b1ea652e432694510c86149c2b3858f143b409c3fd485b87161b8c35481dd166251f4285885a94371aa419d8f53096229d250cc52d21723e2217bd00105ee48e250bcc3f1423000c5914a0fa07e3f5c837420d841a083c28584fe9403159c8d2849f196127ce31880d70aea163c3fb87cd1f1a470c92549f19856035c24a916693df05d44f847e58aea27ba2b8c5710fc927b606289ec91ff14ac47f49f18aee4fb24f7d4810fee3dcc7c68c4693db482c0f549e9a99e3e624f3caaf231e2b8a4f1d5b9073527860e7856a8ef3073c3bc49dd86624f124ecc3311755275e1978327144527460ab90250cf9273e0c59386939b1b44a5648e389aa000c0b088e29397075c57049c99632000c61a49c796ca000c55c45e5a71617924e2c5fb1441270e8578c2e809b34f4722804d1c5526fe368834685ff0bfc99b47198a721c624ded0b5256526ee1988ba29353148c0b081a083df033c0f749a396c2000c55a49a180062aaa4cfc9e5000626a24cdc9c10006268a4cacb5b00062aba4c5c9f3000626b24c4c32b179d25ce2c18972930b0754234498386562b424c0d0af14c920562fd881502d120862918161104243724bec1cf16991c860678d4d0e4233da4bccda31ba60b7c6cb45f78bee29fa4bbc38314c925c61c38b6492d70a8493c496794ee0c8c53a4961830a073c7ec495d86f6062c4adc62d072e4f8c29d93ca92b30e9c4a1c7cd1f1a429a49bc38b1c9924ce2519516925f12ac4fa492b83e20862493c1850a4e44ca44bc897124d24a60b78f32875f00ac1d74923924622fa493cec719d20fc4761481d988a2072491c003129524860ca951e92330e8c1d28a88922737fc77280e484a7094c716490d9cea398c1318cd49217381466a82611ce9015602a8cd49203001400780de91eb02d490948958a4a259a02ac8951ce50146028805491e700dc9cf48ef93fa01c4611425384a63812476c04b10f523ae29685311e31239e2a5916c91c719f452c48df83220842469c21d04191d8e10d876291a3174479548778b660e9402d8876919b0b6c76548cb896a312245bcd2d0585225e44b8ec507e6339a44bc3eb07da33aa42bc4cd1391029e053811510ad094e1298cd48d1f1a3c68c4895823234fa0dec1bd035e146a449c58b2b512246894821090fb00f4022846c90f7009403a4877874622da1e4c3e707911cfe1158f0d29ed036601280a729fe1cfc06c486f8376087242ac9a5095a2b0a3a3c4b710a9045e05381170e8d215625588548e8f0fac21b85bf0e8d215e2dd843b27f521562588a0090a70dec1c38c40907b512c57e482390460dd41be8aee90472b841c18afc903b4bc462684a718ad204e2538a0a901f2c4c1d48b088fd33d842af47dd9372034c58947d596ba18ac5b247c98c5a18bc62f47898c5630aa374c59f0b5a18e230ec61d0dd11d266ae8d9b1ad51c867de9406878b42bc1c18be685c30f14393814905c2066c3a4817d0fc213342bc916f0d1614b488180432532501464487211dde1c24a7b91a08ec704cc6f247218dea1754390474985c205240af8d708e433cc43c5446f87a206321e2c00317a505260018bd305c2000c620815f06560f145b1872106e20dac0cd86fd0e0611bc36181491872148c2648003078a2d8c0c486a30b0640fc3b187651f4e1f8c7b983cf210a079441880d718663b7461541498006057c19583c516c6066c0a4446f80060dc438187010dfa0dac0ee858b18821b743a4817d18ee36142af862f1856109c2148c330c8a361c3278b310d56179c237474986e21c0c37e836b03ba162c2968749252e0d2c343474986d60dc436e86fd0e0215e42668d0f1fd206e414447218b160cac0c4800306d60dc436e815f033627ec10e80cf03ca1dc480b9207207e147461c868b1a1e19e43e443c5870e1d22170c003078a2d8c5e987890e420b8461c472180060f145b187270f121c8481246978976109ca06905e878b000c53e878900062f4c3ea800317a61a5c001821313f6560486080eb078a30ca3ead25b1ec62fea3e4c70119e6341465382d5069a33e23e3c14d25691eb686d8bd48f5718b43178c2c8f2b000c06780d713e91e2e78f863a8f13000c620404f809e083a3bccf6722691d260c281cf0b0a3bac29c90b08e7340945e8472182ae073c38c90450eda421238cc387274d0b860e782e08e0b1c144ea807313e51c16037806d17411b96a6a8bf68da7126c3e4469faa024a6234bd25b17f51a567d388308bef18ac53b447788ee17dc9f74687832a07647e442b5884e12ec07e82b48b031a1c357857b1dca469c9e485810d291a3e66a81151a7d1a0e0ee8e468cf303942bb8d808cdf06d4a3b4625800e189232ccff91e350ede32283b68c6f0df492e4627874e136a2b5c1610ad5189621591ac810b0214ad846218426250a2e1c37712b10fd624983f48b471a446fb45818dce18822bec12723950ebe2df83ae8adb0bf44904551853a4932205c6e30815144e372866e89fb1a9c6914125824a248a26dc56f09b50f6e01585c287a714bc1ed439f873e0f4a279d41322b1) (ReplayFast.packedGroup 6 0x257400182eb087e2aca148c0ab052202ac1b7826d0d520bfca5c86430c9a0bb217fc00312ba287a176c52727b61fec40b949305d7000ca458ab284db1aa41758535067a0644136836e85d702ac1b782eb0523000c519852703120cbc1cd90790f62055c7f38edb25520a42175c6a91ffa190c0ee86e3071a51f40018b3105c621c428585a3175e28b4510862d093e0cb44f14291963e566c58840ab815630fc57c857506de02ac148894b05d61aa419e85350d8a1a4417142eb815630fc2fc862d0d52252ca5c82e30c8619343018c3308de3082055c0ab06de2544148833d0a6a1aa4a5c82e30c86193434889c90d8a127ca6691f681570a4419e80ab0ace0bac46c88ab039e216c49e92fb128a0bb476d86710fee0ff43bc42eb85d60dba176c62d10b61bb47c1802685d71aa4148833d0a6a02aca5c82e30c86193434889630d8a31cc30185cf28a2573417582ed143a2bda176c5670b261fdc7b981cf03d607a4062815706160d3414742eb943a2d82174c51f26190b8e35487370d0a1cea055c291032214d419e86a9221602ac5fd826d871a3ff48a780ef8542102c17582ed05d2560c3628125121d02ae1c78291032214d4354833d05c61b1434886852b9e442c17a94e101de02ac39b826c85c70a44ae7910b05ea538407781910d520cf429a80ab05c6071c0b8816b2356077413642e38522442c17a80ab2b9e538407781910d520cf429a826d1ffa453c1508c7305fe0494147426d933e12dc17140efa2160a44ae78535032225bc1368bfb26f21b8c07742f5845a08ac1f2426d852214d40c8896f2216573c354833d071e09b4362830105da46ec88982f52b620f96205891c84db21941c78535032225bc35485a31112573c2c4860728e213141368157060205ac1f288ab0e762b821f2c5690b261fd43fb87d31ee607a40e68543042246ac075885f1272450c4a0426d8c0e180419e95831f6e46ec13683e5037a32cc64783171955100629a86c50ce24e5a17ac22b0c821ffa055cd6510ca0e3cae786a9067a14d40c884c501561b1418082ed2b06444c784808f2b6102ae3548589080202ac30184d100b50b8e7328e7d062e20a2148c541052230fc1718b6314fa2ea41988af912c2073c61c82f517f618b4349894b0d5252e4326873b1866261c4f842f58aea2d8c1c0918f0b0a1dec0ab8f8d2b36494c61542e38a820a445d48a7d129e252c61f86a922162fec1c68ffd15f2190c316857508ee3084438805d186627ec42484a301d640b202ec5310d523ff40ee838d0dc6162459886af01fe191c288805d1f861cec30186c505ea0b8c1b382831122022c6654477975214a403985fb0f8621c461942918a820a4423b8a7f144e28f452781cf0316159c354856d14ca18b4a558a7510b629dc4b380270a3e3b6c7dc91330ff60dcc075881723923bcc321948b14f1216e31680d70956459a2b6c1cf0316463c1c0877b1dbe3ee47c6815714f6494cacd8a7688ef0a4423b8afb138e3e643fb8f73143511de148852727b61fec40b87f9202e1fdc7c685670d52150423b8aad157e0624198874d02aa069c4d58a4100e61b8c578862d0de24cc41b9872326d6190ca458af488ef0a4429393db0fee3e347b9856704321504478852d0ada280c2a2908503d6055c062959b0c7a3832148c6a90a82216c885829114ca29fc5138ffd0c861f944cb847714f6287425589e114ed287650e91fe93c312c424f8a3b14e911de31685670d521a4c29686c521a6566c53b80d7095611da148d10b0d5215041488bab17fa2bec83d8ffd1f32055c0b086430ff630ec40b959b167230b2148c5272216216c354854114823ff43218291157e4f6c3fc87fb202e205c3a69339135612c4255849f15e2278457942918d523ff432185270a823e6447887f70ff21fec349852d0f223c4480b88170d8a0c9486982e32b36102c3d58ba304fe0624148865b04c2069a520c56715c22e647cc88e10662486446b87f70d2614b40ab832309d62fd41d384ab0c56250a51fd4810b1e265c24f8a3ba06a29e24f0d03515e9216e35485f92216216c5328a7f11063ff42b386b70c5a4d9c9b289e114e9216e88585f90d52150442d89d917fa2bec90c8ffd1f32055c0b086430ff630ec40b959b0f56196a42dd10b0bf21aa42b3885b11e222ac5708ffd0d6e18b49b3936515e22786301805a91e33e643fb8f731f1a3c44013816111e123865cc90df17f1235e5cc88d717e5216e349910b0d5221c442d88ab15c22bd439d8ffd0c06261c3218af108f62bca42dc6a910e203841c7852d0d26159c36085410b123e643fb8f7309fe0dbc78886e31ffa4d9c357947d18e6016c47086030f5626ec260943f1d711bce2938f990fee3dcc3794779845a089c18546f3818e199651b80268a83150453e8c3f15f2216c5b1836f0cca19c434986f3187119960e7857503121aa419d8f53184214a451d8c39099205844f089610cca427c3bc8c2b06361db4075904b105630ca51dd3670d52252c2968a398b461cda42dc541187e2be42ba86a914fa252c42d86710d0a1a443498c3909ba1f7c4198fbf0e6e2fea42dc85b06dd11be24d846e946f07448374541a216150453f8bfd15f63e643fb8f731e06286c5b2885b0ce21a4c26e8c3a9437073c86c906f27de055c61d959b1859150688586a9146e)) (q (ReplayFast.packedGroup 6 0x2943b68fa70da2487461986451ab101ae0348065035a01741b4800317f6310436882f720462d8c619864506bd019621981ad00ba0da40018bfb18821b442c18069206e30e42b784c903a225244a68c2100da27eca7280a503de1db43b9806b00ca1e7c7d387a70ea61eec05686d107061a8c1a289bf08fa0adc14086450ead01b6001805d035a30841b48bfb18821b440349037187215bc0368b63070a0d7c0eb830080db06b4034892308e25382034c05d0e4a01740d6800314fa0da45fd82cb18821b440578c2b1db21db43b98f151f4e1d4c3c987cf22f62d8c08e8c2100d227ec07f944d1ab101a631780d70ae612bc9e7811f25820a54220841d083e0124078806900da17243c2821e823b01740018369035a2fec76c87730f9e18bc06b8a7d03a215ac2538c3908820e9c8b740af80ba0da40d6800317f6310453e81d103da086410e80ff015e0c8c61c909f26821db43b886710fbe136c1d38eb317520cc41c1811c815f07b410e8003035a3104610805d0af60da40d6800317f61b4453e892308e21c040578c39204a05bc2a082b883db000c0d68c4114fa0a441918c3902c207b439089fa83db06b400181ed14f90a4602e8003035a310453e836917f60c2c4fd829116c60e148bd8783108e1b44389896d0603190c180430b800601740d68c2106d22fec067806f061653942b78911213230e2148c1ad000631040d6805d06d2000c5fd80ff14fa07440f68c39204a055c14889bd18550a4602e902502de0da42bc81ad14fa2fec368892308e20c8c610829105731b4c619429189761504993813e83db01740018369035a2fec057c1610a4615bc26483830da2160c0e88003129242bc4b9883f1ee61e8478187cb256607b41a3834509ba136c20d860d015e30ac06282b9074e171c2bd8467073e17120f2c51f0a4e28ba0d6c05d03ca40dc0d6800306d21c941488ae90a3e158c41192928523079402e872506d206b40018823206e0a441cb41e58c3a06b4001805d06d20794512881f15dd0bfe1bf82fe83cb06b4001805d06d2208c1cb87a905223e9c8128157215e0792148c7a90f623e9c7f38edb1ded07960018a350a4e1d9a0d6c05d0e4a06b2042c19128ba05ac0b891a9010906b602e81ad03ca40dc57b85630a3e0da4570850115f907960d6805d03ca2bcc1b482910e4a2bf2148c565095647e457041e58c3a06b457e805d06d206b457081e515ee0c8c57890b712e9079602e81ad144e149c1b48ae10ac614020d6c1e50ad201741b483b5169a073c14881ad17e90a460f2805d06d22d34148903717f23b6c3fa8f150e4a42f45ff42918866079402e8369169a15a41488a64876b01740f281d1076a40dc2c286651ef61c946178641187919965ae89a30c8312ac3b74585876a017439290370866009c0f28edb0b0a1fd48fa8b668b0b017481b8433004e147c2b48500876b01740f2820d147a0dbe7bd8725150108367cc8eff0ad9079602e820d206e0da41da8bf90a3e06442b4836f133e033c25b858f0fee20047b9875503ca048c0ab87ea86df01741b4836e876b0ed40e8820d00ba40dc2b480a91db61fdc7b980a50b0a1876392805c8b0b147c28089fe876b0174106903705ee0ba410981d1032215a42c887f71ee60ed40f4456d83a215a476c81e9213219922a3c425132d14e62928500841b01741b4820d0e4a15b2106c05d0b0a0874346856906d2151c532899f096e149c7cc80cf0d4645ac3fb87a30a7203ac7b9816106e608345fc458580ba0da4392856d01fe15a42c285250b221fe480b90c30fee3c0c7b987f51f4e1f4c02e857f06d2151c48e891f14ca12c447b86a303122fdc1f48bf9204a25fc0ab816f00c6079415a944287d313240b084db0fc60fa40d0458580ba0da439285850adb15b45ff458580ba0da42c2854714ca3e643fb8f730c3a189e81294bd02ae4cf45fa461d9f321fdc781805d0d1a0da44708bf90c4e3aca2a3d0bb0a8d161602e856906d229d45f985270a0115b60e8856915023e643fb8f73146e07a484c8c3c89f71b44258858d25b21fe434e84fb2186458a2a3c05d0d460da453286d112ee07442b492d9130220fc4228f731fce03bc28f8a7b204a20ec4b340efa55203ba2a0c42709764fac07e81d485db0dfc17645398fea1fdc7d38f732b3a1c42280d12f215d11de30e855e83af14840eb404f8322013c85f44719182000c4a74385870a0de45b141d783161a8c264858303ae447a237c45f037110fe0018aee87fb0f4450c43e5a54e0dbe48e891f29c10c2e03784b503dd0c06a358c3283f72d8c0018ab683af062c26481d70a420f4428085470efa11c40fd42ff872e0bb63d48d311e2a3e9c29d853926950bae6218003164d0a460e792810fee3dcc84f90d902ae566c013426daa124f6a02ec05d0e4d03be53b8a3f14e902ae95389fe80bb09b402e8a110155017602e80ab000609b44ae8ab680bb442c02e80ab000609b43548aeb14623bf41c68ffd0a6a0cf40c880ef109101760cd80ab000609b48858aeb0c5a0cbc3548ffd0c86000c4388b1700ba26d425189e280bb000c35488bf05c62cc428585a3159221c458b8ffd0c86230402e8b050936278a136c29104da02ac001836f05d62ae41bd818b0eea0e5c29d87b1100e3f9c28f8593163e12ac97d8b1085d71aa4a5c86430c9a) (ReplayFast.packedGroup 6 0x277c5e74147800629647cc87f50fa6127c0338bd1099a14b42bb855f08364d8c23a8bcb079e12fc27283b31f09019e0018a5903123e643fc90170fee3c0c3fa87d31002149c48189070afe238c2d4922109b619d4339907b034219c4192802b17263d4c5e583e926c6019c35283150a86108421181470e610326001806d14b2069c0018bbd03a23e643fb8f730191069e0018bbd1f321fdc7c68f7317aa443486e92530de619c40ab94871799031e2b884ef018d05be0018a5917ae42ec5de40c98ad2074c0f4402582de149c0368f990ff2405c0d3920701fe3e643fb8f8d00da000c85d8bbd1662142c0ca8b0d17aa000c0c48903120a24244838f990ff2405c29381d320f648640d08b9300c600944c482b521e60ef43f840258a4e3e643fc90170312068490c907b0d461fdc7b987f51f4e1f4c2b4857f093e19141db88f7106210342a2853f0fc60f5c0f394ff0622009406487290e79074e001815702c21ce20d3c003240e2f5a0b7c06d00062964540925b14ca2cc428b816f13a2000c0bb8a791dba074c53b41778ad2127c2c987f50fee3e9c7b99085106105be001856914fe1b2407789e11dba534453c86950fe9042e8d88bf481df29fc2fb8a770de212ac35040af8b1a03ba036c05d00da05bc1c48b312826142c28c80af1a6e0af451c40af82de01b459885190a2e142c02e838928261a1c0ee80af000605dc1d2800d01c2221c4ab80f1021612343518f991092123c25d86430fea1fdc49f8fa70f9a1c3a0bbc33b02221a34393416f80da05bc39286a910e205dc7cc87f921861fdc7b985270d520cec00181a70d265644a28820d17fa2fdc5f98f1107a228645fa420d8a4e000c4f48ed9186a308c1fe8c2c82ef1aa443880e10e4a0cec1c7800314ca29fc53c8547140203fc29282412b2229d20b7c06d0e4e0e147cc85270d1a0cec001858b0afe1fd43fb87f91ee61f3478190c3202e15b448f891d17fe0624351820d17f213342bc90250a5a05dc0b780f104be0c2c05f825484bf1a3419d86d90db60da44018237223909568b783a70006188c12a8bf50956035c22042558a5a15e4a04916f099a247448f94bd089a18cc2308bf31e0240542588a19079e224a106c00302c2136c1f481a1074e523c5f941a7834e000c61d89e917f1069e7cc87f71f1a3dcc0018161146e42145018bfc80db0b9c10686dd03ba01741c4836304fe0d841588b310a3214440c1850b0f6a1c94060868d04aa01740ee8389015e069c7cc87f9202e1fdc78187f50a4e15fc00188fb175a2e9c351922107d20c940368ba0834f3e643fd88170ff2405c3fb87cd0a4e15a4001907b0e9a0cc40b081a7004e267461e8073095618bc06b8443246a03fc60f841b228e30c2036c06d0d8909560018a4f150229ec3518edb0fea1fdc3fd87990f22205c1cf8a77095618bc06b93b10526097c12a8320873f1b742bd91a720be188ca3c8a78841b0b9c1068385800629940e885690e4a1a3454089770da22604351883f108a4b647b98fe701de147c53d902510764b92106cf990fee3dcc2b48003041a238431388d685cf0b9c1b8c38f0e4d0b9e00182e7175629fc3438371064a0e145fe8b310a16065c0c483250006254c4a8805d20f6488439386bb02ae30ec37182e309d60f0c27943858312000c0e88a0f20f63e6461d81570fee566c7b98ed918590dc600182e714fe01744ec8e6285cf000c02e83711f321fdc78882e7064a0e145988183101a48840ab80272b361eac31e8e76870b0c9402e8f990ff2405c00187f71e22149c1c2818924321a4c29681a702ae018c7fc84eb17462014360890a85cf0dc402e80031f321fdc7888687076a0b9c59894130a1614640cb8727297221c41b582e301c20874348896303aa1b1463992d685cf017429393db0fee3e349f28671070a14b44c382e7073e08fc1af86c50cd622da1dac7ab13763ab21cfc52d00ba261c27282e70c1208fc1af85a7116d0e1600186f311c10dc6001805d0ad229fc52787e50c5a265ca558e7714ea18f425f89e11ce50db625692c08397092c14d81ca86d721e44b5956e822b1eec32f80eb0c46431410840d9822a03620d6c55303590da602e8d2c86bf017484443478006275a1a2c1131195052602e8148864735bc480430f80ba3a6a186d03720390c2e02e906286130174186430780ba0c22182c05d061d0c0602e830685ef01741b842f380ba0daa15cc05d06d90ade36c84fc852b01746a2429180ba0c12124c47f04910a062878750848322642f8421f8a521daa101c07d221107be00b8f4e83db0b2c10141d789a60bca0d6c4d31afd047e2b284f6823b0b2c12041118a26200c36240f1821e03848d440af8dce479a056d249088a4b5a036c5ff18b901ae07587ba80cb03ac2b480cf096e45aa02ec05d0e4a01740d6806515f20da45759107164901a621384bb01fa417c0ed81d902760082032c05d0e4a01740d6800300d240dc61c856f09920da45fd81d11882160c36880651856035c76c862f0eda1dcc4c987a70ea61f3c40b8c3308363c94610853307b24db44fd84af25821eec220806301d60e9c20a848d0bf21972032c1ad00ba000c6208069206e30e42b7836917f6019403589fb014a1db478a87d300da2d8c1c2897b02225054619406d80ba000c0d68069206e30e42b7836917f6))) (q (q (ReplayFast.packedGroup 6 0x198a04fc57b0d1a017429a809f061e03bc12f866b0d56508a085c09100be000c38587270ad22fdc25085930fea1fdc3e98fa70f9a042c5fc916f074e3bec5fa94bd0229042e02f800317ee042c5de816502ed045647b8bf2821715a404884a10b261fec40b88010eaa1fd402f80030e161c9c036819100ba1a34a6a90ad06e60452048c05f000624743858727123e01b40c8856913ca02941098fb3204a05b40b98621089e219c010904f0ab6042c5fb83e1277e0242085c21303223ecc351891d123e18841b9902502da05cc0108825099a14d408586b50fcd042e3858bf30a4a1264a6a840c814b01b405290c1014a01b4001810b133a27dcac080eb2965042e05292a700d902960368535014a017c0c885690006247c4cf8bf9177a084c0b2844f0a9a155c2ae81d9044605fc08f81a700d2042c5f9411f8d46147c5fb811f17e655d45fa91af0fea133c7d383730dca1c5208fd2ed018f1fd43e98fa711ed02a60c882130fb1029639386eb00be01b42b4800307ca2794a3686a3014a147ca598645093e03ac20683731091029686089f680e305d419e86932b9a4bec78d830480cf12dc497405f80be02943928071023e1aa421281d100da064400189db13fa019c0548a63273627d406389f680e3047c35481d10ad2000ca3885930fee3dcc39290570ad2000ca3885930fee3e34036853503a204846d68181067e07446d68569000651c42c987f71ee607a41a182b90ff2430c7c6807103ce44346118c2d175614949e985fb11de4a6a0f3c671290e13ac5e684c71e360b7c70f40718ad2164c3fb8f7303a207a43fc90c31f1a000c17480a902ca2f545e58b931f7e17ec03891d883030d0c15c85690b261fe486187f71f1a01b429a81910b16000c0e380630302215c1e781e70ce244346118c2d0a4a0fdc1d393d283cf521c0f68bcc830315a42c987f71ee607440f487f9218601b400182e9015205945ea8bcb272e100426b90e88243000c8d289fc823f01b40c886a903a20e4c0c0811f00da0644ac1808f00c60cf4784829126ae1c9435483930a6a074400180a90a3e3b6c4008755071e1ffc0b780eb020a134c4498403080227f425b8120823f01b40c886a9072607440c0806d03221aa41c98725067a14d41a1858b2b060a44a6180ef0ce21a4434280030ad251c4174858f0fee3e348868f031ee6074405481eb018a13646928c2d071e21c402d8723098a2f82077d583067a14d418286c504e6027a052c05f03a215a400180a50e4e083408f9025297a055c07781e8823f07442b48003023e02a428f816503cd08362b4800328e2164c3fb8f73041a50ac812420d83a215a400182e903ce019c05441e78a022f5a0e9d25b13fd029602f80a50e4d06060ab811e81df1db47b98fa70fee03bca7589c282df162c9bf80f12b6208442ab87e6814b01b481b81d10ad2000c0548edb0fea1fdc7d38f73014a03ba0adc22d044e0c020a3c6b321c1047e2b481e9030202a2077d0af13fd027e19e85352b060c141838037013e004416484d10d4e4aaa02fc06d1aca017a064c58d096217eca0d405f81de0d0c036800300be089c2da895524b6241419e868d06d1017e077806d0322084c7d9858b0ad2000c29a95b7023e051c0ad816f089e15342ab855b03b2429482782230192496c1598bad0d6a1b0428d805f199a38546fc825b198d05be5eb90af0d460e0c368884525b23f9c5e5816f179e069e0808ffa82df4b8c24f841d23fe2f34a5e8bd082b7000c7c741478a6a084c0c89195038a021c0a3935903b2113a0a3c01f074245bc0bf411f8a6a084c0e0833d0d1a53844a39239232a255c49d851f00c60e0c27d40ef8e3601b2048c1910121032e3288e8681934ecc79180411af902461049375083101b603685272ac20242036c0250006265c03680c90046024410e858b0196077443c903921a21c94321851101d629fca4084b714ae20d43fa8a7b14ee1f4c2bb80af0abe29e420d82328197000c53281d100ce0acc6d68a7b14ee14b4392857705721a7c6e540c98122558c0128003043a265c54094810fea3e9c4c0936f01d6043c4998a78812301b4012821d0006032c064838d21a221e415280ef01d640e428b864313b629647cc87f9202e1d345c987f50fa62414484875910d63f1c5e795490e6a02445e540ef800629640c4817d17a2238c91082171aa9032e0368003004a08744ed8a591f321fd45eb816f26de03ac0878933179d02be26689ea80cf059474a402580ce558c01286a910e2000c4428881004a1aa4033806d004615a453c80af0e4a29fc24f811f03ba0e347fe8643299a53443fa87f70fa63dcc7c6814714ee17dc077950d1d8244044a186ed0d9a1b2c842802d019616f41eb83d502b5051e29684cd110e220c2c584330aee157c20d842b04664d8c0758a7525ca3b9c44884bf01161adc20b411f800600943928a7f14ca29e424f94cf29a102be03380250ad2000c33e8a7b0a3e1c9453f86771e0a02ba033c025000601b406481dd00ce21a45e7406780da000c01280c90d523ff4321872517aa29647cc87fb102e051c5e68ec10bf218ac255838d0fee1f343fa87d30ad2047c033847b083a44040758bd1179610f41e79279229e14b41d39277026e103a0a3c06d0006009435480c91ffa190c3928bd5071a0774011858b028e) (ReplayFast.packedGroup 6 0x740058179110626cc6978951204a2512153c003118d067e11582272491048e115822926d2040c15340e18a9649ea04ed2b7047600f4693407797a601ae0018ada803f2b3c29c8ad2802b1d2474c82d726ed003600a80e100d612ec2db800d003e01da035c47100d6027400188b1000612ac375891723fe1fec40b80150956038400683a5003e16dc1d182bd091a190c9be409d80d611c47be893f115a12ac02f88db0e4a19ea03bc2bd123101ae393806b0029006e0b1819e802b105c006801f0036005420e841f0006214443a80770a4611c47be821d245e1fe480b8123013a3f72091c87510a2003400a809b2772228204ec41f0006105c43a801f002a003400d841d00ee058c452805d10a23df4238922f10021d5425b821d0742048c06988b11a66027466043a1883e000c20b8875003e0054006801b083a01dc0b188a50676214423884b7043a03841d08063033a01bc6eb88af0a6212e41fb441f883a105c006801f02f6006c06f8863110e22b44a380cf02c233ba20ec5af0b420e848b78639082e239410e93551b85105e20e8417000621441938f7d29be11c220bc41d0846254c45685b30b6e1684238805f11b63e440e7891f2026105c4ab441d88460e842db85a1083a218c456890912a657344a384710a3e017c46d8fa512ae1b5420f441d8846000c46288a5003e000c00a800d00360e84ae680770b6e16842388edb083a1fd444e90451072232417188a888470e848b78471084a10e400188db128e1c942114439884a11c437588ad113a245c1bd94d8884b11c47be86eb01c2573c02f88c9122e147c28090c111511076006801b002a007c02f95cf11920df41d09271295e147c20e95cd00ed108e90289568843380470782d71ab9107e171891e883b245402f88a4883310a478f8464882f1aa439b440d85c61006348896306090ff6176908e866f0cdc28f85630b2220043d98a8c87ef181c8c443e9865649aa088c33b02210f9640087b329890f868b0841687af0874107431985060c621b5c38d06d50f563d487b10fa63f9c98043c38c5e0ef66158003161d0ede0018b0a876b017c455439f920a000c451438591f2000c44f438381b610ac67f436d965a000c55340cb81963a0c74486531d15032e06586570caa3a3a065c0cb1d090d866858e210872387a0c0c06303010d1615e82ac85e34b5c7ae91a082ef0bc40bb43318a4e149451443218a52277218ac5770cfd0c3e0e7918124ad0bd6321847285d30ecc25f80cc85cf1a4c7c442bd8206274a07bc0f701c212f4242420b884e082a035c5b700d50ad61a2874710262812149c601294909fe56f805f17dd09ce2978f23254a4e7c33f426d8cae39d212ac08120b9051e0a3957a8467017c170421789562c4a0fbc1f7159108362cf82c483ef2b345108ee9154d07b624f84b7136107ae94c8f3b252d079e0ba852f0d2601c408f945d0a32550a08fc305023e0c1a0c0c527030a528c940417785de196427541218d124d9a035c0e1020601aa08fc2ef25fd045630791a081df19c48aa40d1895618aca6887f71ee63e3486c80ab8dda19c40ab895909d502a66cb82cf1b3101fe9cb807f04d9027e0ab900c8123506c2c8406d8ff2405c3fb8f730fea3c540e78161030a44d4aaf959480d7168443b406580ba426a02fc09f03ba0244089806d0322017c2c5800300ca01ac9ab87250d52434417a8ffd10ae03ac32183cf1e42120c2f78619000612dca4087f50fa611e461a8835184d01ae03280910e4e40940ab80d1290101960358064814b009c41a8c3a80d7027c04881131ed64342032c06b000630f428f809f012201b40329580813f017c035800317fe1c94048800300be1f945fe409180d6017c0368003013e02440ee80a522de40940fb8725008605b44aa80a913fd0296036805f00d6027c04881910b1615a400187270d523bf48688ffd10ae03ac3218483079e20644fb409f80da01ac001809f014a1c9405540a5813e01ac02f80030e4a2ffa04fc06d00d6017c00180910e4e1aa477e90d1133a27f452b89db00ba33b2048c00313ca35945ff406b80da01ac87580910dba07741c490c128fa027a035c06d012243040528569000601ac6188027083a53ac3fb87cd279d01ae0528edb10021d543fa806b00da0244001958101d603bc25687ba81df24cc613406b8866009c0528edb012220043aa806d096e01aa052c0910e1601b400180ef0149042e0b291b080d701acac040efa54e217a04fd0eb012201b4070819122de4094021816d0d05024602f80030e161c9c048809f17f245bc3459025074e055c0778bf309ca45f45fa40ef80be000c3858727013e2fe48128157012215a43f680d18fee3dcc4b2409f82160244036819100be000c76d87f50fee3e9c7b9809f01de2ef40b2810f243a2fd4068906081df027c0488edb10021d543fb8f730fea3e9c085806d0a6a017c0018191067a043c90e8bf50d4603bc0ab9061039a15148ba821081df01b40c881c700c60db204fc0911db61fdc7b9805f00061c2c393809f177a05944b240d1839a1514108837326b5027e02f800317e612cc76d87f70f9a027c5fa80d1075218bc220409f80be000c48f806d123a1a3402e8bf309663b6c3fd881710021d5408985350322162c2bd809f02ae44ac7858b9904be1c2431180cf2726)) (q (ReplayFast.packedGroup 6 0x1c2419a8d4284bf1c9c0128045007a1ef48b780c10082068c0948009044e1c9c2bd916f0f7a198c330862300a6239c38486710d1a1ae4111825f0c8a2b5c5168f9f1629097e13f8a351f3e2c820d1c12910221f4c7d3825f15f22c9458b81a31609097e40d8fe710221f4c8ff8b21162a2c0c322858d0a6e4d8a101c129044e08d42a08177145e47fc5184177825201a40948b17160a2b2402988148253044458b849b16090446258849f160103363318e530b2903063938025008a45bc01e87bd006e01040048007000a15ec11384bf200217c422085f70826188c2eb841b0bf217fc30388b508e208f41e78a55019a208c06040cd8006017c1858bfb14fa3104264852312e5030606083970f5e1ec440b8fe70cb6198c0298edb093e2c52029cb250c8a2c5a012c727004a12fc29880cd0d1a014c4028097067643d2029c4bf019a1a3411380531d664b12066d103019a08ea060c30b15c22be457e8af50ac64b8a034c3310b2901361988faa804b03042bd8227004a014c11d9243009a10ac06d846c809b0134444806881f3393c748828d1a4103867218e5d051a3452034c5430c4d01362bd804c80a715ec02e868d009b1c2486280e111ce04a409a80db0a860822012c0c122de089c2eb93150c661be437a9237047e15c419d811100d211442158449004a00842a380f90279009611392370bae08fc319857106760444034842b0a86109c22484510a821bac21982bf08e213dc2d98177166214742ef92370e5a097c0ab8fd5044e150c2eb823f049e044c0f8806300a604ac101861d06e6190c0128003009a0e0c9498563065e28ba1c1c003065e28c2012c4170616009457c8bfb14fa06242b781d12449009601285631f522bf212fc2cb1cf622e412f430b95ee017c61c425f9ce2171c79483b11e6e00b467740698af6162c034855f03b6076401041118a0613442db406986761504319857b0b164b2c18380690abe1414088946280d303e4008800f0aae077414382c90b4e01a4100928880d301a4327928c82ef142c2ad877e8183162c78c84cd0aee1c9c060842b03b6157c37a84470705030678c88eb0e4e1774113858b0a8619048818805018205dc12f82b7061611c431983e30c7d111e266844726ba114c47582272206201412f830a8c83089c78c857702ce440a31fc57110ad189e59882f28c43036c0ed947a8c3b099c22282aa8c3300f401b813c8c2f000c02f8c3e8c1b440c23243038606522488945f78b1636c4233c2270042075423345f18ab2152c01e8467808a119a2f7d4090c7d17267bf84d88b8b30e40018b1c84ab095c71641c592c61a44180411f8a5a1a4c08f8307060a181c0bb40f183220ce44b781c504aa05ac07885b99d5e00822dbc4f70b6715c436243af9d3a337c71b8ea1075e1c1c3db4225844a2b6a18cc6dd0af61c242368f1d1f9900360068318821300340844085801a0212034c00d00d1072e00681ca84bf003412f4111801a0442027c00d009d16be00689128b53003439f45a1801a1a5a2c2c00d1125160e00688908b0300342c04249801a0922111c00d044515ce00695b082cf00340b34281801a0a02120c00d0481075600681d4840700341014571801a40522b6c00d235515ae00686828a8f00349414545801a3f1a2a1c00d2251150600694e0875700341d544f3801a13ca29fc00d142914e6006952289fb00349e444fb801a185a27bc00d100513d600692ea89df003497944dd801a3cf226dc00d250d133e00690c8892300347e1448d801a413a242c00d20cd120e006904888ff0034801447d801a41c223cc00d0ffd11c60068ee4889f00342dc4021801a0082226cad500be2d02221d3771b260b4474c4441801a261221ec8bd013910e60bc817d0086572a212c5170a1643ba211c2cb05c1107e4668e1e86530ca4728441d96ba000c5584417a8a2308424d8c3288171aa48e440a98816222c054440b9a9e35441668d4887ef0c9c1948abe876b51c4a7289fa874714d436242c7858e1fa21d0cd171c860a346d4439f9c2e0c343f0431d863a345a1aec05d14190c7672e82d11d210bb616e9376854f0b6c16f8d8480f301e4153849f0946282a153c079140e12dc62b42299c6639fc66b8e888247048c491822912a22414115822d076a23641538f91123a0e2c17b835c854f048c491822912a20ed446c895521b622aa114c123124608a44a282a70e4a2552153c8ab0a3e017c97e88d8845308a409188ab1246017c46c868b0e4a0a9c7e089548453048c455892300be2364482801d001608a4116817913a208641d08d4f063a352a153c76909d1073600188a68247048c1cf41598ace256c27a929282470bb44918567054e000c453815910e6149c19a859129be1fd4400884d1e2a1ecc1ca83731132048c07580ff0746226c0e693d682b3000c115822d02b2226c20592a72b02430446380eb116607b46af415980060c9c0ac837b0316231c80581cd074708ac1168936854f0e8c1a182a7045a0e7c1fb82b9071e165a1fbc2a70e4d0e8e49183a30b860bb6153800311850a9e1538725073e000c49188c711360566006837f05da000c2da85b1044e0c9c0ac8ee920ea2134439838501260cfc24842a7800608ac11682a7114e077468442a7873e1c944e682a6874b1ff4a3943a38006226a1d0c8ab120a) (q (ReplayFast.packedGroup 6 0x467c6ad42619c16098470143198006009c61c430b88ae406a033c2f900ce0ed217cc4ab095e27ea033c2f9048a4ab403342f998564ab41224281890652e213fc00300be2fd46178f7b0839085e255849f076e085a122c2451866128c4fd4245896e127c4fb4225808648240134129882e000c09442178956127c61341e596c6127c5af41a38006263a0bbc03712c6090a06ac16d004101de0608043064e01dc1fe818b06f6000c17b922d20160e547d785250a761ec45908b091fce52f410b8592813f000c51a407785ee01dc0018725164901de35189cf0087010c02e80768087017402180c117ae068c02f8177013e49f45e8409f813e1aa40d1805f02ee073c2b480d5008601743928bd503ca07a47b987f729a2531c24f8bce83cb055c02e872500862f5429680d503ca2f342558203815609120f2c6a90246261c1ff948681573e34255862b0155027e0d1805f02ee010c02e8bd703ca080c04f90248407010c02e8bd117ae068c28f805f25fa05da0f2c05d00862f5c0d1805f0f5a05da0d1c05d00862b4206ac04300ba068c06a81e517ae3dec56841a382ee010c02e805f15a1035602e8bbd00870bdc112805d000603542b18ad90e4a09fc2b0853703e21594226804305e504469f494be815f263432288430fae4d8a021d4bd15a614948b790250086261c29684cd0b16048c0ee86dd26ba0a04057842b0b0a2b5c08883cf0c8a516423a40d5844a07c402e812301aa068c2bc90250d1645bc0218203032205b42b5420380ba08940f881a30a5a138c0ca8b3081ab089402e8003159e1c9413f83791daa269c101800300ba222406a8aba85732b5456994bd15b1089602e800301822b7c17f817684471c9456e4203903e288a0f2c7250571068e0bb805f03ca068c2b1851f00ba0bdc392912504fd079602f805d15b1068e02e8ad082ef017459e80031551031e5678003177902465fd800315d501862a18061004101a61a38983144d014e029801b0c920e3c07f82270b1601a42eb804d256e016c23f823f0af616042688005017e3432034c0c700a6201400d8647071e03fc0d1822700d2024406d80dd0b0615342ad81768123201400d838f01fe3b9c6b2805f1a4e11a43968287091e12fc0bb80071e820cc42b0857b047e05ec2c785db0fee22e47c68b1f234a2ba2034c0c700a6201400d838f01fe3b9c32394991aca068c02f8643044e1b8cab78d3716620afc0068f1d0a160c642348041117223f42478b15255e2c7a029c01b0182089c07f801b071e191c7738223009a0894a4c829b0c9235940d1805f0c86014c02080450c324f4c24784bf00d2097c3fd88b9102e2c54a458b1e80a7006c354822701fe0e3c3238ee7044601341129499053619246b281a300be190c2c582030856076c06180530a16144417c896300b611fc121825f0d5a157c177959b2b221b142b081e5025217e404842f984e209bc19d9243220605e46d38f8911720ebc57482b315b1080e1018286857f036c06e80e9040707742c141a38036089c07f838f1aca19243238ee7018e068c111804d044a0a6c12f82bf1cc60cec8818f8902fa080a15fc383187e18b475f83171c7d097e11385db0d761adc248827b006e090a112cd2725120752111c01b0dae15ec324822704461c242ed84fd00b6090c78b866910fa349c69b872c8447006c2bd838f01fe3b9c113847109a21be43568223246e186422490a48447006c36b857b071e03fc77382270b1608d42c080bf0c424a2401041a380361c94063801b071e03fc77381a3087a08f41068d368347013440280c700360e3c07f8ee70c8e19246b282270e3e12447c481a302ee15347e4850b032e110425f88d10d8a0be4101c8b90b89068e1c782270ab610ac2c1803d0472349c39d828682ef006c1c780ff044e21f4232846d026a136a063c01b01831c9417b405381fe003c06d81db28f60a7c23c404d8bae3cfa012c1dd0712497a00dc0c10e4e0094022916f007a1ef402080090af6089c0bb801b00ba1c04119846908da123c20d804d018e2c5c582805314622b6c1e8833508ea50d43ed40c7846601a440087b30762031c514825115a5031e11987f510021f4c3d993630c8a0afa026c30b15f22bd4578883d25c247fa00dc227004a0024020817701821c9c022803d0f7a006c001805f082e29f46208c2118661914026881517510136001823508462f4a00dc727004a0304022916f007a1ef4094801b06162be457e8af515e2031c8ff401b84be17e43938025008a00f43de916f018201040d18129044e00240bb8225009a006c34682030fea20043e98fa70f66088c19b850b0a321b1419282e507320dcc41181dd24bd0cde1f18ac116120cdc58143e38bf62b1456683d10c8a44644c6929d01d6454455e4223938a28a20bbc5350445006e1f187bd025205dc51a8a2d145e191400d43e395a617ec55d417782ee20043d98250809b011401e87bd0252222411a83e315b228bc026825087c704a48ff88010f66006c15f8645076328b41288ad6857f09fc1288a34803747fc3fc90170fee3c0c3fa87d30af6197c311846d11ce106c3848671247e136400d94111451006e9b183f1145a006c56b42258e4e0094022916f0af6010412f803d0f7a03040d18129163a2c1402985fb0cbe2b243118889046a239c518822515b6) (ReplayFast.packedGroup 6 0x4cd21dbcc3f15f615a43138c230fda1fd478a805f138e073c85e90fd231e0bac1b983b717f9189e61f84b715f6017c4e385690c4e4ccc1754627a8a630b461f8ea528a630b457d8c3f00be56644e3462180ba07741c48065001a0d8a122c1ed000609122a3c2db05a2151a167c62105ba0b3c73046219af60b446b6461f81f20b7430ecd071ad5029e8818e811bce0a6474680a71a81113630e82d7089a32f230ece591c523344ae18e5a8b7f3a446bb82d71cb90ffe132820c854f0fc42df42898d0e05e2116cba900062b220bdc6dd008601746578cad1c361bf43818ebb054e0b5474b834d029a0d3c14481b907fe4ad418a8f46803b0cf4ac193070609002e19e822d001600740bd461b9cc60b4472b4619844e08ac8d0449d8d6a142215fc267262508e64e4849b0939080e10186a9298e0e2c02e941305c61a4439286e300ca162430c956f19da0034868914f000a08e42888517057e186c96b81d5007e00ec446461b83ba186c31e42bf80ba1aa4676914f0a2e1444868956f03ba1674a0986e30b12187c15f92d70c370c2c3a2860c8c33080c35494c707160174a0982e30d22086c10c833d1eae258c30185cb25ae04d4306c1291ce5080e2858535166208620e9c63d1d9105564d5841b1382073c10d860d13f6276c10189e502aa0e040d18fb903a5080e2fe841b138226ac37589fb0c3217f4306841b0d5226ac4e081cf13f6276c42f8157040626747ba81a3067a14d4206460d8c1a27f44d5841b1382073c4fd88591f2226744f2861b040727f40ab85fd0d5214b44fd885f075e531c7fc8245040627d230dc9fb083627042fe89ab13fa186649290d906e63dcc20587f70c9a0914a68460d8e4a17f620d89c113f626ac2b489ff266611cc033c64300cd0426084939d0041174e2c485d31709034e3ca80d28bef1b74a7b45f58aba02fa069c9ab01a62bca2f8c8f50ec5178e4b88c42850308ac14282808bbf26dca3a89b888ef1cb423b4469900a11a22e3c34d05e511962328ba88897039417b82f30436112c9ae4149829227fc00189b88b7f178c2fe83f11012202c3dc87410f1e034c47645bb8b7e16f42dd8ecc8b8b335468c8e771cea34fc0538e7084ab335412a8e628b6f39c466a8e7519ae38b208ac61b022916d6461800312a10e1e6c68d8f086e33c20d1c1a3132d074e0e0899c82930e1c0a4805f135605241c3805f03a6207c4c74387870e074c0a489c1103e26421c3c1d3029201dc774899683a7052402181d30b6a017c2db899b13fa48241c3892d133916de0a485b500be436c4cd45b59356074e0a481d300ee266c001804306fa0c9c8609581136203ac1ca849f07a9074e4cf80430e1627340e941498e1605244da45b390c2000c427450f810200820bbc5b3220605da286cc2d0a07000c588441584d24c820bbc5b30a1e140c0bb85030a1a105430390288b67017464a459594f6000c5174585871a006a2b0c4ab096e26ba2a3cde31c21054e0a9814b060d11d626e80b909ea11d40f144f9a46e1832131c26309f1150629b8f1f170a18ec37a8f4c8a6f1bfc231863c8a2702641e541ed8a2607b42518b168a3b134c0a58f308a33146424d84b117c914665ed849f17b1144e0f689b48a0b039406f846301663b4c27ec6f5170910c62eb83f5808208fa11dc01f15a1083611d823d0012083215cc45b01c9088e05a81a8834f03ac493413b86fa0e643d487b11f4e3f9c057d2411f4101ae21892912341007e0018adb00d2000c111800300d2007c321864d25862b5a00fc003003e2aa41bd818b00d63874063406ba99601a6001806b003e2aa417f8ade803f000c00f8a2315b6149c057859510021ecc034839a81fb1a8c31b40af895612dc258849f15aa269c569903515ad007e00184fd018e141456f90af108621143a988171fce007c56b80af134e2b6c00184b729d652fc9178ad511762b4a057c1910006084c0d38adb01fa2b4a00fc4fd0006141456f813b134e2b6c32280c7000642bc4228fe70da2048c24f83f523fe2b5456c8733003e2b4c29b80ae8277000c2828adf0c8a13f406390af108a3f9c368837515b604ec1fa89751db60ae2282c4fd000635944d38adb018e0dd4392813b800604ea27ec003008656049538389218203ac4d38ad715b6078456f956f09ef0a84205413b95ba041e2b38ed4820315944fc40fd820e048c00194bf26f6269c56a81010976109c104892101fa04ec01044838b6a120a0bbc42102ed0036115800c89e308ec92444db812a4fda190c1890641079e19e81e682b7056c09142918522048a10fc49b043d07be26981ee89b330740018b0087c3001c1f0417b82f60c221f0c00b00120f82256cd272426468224ecb070006308a24bcb15093a2c0a241c4910a25074e0e989aa88eb054c183446580be2afa110c2210f1a1d0402583f119ae4eb403a422999b639fc7198e890452034c2fa444d9ae6359cae18d74888f3284651855e88831bf417b443d8dd24f4ca4f442b83ba0bca210c26f1bb10ffe1ff8e12883727ec02f89aa87ff15e468e42cd859a0b6c73043e387c60b6c1668ca887c732341688c86876f193420543b59cce194473543b19cbe194472d43af8d5213c21c1c33f07450cde0d9821c866b182c4ce84ad092e318a169c42105a635b416a8d7a85a70b4c68d433192f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d403b8015263206d42c5842b07c605f203bc6fd0e061bdc380804b02a2004c053802d00ea4ddc14782f300860174106834901c21d2416f80f909d2032c02182df051e381c26b80c10436268c09a807715ee30e42048224818306fc192805d11be084c07591cb0182112c072814907c208cc82f8af7163a125c58a83d5073503e6021804b0dfa1c04016937700ba004c14787030dee029c03a80e10e920b7c1798349041a048c10c821d0b1604d40938ed30372160c70384ed01ba135c204860a81c306d47a44075a6ee0a3c02182430886364c106807505b6032e64281b8805b012c00987010dfa010c02e80e1019603e40da802c81f301748818132805b0c34a1c802d0639032e02e80e10dfa1c0c88182f300820e7c0a6942502a21c04009804b014e1bdc8af80750afa04d4098836702c64c6413d82a30195038602e81510dfa1c0c38080130096029c37b80e11e4e00f42be80f902c700f4179805d0246162c2158ed3288a484c2c2858281f31c0c00986f700ba048c110821a81c3017488180e105da03e421083ff02c632e42e0828d1c92389c7258ccf04b60a9a0b1c2291a3d029e053805d1ac2010c63a8ca505ae526c64940a780860a3c9bb82950e920b7c641404b80260654179834b0dfa054402e804b02f650940b181b50cde0a6c1da872500260654179834b0dfa01740a88701009605ec0b181ab06a2509433782990422086c14d834d061a06cc0ab80430196123c09a822f053636a41d882d1014e3372117c62f0086000c211822516c2445416883b082f70bcc1a5834d0086058c0da8d9082c7017410c868702c62cc2025c013032a0bcc1a687010e061bf402e822f02f64c640da804b166108be179834b069a010c020822f1cba3a440da82d11cd108be02e82890431065602e819500861bf4380822f059e108488181510b7e0a2c7468e8119ba194474995c3053638d2145c043058e0b5c14583b0858f010c6ba86511af20a2e14d844c844308641d5886c832b1bf402182f3069a0b4a0b1c50b0871012e285819480031f043a18000805b0e8468b82d101f1004e17980130e0201740258e0d220600b4099d16f02f900b602581510dfa1c0401680131c1a0b3417e404b8dfa012c099834d00860b4c11086fd0086017488184ed0516353433e800302c50a2e02e87010096004c099802d02a20a2c09c82a1111d0a2e0498dd881c3010c07c80e105ae1872110d5770059004e17987030dee012c009822102661bf40a8804306a20a2c6cf8c7918f60cc470983c10cae3672145c04b02661c0c016870100ba440c8f692b90b36167477a870102a2223c392864e805b012c37e8043005a0a2c09980b522be484c198428b805a004c02586f70e06088602e8133045e0d340748c7b0e5a0b1a016c7011c1a00b40a886fd0e02012c145804300ba440ca12824f044208bc6808d0519f233f41688db70842099465b84c919e90886099804a805b054437e870100960a2c16a813300ba50941279103008608bc6da8dc71b8236f4168802d1b6e10841328cbf0442369216ac7011c190a2e7068043026608bc6a68dc705ae36d2117c34d06b9004e025828b008608bc38086fd00260bcc1a68db2859b024c24e8382841b0d3c179417b80861c0437e82f302f60b342a38e24829b01740ee94050cfe38ea025c04b0e021bdc38186fd008601746fa8c8118fe368416f82d51aae37442e38ca71da61f1c03a8f5f05e613847a2407580ba1f1c33f8f4880971c0437b87030dfa054402e9103041a093c6f98c8118fe37b42dd814d1bb609bc1328cc31b5e0b7401e804b0226455c2198cd68097012c1f8802b133201d216eccc3054e340a0a6cdf500ba440c02182dd05a2355c6e88041029a1cba264c02b0441083602e820d05fa1c0437e85bf0085058e03b8a1f02c6268a1d2c38f01fe0e941019278874b0e9419d805d071e1c94323824106d2167c31c91a125ae02d488243a5867601741c7864d00a60904ac88626820f2b8425b83a515560dec2718aef0e4a041c57643a5899228942938ae1065e0e92264cae10b9a2ba4264851f0ac63b6c3fa860525262b8c2bf882310ca2b9c1e888d5074a2b82302cae129b22b8428f8373074a2b844538327065a08ec0428abc8b9b064425b8ae10c0a20043d985cd10461c943548aed0726159ca4a8ace8b9b2b841cc85cd064e01c411d4605a97e53aca688ae315ca52f457645cd95c20e6483a8327157a1c5c11d44e3a66614ec38c4441944e017c53e4329865207444be432993962ab206ac17301a90b0e2408280801b5614343800c84870b0c6c9415182a20bca0cac1950322138a0a8c0c10e4e1bdc38193150d821adc0a8804304863644194834d069e0a3c02182c300ba0a543e383e3837245ba194c04307c60d341948c8b05b632d2194cc8505b60a2c648424382a21adc36080c1262a090c1a68d9284873644021415182a2010c02e8d6305ee3cd412191ed08821c0400382ed18fa0b3e1678d4685db1104021861f1a2d0b0e176874882a31b0402185cd0ba201742cf81511d9e36420a8c59f0ba2173402e8043105a0b0c162862b0b960d3414781510d7e18141948b9b038d0ca6021882d069a0ca46c9462b8ba2172c02185cd105a0d347de828e8c4f130440e8e72876f30fc25b8afb00be271c1db89c901da) (ReplayFast.packedGroup 6 0x1fdc7b98569039e2e9425089d50866143c26091b2880f11945968abf045a43fc3fa8f15226a03ac3fc90170fee3dcc2b481cf094227540cd8219030a149c2988505097e2e8c28780c50272018c20389a903422e9c055916f1755143e0e793052b2a54340ab8ba7204a2eaa282c46509b7066c10c82f689430614250927323c90ed61d483b487db0a2418783ed07c111ae01980370419112e30b8afa858f0b1c1a7443d8a9a077405f4127824e084221dc29b04f51036354840c87972bcc02f83bc838f064c796418f831e05ac0e34119a87e12ac2588118846b08ec160844a832b03042ed8195046a06fc37c86b7037e491c11f80051e262014219824d099508d606081950bb608f434680c10bb6065411f8007047a3c4c4028727241e1adc342805d033e016c0a0829702fd03060ad80c104190656922819505f61a4c11a81bf0df244f402687270dc21adc0a0838f00d2093c219822102260a4c0cd80930a0e136c78c83e1198a0c3a149c219042108d60ca85db033e08d437d8727241e1adc342805b052a097e0998068846b0654349823505f6176c0cf825f0e4e483c35886b705c61544396824108da11ac14b83cb080e09ea12fc68d032b491488193d3248a440c21d825f0af6490c01b85db033e1be40ca8681089e1aec149425fa486001c2ed869b11ba169c353828704be1c9c14d94b8887706fc37c843c886b3ad475c843b086913ce14d817e89e3146414444ed8b3a54c207cc8051236354c2394013802603e20d5c0130355038600980e081d3004c0744133802604ca274c0130be1074e00981d289c3004c2e244d78026186a268c0130c31132e00985b684ab004c12a438780260e1a08ac013022901ae009806a80ab004c02a44ad802612b2264c01324bd00960098024813b004c04e441f8026107a0cfc013033d02b600980ac86c3004c1b042f180260bc20f5c01303d51276009890c892f004c485447b80261a3a239c01311710476009811c889b004c278444b8026165a221c013180d10e60098d36886f004cab7442b802613ca214c01319d9108e0098eee8843004ca094409802639ea1ffc01320b50f8e0098eca87c3004c73843c18026377a1dac0131d850ec600987088747004c73c43a1802635c21cfc0131d3d0dae0098c9686cf004c737436380263af21aec0131bb90d6e0098d8e86b3004c1b143518026395a1a7c0131c590d360098e048697004c71e4349802633ea198c01319810c760098eaa862b004c68c430f8026335217ec0131d4d09860098f390c22184c64b8c950abd07560098e6282ff004c14a862f0b6d01d6316829480d3004c73a400b80d21a3415186350dea002c03a815a8017004c005924882b7004c924400b80d21a34151846122de05fc005815a82ff0a8c22d80690d1a18d4319857102fe098411281d505db087410841d580260bb40ea4261802601a4151817f08b61bd434686c1060a00ec130802105db0c8c306417f8c6618d42b8846122de116c37a868d193215ec0bf86c10bfe0c14238940700761344769853882ff14c411286c50826103c19d803302fe036c7a140759932134c03a854083b3134c0ec854084db004c76341ef9842017c57841798006017c61940759932052c0f7830880d3004c92480132342004c03a80dd00d2048c31a86f90dea116c2308c97192a39cc2a082ed03aa05e419184cb02521b049ca407580d215ec15186f90dea09b40098e0500ea39ea17bc0131bc109b6009826d24910bce009924908b64682034c01300d249248d0845b1ce6007c5e984b713b501a600987252492468422d8e7300d22f4c258849f04222f2c5e781271de50bb600981ef0296388a16ec5a12a350b5e55f847317590b565cc800315790b460098dd4859f004c7fb42cd8476007c02f8bd2815301dc05442c780264b2473a42538026094a15fd3790a1d0a9e009803d05424682151c01323410a560098e768233000c57f40a5806e0afc133859b047d01b6110801300da06441c6914f0d5233b2036c72500260a5410e836b00da07ec3f289c680db000c14a806d14fe1f9453e406d852a08740c281cf019e000c37182a3014a15bc29181612b2a01b4187876d0ee21dcc1b98f15202e205c0a091351352190c7cc8119267230fa052c003014a30e2151c013019e1b8c2c4852d0cf233ea14ac28f00060556392815513f90a3e0d1821d135626d4145949313350a36aa3899e8517004c1b54289802639ca137c013112d09b60098c97192a4aea130c0130166325c64a8f4c84b7004c64a42438026325c826422f826a0842114c0131a7d089619e83a28443004c10d8db88423004c6dc420d80264b5a0dfc0131a4d05fea9581a8802b098400a417982f20c540bf41b98e5a440c43e846d016a4e020dac219003608720d5ce73178239e2071c455007e038a0cac42910f905ee61a8c2d187e11ec61140e981d24b5a0b1ca7f16ca30fc7748c4282a3293c0a6cb2d175a3ba45d4414984de3c4a099c6511cf103e67e6872c81c309b473940cb807a175c28240c18c2a3722054cf5906b63d32053c6f50e5501de2ae85530aae15341ac80be80eb0b7c6b8405d8dc653da025c037246d010e05486bb066100b621a84371bfa3ada009c01305ed00566728cd31991004e02580130e021bdc38186fd00860174053802d051e)) (q (ReplayFast.packedGroup 6 0xa9428583d682d30e3c1d281690dbe0502091c10d098a048c18e41698d520e3c07f83a50b5621fc12081850395048e08684c503420c441cf40f7819201c4392844b021a04a40398af903a215d449186a902f20f441c7834301ee0b3401187230c8606343c490cd187214b42a283be81ef1c94225807101920434094805300e62be42ba817907a20e3c1a1862d052a063437486430282152c2aa855d0dc2174c79c836880e704340bc85251401014e086812900e2014c6b2833f098a019c36085fb04d9014e192810d02f204a41c780c906861104343818900a601cc19d82cd058203da039c44100e2087c033405388820624192810d02f204a4392844b01920d0c03884c1098a014c19d80670bf601cc0b481a52186055c3fc959b25d22be40b08c3880a70e3c34386a902460b3401182c10e461aec2408053130e05f416941e98882087419582d083c3237c4694185846e0da207bc2b3073d032605580c901ed05e60bc8af481ef1c9422540c9819202440a680f7071a10e437580ff2aee080c31688cf0dd20a5207bc0910193017c06486a908520782064cae101570434094818501ee02ac0018071071e0324575837506cd03261c785250ace4a7c3fb8f8d01920504363945e8193149494f88010f66159c6b286430192019c1d28347073506160c280ab03c30e3493c8ee708721bac10182c50dd201d20c2c0ff01ef1aa40c281e101ee267a0f0c003136a01c425883750341072600189b503460a3c14641858d5203dc0c2807101220dd425a81a18d520e3c0d041858d52000c03884b3029a0e3c4388107098a0dd41b1414d8d5203de1c6843728d24342055c0ab00061c9459140ab815601c43548003071e1c945768437239225d4150828b1002560410187b31466094400f40ab80e2257c4ba407180e202ac0018b09029a26541c7818501ee0dd457190d1034f13dc21b40f780e202ac0018b09029a26541c78185131603dc25b86a9034321c4594414d830a262c07b80ab00e2000c58486a9029a2c1c2b385c315c61b8c8c594c709b1061603880ab00062c2407b814d160e061435494c72972302426c41858156000c0a68b0701ee2b8c0c2954714510616055800315c601c45848d65132a0ddc7e58f1513cd0536055800300e21c945844071842202ac1be800300e22b8c07b814d043605461c48366829b02ac001881f14524a9c17f899480e302ac001807104762734055407182a202ac07b800300e205320a8c0ab0da2000c9a68a28829b40c4581413b871e0502055c939015607bc14940ab82763c540f78af1132a42f40558c2482771fd43b680f703de2bc44ca85691db652040e78593183e262c20b8119099a01c42bb83d30276308c82b902482772f2c57890db1f2230945f980230b4102ae35480f70a6a07bc57889950ad2463c5f994c70e4a13640948c2303e6164c4c587f700ca3dcc5e58a5721b2307c0ab80ab075e521c60d40f79842000c58240af865e04ea051c37f0006480c4ba9233096e1584a5e89ac80cf019c00180a3159a08b4057881f144102be05782d500ce000c11680a3159a42bc42287811fe22a9c42387b31fce0e144e68edb003e2b1c81b852f159640ec07b94d1064a15dc23e8854815f019c00180a3159a08b4057814d06da41143fa8edb158e079c55d83f707f9053605780670006028c566822d2b024a9c86080eb134a078456240af80ce000c0518acd0d460df41168a2103ee149c0c4832f14120e240ee8acb09920ac418f879d0f363f9c42080ae81ef019c00180a3159a3e8c4228fe7045a52bc76d801f2afa2b1a051c067045a03dc1b680030146524c51040f780ce000c0518a2101ee2af41458203065e0d040ea40f7814608b4033800314421c94aa38aca8147019c00186a901462b143928acb01ee52e432192c3045903de116806700061c94565856705aa170c5538d6514d62692051c6a900ce000c1168865298e1c941b682d50b862b2a033c0670e4a019c354822d157e15a42328b2d0146275407b86e3298e462c5d240f79756119459540a397560e141168abf08ca2cb40518a4f00ce073c07b8ba70a3e3de45c98b2b00cb0cf429a86e307161034101806502e2072421540f7870a08b455f8465165a028c52780f70fee3dcc0e7814d27de2e8a0a6cbab070a08b455f8465165a028c527806701ee1fdc7b98535039e15a43998ba10a4a07a403f815717320ebca4340f79db60404a408975174e2e8c4ea87331741019e0338bad0146293c55f8465165a073c116838505ae4cb486d92fd09c6190c7dc8bab0a4a2e9c8b7902517420eec1d9816d01ee085a033c465165a08b45d682d700ce138a051cabf045a3e643fb8f8d08ca028c5d18185029a1c943548bab298e494c16a40a383361194051872502a1028e0c2822d157e1194596892701d63bcc213819b0432068425d870501460cc20d0d1390e4d06161168ba5030a123c2328b2d157e15a40e784a113aa069c232819b04322afc59681cf045a15a44f6813e830b2e942038ba1157e1194596822d21fe1fe480b87f71ee615a40e784a113aa066c10c81850a0a2e8c0d083a7260a56540ab815f174e566c5c943a780c611945968abf045a43fc3fa8f15226a03ac0cd82191fd50686293856922e626a40d083a7174e055c9e94505a1fe1fd478a913501d6) (q (ReplayFast.packedGroup 6 0x74017932b005e01c402281ec805f015c012801d014212fc31e86f908121bac0ad85d723060f9c022806902260c541878229074601242f08059013a201421882cb07c200bc1d040598b7a093c43d87610e85015e102801c808b0114012815b0d82181c0338d2904a9011600e80a1023600940ad94970bae011479582aa808b0074012815b292e01142eb80a10c021c94155860f0c9e12ec8c14045803a00940ad85d704b60dac050819f0c7a31cc7f792470dd2115c25d861109da3c7c39382690d661afc0a081ad055602e4103873703c50076012836b02b602840cf813d0286015c02c801d100a0114881827101763c640668fef0c22047c28e82bc819b056c06681ef80a6006a066c15b1e320c3410c40bb803a009402b815b0c0e201200ec02500ae01640508143027a056c1f6801d00e231cc5f087270d823f3c45a81410862141c6e2401d8142016401283ed00e2015c0a184250c0e1be40ad809d08621c9400e801b0431016631e8059017602f61f680708177016402b802502b60f9c05d809d08620b2c79986b7081211cc30583870dd600bc1f040bb8c0e015a02cc025014204f40ad819f008a440c78d93b712520af202bc0a1027a00940ad85d704b60dac0cf818d008a440c02c8f1b276e21742958f4b00ae02ec0668f3309ea121405e8242819b016431e40bb8a96184426785ee80b30634012815b0bae096c1b5845d00b2157427e4059804a056c02c804d035501660508143027a0634012815b03de07fc8818045100a067c05d805904ca1be423a40bb82b60634881910f100900960508615019a00940c6813d0baa0a6405d80fb0c76528422285f704b608f410f8c99220508f60cf8f31043e011426e4025819a02840128453097e07b40384025a59e18f437f836b04b61bd405f80cd092e494410f8067052e09f419f833b05261a1c1628024819b0c3c2e586150142067c0668071048204f414c80bb088a37ac7f786070ae217fc2388483047a094c03342418b9608b625f863a819b172c30a80a1033e08b409e863b032a18547f786f50b9618ec229857b091e17e4311836b04b60f8418580bf07de10f403b835505860d9c066885303f508b62e580a101d602ec1508445053a040c14080ff040a0a241d18367093608b4120870d1f390816050811b825e0842050c01f02360284142825b08f60dac10882050dea0a941854205803e096c05082850236112423d828702b6175c108819f009a1c9c923847f040a0502143c61501760a84143829d08161c9c160d35d04410a1600f80a108f606fc05d8195050a1c9c14e801f08f606fc15080bb00ba0502142c57b0bee0ec2050c01f08f602840df8285054202ec393805d053a0502142c01f08f602841608285037e0a7439280d3803e0c541b380cf01a64af41bc87dc850b0a140df42c1803e11ec05081bf0176046c14382110986086c860821c8143007c23d80a102b6185414c825300ce24c431d40a184b618f400f85d708f64b3c1b5863b0dfe3c7c05082a583fe08820f6c30f03da01a2147c36b0abd046e187828902360c52146c6a90bc909e61a7826d86260d4209cc13906ca007a12ec2890ca60e8a12cc2110262019c12e825504ba0964108813100ce127435f86b31b12428c64c81772a5d097603382110262097414a81350d82038212cc21100ce04c412c425da64a096624b86c103aa0c3c12e834c84af06440b7420384b20d3a0f6c3f107c1072607385370c7a0dac12d86f51da5068e328806882df24842dc41558812075416d834c82a3127ca0b414d87b201c2051c2df07c5007e0a68203029a17f400189b51372007c4cd8151014626720a8c99b029a17f400189b9240a26d200fc01f029a17f400189b906fa054200fc14d0bfa267c0aa801f029a17f400189cd137105564cf814d0bfa000c4da8155133a147c2b18501137105560a685fd206e068a0a6c155029a086c4cd816f1f36267a0b7c38b06f60d720a6c16f029a267a0b7c7250836000c4db81c900a614c4354841b000626d44db8567032205bc19f954301323aa433881571f7e1fcc419899d0f2e0e4c3f7801e82df106c033816f00120e3c1a1800306ea0cb411a833d05f905be20d81910006014c29886a9136a21340b787e721da07b44d8838f0836019c0c88003109a11e4075841b07aa43e20b7c4d3071e05ba0d1c1a3065e000c13689b9136a000c42584d50b66166412b426d80061c944db95471369095e8329099136d094617c8c2b096e27d2125c2a102b509065af80031565061e29686930d5245c4a0485d50b960ffc0c3875e846f28ac0018a76845b2c6c0018c36805b00b421a421f999609e403342038bfa000c2ef41efa20607bc64c8f3083ef14c48db41ef899a05dc78c41e995fa017c62041cb812a01c20d2c6670cda0c1a0d0c2571c5d0636137841300e106162f2839106cd05e6573800317ed05a604c8070824747c408040f7884e471c03840c991d2019a029c0ab00a501ce3e28d1080a703241a1838f00a601cc16680f71aca110434382c1088503de03982cd01ee17e4064810d0252014c1a181e9024654047ab407380e203dc2fd84650bf20324392844b021a04a4029807312461aa41c783430b1205a426281a102460c7418b834b049605e416486870a6a075a0bcc6a90dbe1a1439183830d8a) (ReplayFast.packedGroup 6 0x2bec2848f07298e060c7c58aec80af1c9c591805715f616d403089c7042621941c78191015609144e4808515da0dd403787b107aa1aa47f380eb1db63b9c58f8393046902161c781a72b0101be83a839900ce0c9c042823a80c32c8c02b8afb0b6a07c41bd818b043601644e4849f00ba3c547f881f515da14ec032859307ca08ea02ecafb0f521fd483a8edb020225d40338b1f16220ba403840598d525264a638b1102462bb202bca3303122bec197805715da0dd4000806315f62c8c1ca85272101015e49589c703ba0e245198afb164608743438fc9032e00fc17586e3015610ac0458000807f149c0578afa807b07541018068807714cc0384031aa521112008c15b0022049c01e4011854616742d2825b00761624018803d0c2204540ad82ab055a16ac1c585370a823b4c0f18011029e09344368292807700f41518613022a16b42d885a5007644dc1518727051211c402a403b807a08bc0ad40318076052c01882a302b600ec23190728077056c01d803d022a16c415182bd068a015c2c4838b0b5600fc23082f308c6036c12d81e3083100fe2d285b10b5a00fc31e82a2807f056c01d803f0545015e0ad803b054616b42d885a50e4e00fe23881c8807b0a8c0ad85ad0b4a16bc3088115044204ec393403185461844309825b051d005613e8067002a098c7058cd8805f09dc0644029841a0a8c017830f016a00a40d4402f80c60002014c1310421009604682be803b056c10680bf0e5a18540534019816a0072000c0010052009401f84610baa0f3400c80e7016602dc31e8d69099e090a012c02f0052000429b8031044e00f48f785d71932084409a818d04b610542a0855d0166511402b821303b201847a1802480af00a40178001042204d4018822704b647bc64c803d0a6e175c2a0855d0166096410c83ab017a14e40a5945c80630004018818d045e00ba018c02900621be437a80010a6e00bc12c80571bd6096c1b5845101ba18547ac822b0b9602a47a683570b420b0c843824880af00a42e58031000200bc12d836b001615047f1855b045e00c4005828907da01c48e38055842e0ef424a80459866000c58b4031805e000412c8029241a3f3c05e402f8002007c0178055031a00a42e5836b04b608441528540805f00a415c8000805300c40008029007a00bc8e5403180ae0004014836b04b600c420a81ed00e2011401782950422016422c84b9242613a410e80b31da60784299871d2a3a3c3c12f4059805e03940004057808a00bc000845501c900c60008029007a011401780e5242623d48e584591da600040228455005210cc26595c1213a07541a785d109a200c40d284fb055500c6177826c80530a8c02b829b07460a540d1802f0002240402b8029049e4c5a014c045000200bc0728057061e0a8c05a915f074210cc14a834d01c60f84033826b03aa0b6401487870f7e00c435b847280af0004022802f0546038c05a830f003e094c02b807100de07b4072915f00ce116413a833f267e1af4239859480af094c10f860700cd0116017801f052a000402a80b10512484c8e584ad061e00fc15383e107460f6c14c87b704a6091c1a740418a9e326427c402f852a0004015804500ae097407085e7005e037406d80590b9e54d422f81f700825704151811501d20a7c2d484ef03d5010614a80e104ba179c31684d102ce1a4c191804104720a2202cc02b008a02f2017c045005600ba02bc00100560964022829509a2097407085e7017a015c0a285cf0d6e010439340578b120a5401580e104ba179c022807109a2000414483ed04b6051401f85cf2a6a117c06d847f0d6e4154444812905ba11ba024c441147901062678040808b00ac0008259052a181c070402f80e20004187828907da0fcc0a28068805708bc000401d80ba17dc3934001803a00bc14a862d0056239c0ca80410e4e3e2450b801d052a18b400080530c5e01c4017820d033e14940228003163e07b42b184730ba24a4ca5382e31269011657d844b138e009c8cc815708e501062bd83b08057007414a80a10c5e000403883c30a4a0844015821300a60f2c02f8237015e2c4a015c01d052a18b4317802b00020f0c10880710a4a00bc106841d04320c34305804115e648248cc8bcd02ae1a342394041803a0a541e180a10c5e000402484c104220864106862d00560c34305841d00e2123c97388010f6604bc017800309c20f841cb82ff292e0dcc8f5880e8057140c3d54001803a0284000813d037e011414a4001805e007410681bf052a0004015902909e6097a015c02f003a0834015827104ca05fa015c01d052a06fc303843b04bd000605084bf003a0a5431780570c16123c1f3802f061e08340df802b01f20754000847300820bbc11f85d104be0a6c13c4001803a083407c81d5052a18bc314830f0142044c33880010d6e1272000c001176100ae14a862f0c5212fc24783e7041a044c1278eb30ce20bec0ea83c30003172488a802b075a06740004057803a0a54317862d014212fc017852b0d26572c286402f803a0a54187820d037e02844029103049e00bc1f38049097e10141e1862f04be0a8414d8315045204e413d80d90672017c10c4049803a06fc14a80a1027a0116150825c805f00741068f1b1e3215dc881819520da0844012c1b500a6086200ec02502b6)))) (q (q (ReplayFast.packedGroup 6 0x2c36e800900024c1c0ad86150b9618ec144836b04b60014110843d2b760912005c00900024c1c1b5825b00a60072004c001000a088c0008033000a014c004800b08b61184228804101964c1c0bb80710aae155464d8c9d07d6111a004c0e5000b02f400a800500de056a002c03f00a6096c1b580af001200fc05e8005002a172c30a863b033e003429f85ed0bce0abc1a981950d820c02006c6dd001200fc05e8005002a172c30a863b001a067c0ca87250026182422782411de60adc09e908726260d4c15740138d821afc1b5825b0b4e17ac2f685e70bfe17a410582af21ee0d546c8830b09e10026108812b0001001601f80150b96185431d800d017a067c1088053047e20148148031000a001c00487bd00ce14fc2c090870bda006c015812f053a119c00982e5005e17fc094402f94260684732402b855e0d4c0ca8219067a0d7a006c01500de00fc00a80bd02b6014c1b5825b0dea02fc0068e09007e02f40ad836b00a6096c37a80bf002a172c30a863b033e0a642f6813d089e11248a982b6801b024c044800c802b084402c8211005600fc03e815b06d6014c12d86f5017e0054038806905120fac1f0802f027a0a6408180fb047a2072017c211025601f4144801500d2056c023802f053604a42448056808f00fc0ad836b00a6096c37a80bf00e208440dd800d0112027200ac07d014e096c01f815b06d6014c37a80bf015612fc14184bd00d6005410f855f03be185411685d5216608440508ce1042614cc0e3842b2632011a055c0a700fa056c09e8299043d0286053807d02b6014c01f836b04b61bd405f82110c6a1754050841324ee42cc097914f0525029e03e8053007e1bd4045809502b60dac12d80bf001b056c1498389001901f601f85d700fa02dc000407d842200ac01f85d7033e0844029836b04b6029c00080371e2601f405982930f1607f405540b383de0a4a053c071007e175c18680b31e3209ba01fc0bd007e02ec10680c9014d030e037820c807f02f410680c3042201c478d83e1007e01bc034403f87d600fa064c097000102ee10880bd037e014c1d885f7018600ac05d8288818702f40df820d0422014c0ca83b10846156436b88e703721d7400d8f19206e086205ec059042102ee02b842d00a902de04b8f128167024c78940b180a602be37a80be815707fc10084788153162c42481e10bea14443a740a78d1a4afa050c103097a017204ec5fb00cd019624f8495185501761ec8ef1230614c43a240538af215ec02e93b700a60274032807100d20fac1f040658af6014c00080650a920844095914700a9027602e806fa60e0002032c5790af601749db8053091e007c032807105da1bec299806f260e174420883d9066a181c1fa847280df007c0328071091e4edc17685330826103c04c8515044a3762032c4b309520ef202ec6ff00a615ec02e8061803e094425780030ac20ef202ec211041a0166098800080af01c408c84a70779014e02980c50dfe08342bc857b276e014c14480010df6015c09b821080af1e5426f8473066e0842029c57b00a6039418a405380a615ec37f80571eaa000202bc289026a209a029c349007f0a24015c1370055009e02b801f007e000c22589c7039e30fc01382eb0b6a01644e481630bc64bf47dc84e30a4a30ec249805300e1016601f800300ae007c01382eb0896271c081805900e20bd49e34059807e000c01382eb187e112c98489c680af00fc00183b680a71ccc6164027807e000c61f802717aa112c4e383e914fe014c1db801f012a0002029c03f000630fc22589c70ad201c429285910fea3c548c78bfd0d5e073c87e8373004e2f541f48a7f004616242da86a90a6a0504a6383b703ae190c00f817b018612340004027807e000c01383b7003d009e01f80030896271c0c58027187e16d40298a7f21261aa4298837307022ff420586af05c6191c24886030b461b14033832520f648840ab88ff1875014e013936b139200fc0018c3f0ad24d0c01f80030896271c2da918f00ca2ff2013c07100a610cc01f8003187e12c42b485250b221fd43e98f150896271c0e785b50316463c87e8cbb17fa0dcc07583b71056102c00f89c90c864d8c29e904b06360b8c032898714fe48840134053807e000c61f80710ad214942c887f51e2a112c4e381cf231e43f45fe83730816190c326817a807f015c00f803f1392014c1758afb06fa03f47d3805d1645015e02982eb007e272402b8afb0b6a07e44e3874b1f2628cc196832700ce08ec29a80f080a72bec02989c700ae0a2c1c78aed06ea0d72029c03f1392014c00f8afb06f6445c591405395f6015c5918053138e0dec02e8f15231e2bb41c58dba80a7015c57d805306ea0a2c576405395f602ac01f89c91646127c02b8053162212fc1c78de880a72bec591803f1392040440087b320ea019c4448a33065e054201fc03f003e1c9c591810d00b2271a01fcb2315f600fc3938053138e19340378afb007e0444038403f896e015c01f84b91b7d00fe57d8b1100c228cc01f82eb065e040440087b315f60e641bd810d138d00fe01f8a3280c32c44080872710021ecc3fa8f1515f6219432689c700c20e64037c37306ee102c576406187b2193477c805715f616d4192953b00c20264047806700420ccc9fc816b0475018643289c700ae) (ReplayFast.packedGroup 6 0x34c2fd806301a600540338095018e002c24780910a4a00b402e937b0ff2430c29a88010f6601ec043803f0192032c12b80571a2253e41fc83fb02f20f3c1d4858700622b845fc8895023a13340d8828d0a3500c6aa280c6805b002c00a806701a6018c066809102f225d42fd8072801702e4005801500ce034c0318ae1005a02dc04880e10a4a1f14a6e402d801602540638ae1007e02f41948091005a005408e81b700ae10cc904831920aa09cca808042805b10cc2bd8577004e216418c400b8122017404a80c7002a019c06984a501460ccc06a80e5010e00540dd81b3089a002c0188f230059039602e84a505ed0356069805d094a02ec17b40a381a6149402e8565094a163c3fb8f7315c2017c1948fed00ba025406380d315c2042c5fc852f00be015c2928565094a163c3fb8f8d002a021c05180d50c464ea4072867109d6107c0b68f5b036e375a072d16f0dda009a06ac52f002a1f440d9820d11e613aa051c4a50a4a0f2479185d90baa0d840519198812b005403380d3010e018c05c8ae101aa02dc06480910a4a53743fb87f92186038402e8095206e3c440134095894a2fe404a83b481c314940708179084e439c24340e189320a2206ac0b915c2005403380d300c6024429294dd0ff2430c0e08bf901aa0384066875b17ed038602e8df107520f0206ac09101a612c417b40bd80f6021c0c880bf02dd0186030851a8173038407c809101d2039405c80e7007e14bc0c8858b099a03cc03390750f521ec47d38fe701e2009c2b38fa30b1a010406986a90386146c0b9806104ae02f406a40f18172064401f85790e4a40949c8804101e205b4351925d0e2a156c0ed81790c860422070c05901c2024207cc0570122524c02c80e901f201041fe832703ce031a07cc09106f603e2074c00301222ba428f856301d2015c1bd92a3008203e63928159004d03a604880e5012203e40708059032202e407440f980062ba407380910082207c02c8191017203cc0ae806681e70054ad340f1832202fc10440e9871e02fc10740e786e6024407080590322039405f80b9041d0396001810681c703ac09c400d81820032070c005175e009a06fc14d090d037608980de8137044c04d40db8226086a06cc1130439007e09f801e8127024c00f408b8116007a047c08f003d034e0e5801e819b12ec00f40cb825a007a064c137003d0226044801e8183040c00f40bf81fe007a05ec0f3003d02ee098801e80f701ec00f40b98426007a043c087003d02de095801e81670a4420640b1800a0982057c00503a502ae37587268037017c00d40318bae00c2054c00529410136002804c814f001479f40a1800a3fba04fc0050c710276002863c813300149234097800a1ba204ac3e7078d01c61d98070812712f4038408b811601c2047c09700e1020e1dc807080fb100c03840798c0601c2036c08300e101ae047807080c30f74038405d97ea000c572405994ca000c512405793422d32029ca79000628b2023c09f1501010621f8bfe807f073448e402b87be192a00dc005003600ac393402fa0262f5a015c52d0dc60e2c39286a90842050401394c7075e190c068802b09ca3fe40cc80708057009c0018055255e309a012c0510001006e00188d9000a00741c5801b167a0b8c4c387d5030e0a5200ec0050e4d006e00188d90a5a15a42c486e307161abc1d786a9298e07942c987f70ff23dcc80b84ff2a720d6451e8283000201b4246809503ad006600183cb08390056049801e8027038414a400d827a007a005c2cf06b500261808d3b0609001600282ed0012002c106800d100a1774000846b061a144a006c009001606fc106800108d613440028053001a239c23691d507621cb492185db0c4208fc0128215042100360008009001608342358005001a08fc00980090016083400083e1260e01a4002807107d6131c144400d8012002c10685db0012002c0df805307621b5c2118001041a4c1c0348005052a034c14f813280170004004846b000a0bc402980090e4a0004002800b0762108c36c8409001a06140c88dfb1f7a21bc0d982c909ae0c1c166400d80a6002400583b10032001410e882680170004004846b0d1a490a004c00900160032004c6f90dea002400a828902b6175c0008149006e08fc025825b06d60014029801b02a63c7c2af92cd084e0bb404c81288037002400a828902b6175c0008037047e067c0028053003600841768061061a0264312401b8012056c2eb8001006e08fc002801c802b00240ad85d70002052401b823f0096096c1b5819f000a014c00a86f50df2006c0a98021003b0204176401b9e3e0c2c96640158dea096c1b58005002a0c2c0ed8220802b00240ad85d7000200dc11f826704b60dac0299183259a3c7c05c82aa8017000402986dd0016012c2eb8c99002a096c846842f0c750056000800b009600dc004819f0bae08fc012800505d9004e04c82ec8017004c0048289002a006c005806904b60dac36e815b087a3cc41f083eb00e218d40608615033e000400285710a621b14207851710de401200dc005056a01e4087805c802700240ad8053000a004c26180150712043c0544015800a0882009c25b000a1124160400b8012000400285cb260e096c0ad8615001618ec22482c100020024983815b001b0dac12d80b08017)) (q (ReplayFast.packedGroup 6 0x4e64c82cb06761ad436180168007002c000804b00060bcc0088615013e3724204834d02aa08c416f86b5130e019c1d0838302f9002e002800a801f0004006845b08d6134400980dd001e0494002931d01b206441b884788027003406e80b508b6209a006c211001a0324000400d803e004c0d580a7009a1754144801b00d2092c1f08315001a08a200fc01f00de00462e5809f0152004200fc0c3003700fc000401981ee011200bc05101360cf40014015896e128c0224003800608ea006c003022d002e03a8026800700040018019002a034c06d82108007003400b801900360cf41488015000606440f4958300d6007c00582bb0049007e00c801b067a005c0028027078a42bc158883f01de0c1a006c0190036005c00a8005001a1354010838f003d008600d8019067a005401d80170166002c0108005004e00347da81fa8043006400d833d002e00140138969231e0e04338877b1f0e0c1a00fc33d052200ec354840119320644027958300d605a4036857300ce134c0a3807b27820c0c474401b8036007c166401b802a00140138019001a15bc001801f17a62cf40e79513005e0e0435480230016531c5e7918b0035007e0028027001a059452b801e802f055c00a8005004e006400180171296007c19e817102d60084005802503f6436c62082e30d2201e47ab4025832215aa010c01f1932000c4a58019002a00ec002802721ba1db478a8fa7231e42bc0fd81e903220e3c2b686a90ae6155c015401f802a00140138019001a000c5e9867714a602ac3bb877b0d52002c04294c703f630cc0f9801b81a6000200bc157000a009c543800c802b005400b84b1042200040648288802f005400287e5004d00561088019000600342908005004e4d7c5e9833d1932252c29a801500ce00040d781b3002e166c789825b0be5005e00b9307014a00f200bc3050052124430a8010802b006400b80150102000200bc019011a000200ac2110032007c00b80150001005e00b80190006252c006856f01b60644082856b03b6006c0058c41215e03d441f401f8032000c0068521000a009c9af8bd3067a252c29a802126f2063c005882f0029006e0c8913e8033003400c800314fa012428f801b25fa011a00dc725000600640068a7d00923b6c3fa8f150036463c005401b8006006400d8a810d52003453e80271db61fec40b94b9298e190ca45805280370064001800d14fa147c97e8048801b0064001800d14f629f4024801b004e14b400f80d114ed006e0068003003229f40248a7b00360dbc005400d8006003461c802d0e4a0092015c19300c1009601680310046000c5e985890a5e1334013802b07a61aa4019948702da00e41c58025085500e60018bd30046009c4c38033290e055c4a5800b1fc20acc240839d028100ce2ba8003129619c41d78545001605040e887a480571f240154031805a40dc0ba803125f61f2414a93a50d521a4c19e839321ca0c1a018d03702ea00b4297800312960e2c090840b0c9a016c61989ef0d3201943e484eb015e4c3c041402d8006310401681fb05c240dc86d8026805b08cc81b8726801b14d402f8003001a002c00d831916c200b461e84ab09c500b600d83190e4a009c7ef8100801b017c001800d0632048c5b0400d801a0014013400d868615a400f800d1ee61fdc4ba85930202520402a827f0c9a00b2006c01f0d9e0d0c2b490dd2462055c062800d006213ac27386710a921bbc41b8fe70b260404a40848f00aa09fc0609138801b15a478a87f512ea164ca40848f00aa034c0064031803e1b3c375856900620a54a3386f10baa149441b92ef1fce164ca40802d00a900c6375805f0006463c3ea401f8036002c03f852500e23e2492c93d2803300640cd805f05250066000819b006200cc00c80d9019e0d2200cc005004e00c401c8035003e000c044808b00ce0c843b28f1100324f4c61c8161074100c60cd803101b20842018c031007f02ec1084031803e07ec00180bf000a009c0188529007e0f2c318802a807f007c0fd80031296066c01f800b16620774a488542807f0624002802700c615d400f81fb000607444109069244a055c166959b187100c600f81fb0422023c03380c9006200fc234820c807f4b1c0ad861501424b1c1638099262500c600183cb01ae0c5200fc19b03e20a4a005c0b9007e007c018809115c2002c02f8057124e03ac255849f00ba05e421380de807f00c40488ae10016017c26d401f95c2002c018809100be066c10c801f09660bda00fcae1001600c4048805f00ae249c0758f990fee3dcc194819b043215a47f6801e80632b84018800b00ba02442478527000a27cc0134031801600c40b0803f008500c6048805f00ae15a4005852703360604018403f8016055c0af959b018d00b606080728057027414a400b81220164005802b005a015c02084b709c500ae016805701722b840c5802b0ad2002c01186a9231652040bc87f50c9a3c548ef8140805702e4570805f169a062c00580db007e14d419e81c12ad2010c28f92052a2644cc5ff837301d603b435481790c9a05042ac86df0dc200ac16481c5089d01ee0dd86a91eae01f40de4073829a024c245404395d2000c5fc403180b2024402f803100ae086406280e3124d00c602f91d100ad00b602f80b915c1002e000801500ce) (q (ReplayFast.packedGroup 2 0xc25a84a3096e0062001c2890003002c229800305ce0004001800b08ae003c0cf80070bae00dc963814904ce02c4054804d05560aa49858207032a11d2003c0030016112422b800f001a0bcc12d80110c2a372404b800904b632640038035015a454c1844009993200140098301001201dc8a98f5708ed) (ReplayFast.packedGroup 0 0x280270002027403a40018002000c00e800d0c9a0052000c001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34106 : (runProg 6 (evenMask 217) (s34106,get4 s34106 0) p34106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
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
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h16 h22 h24 h27 h30 h56 h64 h78 h87 h88 h91 h96 h112 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34106 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z753,Z4868,Z753,Z753⟩,⟨Z1869,Z5718,Z1869,Z1869⟩,⟨(R u124 Z2663 124),(R (R Z7423 u24 24) u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z175,(R Z4081 u96 96),Z175,Z175⟩,⟨(R u22 Z1051 22),(R Z5020 u96 96),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z2032,(R Z6280 u16 16),Z2032,Z2032⟩,⟨(R u124 Z2973 124),(R (R Z7671 u24 24) u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z335,Z4426,Z335,Z335⟩,⟨Z1352,(R Z5158 u78 78),Z1352,Z1352⟩,⟨(R u43 Z2225 43),(R Z6927 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u128 Z3199 128)⟩,⟨⟨(R Z511 u78 78),(R Z4701 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1584 27),(R Z5293 u112 112),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7246,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3848,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4905 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1904 45),(R (R Z5756 u96 96) u112 112),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2731,(R Z7457 u30 30),Z2731,Z2731⟩⟩,⟨⟨Z191,(R Z4128 u78 78),Z191,Z191⟩,⟨(R u87 Z1190 87),(R Z5049 u112 112),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2058,(R (R Z6474 u24 24) u88 88),Z2058,Z2058⟩,⟨(R u43 Z3016 43),(R Z7700 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4520,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u27 Z1384 27),(R Z5182 u78 78),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u43 Z2244 43),(R (R Z6980 u24 24) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 Z3246 128)⟩,⟨⟨(R Z587 u16 16),Z4749,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5373 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),(R Z7303 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z933,Z4929,Z933,Z933⟩,⟨Z1966,(R (R Z5782 u96 96) u112 112),Z1966,Z1966⟩,⟨(R (R Z2786 u86 86) u120 120),Z7543,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4172 u78 78) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1301 u91 91),(R Z5079 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R (R Z2096 u112 112) u120 120),(R (R Z6770 u16 16) u30 30),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7773 u30 30),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4562 u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1460 u91 91) u96 96),Z5239,(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,⟨(R u45 Z2309 45),(R (R Z7116 u24 24) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3357⟩,⟨⟨Z612,(R Z4774 u96 96),Z612,Z612⟩,⟨Z1776,Z5601,Z1776,Z1776⟩,⟨(R u49 Z2527 49),(R (R (R Z7338 u16 16) u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3641⟩⟩,⟨⟨⟨Z139,(R Z4011 u96 96),Z139,Z139⟩,⟨Z1005,Z4989,Z1005,Z1005⟩,⟨Z1988,(R Z5831 u112 112),Z1988,Z1988⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7641 u24 24) u88 88),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),Z4224,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1330 u30 30),(R (R Z5138 u78 78) u96 96),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2196,Z6834,Z2196,Z2196⟩,(R u109 Z3145 109)⟩,⟨⟨Z472,Z4624,Z472,Z472⟩,⟨Z1515,(R Z5271 u96 96),Z1515,Z1515⟩,⟨Z2329,Z7192,Z2329,Z2329⟩,Z3420⟩,⟨⟨(R u109 Z664 109),Z4836,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u107 Z1828 107),Z5626,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),(R (R Z7364 u16 16) u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z772,Z4877,Z772,Z772⟩,⟨Z1877,Z5726,Z1877,Z1877⟩,⟨(R Z2677 u120 120),(R (R Z7428 u24 24) u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z179,Z4088,Z179,Z179⟩,⟨(R u22 Z1101 22),Z5028,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2046,(R Z6316 u30 30),Z2046,Z2046⟩,⟨Z2982,(R (R Z7678 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u87 Z342 87),(R Z4432 u96 96),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1356,(R Z5164 u78 78),Z1356,Z1356⟩,⟨(R u107 Z2229 107),Z6936,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3209⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4706 u112 112),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u87 Z1612 87),Z5301,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7255,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4912 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1924 109),(R Z5762 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 (R u22 Z2747 22) 56),(R (R Z7501 u24 24) u88 88),(R u56 (R u22 Z2747 22) 56),(R u56 (R u22 Z2747 22) 56)⟩⟩,⟨⟨(R u1 Z205 1),(R Z4148 u78 78),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5060 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2062,Z6528,Z2062,Z2062⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7734 u30 30),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z383,Z4532,Z383,Z383⟩,⟨(R u27 Z1415 27),Z5195,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u43 Z2251 43),Z6997,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3317⟩,⟨⟨(R Z591 u16 16),(R Z4757 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1742,(R (R Z5377 u96 96) u112 112),Z1742,Z1742⟩,⟨(R u113 Z2513 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3976,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z968 87),Z4935,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1972,(R Z5791 u112 112),Z1972,Z1972⟩,⟨(R u87 Z2831 87),(R (R Z7571 u24 24) u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u22 Z255 22),(R Z4188 u78 78),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R Z1306 u91 91),(R (R Z5083 u78 78) u112 112),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6783,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u45 Z3108 45),(R Z7783 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4569 u96 96) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1493,Z5245,Z1493,Z1493⟩,⟨(R u109 Z2315 109),(R Z7173 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3382⟩,⟨⟨Z616,Z4778,Z616,Z616⟩,⟨Z1780,Z5607,Z1780,Z1780⟩,⟨(R u49 Z2532 49),(R Z7343 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3665⟩⟩,⟨⟨⟨Z152,(R Z4032 u112 112),Z152,Z152⟩,⟨Z1019,Z5004,Z1019,Z1019⟩,⟨Z1992,(R Z5846 u112 112),Z1992,Z1992⟩,⟨(R u113 Z2928 113),(R (R Z7648 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4232,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1338,(R Z5142 u78 78),Z1338,Z1338⟩,⟨Z2204,(R Z6850 u30 30),Z2204,Z2204⟩,Z3153⟩,⟨⟨Z484,Z4644,Z484,Z484⟩,⟨Z1552,Z5277,Z1552,Z1552⟩,⟨(R u45 Z2333 45),(R Z7206 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3436⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4852,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1841,(R Z5638 u112 112),Z1841,Z1841⟩,⟨(R u113 Z2603 113),(R Z7371 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z776,Z4887,Z776,Z776⟩,⟨Z1885,(R Z5738 u112 112),Z1885,Z1885⟩,⟨(R u113 Z2712 113),Z7434,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z183,(R Z4102 u112 112),Z183,Z183⟩,⟨(R (R (R u22 Z1117 22) u24 24) u30 30),Z5034,(R (R (R u22 Z1117 22) u24 24) u30 30),(R (R (R u22 Z1117 22) u24 24) u30 30)⟩,⟨Z2050,Z6444,Z2050,Z2050⟩,⟨(R u124 Z2987 124),(R (R Z7683 u24 24) u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z348,Z4448,Z348,Z348⟩,⟨(R u27 Z1361 27),(R Z5170 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2234 107),Z6961,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u107 Z545 107),Z4734,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1621 u91 91) u96 96),Z5341,(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7263 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z894 22),(R (R Z4916 u78 78) u112 112),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1939,(R Z5768 u96 96),Z1939,Z1939⟩,⟨(R u22 Z2754 22),(R (R Z7507 u24 24) u88 88),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4160 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,(R Z5065 u78 78),Z1254,Z1254⟩,⟨(R u56 Z2066 56),(R Z6596 u30 30),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7744,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z390,Z4546,Z390,Z390⟩,⟨(R u27 Z1421 27),Z5201,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7024,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3325⟩,⟨⟨Z599,(R Z4761 u78 78),Z599,Z599⟩,⟨Z1756,(R Z5392 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2517 113),(R (R (R Z7320 u16 16) u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3980 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z991,Z4946,Z991,Z991⟩,⟨Z1979,Z5805,Z1979,Z1979⟩,⟨(R u56 Z2841 56),Z7593,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z262,Z4202,Z262,Z262⟩,⟨Z1311,(R (R Z5117 u78 78) u96 96),Z1311,Z1311⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6818 u24 24) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u65 Z446 65),(R Z4582 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,Z5261,Z1500,Z1500⟩,⟨(R u109 Z2320 109),(R Z7178 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3393⟩,⟨⟨(R u45 Z628 45),Z4786,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u43 Z1789 43),(R Z5611 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),(R Z7349 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3677⟩⟩,⟨⟨⟨Z160,Z4048,Z160,Z160⟩,⟨Z1030,Z5010,Z1030,Z1030⟩,⟨Z2012,(R Z5868 u112 112),Z2012,Z2012⟩,⟨Z2946,(R (R (R Z7653 u24 24) u30 30) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z326 u23 23),Z4248,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1342,(R (R Z5148 u78 78) u96 96),Z1342,Z1342⟩,⟨(R u43 Z2212 43),(R Z6908 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z499,(R Z4656 u112 112),Z499,Z499⟩,⟨(R (R (R Z1571 u78 78) u86 86) u96 96),Z5283,(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96)⟩,⟨(R u45 Z2337 45),(R (R (R Z7229 u24 24) u30 30) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3454⟩,⟨⟨Z724,Z4858,Z724,Z724⟩,⟨Z1853,Z5652,Z1853,Z1853⟩,⟨(R u113 Z2614 113),(R Z7384 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z4896 u112 112),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1889,(R Z5746 u112 112),Z1889,Z1889⟩,⟨(R u113 Z2719 113),(R Z7444 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z187,Z4120,Z187,Z187⟩,⟨(R u87 Z1186 87),Z5040,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2054,(R (R Z6464 u24 24) u88 88),Z2054,Z2054⟩,⟨Z2992,Z7695,Z2992,Z2992⟩⟩,⟨⟨Z360,Z4466,Z360,Z360⟩,⟨(R u27 Z1366 27),(R Z5176 u78 78),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 Z2240 107),(R (R (R Z6973 u24 24) u30 30) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 Z3238 128)⟩,⟨⟨(R Z559 u91 91),Z4743,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5363 u96 96),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R Z7297 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z929,Z4924,Z929,Z929⟩,⟨Z1959,(R (R Z5774 u96 96) u112 112),Z1959,Z1959⟩,⟨(R (R Z2782 u86 86) u120 120),Z7517,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4166 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u27 Z1267 27),(R Z5071 u78 78),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2076,(R (R Z6719 u24 24) u88 88),Z2076,Z2076⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7755,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4554 u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1453,Z5207,Z1453,Z1453⟩,⟨(R u45 Z2300 45),(R Z7062 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3337⟩,⟨⟨Z606,(R Z4767 u78 78),Z606,Z606⟩,⟨Z1771,(R Z5410 u112 112),Z1771,Z1771⟩,⟨(R u113 Z2521 113),(R (R (R (R Z7334 u16 16) u24 24) u30 30) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4000,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z998,(R Z4981 u96 96),Z998,Z998⟩,⟨Z1984,(R Z5823 u112 112),Z1984,Z1984⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7636 u24 24) u88 88),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z269,(R Z4214 u96 96),Z269,Z269⟩,⟨Z1321,(R Z5121 u78 78),Z1321,Z1321⟩,⟨Z2176,(R (R Z6824 u24 24) u88 88),Z2176,Z2176⟩,(R u109 Z3137 109)⟩,⟨⟨Z460,Z4600,Z460,Z460⟩,⟨Z1509,Z5267,Z1509,Z1509⟩,⟨(R u109 Z2325 109),(R Z7185 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3410⟩,⟨⟨(R u109 Z657 109),Z4827,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1815 107),Z5618,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),(R Z7357 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3686⟩⟩,⟨⟨⟨Z167,Z4056,Z167,Z167⟩,⟨(R Z1038 u88 88),(R Z5014 u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2020,(R Z6234 u16 16),Z2020,Z2020⟩,⟨(R Z2968 u60 60),(R (R (R Z7657 u24 24) u30 30) u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z331,(R Z4274 u96 96),Z331,Z331⟩,⟨Z1347,(R (R (R Z5152 u78 78) u96 96) u112 112),Z1347,Z1347⟩,⟨(R u43 Z2221 43),(R Z6921 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z506 u78 78),(R Z4676 u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1576,(R Z5287 u112 112),Z1576,Z1576⟩,⟨(R u109 Z2361 109),(R (R Z7235 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3460⟩,⟨⟨(R Z749 u16 16),(R Z4862 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1862,(R Z5711 u96 96),Z1862,Z1862⟩,⟨Z2628,Z7400,Z2628,Z2628⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z755,Z4870,Z755,Z755⟩,⟨Z1873,Z5719,Z1873,Z1873⟩,⟨(R u124 Z2668 124),(R (R Z7424 u24 24) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z176,(R Z4082 u96 96),Z176,Z176⟩,⟨(R u87 Z1082 87),Z5022,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2041,(R (R Z6302 u24 24) u88 88),Z2041,Z2041⟩,⟨(R u124 Z2975 124),(R (R Z7673 u24 24) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4429 u96 96),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1353,(R Z5159 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2226 107),(R Z6928 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u128 Z3200 128)⟩,⟨⟨Z512,(R Z4702 u112 112),Z512,Z512⟩,⟨(R u27 Z1585 27),Z5296,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7248 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3467⟩⟩,⟨⟨⟨Z35,Z3849,Z35,Z35⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4908 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1905 45),(R Z5759 u96 96),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2734,(R Z7459 u30 30),Z2734,Z2734⟩⟩,⟨⟨Z192,(R Z4138 u78 78),Z192,Z192⟩,⟨(R u87 Z1192 87),(R Z5050 u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u56 Z2059 56),(R (R Z6476 u24 24) u88 88),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7702 u30 30),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4524,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u27 Z1385 27),(R (R Z5185 u78 78) u112 112),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u43 Z2246 43),(R Z6992 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3263⟩,⟨⟨(R Z588 u16 16),(R Z4751 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5374 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),(R Z7305 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z934 u86 86),Z4930,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1967,(R Z5788 u96 96),Z1967,Z1967⟩,⟨Z2787,(R (R Z7567 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z244,(R Z4182 u78 78),Z244,Z244⟩,⟨(R Z1302 u91 91),(R Z5080 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R (R Z2099 u112 112) u120 120),(R Z6775 u16 16),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z7776 u30 30),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4564 u96 96),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1466,Z5240,Z1466,Z1466⟩,⟨(R u45 Z2310 45),(R Z7128 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3359⟩,⟨⟨Z613,Z4775,Z613,Z613⟩,⟨Z1777,Z5602,Z1777,Z1777⟩,⟨(R u49 Z2528 49),(R (R (R Z7339 u16 16) u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3654⟩⟩,⟨⟨⟨Z141,(R Z4012 u96 96),Z141,Z141⟩,⟨Z1009,Z4990,Z1009,Z1009⟩,⟨Z1989,(R Z5838 u112 112),Z1989,Z1989⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R (R Z7643 u24 24) u30 30) u88 88),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z296 u86 86),Z4226,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1334,(R Z5139 u78 78),Z1334,Z1334⟩,⟨Z2201,(R Z6839 u30 30),Z2201,Z2201⟩,(R u109 Z3147 109)⟩,⟨⟨Z475,Z4626,Z475,Z475⟩,⟨Z1516,(R (R Z5272 u96 96) u112 112),Z1516,Z1516⟩,⟨(R u45 Z2330 45),(R Z7193 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3432⟩,⟨⟨(R Z665 u78 78),Z4837,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u107 Z1830 107),Z5631,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2579 49),(R (R Z7365 u16 16) u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z773,(R Z4878 u112 112),Z773,Z773⟩,⟨Z1879,(R Z5727 u112 112),Z1879,Z1879⟩,⟨(R u49 Z2682 49),(R (R Z7429 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z180,Z4092,Z180,Z180⟩,⟨(R u22 Z1102 22),Z5029,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2047,Z6336,Z2047,Z2047⟩,⟨(R u124 Z2984 124),(R (R Z7679 u24 24) u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u87 Z343 87),Z4438,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1357,(R Z5165 u78 78),Z1357,Z1357⟩,⟨(R u107 Z2230 107),(R Z6937 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3211⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4708 u112 112),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u87 Z1613 87),Z5302,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7257 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4913 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1925 109),(R (R Z5763 u96 96) u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2748 56),(R (R Z7502 u24 24) u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4150 u78 78) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5062 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u56 Z2063 56),Z6546,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7735 u30 30),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z384,(R Z4534 u112 112),Z384,Z384⟩,⟨(R u27 Z1416 27),Z5197,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u107 Z2270 107),(R Z7001 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3321⟩,⟨⟨Z592,(R (R Z4758 u78 78) u96 96),Z592,Z592⟩,⟨Z1749,(R Z5380 u96 96),Z1749,Z1749⟩,⟨(R u113 Z2514 113),(R Z7314 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3977 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z969 87),Z4936,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1973,Z5794,Z1973,Z1973⟩,⟨(R u87 Z2832 87),(R (R Z7573 u24 24) u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z256,Z4190,Z256,Z256⟩,⟨Z1307,(R Z5086 u78 78),Z1307,Z1307⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6794 u24 24) u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u45 Z3111 45),(R Z7785 u30 30),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4570 u96 96) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1494,Z5246,Z1494,Z1494⟩,⟨(R u109 Z2316 109),(R Z7174 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3385⟩,⟨⟨Z617,(R Z4779 u112 112),Z617,Z617⟩,⟨Z1781,(R Z5608 u96 96),Z1781,Z1781⟩,⟨(R u113 Z2549 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3670⟩⟩,⟨⟨⟨Z154,Z4042,Z154,Z154⟩,⟨Z1024,Z5005,Z1024,Z1024⟩,⟨Z1993,(R Z5855 u112 112),Z1993,Z1993⟩,⟨(R u113 Z2934 113),(R (R Z7649 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z300,(R Z4234 u112 112),Z300,Z300⟩,⟨Z1339,(R (R Z5143 u78 78) u112 112),Z1339,Z1339⟩,⟨Z2205,(R Z6851 u30 30),Z2205,Z2205⟩,Z3158⟩,⟨⟨Z488,Z4648,Z488,Z488⟩,⟨(R (R (R Z1566 u78 78) u86 86) u96 96),Z5278,(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96)⟩,⟨(R u45 Z2334 45),(R (R Z7215 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3439⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4853,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1849,Z5642,Z1849,Z1849⟩,⟨(R u113 Z2604 113),(R Z7377 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z808,(R Z4889 u112 112),Z808,Z808⟩,⟨Z1886,Z5741,Z1886,Z1886⟩,⟨(R u113 Z2713 113),(R Z7435 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z184,(R Z4104 u112 112),Z184,Z184⟩,⟨(R (R u22 Z1118 22) u24 24),Z5035,(R (R u22 Z1118 22) u24 24),(R (R u22 Z1118 22) u24 24)⟩,⟨Z2051,(R (R Z6450 u24 24) u88 88),Z2051,Z2051⟩,⟨(R u124 Z2988 124),(R (R Z7685 u24 24) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z353,(R Z4450 u112 112),Z353,Z353⟩,⟨(R u27 Z1362 27),(R Z5171 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2237 107),(R Z6962 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u107 Z547 107),Z4738,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z5342 u96 96),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7293 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,(R Z4919 u78 78),Z907,Z907⟩,⟨Z1943,(R (R Z5769 u96 96) u112 112),Z1943,Z1943⟩,⟨Z2768,(R (R Z7508 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z225 65),(R Z4162 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u27 Z1255 27),(R Z5066 u78 78),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2067,Z6606,Z2067,Z2067⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7745,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z392,Z4547,Z392,Z392⟩,⟨Z1424,Z5202,Z1424,Z1424⟩,⟨(R u107 Z2277 107),(R Z7037 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3326⟩,⟨⟨Z602,(R Z4762 u78 78),Z602,Z602⟩,⟨Z1768,Z5395,Z1768,Z1768⟩,⟨(R u113 Z2518 113),(R Z7328 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3982,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,(R Z4947 u112 112),Z992,Z992⟩,⟨Z1981,(R Z5810 u112 112),Z1981,Z1981⟩,⟨(R u56 Z2843 56),(R Z7601 u30 30),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u22 Z263 22),Z4204,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1315,(R Z5118 u78 78),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6819 u24 24) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u45 Z3124 45)⟩,⟨⟨(R u65 Z449 65),(R Z4584 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1503,Z5262,Z1503,Z1503⟩,⟨(R u109 Z2321 109),(R (R Z7179 u16 16) u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3395⟩,⟨⟨(R u45 Z631 45),Z4788,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u43 Z1792 43),(R (R Z5612 u96 96) u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2553 113),(R Z7351 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3680⟩⟩,⟨⟨⟨Z161,(R Z4050 u78 78),Z161,Z161⟩,⟨Z1031,Z5011,Z1031,Z1031⟩,⟨Z2015,(R Z6172 u16 16),Z2015,Z2015⟩,⟨Z2952,(R (R (R Z7654 u24 24) u30 30) u88 88),Z2952,Z2952⟩⟩,⟨⟨Z328,Z4252,Z328,Z328⟩,⟨Z1343,(R (R Z5149 u78 78) u96 96),Z1343,Z1343⟩,⟨(R u43 Z2213 43),(R Z6917 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z500,Z4668,Z500,Z500⟩,⟨Z1572,Z5284,Z1572,Z1572⟩,⟨(R u45 Z2338 45),(R (R Z7231 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3455⟩,⟨⟨(R Z746 u16 16),(R Z4859 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1856,(R Z5708 u96 96),Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R Z7388 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3831,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z4897 u112 112),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1890,(R Z5753 u96 96),Z1890,Z1890⟩,⟨(R u113 Z2720 113),Z7449,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z188,(R Z4122 u78 78),Z188,Z188⟩,⟨(R u87 Z1187 87),(R Z5042 u112 112),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u56 Z2055 56),(R (R Z6466 u24 24) u88 88),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2997,(R Z7697 u30 30),Z2997,Z2997⟩⟩,⟨⟨Z366,Z4468,Z366,Z366⟩,⟨(R u27 Z1367 27),(R Z5177 u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u107 Z2241 107),(R (R Z6975 u24 24) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u128 Z3239 128)⟩,⟨⟨Z565,Z4744,Z565,Z565⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5365,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z930 u86 86),Z4926,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1962,(R Z5777 u96 96),Z1962,Z1962⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z7522 u30 30),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4167 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1286,(R Z5075 u78 78),Z1286,Z1286⟩,⟨Z2079,(R Z6748 u16 16),Z2079,Z2079⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7764,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z401,(R Z4556 u96 96),Z401,Z401⟩,⟨(R u124 Z1454 124),Z5236,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2301 45),(R Z7066 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3339⟩,⟨⟨Z608,Z4768,Z608,Z608⟩,⟨Z1772,(R Z5411 u112 112),Z1772,Z1772⟩,⟨(R u49 Z2523 49),(R (R (R Z7335 u16 16) u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,Z4984,Z999,Z999⟩,⟨Z1985,Z5826,Z1985,Z1985⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7638 u24 24) u88 88),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z277,(R Z4216 u96 96),Z277,Z277⟩,⟨Z1322,(R (R Z5122 u78 78) u112 112),Z1322,Z1322⟩,⟨Z2177,(R (R Z6825 u24 24) u88 88),Z2177,Z2177⟩,(R u109 Z3139 109)⟩,⟨⟨Z465,Z4616,Z465,Z465⟩,⟨Z1510,(R Z5268 u96 96),Z1510,Z1510⟩,⟨(R u109 Z2326 109),(R Z7186 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3412⟩,⟨⟨(R u109 Z659 109),(R Z4828 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1818 107),(R Z5620 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),(R Z7358 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3688⟩⟩,⟨⟨⟨Z172,Z4070,Z172,Z172⟩,⟨(R Z1040 u88 88),(R Z5015 u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2021,(R Z6236 u16 16),Z2021,Z2021⟩,⟨(R Z2970 u60 60),(R (R (R Z7658 u24 24) u30 30) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4276 u96 96),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1348,(R (R Z5155 u78 78) u96 96),Z1348,Z1348⟩,⟨(R u43 Z2222 43),(R (R Z6923 u16 16) u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 Z3196 128)⟩,⟨⟨(R Z507 u78 78),Z4688,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1578 27),Z5290,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2363 109),(R (R Z7236 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3462⟩,⟨⟨Z750,(R (R Z4863 u96 96) u112 112),Z750,Z750⟩,⟨Z1863,(R (R Z5712 u96 96) u112 112),Z1863,Z1863⟩,⟨(R u56 Z2647 56),(R (R Z7411 u24 24) u88 88),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,(R Z4871 u112 112),Z758,Z758⟩,⟨Z1875,(R Z5720 u112 112),Z1875,Z1875⟩,⟨(R u124 Z2669 124),(R (R (R Z7425 u24 24) u30 30) u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z177,(R Z4083 u96 96),Z177,Z177⟩,⟨(R u87 Z1083 87),Z5023,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2043,(R (R Z6304 u24 24) u88 88),Z2043,Z2043⟩,⟨(R u124 Z2976 124),(R (R Z7674 u24 24) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4430 u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1354,(R (R Z5160 u78 78) u112 112),Z1354,Z1354⟩,⟨(R u107 Z2227 107),(R Z6930 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3202⟩,⟨⟨(R u43 Z519 43),(R Z4703 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1588,Z5297,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7253,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4910 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1913,(R Z5760 u96 96),Z1913,Z1913⟩,⟨(R u56 Z2745 56),Z7484,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z193,(R Z4140 u78 78),Z193,Z193⟩,⟨(R u87 Z1193 87),Z5056,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2060,(R (R Z6486 u24 24) u88 88),Z2060,Z2060⟩,⟨(R u43 (R u27 Z3019 27) 43),(R Z7703 u30 30),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩,⟨⟨Z380,Z4528,Z380,Z380⟩,⟨Z1413,(R (R Z5186 u78 78) u112 112),Z1413,Z1413⟩,⟨(R u43 Z2247 43),Z6994,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z589,(R Z4752 u78 78),Z589,Z589⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5375 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),(R (R (R Z7308 u16 16) u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,Z4931,Z936,Z936⟩,⟨Z1969,Z5789,Z1969,Z1969⟩,⟨(R u56 Z2795 56),(R (R Z7568 u24 24) u88 88),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z247,(R Z4184 u78 78),Z247,Z247⟩,⟨(R Z1304 u91 91),(R Z5081 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R (R Z2100 u112 112) u120 120),(R (R Z6781 u24 24) u88 88),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R u124 Z3102 124),(R Z7777 u30 30),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4566 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1489 u30 30),Z5241,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2311 45),Z7159,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3373⟩,⟨⟨Z614,Z4776,Z614,Z614⟩,⟨Z1778,(R Z5603 u112 112),Z1778,Z1778⟩,⟨(R u49 Z2529 49),(R (R (R Z7340 u16 16) u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3656⟩⟩,⟨⟨⟨Z148,Z4020,Z148,Z148⟩,⟨Z1017,(R Z5002 u96 96),Z1017,Z1017⟩,⟨Z1990,Z5841,Z1990,Z1990⟩,⟨(R u49 Z2902 49),(R (R Z7646 u24 24) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4228,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1335,(R Z5140 u78 78),Z1335,Z1335⟩,⟨Z2202,Z6843,Z2202,Z2202⟩,(R u109 Z3150 109)⟩,⟨⟨Z478,Z4628,Z478,Z478⟩,⟨Z1517,(R Z5275 u96 96),Z1517,Z1517⟩,⟨(R u45 Z2331 45),Z7200,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3433⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4849 u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1833,(R Z5633 u112 112),Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R (R Z7366 u16 16) u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z774,Z4883,Z774,Z774⟩,⟨Z1880,Z5732,Z1880,Z1880⟩,⟨(R u49 Z2700 49),(R (R Z7430 u24 24) u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z181,Z4096,Z181,Z181⟩,⟨(R u22 Z1105 22),Z5030,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2048,Z6344,Z2048,Z2048⟩,⟨(R u124 Z2985 124),(R (R Z7680 u24 24) u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u87 Z345 87),Z4444,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1358,(R Z5166 u78 78),Z1358,Z1358⟩,⟨(R u107 Z2232 107),(R (R Z6947 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3226⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4732,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1614,(R Z5305 u112 112),Z1614,Z1614⟩,⟨(R Z2456 u64 64),(R Z7258 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4914 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1931 109),(R Z5766 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 (R u22 Z2749 22) 56),(R (R (R Z7503 u24 24) u30 30) u88 88),(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4152 u78 78) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5063 u78 78) u96 96),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2064,Z6554,Z2064,Z2064⟩,⟨(R u107 Z3037 107),(R Z7737 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z386,(R Z4536 u112 112),Z386,Z386⟩,⟨(R u27 Z1418 27),(R Z5198 u96 96),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7005 u30 30),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3322⟩,⟨⟨Z594,(R Z4759 u78 78),Z594,Z594⟩,⟨Z1754,(R Z5381 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R Z7315 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3978 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z986 u91 91),Z4941,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1975,(R Z5797 u112 112),Z1975,Z1975⟩,⟨(R u87 Z2833 87),(R (R Z7574 u24 24) u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z258,Z4192,Z258,Z258⟩,⟨Z1309,(R Z5087 u78 78),Z1309,Z1309⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6795,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 Z3113 45),Z7828,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4571 u96 96) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1497,(R Z5258 u96 96),Z1497,Z1497⟩,⟨(R u109 Z2317 109),(R (R (R Z7176 u16 16) u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3388⟩,⟨⟨Z618,Z4782,Z618,Z618⟩,⟨Z1782,(R Z5609 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2550 113),(R Z7347 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3672⟩⟩,⟨⟨⟨Z158,Z4044,Z158,Z158⟩,⟨Z1025,Z5006,Z1025,Z1025⟩,⟨Z1994,(R Z5856 u112 112),Z1994,Z1994⟩,⟨(R u113 Z2937 113),(R (R Z7650 u24 24) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z309,(R Z4236 u112 112),Z309,Z309⟩,⟨Z1340,(R Z5146 u78 78),Z1340,Z1340⟩,⟨Z2206,(R Z6901 u16 16),Z2206,Z2206⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z489,Z4652,Z489,Z489⟩,⟨(R (R Z1568 u78 78) u96 96),Z5279,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u45 Z2335 45),(R (R Z7227 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3451⟩,⟨⟨(R Z696 u30 30),(R Z4854 u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1850,(R Z5645 u112 112),Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R Z7379 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3828,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z824 u78 78) u96 96),Z4892,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1887,Z5742,Z1887,Z1887⟩,⟨(R u113 Z2714 113),Z7439,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z185,Z4114,Z185,Z185⟩,⟨(R (R (R u22 Z1121 22) u24 24) u30 30),Z5036,(R (R (R u22 Z1121 22) u24 24) u30 30),(R (R (R u22 Z1121 22) u24 24) u30 30)⟩,⟨(R u56 Z2052 56),(R (R (R Z6458 u24 24) u30 30) u88 88),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2990,(R Z7688 u30 30),Z2990,Z2990⟩⟩,⟨⟨Z354,(R Z4452 u112 112),Z354,Z354⟩,⟨(R u27 Z1364 27),(R Z5172 u78 78),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u107 Z2238 107),(R (R Z6971 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u107 Z551 107),Z4740,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5347 u112 112),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7295 u16 16) u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z923,(R Z4920 u78 78),Z923,Z923⟩,⟨Z1955,(R Z5772 u96 96),Z1955,Z1955⟩,⟨Z2777,(R (R Z7510 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z226 65),(R Z4164 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u27 Z1257 27),(R Z5067 u78 78),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨(R u56 Z2068 56),Z6696,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7748,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z394,Z4548,Z394,Z394⟩,⟨Z1425,(R Z5203 u112 112),Z1425,Z1425⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R (R Z7056 u16 16) u24 24) u88 88),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3327⟩,⟨⟨Z603,(R (R Z4763 u78 78) u112 112),Z603,Z603⟩,⟨Z1769,(R Z5403 u112 112),Z1769,Z1769⟩,⟨(R u113 Z2519 113),(R (R (R Z7332 u16 16) u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3984,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,Z4951,Z993,Z993⟩,⟨Z1982,Z5817,Z1982,Z1982⟩,⟨(R u56 Z2846 56),(R (R Z7633 u24 24) u88 88),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z265,Z4210,Z265,Z265⟩,⟨Z1316,(R Z5119 u78 78),Z1316,Z1316⟩,⟨Z2155,(R (R (R Z6820 u24 24) u30 30) u88 88),Z2155,Z2155⟩,(R u45 Z3125 45)⟩,⟨⟨Z455,(R Z4586 u96 96),Z455,Z455⟩,⟨Z1506,(R Z5263 u112 112),Z1506,Z1506⟩,⟨(R u109 Z2323 109),(R Z7180 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3399⟩,⟨⟨(R u45 Z633 45),(R Z4789 u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u43 Z1801 43),(R Z5615 u96 96),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2554 113),(R (R Z7353 u16 16) u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3682⟩⟩,⟨⟨⟨Z164,(R Z4052 u78 78),Z164,Z164⟩,⟨(R Z1036 u88 88),(R Z5012 u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2017,(R (R Z6186 u24 24) u88 88),Z2017,Z2017⟩,⟨Z2963,(R (R (R Z7655 u24 24) u30 30) u88 88),Z2963,Z2963⟩⟩,⟨⟨(R u87 Z329 87),Z4270,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1344,(R (R Z5150 u78 78) u96 96),Z1344,Z1344⟩,⟨(R u43 Z2214 43),(R Z6918 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 Z3186 128)⟩,⟨⟨Z501,Z4672,Z501,Z501⟩,⟨(R u27 Z1573 27),Z5285,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2339 45),(R (R Z7233 u24 24) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3456⟩,⟨⟨(R Z747 u16 16),(R Z4860 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1858,(R Z5709 u96 96),Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R Z7393 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3842,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),Z4903,(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨(R u45 Z1892 45),(R Z5754 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),Z7451,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z189,(R Z4124 u78 78),Z189,Z189⟩,⟨(R u87 Z1188 87),Z5045,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2056,(R (R Z6470 u24 24) u88 88),Z2056,Z2056⟩,⟨Z2999,(R Z7698 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R Z375 u16 16),(R Z4514 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u27 Z1371 27),(R (R Z5178 u78 78) u112 112),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2242,(R (R Z6977 u24 24) u88 88),Z2242,Z2242⟩,(R u128 Z3241 128)⟩,⟨⟨Z579,Z4745,Z579,Z579⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5367,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),(R Z7301 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z931 u86 86),(R Z4927 u96 96),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1964,(R Z5778 u96 96),Z1964,Z1964⟩,⟨(R (R Z2784 u86 86) u120 120),(R Z7533 u30 30),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4168 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1287,(R Z5077 u78 78),Z1287,Z1287⟩,⟨Z2082,(R (R Z6752 u24 24) u88 88),Z2082,Z2082⟩,⟨(R u124 Z3093 124),(R Z7770 u30 30),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4558 u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u124 Z1455 124),(R Z5237 u96 96),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2306 45),(R (R Z7108 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3351⟩,⟨⟨Z609,Z4771,Z609,Z609⟩,⟨Z1774,(R Z5598 u96 96),Z1774,Z1774⟩,⟨(R u49 Z2524 49),(R (R (R Z7336 u16 16) u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1003,Z4985,Z1003,Z1003⟩,⟨Z1986,Z5827,Z1986,Z1986⟩,⟨(R u56 (R Z2863 u24 24) 56),(R (R Z7639 u24 24) u88 88),(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨Z286,Z4220,Z286,Z286⟩,⟨Z1323,(R Z5125 u78 78),Z1323,Z1323⟩,⟨Z2178,(R (R Z6827 u24 24) u88 88),Z2178,Z2178⟩,(R u109 Z3141 109)⟩,⟨⟨Z466,Z4618,Z466,Z466⟩,⟨Z1513,(R Z5269 u96 96),Z1513,Z1513⟩,⟨(R u109 Z2327 109),(R (R Z7190 u24 24) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3417⟩,⟨⟨(R u109 Z660 109),Z4831,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u107 Z1819 107),Z5624,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3708⟩⟩,⟨⟨⟨Z173,Z4078,Z173,Z173⟩,⟨(R Z1041 u88 88),(R (R Z5016 u96 96) u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2022,(R Z6269 u16 16),Z2022,Z2022⟩,⟨Z2971,(R (R Z7661 u24 24) u88 88),Z2971,Z2971⟩⟩,⟨⟨Z333,Z4292,Z333,Z333⟩,⟨Z1350,(R (R Z5156 u78 78) u96 96),Z1350,Z1350⟩,⟨(R u43 Z2223 43),(R Z6925 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z508 u78 78),Z4690,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1579 27),Z5291,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R (R Z2381 u78 78) u112 112),Z7238,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3463⟩,⟨⟨Z751,(R Z4866 u96 96),Z751,Z751⟩,⟨Z1864,(R Z5715 u96 96),Z1864,Z1864⟩,⟨(R Z2652 u60 60),Z7413,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z764,Z4876,Z764,Z764⟩,⟨Z1876,Z5723,Z1876,Z1876⟩,⟨(R u124 Z2674 124),(R (R Z7427 u24 24) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z178,(R Z4084 u96 96),Z178,Z178⟩,⟨(R Z1093 u86 86),(R Z5024 u112 112),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2044,Z6308,Z2044,Z2044⟩,⟨Z2979,(R (R Z7675 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z341,(R Z4431 u96 96),Z341,Z341⟩,⟨Z1355,(R Z5163 u78 78),Z1355,Z1355⟩,⟨(R u107 Z2228 107),(R (R Z6934 u24 24) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3204⟩,⟨⟨(R u43 Z521 43),(R Z4704 u112 112),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u27 Z1591 27),(R Z5298 u112 112),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7254,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4911 u78 78) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1918 109),(R Z5761 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2746 56),(R (R Z7489 u24 24) u88 88),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4146 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5057 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u56 Z2061 56),(R Z6500 u30 30),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7733 u30 30),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z381,Z4530,Z381,Z381⟩,⟨(R u27 Z1414 27),(R Z5192 u78 78),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u43 Z2249 43),Z6995,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R Z590 u16 16),(R Z4755 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1731,(R Z5376 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2512 113),(R Z7310 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3613⟩⟩,⟨⟨⟨Z87,Z3886,Z87,Z87⟩,⟨(R Z959 u23 23),(R Z4932 u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1970,Z5790,Z1970,Z1970⟩,⟨(R u87 Z2828 87),(R (R (R Z7569 u24 24) u30 30) u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z249,(R Z4186 u78 78),Z249,Z249⟩,⟨Z1305,(R Z5082 u78 78),Z1305,Z1305⟩,⟨(R (R Z2101 u112 112) u120 120),Z6782,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z3105,(R Z7782 u30 30),Z3105,Z3105⟩⟩,⟨⟨Z429,(R Z4568 u96 96),Z429,Z429⟩,⟨(R Z1490 u30 30),(R Z5242 u112 112),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2312 45),Z7160,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3375⟩,⟨⟨Z615,Z4777,Z615,Z615⟩,⟨Z1779,Z5606,Z1779,Z1779⟩,⟨(R u49 Z2530 49),(R (R (R Z7341 u16 16) u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3660⟩⟩,⟨⟨⟨Z150,(R Z4030 u112 112),Z150,Z150⟩,⟨Z1018,Z5003,Z1018,Z1018⟩,⟨Z1991,(R Z5845 u112 112),Z1991,Z1991⟩,⟨(R u113 Z2924 113),(R (R Z7647 u24 24) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4230,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1336,(R Z5141 u78 78),Z1336,Z1336⟩,⟨Z2203,(R Z6849 u30 30),Z2203,Z2203⟩,(R u109 Z3151 109)⟩,⟨⟨Z483,(R Z4632 u112 112),Z483,Z483⟩,⟨Z1518,(R Z5276 u96 96),Z1518,Z1518⟩,⟨(R u45 Z2332 45),(R (R Z7203 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3434⟩,⟨⟨(R Z693 u16 16),Z4851,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1837,Z5636,Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R (R Z7368 u16 16) u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z775,(R Z4884 u112 112),Z775,Z775⟩,⟨Z1884,(R Z5733 u112 112),Z1884,Z1884⟩,⟨(R u113 Z2708 113),(R (R Z7432 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z182,Z4100,Z182,Z182⟩,⟨(R u22 Z1114 22),(R Z5031 u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2049,Z6378,Z2049,Z2049⟩,⟨(R u124 Z2986 124),(R (R Z7682 u24 24) u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u87 Z346 87),Z4446,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1359,(R (R Z5167 u78 78) u112 112),Z1359,Z1359⟩,⟨(R u107 Z2233 107),(R (R Z6959 u24 24) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u107 Z542 107),(R Z4733 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1618 87),(R Z5306 u112 112),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2457 u16 16),(R Z7259 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,(R Z4915 u78 78),Z883,Z883⟩,⟨(R u109 Z1936 109),(R Z5767 u96 96),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u56 (R u22 Z2750 22) 56),(R (R Z7506 u24 24) u88 88),(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4156 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5064 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u56 Z2065 56),Z6556,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u107 Z3042 107),(R Z7739 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z388,Z4545,Z388,Z388⟩,⟨(R u27 Z1419 27),Z5200,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u107 Z2272 107),Z7010,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3324⟩,⟨⟨Z596,(R Z4760 u78 78),Z596,Z596⟩,⟨Z1755,Z5391,Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R Z7316 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3979 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,(R Z4942 u96 96),Z989,Z989⟩,⟨Z1976,(R Z5802 u112 112),Z1976,Z1976⟩,⟨(R Z2834 u120 120),(R (R Z7576 u24 24) u88 88),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u22 Z261 22),Z4201,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1310,(R Z5116 u78 78),Z1310,Z1310⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6806 u24 24) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u65 Z443 65),(R (R Z4572 u96 96) u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1498,Z5260,Z1498,Z1498⟩,⟨(R u109 Z2319 109),(R Z7177 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3392⟩,⟨⟨(R u45 Z622 45),Z4783,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1784,(R Z5610 u96 96),Z1784,Z1784⟩,⟨(R u113 Z2551 113),(R Z7348 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3675⟩⟩,⟨⟨⟨Z159,Z4046,Z159,Z159⟩,⟨Z1029,(R Z5007 u112 112),Z1029,Z1029⟩,⟨Z1995,Z5862,Z1995,Z1995⟩,⟨Z2942,(R (R (R Z7652 u24 24) u30 30) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z321 u23 23),Z4246,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1341,(R Z5147 u78 78),Z1341,Z1341⟩,⟨(R u43 Z2210 43),(R (R Z6905 u24 24) u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z495,(R Z4654 u112 112),Z495,Z495⟩,⟨(R (R (R Z1569 u78 78) u86 86) u96 96),(R Z5280 u112 112),(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96)⟩,⟨(R u45 Z2336 45),(R (R Z7228 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3452⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4857,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1852,(R Z5646 u112 112),Z1852,Z1852⟩,⟨(R u113 Z2613 113),(R Z7383 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z825 u78 78) u112 112),Z4893,(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1888,(R Z5745 u112 112),Z1888,Z1888⟩,⟨(R u113 Z2718 113),Z7442,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z186,Z4116,Z186,Z186⟩,⟨(R u87 Z1185 87),(R Z5037 u112 112),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2053,(R (R (R Z6460 u24 24) u30 30) u88 88),Z2053,Z2053⟩,⟨Z2991,Z7693,Z2991,Z2991⟩⟩,⟨⟨Z357,Z4464,Z357,Z357⟩,⟨(R u27 Z1365 27),(R (R Z5173 u78 78) u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2239 107),(R (R Z6972 u24 24) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3237⟩,⟨⟨(R u107 Z556 107),(R Z4741 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5350,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2496 49),(R Z7296 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z924,Z4921,Z924,Z924⟩,⟨Z1956,(R Z5773 u96 96),Z1956,Z1956⟩,⟨(R Z2781 u120 120),(R Z7513 u30 30),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4165 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u27 Z1266 27),(R (R Z5068 u78 78) u112 112),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R u56 Z2069 56),(R Z6715 u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7750,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z397,Z4552,Z397,Z397⟩,⟨Z1430,Z5206,Z1430,Z1430⟩,⟨(R u45 Z2299 45),(R Z7061 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3328⟩,⟨⟨Z605,(R Z4766 u78 78),Z605,Z605⟩,⟨Z1770,Z5406,Z1770,Z1770⟩,⟨(R u113 Z2520 113),(R (R (R Z7333 u16 16) u24 24) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3998,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z997,Z4980,Z997,Z997⟩,⟨Z1983,(R Z5818 u112 112),Z1983,Z1983⟩,⟨(R u56 Z2852 56),(R (R (R Z7634 u24 24) u30 30) u88 88),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u22 Z267 22),Z4212,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1317,(R Z5120 u78 78),Z1317,Z1317⟩,⟨Z2175,(R (R Z6823 u24 24) u88 88),Z2175,Z2175⟩,(R u109 Z3134 109)⟩,⟨⟨Z459,(R Z4588 u96 96),Z459,Z459⟩,⟨Z1507,Z5266,Z1507,Z1507⟩,⟨(R u109 Z2324 109),(R Z7184 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3403⟩,⟨⟨(R u45 Z634 45),Z4797,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u43 Z1802 43),(R Z5616 u96 96),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2555 113),(R Z7356 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3684⟩⟩,⟨⟨⟨Z166,Z4054,Z166,Z166⟩,⟨(R Z1037 u88 88),(R Z5013 u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2018,Z6194,Z2018,Z2018⟩,⟨Z2965,(R (R (R Z7656 u24 24) u30 30) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z330,Z4272,Z330,Z330⟩,⟨Z1345,(R (R Z5151 u78 78) u96 96),Z1345,Z1345⟩,⟨(R u43 Z2216 43),(R (R (R Z6920 u16 16) u24 24) u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u128 Z3188 128)⟩,⟨⟨Z505,(R Z4674 u112 112),Z505,Z505⟩,⟨Z1575,Z5286,Z1575,Z1575⟩,⟨(R u109 Z2360 109),(R (R Z7234 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3458⟩,⟨⟨(R Z748 u16 16),(R Z4861 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1859,(R Z5710 u96 96),Z1859,Z1859⟩,⟨Z2626,(R (R Z7399 u24 24) u88 88),Z2626,Z2626⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4904 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1899 45),(R Z5755 u96 96),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2726 113),(R Z7455 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z190,(R Z4126 u78 78),Z190,Z190⟩,⟨(R u87 Z1189 87),Z5046,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u56 Z2057 56),(R (R Z6472 u24 24) u88 88),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u43 Z3011 43),(R Z7699 u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4516 u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u27 Z1383 27),(R Z5181 u78 78),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u43 Z2243 43),(R (R Z6978 u24 24) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u128 Z3242 128)⟩,⟨⟨(R Z586 u16 16),(R Z4746 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5368 u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2508 113),(R Z7302 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z932 u86 86),Z4928,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1965,(R (R Z5781 u96 96) u112 112),Z1965,Z1965⟩,⟨(R Z2785 u86 86),(R Z7535 u30 30),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4170 u78 78) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1290,(R (R Z5078 u78 78) u96 96),Z1290,Z1290⟩,⟨Z2088,(R (R (R Z6767 u16 16) u24 24) u88 88),Z2088,Z2088⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7772 u30 30),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4560 u96 96),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u124 Z1459 124),Z5238,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2307 45),(R (R (R Z7109 u24 24) u30 30) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3352⟩,⟨⟨Z610,Z4773,Z610,Z610⟩,⟨Z1775,Z5600,Z1775,Z1775⟩,⟨(R u49 Z2525 49),(R (R (R Z7337 u16 16) u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4010 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1004,(R Z4986 u112 112),Z1004,Z1004⟩,⟨Z1987,(R Z5830 u112 112),Z1987,Z1987⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7640 u24 24) u88 88),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4222,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1327,(R Z5126 u78 78),Z1327,Z1327⟩,⟨Z2195,(R Z6830 u30 30),Z2195,Z2195⟩,(R u109 Z3143 109)⟩,⟨⟨Z471,Z4620,Z471,Z471⟩,⟨Z1514,(R Z5270 u96 96),Z1514,Z1514⟩,⟨(R u109 Z2328 109),Z7191,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3418⟩,⟨⟨(R u109 Z663 109),(R Z4833 u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u107 Z1827 107),Z5625,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,(R (R Z7363 u16 16) u30 30),Z2575,Z2575⟩,Z3710⟩⟩,⟨⟨⟨Z174,Z4080,Z174,Z174⟩,⟨Z1042,(R Z5019 u96 96),Z1042,Z1042⟩,⟨Z2029,(R Z6278 u16 16),Z2029,Z2029⟩,⟨(R Z2972 u60 60),(R (R Z7669 u24 24) u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4294 u112 112),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1351,(R Z5157 u78 78),Z1351,Z1351⟩,⟨(R u43 Z2224 43),(R Z6926 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 Z3198 128)⟩,⟨⟨(R Z510 u78 78),Z4692,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1582,Z5292,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7239 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3464⟩,⟨⟨Z752,(R Z4867 u96 96),Z752,Z752⟩,⟨Z1866,(R Z5716 u96 96),Z1866,Z1866⟩,⟨(R u124 Z2662 124),(R Z7414 u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34106 ok34106)
