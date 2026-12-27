import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s32338 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 57349) (lf 57349)) (node (lf 123705863954577) (lf 109961766567966) (lf 123705863954577) (lf 123705863954577)) (node (lf 125908377215173) (lf 1062972120760156228) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 140753058463824) (lf 1990885) (lf 1990885))) (node (node (lf 9740205138888510980100) (lf 3293521) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611234443) (lf 139651399532616) (lf 11611234443) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 1153055654153191432) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 15638241481)) (node (node (lf 13892722831) (lf 3383707) (lf 13892722831) (lf 13892722831)) (node (lf 7852204085) (lf 1080969471739166784) (lf 7852204085) (lf 7852204085)) (node (lf 102762089264516544363790356) (lf 9003056024455457079316) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13577312605488510992464)) (node (node (lf 10268893331) (lf 100065222246416) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 14161281104) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 9003056034351061729318) (lf 680011) (lf 680011)) (lf 1007733))) (node (node (node (lf 1597575) (lf 3244331) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 15033794656) (lf 1351843) (lf 1351843)) (node (lf 13893165191) (lf 140753462091886) (lf 13893165191) (lf 13893165191)) (lf 7047258181)) (node (node (lf 13490069641) (lf 3318163) (lf 13490069641) (lf 13490069641)) (node (lf 11476983951) (lf 131956428636256) (lf 11476983951) (lf 11476983951)) (node (lf 1695823) (lf 1098955282677628940) (lf 1695823) (lf 1695823)) (lf 7315742797)) (node (node (lf 44533509398541) (lf 1409187) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702591025301) (lf 1004393985495842824) (lf 134702591025301) (lf 134702591025301)) (node (lf 729159) (lf 130852622024752) (lf 729159) (lf 729159)) (lf 16443662515)) (node (node (lf 10330573011789929414664) (lf 7822257235954015617040) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362559541) (lf 1071979317867429924) (lf 4362559541) (lf 4362559541)) (node (lf 1728667) (lf 1071957873766367280) (lf 1728667) (lf 1728667)) (lf 141304358904033))) (node (node (node (lf 4630683653) (lf 3178809) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 105565330604086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 87970057682952) (lf 110514274869385) (lf 110514274869385)) (lf 15369543845)) (node (node (lf 11476787339) (lf 3309929) (lf 11476787339) (lf 11476787339)) (node (lf 1369155863667154960) (lf 1080962878159061044) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 53331750412365) (lf 882783597659455502) (lf 53331750412365) (lf 53331750412365)) (lf 69826572574823)) (node (node (lf 10403094675) (lf 13422362659) (lf 10403094675) (lf 10403094675)) (node (lf 93696104703966975552176150) (lf 122604942131212) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728711) (lf 130852622024784) (lf 1728711) (lf 1728711)) (lf 134706416615604)) (node (node (lf 119307817394313) (lf 100065759117336) (lf 119307817394313) (lf 119307817394313)) (node (lf 12550856863) (lf 1004403883382341674) (lf 12550856863) (lf 12550856863)) (node (lf 794719) (lf 1099008059235991600) (lf 794719) (lf 794719)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 3342661) (lf 2617368583) (lf 2617368583)) (node (lf 15637733513) (lf 12483231802) (lf 15637733513) (lf 15637733513)) (node (lf 13893214411) (lf 801715505831755784) (lf 13893214411) (lf 13893214411)) (lf 16040911015)) (node (node (lf 918813498284261508) (lf 3252619) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133603213631667) (lf 7822257256844736544822) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750363153) (lf 828743699055116308) (lf 53331750363153) (lf 53331750363153)) (lf 140203773452495)) (node (node (lf 117110136283283) (lf 918841536971112478) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136309) (lf 140752454795278) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120967257) (lf 9002812838871671652388) (lf 8120967257) (lf 8120967257)) (lf 13872496543863466164312)) (node (node (lf 12550627467) (lf 8264952076524132401176) (lf 12550627467) (lf 12550627467)) (node (lf 141300197695649) (lf 127557509644336) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345441441) (lf 8707908139066776682552) (lf 141302345441441) (lf 141302345441441)) (lf 3293455)))) (node (node (node (node (lf 155655) (lf 3195173) (lf 155655) (lf 155655)) (node (lf 123708011454617) (lf 123155906297886) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172896167502018) (lf 129757338239056) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 1099009158747635792) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432583) (lf 3473749) (lf 84122371432583) (lf 84122371432583)) (node (lf 8633913990596238000266) (lf 131955086458956) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886871749) (lf 1152999579327774732) (lf 130305886871749) (lf 130305886871749)) (lf 7449976939)) (node (node (lf 13892706439) (lf 3506559) (lf 13892706439) (lf 13892706439)) (node (lf 3557072917) (lf 8265069196502723313736) (lf 3557072917) (lf 3557072917)) (node (lf 119311307415701) (lf 1153055654958497812) (lf 119311307415701) (lf 119311307415701)) (lf 141303419363561)) (node (node (lf 10671546515) (lf 112159850332176) (lf 10671546515) (lf 10671546515)) (node (lf 864792845495992472) (lf 130856850292846) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 614427) (lf 8560172049193664806954) (lf 614427) (lf 614427)) (lf 14093884496544902529118))) (node (node (node (lf 1335443) (lf 3244337) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 100067638165556) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 6789032397843495747592) (lf 40136939708425) (lf 40136939708425)) (lf 7852564549)) (node (node (lf 1006739467) (lf 3473761) (lf 1006739467) (lf 1006739467)) (node (lf 16040419471) (lf 139654083887216) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644900102929465414) (lf 666610815545278478) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507057873069)) (node (node (lf 88520417992845) (lf 12080144436) (lf 88520417992845) (lf 88520417992845)) (node (lf 1098979476296319124) (lf 116007604191240) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 679959) (lf 1098976176351641650) (lf 679959) (lf 679959)) (lf 9224480056519836713138)) (node (node (lf 10330573028832560971784) (lf 8265042144118633463824) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 173727132631092) (lf 122606686961702) (lf 173727132631092) (lf 173727132631092)) (node (lf 1810525) (lf 1098986069003108400) (lf 1810525) (lf 1810525)) (lf 141304291786976))) (node (node (node (lf 11074084997) (lf 3244349) (lf 11074084997) (lf 11074084997)) (node (lf 1324114368157466630) (lf 116560447045686) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128106595131529) (lf 738665111048454152) (lf 128106595131529) (lf 128106595131529)) (lf 7047274567)) (node (node (lf 1155085) (lf 3162479) (lf 1155085) (lf 1155085)) (node (lf 92484965266054652776169490) (lf 102266125090874) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62127843434569) (lf 828750302298963988) (lf 62127843434569) (lf 62127843434569)) (lf 13503584177088541573198)) (node (node (lf 12013756563) (lf 13826023502) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 1099000914021089292) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023647) (lf 140753058922600) (lf 2023647) (lf 2023647)) (lf 134705476960436)) (node (node (lf 7969822190145161576596) (lf 112160387203096) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114292383) (lf 122606955659306) (lf 17114292383) (lf 17114292383)) (node (lf 1843423) (lf 828760193340211250) (lf 1843423) (lf 1843423)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3424585) (lf 9597689991) (lf 9597689991)) (node (lf 15637880969) (lf 113262583201856) (lf 15637880969) (lf 15637880969)) (node (lf 13893197963) (lf 8707691939896383438856) (lf 13893197963) (lf 13893197963)) (lf 66528037642343)) (node (node (lf 918828891648401540) (lf 3449251) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8929061901273753084066) (lf 9371810780636921724982) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 101553901350691461164236816) (lf 801722102901522452) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 9372026984762366017742)) (node (node (lf 117110136283269) (lf 954862082686615587) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542169) (lf 950360686377500692) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120901657) (lf 882795692287361060) (lf 8120901657) (lf 8120901657)) (lf 13872496542763149099064)) (node (node (lf 1288081172555055126) (lf 8264979098121896673304) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 1614019) (lf 134154579509296) (lf 1614019) (lf 1614019)) (node (lf 1153045214564941984) (lf 1153055657374416952) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277077)))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 1106053) (lf 1106053)) (node (lf 1008911880453079192) (lf 12081004596) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670172895966150788) (lf 17181696080) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 1153051262549065832) (lf 1925283) (lf 1925283))) (node (node (lf 13490004103) (lf 3408215) (lf 13490004103) (lf 13490004103)) (node (lf 130303739076749) (lf 123159127523406) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 738667310071709708) (lf 121509793800333) (lf 121509793800333)) (lf 16846266603)) (node (node (lf 9346855575561) (lf 13087408144) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 8855365009061525962828) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206549) (lf 140748495519780) (lf 134705007206549) (lf 134705007206549)) (lf 132507124990184)) (node (node (lf 12282159239) (lf 139647641436176) (lf 12282159239) (lf 12282159239)) (node (lf 12550824107) (lf 1004393987374891044) (lf 12550824107) (lf 12550824107)) (node (lf 1810635) (lf 1153052357899960362) (lf 1810635) (lf 1810635)) (lf 14093884496544902529118))) (node (node (node (lf 872488965) (lf 3227955) (lf 872488965) (lf 872488965)) (node (lf 10773348927598900822020) (lf 112162266251316) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120437257) (lf 639585917098639368) (lf 44535120437257) (lf 44535120437257)) (lf 16443580645)) (node (node (lf 2885804043) (lf 3162467) (lf 2885804043) (lf 2885804043)) (node (lf 1958031) (lf 918828892587393054) (lf 1958031) (lf 1958031)) (node (lf 100949364644899552838074382) (lf 140748226936846) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 130307497500845)) (node (node (lf 79724123619464) (lf 13087719478) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772796967) (lf 1062972116733624328) (lf 31339772796967) (lf 31339772796967)) (node (lf 581655) (lf 1098979474886524984) (lf 581655) (lf 581655)) (lf 8121131093)) (node (node (lf 88520954929289) (lf 8855355968876922372112) (lf 88520954929289) (lf 88520954929289)) (node (lf 17114341563) (lf 1044957720237375526) (lf 17114341563) (lf 17114341563)) (node (lf 6241820749) (lf 130849266335792) (lf 6241820749) (lf 6241820749)) (lf 141303352131776))) (node (node (node (lf 13221601413) (lf 3440961) (lf 13221601413) (lf 13221601413)) (node (lf 1892519) (lf 139650191573046) (lf 1892519) (lf 1892519)) (node (lf 1044945627757707400) (lf 7231889363602151653384) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7986798631)) (node (node (lf 1207006482449645572) (lf 3375473) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 92487031319406406267060242) (lf 819754096281436212) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 62127843434513) (lf 6567779561946705330196) (lf 62127843434513) (lf 62127843434513)) (lf 140203907735783)) (node (node (lf 46730922074117) (lf 15033983072) (lf 46730922074117) (lf 46730922074117)) (node (lf 12416639127) (lf 950352989393338382) (lf 12416639127) (lf 12416639127)) (node (lf 2023575) (lf 140753461575790) (lf 2023575) (lf 2023575)) (lf 8523800631)) (node (node (lf 1269787) (lf 131951596797976) (lf 1269787) (lf 1269787)) (node (lf 2089119) (lf 1071972721200316458) (lf 2089119) (lf 2089119)) (node (lf 1843297) (lf 1153049059901898802) (lf 1843297) (lf 1843297)) (lf 3293449))) (node (node (node (lf 10134610055) (lf 3440973) (lf 10134610055) (lf 10134610055)) (node (lf 127555698213000) (lf 12885884992) (lf 127555698213000) (lf 127555698213000)) (node (lf 59928551710789) (lf 882780299124572168) (lf 59928551710789) (lf 59928551710789)) (lf 13282160193960349040712)) (node (node (lf 9961376916589078724614) (lf 3187075) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1482805) (lf 9371810782835944980538) (lf 1482805) (lf 1482805)) (node (lf 679955) (lf 9002839851673342902292) (lf 679955) (lf 679955)) (lf 62129856946225)) (node (node (lf 7822230218758660702340) (lf 1008906378532012067) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11511056563710617616408) (lf 1098994317488193556) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15101272265) (lf 140748494864420) (lf 15101272265) (lf 15101272265)) (lf 1007675)) (node (node (lf 10805829787) (lf 864774699392434200) (lf 10805829787) (lf 10805829787)) (node (lf 46734412161093) (lf 1004410480989077554) (lf 46734412161093) (lf 46734412161093)) (node (lf 942181) (lf 140750642348100) (lf 942181) (lf 942181)) (lf 3408153)))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 13423181896) (lf 303139) (lf 303139)) (node (lf 13893181639) (lf 1099005867393450088) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 1153052362329145452) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370117) (lf 3391835) (lf 110511187370117) (lf 110511187370117)) (node (lf 129753983303820) (lf 123159530176596) (lf 129753983303820) (lf 129753983303820)) (node (lf 990904631520952460) (lf 140746883989516) (lf 990904631520952460) (lf 990904631520952460)) (lf 16846250155)) (node (node (lf 44531361898505) (lf 10939990040) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573477) (lf 116009886015530) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406036) (lf 140748898172970) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1990771)) (node (node (lf 31337759301641) (lf 8855247882485865283600) (lf 31337759301641) (lf 31337759301641)) (node (lf 16845856939) (lf 116009483239460) (lf 16845856939) (lf 16845856939)) (node (lf 2056415) (lf 882806686598234160) (lf 2056415) (lf 2056415)) (lf 17249067255))) (node (node (node (lf 1409392645) (lf 3408183) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 131953475846196) (lf 12148056197) (lf 12148056197)) (node (lf 99135164195684672269221896) (lf 666607517010395144) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906676933)) (node (node (lf 10403029131) (lf 3342691) (lf 10403029131) (lf 10403029131)) (node (lf 167133284139057) (lf 819754099771097140) (lf 167133284139057) (lf 167133284139057)) (node (lf 1071978770998050958) (lf 78070694674446) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1067481769849749676)) (node (node (lf 1204243) (lf 12885426211) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 1004384090159480844) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827033) (lf 1098986071956291652) (lf 1827033) (lf 1827033)) (lf 112434528969722038816768052)) (node (node (lf 119307817394325) (lf 8855446040869469945872) (lf 119307817394325) (lf 119307817394325)) (node (lf 1581215) (lf 116009885630506) (lf 1581215) (lf 1581215)) (node (lf 15101305037) (lf 1071984262045827120) (lf 15101305037) (lf 15101305037)) (lf 3219847))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 11208532105) (lf 113262180548666) (lf 11208532105) (lf 11208532105)) (node (lf 1663051) (lf 74772159791112) (lf 1663051) (lf 1663051)) (lf 15638257863)) (node (node (lf 95117487743109) (lf 3482023) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816485367955) (lf 8855301945472603127860) (lf 102816485367955) (lf 102816485367955)) (node (lf 62128917192781) (lf 9002749779680795328532) (lf 62128917192781) (lf 62128917192781)) (lf 17114734831)) (node (node (lf 10182981059645083369476) (lf 983107) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076626847213796245654) (lf 122605076611086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 90165322580004) (lf 5973385289) (lf 5973385289)) (lf 17114783927)) (node (node (lf 10671579283) (lf 1008900884732313624) (lf 10671579283) (lf 10671579283)) (node (lf 175926222979120) (lf 140751649718314) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401457348688) (lf 1062950674377605176) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244301))) (node (node (node (lf 7305658333200028598407) (lf 3440975) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1342104577679573002) (lf 116561655005256) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 59928820162573) (lf 1098953083654373384) (lf 59928820162573) (lf 59928820162573)) (lf 132506789404873)) (node (node (lf 9731956871) (lf 3416479) (lf 9731956871) (lf 9731956871)) (node (lf 7852171315) (lf 8855364999165921312826) (lf 7852171315) (lf 7852171315)) (node (lf 1728659) (lf 1044916484390387732) (lf 1728659) (lf 1728659)) (lf 62129722695761)) (node (node (lf 2080579607) (lf 83572547584016) (lf 2080579607) (lf 2080579607)) (node (lf 101717107974297) (lf 10738098224) (lf 101717107974297) (lf 101717107974297)) (node (lf 761931) (lf 91264834207782) (lf 761931) (lf 761931)) (lf 17114816699)) (node (node (lf 88521357598865) (lf 98966650126366) (lf 88521357598865) (lf 88521357598865)) (node (lf 97926681115941660810297348) (lf 122607895183416) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876611) (lf 1153055658179723332) (lf 876611) (lf 876611)) (lf 3522841))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 90117) (lf 90117)) (node (lf 123708011454623) (lf 112160789856286) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853765) (lf 1099000917779185732) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 1071986461069115472) (lf 1876163) (lf 1876163))) (node (node (lf 9740205143286557491204) (lf 3375445) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15772000427) (lf 113263388508236) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 720654015100207116) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16175145161)) (node (node (lf 10671480971) (lf 3408255) (lf 10671480971) (lf 10671480971)) (node (lf 31339638464533) (lf 7600977402648716738632) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 1153049057888632852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13577312604388730732592)) (node (node (lf 10671562903) (lf 102264245534736) (lf 10671562903) (lf 10671562903)) (node (lf 106115288703129) (lf 10738196560) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007699) (lf 1153052357631524902) (lf 1007699) (lf 1007699)) (lf 958573))) (node (node (node (lf 1204363) (lf 3326251) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 16107536496) (lf 1368227) (lf 1368227)) (node (lf 8486430125394151096454) (lf 5239505895649074839560) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7047258149)) (node (node (lf 13490135177) (lf 3375457) (lf 13490135177) (lf 13490135177)) (node (lf 16040419495) (lf 15033368672) (lf 16040419495) (lf 16040419495)) (node (lf 61028331806735) (lf 140746884251660) (lf 61028331806735) (lf 61028331806735)) (lf 7584194637)) (node (node (lf 44533509398537) (lf 1597612) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322458773) (lf 950352988990685192) (lf 134702322458773) (lf 134702322458773)) (node (lf 974937) (lf 134151156957232) (lf 974937) (lf 974937)) (lf 16846348531)) (node (node (lf 10330573028832560988180) (lf 8855274904083629555728) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 532539) (lf 140752454975524) (lf 532539) (lf 532539)) (node (lf 2056395) (lf 1098979471933243440) (lf 2056395) (lf 2056395)) (lf 141304358904001))) (node (node (node (lf 4630814725) (lf 3277113) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 109963377180726) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 1098966279136378888) (lf 128106595147913) (lf 128106595147913)) (lf 1892455)) (node (node (lf 11476885643) (lf 3342697) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1144013272942362676) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 1098956382189256718) (lf 62127843434573) (lf 62127843434573)) (lf 69826572574799)) (node (node (lf 12013707411) (lf 13423370312) (lf 12013707411) (lf 12013707411)) (node (lf 11437512781245968597014) (lf 1004410478438940684) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 2023635) (lf 134151156957264) (lf 2023635) (lf 2023635)) (lf 134706416484532)) (node (node (lf 119309428072601) (lf 102264782405656) (lf 119309428072601) (lf 119309428072601)) (node (lf 17114292407) (lf 950367284923760682) (lf 17114292407) (lf 17114292407)) (node (lf 778319) (lf 140753326932016) (lf 778319) (lf 778319)) (lf 3350935))) (node (node (node (lf 4764852231) (lf 3293511) (lf 4764852231) (lf 4764852231)) (node (lf 12416491657) (lf 139650460008506) (lf 12416491657) (lf 12416491657)) (node (lf 15772262603) (lf 7231952413996934955016) (lf 15772262603) (lf 15772262603)) (lf 15503777959)) (node (node (lf 7527046280383705464964) (lf 3375481) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 133602945163411) (lf 8855274924974350483510) (lf 133602945163411) (lf 133602945163411)) (node (lf 62127843385361) (lf 1098959680723877908) (lf 62127843385361) (lf 62127843385361)) (lf 17114718439)) (node (node (lf 99516071190661) (lf 954870333990141982) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558553) (lf 950352989795991572) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288921) (lf 1153019372147982372) (lf 6510288921) (lf 6510288921)) (lf 13872496543863466164280)) (node (node (lf 837756402512576650) (lf 810731503863889944) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140750441873568) (lf 129757338239024) (lf 140750441873568) (lf 140750441873568)) (node (lf 1153045214564942040) (lf 1153049060304551992) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375377)))) (node (node (node (node (lf 548871) (lf 3227941) (lf 548871) (lf 548871)) (node (lf 123708011454609) (lf 131951999451166) (lf 123708011454609) (lf 123708011454609)) (node (lf 7822338331541218279556) (lf 130856849883216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 140753461166160) (lf 1892547) (lf 1892547))) (node (node (lf 9731907719) (lf 3490133) (lf 9731907719) (lf 9731907719)) (node (lf 95119232770189) (lf 13691191372) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 87970325856268) (lf 112713566560397) (lf 112713566560397)) (lf 7315742763)) (node (node (lf 13892837519) (lf 3539327) (lf 13892837519) (lf 13892837519)) (node (lf 7852171301) (lf 8855365006862502707272) (lf 7852171301) (lf 7852171301)) (node (lf 134704738771093) (lf 801730904363253796) (lf 134704738771093) (lf 134704738771093)) (lf 141303419347177)) (node (node (lf 12282159251) (lf 116557896908816) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 17181179987) (lf 1531963) (lf 1531963)) (node (lf 1007643) (lf 1044928579018293290) (lf 1007643) (lf 1007643)) (lf 1720444884832141406))) (node (node (node (lf 1597587) (lf 3309873) (lf 1597587) (lf 1597587)) (node (lf 1315079680977813508) (lf 102266661453876) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 57729796874311) (lf 630578719991365640) (lf 57729796874311) (lf 57729796874311)) (lf 7852564517)) (node (node (lf 1812045835) (lf 3490145) (lf 1812045835) (lf 1812045835)) (node (lf 1368207) (lf 17046683768) (lf 1368207) (lf 1368207)) (node (lf 100948774286038799349235726) (lf 87970460073998) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 130307900154029)) (node (node (lf 88520417992841) (lf 13087703092) (lf 88520417992841) (lf 88520417992841)) (node (lf 1098977826827436180) (lf 74773166686216) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778311) (lf 140749435043890) (lf 778311) (lf 778311)) (lf 2007157)) (node (node (lf 88520954929301) (lf 8855337954478412857360) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953542839) (lf 1004403883113906214) (lf 12953542839) (lf 12953542839)) (node (lf 6510321749) (lf 140750642249776) (lf 6510321749) (lf 6510321749)) (lf 141304291786944))) (node (node (node (lf 13221568645) (lf 3277117) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 123157516910646) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107668906121) (lf 6789149491433807593480) (lf 128107668906121) (lf 128107668906121)) (lf 7047274535)) (node (node (lf 1206973497100812292) (lf 3211631) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 92487031319406406334308386) (lf 1144019870012129344) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 44535523123217) (lf 87970862989332) (lf 44535523123217) (lf 44535523123217)) (lf 13503584176538450182222)) (node (node (lf 7748434236364146507923) (lf 14228414548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 140752454778892) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826967) (lf 1071986464424575084) (lf 1826967) (lf 1826967)) (lf 8523817079)) (node (node (lf 7969822186296669536392) (lf 113259898847256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1499295) (lf 1044951123436044330) (lf 1499295) (lf 1499295)) (node (lf 1827023) (lf 9002839868166017318962) (lf 1827023) (lf 1827023)) (lf 3178761))) (node (node (node (lf 10134560903) (lf 3457353) (lf 10134560903) (lf 10134560903)) (node (lf 101166211170440) (lf 116561118134336) (lf 101166211170440) (lf 101166211170440)) (node (lf 15772246155) (lf 8781478916191355863048) (lf 15772246155) (lf 15772246155)) (lf 66527500755017)) (node (node (lf 1171471) (lf 3473785) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 7600977392753112088630) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 9002812830075578630164) (lf 1728595) (lf 1728595)) (lf 1974385)) (node (node (lf 810731505810817156) (lf 1008905283517022260) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524816023605) (lf 1004410478975811604) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101272277) (lf 1044925280483409956) (lf 15101272277) (lf 15101272277)) (lf 1040507)) (node (node (lf 1288081172555055118) (lf 7527136356769936703512) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 1630403) (lf 134155384815664) (lf 1630403) (lf 1630403)) (node (lf 1153045214564909216) (lf 1044942872669454404) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3293461)))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079184) (lf 12215222326) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1630279) (lf 1062977070374420584) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 9003083092232709718120) (lf 1990851) (lf 1990851))) (node (node (lf 84122371432581) (lf 3424599) (lf 84122371432581) (lf 84122371432581)) (node (lf 95119165653132) (lf 131955220676686) (lf 95119165653132) (lf 95119165653132)) (node (lf 130305886822541) (lf 882782497342357516) (lf 130305886822541) (lf 130305886822541)) (lf 15906726091)) (node (node (lf 26939175854093) (lf 94567664214032) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973740181) (lf 9371873843126332932172) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 91270203179046) (lf 134704470204565) (lf 134704470204565)) (lf 140753663541484)) (node (node (lf 6715326495144419672198) (lf 810742500590780432) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550824091) (lf 950352990869733412) (lf 12550824091) (lf 12550824091)) (node (lf 2056413) (lf 828760191729549360) (lf 2056413) (lf 2056413)) (lf 141304358985967))) (node (node (node (lf 1409359877) (lf 3309875) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 113261777895476) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 6789041405042750504968) (lf 57729259970569) (lf 57729259970569)) (lf 15638241477)) (node (node (lf 2885902347) (lf 3195235) (lf 2885902347) (lf 2885902347)) (node (lf 130853293572238) (lf 927836091842150430) (lf 130853293572238) (lf 130853293572238)) (node (lf 131405532684431) (lf 738668409583337486) (lf 131405532684431) (lf 131405532684431)) (lf 1080994218402152652)) (node (node (lf 87970662170764) (lf 12482723875) (lf 87970662170764) (lf 87970662170764)) (node (lf 31339772698647) (lf 1071979315988381704) (lf 31339772698647) (lf 31339772698647)) (node (lf 974871) (lf 140749837697080) (lf 974871) (lf 974871)) (lf 8121131061)) (node (node (lf 101715631349911) (lf 8265069165716397735952) (lf 101715631349911) (lf 101715631349911)) (node (lf 1581239) (lf 1062972118746890278) (lf 1581239) (lf 1581239)) (node (lf 761941) (lf 134148203872304) (lf 761941) (lf 761941)) (lf 3162371))) (node (node (node (lf 11074183301) (lf 3506497) (lf 11074183301) (lf 11074183301)) (node (lf 12282290311) (lf 105565599039546) (lf 12282290311) (lf 12282290311)) (node (lf 8560262138234951729288) (lf 765686708812726280) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 6912794663)) (node (node (lf 1207006482650996740) (lf 3408241) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 102816619602099) (lf 8855274923874838855732) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750395977) (lf 6789140490831622602772) (lf 53331750395977) (lf 53331750395977)) (lf 132507192058063)) (node (node (lf 46732801155093) (lf 16107724912) (lf 46732801155093) (lf 46732801155093)) (node (lf 16577405111) (lf 122605076348942) (lf 16577405111) (lf 16577405111)) (node (lf 9076798002143725928598) (lf 140753864228980) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114783987)) (node (node (lf 2080595987) (lf 10201530392) (lf 2080595987) (lf 2080595987)) (node (lf 1144019870952112286) (lf 1071979318270083114) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 12986944728738600517712) (lf 9003074055346641010738) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326217))) (node (node (node (lf 11208351879) (lf 3457357) (lf 11208351879) (lf 11208351879)) (node (lf 127555698196616) (lf 139650862661696) (lf 127555698196616) (lf 127555698196616)) (node (lf 42336231399437) (lf 1044909887320621064) (lf 42336231399437) (lf 42336231399437)) (lf 13282196222757368004680)) (node (node (lf 87420906365067) (lf 3219847) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825639475) (lf 7822320309438543102010) (lf 3825639475) (lf 3825639475)) (node (lf 1745107) (lf 1153022669609173012) (lf 1745107) (lf 1745107)) (lf 62129856913489)) (node (node (lf 954862087049461892) (lf 954865381221548067) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11511308769138242404404) (lf 122606553661476) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 15101272217) (lf 9003056033251550101540) (lf 15101272217) (lf 15101272217)) (lf 8523833403)) (node (node (lf 10805829775) (lf 7822320290746845429784) (lf 10805829775) (lf 10805829775)) (node (lf 55531042086981) (lf 116010422763570) (lf 55531042086981) (lf 55531042086981)) (node (lf 876647) (lf 1153049061109858372) (lf 876647) (lf 876647)) (lf 3424537)))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 13691617356) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 1071986468652433516) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 1153055660864077932) (lf 1876069) (lf 1876069))) (node (node (lf 13490004101) (lf 3440987) (lf 13490004101) (lf 13490004101)) (node (lf 1062944631225090188) (lf 131955623329876) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062962225558880396) (lf 828739302619283468) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 15772246187)) (node (node (lf 44533509398543) (lf 13087473688) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702322573461) (lf 1004379691844468744) (lf 134702322573461) (lf 134702322573461)) (node (lf 9002984002601856041108) (lf 107762877497392) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7852679219)) (node (node (lf 31337759285257) (lf 810727105817378832) (lf 31337759285257) (lf 31337759285257)) (node (lf 102816351084699) (lf 122606553006116) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826971) (lf 101160438923312) (lf 1826971) (lf 1826971)) (lf 17249067247))) (node (node (node (lf 2483134469) (lf 3424567) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 12080578612) (lf 15369412773) (lf 15369412773)) (node (lf 99135754527527676485877768) (lf 87970057420808) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906676901)) (node (node (lf 11476770955) (lf 3178857) (lf 11476770955) (lf 11476770955)) (node (lf 167133284016144) (lf 864790096044884020) (lf 167133284016144) (lf 167133284016144)) (node (lf 1071978770998018190) (lf 140747018207246) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1080994217999302828)) (node (node (lf 1812111379) (lf 12886237248) (lf 1812111379) (lf 1812111379)) (node (lf 11437233557518980268054) (lf 1004392886252634124) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1777863) (lf 140750643003460) (lf 1777863) (lf 1777863)) (lf 134706483601589)) (node (node (lf 101715094446217) (lf 86871619387416) (lf 101715094446217) (lf 101715094446217)) (node (lf 2089153) (lf 122606955397162) (lf 2089153) (lf 2089153)) (node (lf 14832804045) (lf 1099005860212703280) (lf 14832804045) (lf 14832804045)) (lf 3252619))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1006706695) (lf 1006706695)) (node (lf 15637733541) (lf 116560715481146) (lf 15637733541) (lf 15637733541)) (node (lf 5302231115) (lf 1071931485487235080) (lf 5302231115) (lf 5302231115)) (lf 15638257831)) (node (node (lf 112711552868493) (lf 3506545) (lf 112711552868493) (lf 112711552868493)) (node (lf 133603213615283) (lf 864790092555223092) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750395921) (lf 1153011674492731412) (lf 53331750395921) (lf 53331750395921)) (lf 16175194319)) (node (node (lf 10182981059645284720644) (lf 1597560) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1515577) (lf 1044957718626762766) (lf 1515577) (lf 1515577)) (node (lf 8120901717) (lf 1071946878650023972) (lf 8120901717) (lf 8120901717)) (lf 16577781943)) (node (node (lf 10671579275) (lf 6715425574329711493144) (lf 10671579275) (lf 10671579275)) (node (lf 12953526433) (lf 116011630624816) (lf 12953526433) (lf 12953526433)) (node (lf 1585320401457315920) (lf 1071957873766563896) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260685))) (node (node (node (lf 1122313) (lf 3457359) (lf 1122313) (lf 1122313)) (node (lf 1342130966965346338) (lf 123158724870216) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 59928551661581) (lf 140746615816200) (lf 59928551661581) (lf 59928551661581)) (lf 16175145191)) (node (node (lf 113809185431687) (lf 3441021) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987412501) (lf 8855392020763685584954) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 1071938082557263892) (lf 1744981) (lf 1744981)) (lf 62129722695729)) (node (node (lf 1677910023) (lf 86871082516496) (lf 1677910023) (lf 1677910023)) (node (lf 12953526455) (lf 14966587440) (lf 12953526455) (lf 12953526455)) (node (lf 1007709) (lf 1153022670817132582) (lf 1007709) (lf 1007709)) (lf 16846315707)) (node (node (lf 106113677910169) (lf 100066161770526) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681115943859833552900) (lf 1071979319209607224) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 1062977062656868432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007))))) (node (node (node (node (node (lf 155653) (lf 3522847) (lf 155653) (lf 155653)) (node (lf 106113677861009) (lf 113260301500446) (lf 106113677861009) (lf 106113677861009)) (node (lf 125908377247941) (lf 127550328823888) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 1099008059235991632) (lf 1876131) (lf 1876131))) (node (node (lf 9740205143287027277830) (lf 3391829) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 129205167038635) (lf 116561923440716) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827939107644646129676) (lf 639588116121894924) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1080992019110461640)) (node (node (lf 13892706443) (lf 3441023) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864357) (lf 8265060189303468556360) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974708232082422267924) (lf 9003074038853966594068) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 132507192107241)) (node (node (lf 10268893319) (lf 105562780467216) (lf 10268893319) (lf 10268893319)) (node (lf 12416622745) (lf 14966587472) (lf 12416622745) (lf 12416622745)) (node (lf 679963) (lf 140748897255466) (lf 679963) (lf 679963)) (lf 1711434936395595868))) (node (node (node (lf 1335435) (lf 3178801) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 1409144) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 720652915320127496) (lf 1646665) (lf 1646665)) (lf 7315693637)) (node (node (lf 7379382255801213173892) (lf 3408225) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400975) (lf 139653010145376) (lf 1400975) (lf 1400975)) (node (lf 61028197556295) (lf 1153052355886694412) (lf 61028197556295) (lf 61028197556295)) (lf 7315693645)) (node (node (lf 10035389090457605734408) (lf 12080021539) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 828761849185206420) (lf 1004396184519131144) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 729111) (lf 17181179952) (lf 729111) (lf 729111)) (lf 16577880243)) (node (node (lf 84628054252196339615170568) (lf 7527172381168909221904) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 483381) (lf 950352991003951142) (lf 483381) (lf 483381)) (node (lf 1663131) (lf 107757508788272) (lf 1663131) (lf 1663131)) (lf 141304358772929))) (node (node (node (lf 9463472261) (lf 3309881) (lf 9463472261) (lf 9463472261)) (node (lf 1324087979878400006) (lf 112162400469046) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 128107668906181) (lf 140748226887688) (lf 128107668906181) (lf 128107668906181)) (lf 7449944167)) (node (node (lf 13624500363) (lf 3178861) (lf 13624500363) (lf 13624500363)) (node (lf 32439284441139) (lf 900822191598796858) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523155985) (lf 140747018469390) (lf 44535523155985) (lf 44535523155985)) (lf 13503584177088541573222)) (node (node (lf 10403111059) (lf 13691543628) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 1044957718492545036) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728663) (lf 17181179984) (lf 1728663) (lf 1728663)) (lf 1103514964915290292)) (node (node (lf 6789122479188201341064) (lf 105563317338136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1532063) (lf 1004410480452206634) (lf 1532063) (lf 1532063)) (node (lf 1040479) (lf 140753461166128) (lf 1040479) (lf 1040479)) (lf 3449251))) (node (node (node (lf 2617434119) (lf 3375433) (lf 2617434119) (lf 2617434119)) (node (lf 15637880997) (lf 109964048269376) (lf 15637880997) (lf 15637880997)) (node (lf 13758980235) (lf 828737103596027912) (lf 13758980235) (lf 13758980235)) (lf 9076870068535266164902)) (node (node (lf 918828891648401546) (lf 3408249) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 133603213598867) (lf 8855301946572114755638) (lf 133603213598867) (lf 133603213598867)) (node (lf 62128917192721) (lf 140747420860436) (lf 62128917192721) (lf 62128917192721)) (lf 16040911055)) (node (node (lf 117108257235077) (lf 98967590559796) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524816023607) (lf 1004396185324437524) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901705) (lf 828752496758816804) (lf 8120901705) (lf 8120901705)) (lf 13872496543863466033208)) (node (node (lf 1302559) (lf 7084369463003828371480) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 130856044576816) (lf 565315) (lf 565315)) (node (lf 1013431976714764448) (lf 8781713129760258621496) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457297)))) (node (node (node (node (lf 155659) (lf 3260709) (lf 155659) (lf 155659)) (node (lf 864779649745617040) (lf 10604183582) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8412634141899923931268) (lf 134154579509328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 140753863868496) (lf 1990891) (lf 1990891))) (node (node (lf 10268778631) (lf 3539285) (lf 10268778631) (lf 10268778631)) (node (lf 130303739125925) (lf 139651667968076) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 87970326118412) (lf 130305886871693) (lf 130305886871693)) (lf 7449960491)) (node (node (lf 7600770206283894702214) (lf 10939924496) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7852171285) (lf 8855446071655795523656) (lf 7852171285) (lf 7852171285)) (node (lf 134705007206597) (lf 90170691551268) (lf 134705007206597) (lf 134705007206597)) (lf 1153054011731837160)) (node (node (lf 10671546503) (lf 131951059927056) (lf 10671546503) (lf 10671546503)) (node (lf 3959840811) (lf 17181597856) (lf 3959840811) (lf 3959840811)) (node (lf 104576584825608356753915930) (lf 1098971775352045610) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1720444884832075870))) (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1315106070263537698) (lf 105565196386356) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 57729259986953) (lf 1152998479547695112) (lf 57729259986953) (lf 57729259986953)) (lf 6778560549)) (node (node (lf 2885787659) (lf 3514795) (lf 2885787659) (lf 2885787659)) (node (lf 1958055) (lf 810742501530304542) (lf 1958055) (lf 1958055)) (node (lf 100949364644900102929465358) (lf 87970460336142) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507057823917)) (node (node (lf 88520417976457) (lf 12214255651) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098979476296204436) (lf 122604673957896) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 778263) (lf 882806692772347960) (lf 778263) (lf 778263)) (lf 8121131123)) (node (node (lf 84122774184073) (lf 7600977371862391160848) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581243) (lf 1004410480183771174) (lf 1581243) (lf 1581243)) (node (lf 6510321741) (lf 127550328799280) (lf 6510321741) (lf 6510321741)) (lf 141304291655872))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 1499303) (lf 131953610063926) (lf 1499303) (lf 1499303)) (node (lf 1044953874296258756) (lf 747672310303211528) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7449927751)) (node (node (lf 9887797105876965343236) (lf 3285391) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 92487031301390908245950482) (lf 1008922876307046484) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62128917192783) (lf 1098966279941685268) (lf 62128917192783) (lf 62128917192783)) (lf 140203907735787)) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 122606285078542) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023623) (lf 140753327358060) (lf 2023623) (lf 2023623)) (lf 8121147495)) (node (node (lf 7969822190145161576584) (lf 116558433779736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2089143) (lf 1044957720505810986) (lf 2089143) (lf 2089143)) (node (lf 2089183) (lf 1044932977064804402) (lf 2089183) (lf 2089183)) (lf 3211529))) (node (node (node (lf 11208302727) (lf 3375437) (lf 11208302727) (lf 11208302727)) (node (lf 127555698213028) (lf 123158187999296) (lf 127555698213028) (lf 127555698213028)) (node (lf 8634004080183119200394) (lf 9002839845076273135624) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 66528037642313)) (node (node (lf 17043571204103) (lf 3506553) (lf 17043571204103) (lf 17043571204103)) (node (lf 8929061900174174208146) (lf 7600923351756606799930) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 696403) (lf 1153019371074240532) (lf 696403) (lf 696403)) (lf 62129856946281)) (node (node (lf 954846693886673028) (lf 98966986227764) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524279119897) (lf 1044957719029415956) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564368585) (lf 1071946878650286116) (lf 14564368585) (lf 14564368585)) (lf 1007731)) (node (node (lf 1288081172555022350) (lf 7822284261949826400280) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1663171) (lf 17180549168) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 1071964470836330564) (lf 843877) (lf 843877)) (lf 3326229)))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624741008) (lf 12483657786) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5302198343) (lf 1071984269629177960) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 1153052362060709992) (lf 1990819) (lf 1990819))) (node (node (lf 9731907717) (lf 3490135) (lf 9731907717) (lf 9731907717)) (node (lf 129753983303844) (lf 13825409102) (lf 129753983303844) (lf 129753983303844)) (node (lf 130306960629901) (lf 76971183046668) (lf 130306960629901) (lf 130306960629901)) (lf 15906726059)) (node (node (lf 44531361898509) (lf 810727101253836816) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025331) (lf 8855446073854818779212) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406084) (lf 140748629737510) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140753663541480)) (node (node (lf 1253401) (lf 6715425569931664982032) (lf 1253401) (lf 1253401)) (node (lf 16845856947) (lf 122606552743972) (lf 16845856947) (lf 16845856947)) (node (lf 1810587) (lf 882803388063301680) (lf 1810587) (lf 1810587)) (lf 17249067259))) (node (node (node (lf 2483101701) (lf 3326259) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 116560312827956) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874249) (lf 639585919246123016) (lf 57729796874249) (lf 57729796874249)) (lf 15638241445)) (node (node (lf 5033517067) (lf 3228003) (lf 5033517067) (lf 5033517067)) (node (lf 62126769446929) (lf 1080958479173025822) (lf 62126769446929) (lf 62126769446929)) (node (lf 1071978770998051014) (lf 828740400520232974) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1080994218402152620)) (node (node (lf 87970662170760) (lf 12483584058) (lf 87970662170760) (lf 87970662170760)) (node (lf 65424767508519) (lf 1099000913752653832) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038938879508502) (lf 107762877595716) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 66528305913909)) (node (node (lf 88520954912905) (lf 8855364976076177129488) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953510047) (lf 1071979318001647654) (lf 12953510047) (lf 12953510047)) (node (lf 761933) (lf 17180524592) (lf 761933) (lf 761933)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 15503646887) (lf 109963645616186) (lf 15503646887) (lf 15503646887)) (node (lf 1044953874296258696) (lf 8560054936911655288840) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16040927463)) (node (node (lf 95117487743115) (lf 3441009) (lf 95117487743115) (lf 95117487743115)) (node (lf 100617462112403) (lf 7527136372163099492404) (lf 100617462112403) (lf 100617462112403)) (node (lf 62127843418185) (lf 738671708118220820) (lf 62127843418185) (lf 62127843418185)) (lf 16175194343)) (node (node (lf 10182836929063844724740) (lf 983075) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282388647) (lf 1004403881503293454) (lf 12282388647) (lf 12282388647)) (node (lf 1777753) (lf 747687703466000420) (lf 1777753) (lf 1777753)) (lf 16577880247)) (node (node (lf 2080595979) (lf 139648178307096) (lf 2080595979) (lf 2080595979)) (node (lf 1581121) (lf 1098994318964588586) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 9002893914660080746552) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178765))) (node (node (node (lf 13355835527) (lf 3359055) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 112163608428616) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 1062924286098538504) (lf 59928820162629) (lf 59928820162629)) (lf 13282196226605860044872)) (node (node (lf 9731956875) (lf 3375485) (lf 9731956875) (lf 9731956875)) (node (lf 3557187621) (lf 8855337977568157040698) (lf 3557187621) (lf 3557187621)) (node (lf 1728707) (lf 882786896194338836) (lf 1728707) (lf 1728707)) (lf 62129856913457)) (node (node (lf 954862087250813060) (lf 1008908577555300387) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11511308769138242387992) (lf 122606687879206) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 14564270233) (lf 9003074047650059616292) (lf 14564270233) (lf 14564270233)) (lf 17114816755)) (node (node (lf 10671579279) (lf 8265096191712208519192) (lf 10671579279) (lf 10671579279)) (node (lf 46734412128261) (lf 1071979318806954034) (lf 46734412128261) (lf 46734412128261)) (node (lf 942183) (lf 9003074065242245660740) (lf 942183) (lf 942183)) (lf 3473689)))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 13825835086) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 1099008065611399276) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 1153055660998295662) (lf 7315726437) (lf 7315726437))) (node (node (lf 10268844169) (lf 3473755) (lf 10268844169) (lf 10268844169)) (node (lf 129753983254668) (lf 14228062292) (lf 129753983254668) (lf 129753983254668)) (node (lf 1062970472097464460) (lf 1044912086343876620) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 9224444023324234301610)) (node (node (lf 26939175837705) (lf 810737553325326360) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973625493) (lf 1004380791356112904) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 10738073648) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577896691)) (node (node (lf 48932092846101) (lf 6863008529720864587792) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001260109995) (lf 1044957720103157796) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728715) (lf 1044936275599491120) (lf 1728715) (lf 1728715)) (lf 17114816759))) (node (node (node (lf 4630618117) (lf 3506487) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 139650057355316) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527527676485861384) (lf 828750301493657608) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16443547845)) (node (node (lf 13624254603) (lf 3211625) (lf 13624254603) (lf 13624254603)) (node (lf 1369155863667154960) (lf 900818893063913524) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 8781650092016033906830) (lf 801718804366639118) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1957999)) (node (node (lf 3422724115) (lf 12885450816) (lf 3422724115) (lf 3422724115)) (node (lf 11437512781245968695334) (lf 1004393985764278284) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 2023641) (lf 127554087092304) (lf 2023641) (lf 2023641)) (lf 134705544077493)) (node (node (lf 119309428007061) (lf 11543969816) (lf 119309428007061) (lf 119309428007061)) (node (lf 17114341535) (lf 950357389318963242) (lf 17114341535) (lf 17114341535)) (node (lf 123160135106764) (lf 140753058463792) (lf 123160135106764) (lf 123160135106764)) (lf 3260675))) (node (node (node (lf 2617319431) (lf 3260741) (lf 2617319431) (lf 2617319431)) (node (lf 12416508041) (lf 123157785346106) (lf 12416508041) (lf 12416508041)) (node (lf 7181279307) (lf 140746615554056) (lf 7181279307) (lf 7181279307)) (lf 16577847527)) (node (node (lf 112711552835717) (lf 3539313) (lf 112711552835717) (lf 112711552835717)) (node (lf 133602810945683) (lf 9371810779537410097204) (lf 133602810945683) (lf 133602810945683)) (node (lf 62127843418129) (lf 747678907372978196) (lf 62127843418129) (lf 62127843418129)) (lf 140203773485263)) (node (node (lf 99516071190675) (lf 17046986878) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558581) (lf 1062972117136277518) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385241) (lf 6789203550022498926628) (lf 5973385241) (lf 5973385241)) (lf 1144050111280365750)) (node (node (lf 12550660251) (lf 7084360455804573614104) (lf 12550660251) (lf 12550660251)) (node (lf 17248559289) (lf 122608700391472) (lf 17248559289) (lf 17248559289)) (node (lf 123709890961569) (lf 1098979471933440056) (lf 123709890961569) (lf 123709890961569)) (lf 3293453))) (node (node (node (lf 40133852274697) (lf 3490127) (lf 40133852274697) (lf 40133852274697)) (node (lf 1342130965958639626) (lf 131954818023496) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100344827939109294114947140) (lf 9003056017858387312648) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15638257865)) (node (node (lf 10671497359) (lf 3506557) (lf 10671497359) (lf 10671497359)) (node (lf 3825639461) (lf 8855337980866691924032) (lf 3825639461) (lf 3825639461)) (node (lf 64327135043605) (lf 1098959680724140052) (lf 64327135043605) (lf 64327135043605)) (lf 62129722499121)) (node (node (lf 3691192343) (lf 11543904272) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719513) (lf 122607895838776) (lf 106115288719513) (lf 106115288719513)) (node (lf 761883) (lf 1098969576328790054) (lf 761883) (lf 761883)) (lf 16846250171)) (node (node (lf 123705863954585) (lf 102265185058846) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747322053) (lf 1098994319904112696) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 1071984262045827152) (lf 1892581) (lf 1892581)) (lf 3408159))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 90119) (lf 90119)) (node (lf 123705863905425) (lf 116558836432926) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747289221) (lf 127550328922192) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 140753326932048) (lf 1925351) (lf 1925351))) (node (node (lf 9740205143287027277828) (lf 3424597) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12550758539) (lf 123158993305676) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114897932) (lf 639588118269378572) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1925227)) (node (node (lf 10671480967) (lf 3473791) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864341) (lf 8855355999663247949896) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 1153052356423565332) (lf 134704738771141) (lf 134704738771141)) (lf 141303419363565)) (node (node (lf 12282175639) (lf 109960827043856) (lf 12282175639) (lf 12282175639)) (node (lf 12953526425) (lf 127558315409512) (lf 12953526425) (lf 12953526425)) (node (lf 1007691) (lf 882798990822244394) (lf 1007691) (lf 1007691)) (lf 2089087))) (node (node (node (lf 1597579) (lf 3211569) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 17047060606) (lf 1466531) (lf 1466531)) (node (lf 57729259987013) (lf 630578717843881992) (lf 57729259987013) (lf 57729259987013)) (lf 7315693605)) (node (node (lf 1138699) (lf 3440993) (lf 1138699) (lf 1138699)) (node (lf 1958059) (lf 16107110512) (lf 1958059) (lf 1958059)) (node (lf 61028197556239) (lf 1153055654421626892) (lf 61028197556239) (lf 61028197556239)) (lf 13429734148749317144652)) (node (node (lf 79724190736521) (lf 12080930868) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098979476296319140) (lf 74772361379848) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 680007) (lf 97867272945714) (lf 680007) (lf 680007)) (lf 16846315699)) (node (node (lf 10330573028832560988168) (lf 7600959357463881646096) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 532533) (lf 1004396186532397094) (lf 532533) (lf 532533)) (node (lf 9224371956932425629850) (lf 1062957271447273520) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141303419248833))) (node (node (node (lf 10000343173) (lf 3178813) (lf 10000343173) (lf 10000343173)) (node (lf 1324114369164140578) (lf 113261912113206) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 119310502109321) (lf 6789140484234552836104) (lf 119310502109321) (lf 119310502109321)) (lf 7986815079)) (node (node (lf 7453250302387237781643) (lf 3342701) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225610018867) (lf 954865387127341114) (lf 63225610018867) (lf 63225610018867)) (node (lf 53331750412361) (lf 1153052356020912142) (lf 53331750412361) (lf 53331750412361)) (lf 13503521126143666995278)) (node (node (lf 12013723795) (lf 13691805772) (lf 12013723795) (lf 12013723795)) (node (lf 12416639155) (lf 1071979316256817164) (lf 12416639155) (lf 12416639155)) (node (lf 1827015) (lf 1099005863165591656) (lf 1827015) (lf 1827015)) (lf 1103514964915290292)) (node (node (lf 7969714099905612644488) (lf 109961363914776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 2089147) (lf 116009885892650) (lf 2089147) (lf 2089147)) (node (lf 778271) (lf 140753863868464) (lf 778271) (lf 778271)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 3408201) (lf 4765048839) (lf 4765048839)) (node (lf 15637717129) (lf 112163071557696) (lf 15637717129) (lf 15637717129)) (node (lf 15772278987) (lf 8560117987306438590472) (lf 15772278987) (lf 15772278987)) (lf 1908841)) (node (node (lf 918828891447050372) (lf 3424633) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6863008549520194945170) (lf 864791192066850870) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901350691461298454544) (lf 6789203541226405904404) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17114718415)) (node (node (lf 117110136316053) (lf 819754099167117364) (lf 117110136316053) (lf 117110136316053)) (node (lf 66524279136281) (lf 122605479002132) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973286937) (lf 9002839860469435924516) (lf 5973286937) (lf 5973286937)) (lf 13872496543862660726840)) (node (node (lf 10551960965571011592206) (lf 819738703118647320) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 581699) (lf 130856849883184) (lf 581699) (lf 581699)) (node (lf 9445746397716005191840) (lf 1153051259327840312) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3178773)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008894837821472912) (lf 139648580960286) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412670170696942895236) (lf 17180549200) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 8781713156148537688168) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370119) (lf 3359063) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739125901) (lf 116562057658446) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 140748226920460) (lf 130306960629957) (lf 130306960629957)) (lf 16040960235)) (node (node (lf 1187857) (lf 9664225296) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 8265069198701746569292) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 1098968479770247204) (lf 121510330671253) (lf 121510330671253)) (lf 1153054011731837160)) (node (node (lf 12282224791) (lf 9664659472) (lf 12282224791) (lf 12282224791)) (node (lf 8254873643) (lf 17181696160) (lf 8254873643) (lf 8254873643)) (node (lf 1810643) (lf 140748897517610) (lf 1810643) (lf 1810643)) (lf 1720444884563640414))) (node (node (node (lf 1089541) (lf 3195187) (lf 1089541) (lf 1089541)) (node (lf 1315106069256880132) (lf 109963242962996) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729796874309) (lf 720654014831771656) (lf 57729796874309) (lf 57729796874309)) (lf 15906709733)) (node (node (lf 5033271307) (lf 3539297) (lf 5033271307) (lf 5033271307)) (node (lf 16040386703) (lf 819749700785061918) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929432590) (lf 1098966279539032078) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507057627309)) (node (node (lf 720655664502898824) (lf 12215148598) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1499191) (lf 1044957718224109576) (lf 1499191) (lf 1499191)) (node (lf 974919) (lf 101165807829048) (lf 974919) (lf 974919)) (lf 8121131109)) (node (node (lf 101715094462613) (lf 8265060158517142978576) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953542815) (lf 122606687223846) (lf 12953542815) (lf 12953542815)) (node (lf 794717) (lf 129749620490288) (lf 794717) (lf 794717)) (lf 1157564758318907584))) (node (node (node (lf 11074117765) (lf 3375425) (lf 11074117765) (lf 11074117765)) (node (lf 1368199) (lf 12214796342) (lf 1368199) (lf 1368199)) (node (lf 972888033719779464) (lf 6789167505832317108232) (lf 972888033719779464) (lf 972888033719779464)) (lf 7449927719)) (node (node (lf 1207006482650996746) (lf 3342703) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 92487031319405306755432466) (lf 7084369478396991160372) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750412305) (lf 140748226986004) (lf 53331750412305) (lf 53331750412305)) (lf 16175194347)) (node (node (lf 46730922074131) (lf 15033720928) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416639143) (lf 1004392886386851854) (lf 12416639143) (lf 12416639143)) (node (lf 1630359) (lf 1099009161700474990) (lf 1630359) (lf 1630359)) (lf 8121147447)) (node (node (lf 7969822190145161560200) (lf 123155503644696) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114259615) (lf 1062965521945559082) (lf 17114259615) (lf 17114259615)) (node (lf 1826975) (lf 9003056040948131495986) (lf 1826975) (lf 1826975)) (lf 3260681))) (node (node (node (lf 13355786375) (lf 3391821) (lf 13355786375) (lf 13355786375)) (node (lf 127554490237064) (lf 131954281152576) (lf 127554490237064) (lf 127554490237064)) (node (lf 1679437) (lf 1153022668803866632) (lf 1679437) (lf 1679437)) (lf 13282196226605860044900)) (node (node (lf 43432789811215) (lf 3539321) (lf 43432789811215) (lf 43432789811215)) (node (lf 8929061901273685835922) (lf 8855301948771138011194) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942163) (lf 828743700665794580) (lf 942163) (lf 942163)) (lf 62129856946257)) (node (node (lf 954862087250813074) (lf 1144013272338382900) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 66524816023577) (lf 1062972117538930708) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368537) (lf 1098968476817162276) (lf 14564368537) (lf 14564368537)) (lf 1007723)) (node (node (lf 88521357615247) (lf 8855301930079440338968) (lf 88521357615247) (lf 88521357615247)) (node (lf 1613893) (lf 17181696048) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 1098986069003206724) (lf 876645) (lf 876645)) (lf 3375385)))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 1335429) (lf 1335429)) (node (lf 1008911880453030032) (lf 12886310976) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 98531217785703672605851654) (lf 1099005866588143720) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1597603) (lf 1153055660595642472) (lf 1597603) (lf 1597603))) (node (node (lf 10268778629) (lf 3359067) (lf 10268778629) (lf 10268778629)) (node (lf 1062944631225090188) (lf 139651802185806) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097464516) (lf 1071933684510490636) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16040943787)) (node (node (lf 26939175854089) (lf 918841536031588368) (lf 26939175854089) (lf 26939175854089)) (node (lf 99517816152213) (lf 8855446074954330406990) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117540287063797563540) (lf 93469226434602) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140753663525096)) (node (node (lf 31337759301653) (lf 7084360451406527102992) (lf 31337759301653) (lf 31337759301653)) (node (lf 12550758555) (lf 1004403882979688484) (lf 12550758555) (lf 12550758555)) (node (lf 1827019) (lf 97861903990832) (lf 1827019) (lf 1827019)) (lf 141304358953199))) (node (node (node (lf 4630585349) (lf 3359031) (lf 4630585349) (lf 4630585349)) (node (lf 15369347237) (lf 123157382692916) (lf 15369347237) (lf 15369347237)) (node (lf 99135754527527676485877828) (lf 1152999579059339272) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16443613413)) (node (node (lf 9597722763) (lf 3309923) (lf 9597722763) (lf 9597722763)) (node (lf 167130062790672) (lf 7084360459103108497438) (lf 167130062790672) (lf 167130062790672)) (node (lf 999912930287337614) (lf 882783596853985294) (lf 999912930287337614) (lf 999912930287337614)) (lf 1080994218401956012)) (node (node (lf 87970662154376) (lf 13087752250) (lf 87970662154376) (lf 87970662154376)) (node (lf 30239992635415) (lf 1004380791624548364) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777875) (lf 1044942876427747396) (lf 1777875) (lf 1777875)) (lf 7852433461)) (node (node (lf 101715631349909) (lf 954842293893496848) (lf 101715631349909) (lf 101715631349909)) (node (lf 17114341559) (lf 140752454991910) (lf 17114341559) (lf 17114341559)) (node (lf 15101305045) (lf 1062977062656868400) (lf 15101305045) (lf 15101305045)) (lf 3195139))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 12416508069) (lf 112162668904506) (lf 12416508069) (lf 12416508069)) (node (lf 1044953874296242312) (lf 828737101985349640) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16577798375)) (node (node (lf 112711552835723) (lf 3457393) (lf 112711552835723) (lf 112711552835723)) (node (lf 133602945179827) (lf 7822284277342989189172) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535388905489) (lf 8560027921910960783380) (lf 44535388905489) (lf 44535388905489)) (lf 140203907735759)) (node (node (lf 10182981059645284720658) (lf 1335416) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 16577388723) (lf 1004410478573158414) (lf 16577388723) (lf 16577388723)) (node (lf 6510288981) (lf 882795691481890852) (lf 6510288981) (lf 6510288981)) (lf 17114783975)) (node (node (lf 3959676955) (lf 954857689203769368) (lf 3959676955) (lf 3959676955)) (node (lf 4362543153) (lf 1099000916034355242) (lf 4362543153) (lf 4362543153)) (node (lf 1585320401457348696) (lf 1044936275599687736) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195149))) (node (node (node (lf 13356032135) (lf 3408207) (lf 13356032135) (lf 13356032135)) (node (lf 58827831861259) (lf 113263120072776) (lf 58827831861259) (lf 58827831861259)) (node (lf 44535388872717) (lf 1071931485487497224) (lf 44535388872717) (lf 44535388872717)) (lf 13282196226605860028488)) (node (node (lf 113809185431691) (lf 3391869) (lf 113809185431691) (lf 113809185431691)) (node (lf 3557187605) (lf 7822347331036307374138) (lf 3557187605) (lf 3557187605)) (node (lf 1990867) (lf 9002893894868871446548) (lf 1990867) (lf 1990867)) (lf 62129856716849)) (node (node (lf 1237015) (lf 918844288233209928) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 116009886548010) (lf 12416639157) (lf 12416639157)) (node (lf 761939) (lf 1153051257985663012) (lf 761939) (lf 761939)) (lf 17114816747)) (node (node (lf 8191075032088930599054) (lf 11544018974) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681079912863791333380) (lf 101160640446520) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 1153051260133146692) (lf 942187) (lf 942187)) (lf 3490073)))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 14228488276) (lf 417827) (lf 417827)) (node (lf 15503843527) (lf 1099008066416705644) (lf 15503843527) (lf 15503843527)) (lf 7852597349)) (node (node (lf 110511187435657) (lf 3490139) (lf 110511187435657) (lf 110511187435657)) (node (lf 1400999) (lf 139652204838996) (lf 1400999) (lf 1400999)) (node (lf 1062970472097415308) (lf 1071933684510752780) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1941613)) (node (node (lf 44531361882121) (lf 13087522846) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025317) (lf 1004384089891045384) (lf 134702591025317) (lf 134702591025317)) (node (lf 729171) (lf 129753110380592) (lf 729171) (lf 729171)) (lf 16846332147)) (node (node (lf 10330428896601853558792) (lf 7379535378184181071888) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126002723126591642) (lf 1062972118612672548) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056403) (lf 1062950674377408560) (lf 2056403) (lf 2056403)) (lf 9445881521099734106334))) (node (node (node (lf 2483200005) (lf 3522871) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 102266795671606) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 882793497022201864) (lf 128106595147973) (lf 128106595147973)) (lf 16443547813)) (node (node (lf 10403045515) (lf 3228009) (lf 10403045515) (lf 10403045515)) (node (lf 1369155863667154960) (lf 954862088592457780) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 44535523156041) (lf 1153022669206519822) (lf 44535523156041) (lf 44535523156041)) (lf 69826572574827)) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (node (lf 11437512781245968695318) (lf 950352989259120652) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1777815) (lf 129753110380624) (lf 1777815) (lf 1777815)) (lf 134706416615636)) (node (node (lf 101715631349897) (lf 98966247473176) (lf 101715631349897) (lf 101715631349897)) (node (lf 1532087) (lf 950360687853895722) (lf 1532087) (lf 1532087)) (node (lf 1826911) (lf 1071986461069115440) (lf 1826911) (lf 1826911)) (lf 3293443))) (node (node (node (lf 4764803079) (lf 3293509) (lf 4764803079) (lf 4764803079)) (node (lf 15637880999) (lf 131953878499386) (lf 15637880999) (lf 15637880999)) (node (lf 5167996939) (lf 6789203534629336137736) (lf 5167996939) (lf 5167996939)) (lf 16040911047)) (node (node (lf 774698310208405636) (lf 3277173) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816619585683) (lf 7379535399074901999670) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192777) (lf 801722100888240148) (lf 62128917192777) (lf 62128917192777)) (lf 17114718443)) (node (node (lf 117108257235091) (lf 17047249022) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772813337) (lf 1071979316391034894) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 801730898994544676) (lf 6510288969) (lf 6510288969)) (lf 66528306077753)) (node (node (lf 12550627475) (lf 7822230218754297856024) (lf 12550627475) (lf 12550627475)) (node (lf 17248559265) (lf 14160625712) (lf 17248559265) (lf 17248559265)) (node (lf 141302345474209) (lf 140749837041720) (lf 141302345474209) (lf 141302345474209)) (lf 3326221))) (node (node (node (lf 9739988966106397196292) (lf 3539279) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12550774955) (lf 13422755912) (lf 12550774955) (lf 12550774955)) (node (lf 100344237589254090412032012) (lf 1153051256106614792) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16175145189)) (node (node (lf 113810124972175) (lf 3359103) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639445) (lf 954868682172563520) (lf 3825639445) (lf 3825639445)) (node (lf 102762974726248130400632900) (lf 140747421122580) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 62129454063665)) (node (node (lf 3691241495) (lf 98965710602256) (lf 3691241495) (lf 3691241495)) (node (lf 12416639129) (lf 10738098256) (lf 12416639129) (lf 12416639129)) (node (lf 1007711) (lf 140748629082150) (lf 1007711) (lf 1007711)) (lf 1144052310303654074)) (node (node (lf 106113677910161) (lf 105563719991326) (lf 106113677910161) (lf 106113677910161)) (node (lf 125907840344261) (lf 140752455139384) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 1099005860212703312) (lf 1925349) (lf 1925349)) (lf 3440927))))))
set_option maxRecDepth 524288 in
private def p32338 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x193c73e4e738d6a31ec37587070e1631dc639875f1ce53aee14f8c4c9d730fa475bc49308213ac61f2862909fa0fea74dc48f0912169a416c7e70ff323c441647c98f921fe273ec2a718ed39ee61580ad0c7631e462c814d0072032c068810f022611bc63d8c41186a39ec38586b29cf730ac61c8039058e183c73d84fb09fa10446384e7b83e60f7c0ad8195041939e61f4841080ef01dc2a948df919a237a73ac7d7118f23cc41348b9844239d2459cc7705a30ac461a42c785a20e9416347c38f86231a259c8f110250b4617882210436087410f8c4d18a6318412b8c6509660bfc1808c3918f2050c16844b38436313412b8c65043e318410e8c5305e2088473e8c3900a6090431f8e7a85a309fc74142c79cf2318416382f318c90b1e73c8c6105e2316412b8265189a31cc3258e9b046a22e4146828b18ea0bdc17c861d0df630e463c82c705a2002c1f285f9049231c44098e510f6a11bc46286a6858f0b1c12388130f6a20941d382b885a331641328c7318ea1bec30e8c2b04ae31343258b29165a3ac41238813102a1ed43dc88251d3a20bc45982bb06fe0b442fd811302721a2461a817118ee0d441a984b29d6331641328c7318ea1bec12b8c4d0c960cbc74e87b510263aae152824900c230d274ec8251d6122e674d826518e6095c626864b1cf231846298e9d1d320b1c40f87b9102a09240058eab18ea187445c4eab84ae31341328c730c963a6c6298e99103e1ee440a82490016000441087bb116a20743da8e7918c23a741638235046e0bc417b82f9187231e47558c711d6b144c3a44eab90b20bc431085fb0d0e1a3463b8ea91d560fec27d8c41036e05d2755c46f0d653aa63838c7a9d3739e46308e9b00a60bdc61c4e9b9cf231841788221048218fc17c8c78902f1eec40b48b99d361a2c41185fb0f8622e2752c6a708de11ec7288c708967142c289855308a20fac03a84b30cbe108a73cc2f1044239e461c80531d520904300863f1c4631e40a182f11d493aa673c8c3905e208847548c531d56319412b82651d3a3134639832f1d32192c711881f10421c6439087b90f7631e440a88b50c3e0924738800b186a17ec759c68d056231da758c2b907aa31040db83889d5739e461c82f104423aac71187211cf53aae755823705e20b84180874118f13abe3598ead8d221a4c2d34eab9d5239e461c814305e2088474182e718f20cbc74e830118c93a7674e8c529d5339e461c814300a60bc4110827f1d060b9c63c8ea5860231941bf816a9d470ae473fc81311e2209273cc2f11cf2314c73e82371d4539f673f82f104420904009801507220bb430682889cf339e41978ea51cf93a9e41282ba9cfb0bc473e82210c7e1c84120801505d53a9611b82f11d470c34750cc791d3f1c843a04e799cf20bfc6328e9d84ae09946268c730c96091c40a87b9103e3a6674c827b18561a2c1488c749cf30bc474e8c65060e39e463c4e9d8442095c1328c4d18e6192c12388150f72207c74c8c2b009e090431d8c751d371a2c13d4e99815a09e273cc2f1044218fc3908241002a0064017804f00ae0bac6158c71015a09e440e881f0f6a1ee440a8e79049a313273cc2470c86193c73c861918ee11ec3478c749d2f23cc40f4e95827a0b22749c0ad075209e474588469d23207c3dc88151ce13a3e1f480570c821032746c3e900ae190420747eb8436091a3e0c7c10fd53a2e478881c9d132054479882e859b0024166449f8f0631e224dc49f0b22126a743c46509393a162ba84548fbb22843ee4e838e420bb2740c8e1101539fe31f8e7d861a31e273dc30118f139e63ea80d09cef1eec45a85fa9ceb0b9c17480150c020902739c6450cdd1aee2db856b0bc91ade35b85ff0d7539c610e8061049139be48087fa9cd718cc3424b0b8a6a1ffc474889296071c8418c8744936f31241848c38934f269c7378e6b09aa12fc4da49a7936e39ac4d584c3134d26de4db8b07098a2c2a4dbc4dd09a22c0a4cdc99b0e6e26da737c4e309ae132c5884e6d89aa19b46fd4e6b935a26c426489a499af0c2c1868cd69cd3017432582489ccf09c413586350d09399606285a69cc71c84318873e9cc31d2c3b38e5f87b2397647388e910a1396e2e485e10f3e168c25a4e5991d621ae46c886a9caf17242b885e49c871724279856b0aa539062e48e429bc3172c7204bdd888a10fc2a94bdb97ba2f6c2a94d9d9b3a1bfc37e8de09b3b367437c8d9e9cab154c2d387230c321ddc3ae4e53873e1df63be877b0c31115e0ed802c88a3115c29d84509ca30fa4289863d0821393e2ba81ca9c9b15d40e64e4b914a19de47c88848ceb19dc2f6867488ff116c23f487d88d212f23cec5cd0aa61e742d347c78f8e21f2724c20913fd391e1c28167039514b6299852d0f1539162e584191c87118425b4e41883212ea71fc4190b9212da71ec5c90b72178a71dc461092d38e63fd89010fdd38de2e381d70ee607ac71ac78b039f200c4568908838b073c29f81c49c6718c43424e31858a0cfa717c17d02a60692573c56906ce1d92568c385039527c62e085570b56175a4f3c9e715a22b9c1af8ada93cf27c44f3835d13c52b461b4836315a138b60bf81e89c5731dc63a86f118b138a62d685c109b6389e2b185d29c4b02e405e85a69c47050c1754e21843208ba70fc04d01c1) (ReplayFast.packedGroup 6 0xb4474c833304ee0192199c22104662314629821d05a23a641c582e7028630e46328c5904fa1a2c63a8291185600e41eb8333056e39d4065433791e61f5a199cec518b10b4600588c5189a314c166c81f0f72205473882d0801731946268c590be6193c63b8065103a1ed441283d7001506760078039187101964628c53043a17d2005cc65189a01941988c6106660cbc00582330c9e31dc3288653058e31641108b2b164e0adc1588c35022630ac620829118ea31ec3cd83df15ba1e3c48287c5112614d40ce82eb0e42127a0cec55518ca050c0a38c39039606744ee4065989a193c63b88c518a60ce4626864f18ee17cc4628c53043a09f440f87b9102a091403082d0801731343278c770016013c11c82b11325002e626864f18ee17cc4628c53043a17d462c8c6507ae0cdc11082710c6a0904626864f18ee194432985f30bda2314629821d058e2cac593881d103e1ed43dc8841102a0dcc1b882450ad2001c0328535059a224c63087c5063224146208c7900160e3c63d878d0f360f7c5654337844209c431a8241189a193c63b864318ca0cc4630831918f20cdc01582dd0c321a3c4894337918a17b42f98c4d0c9e31dc629821d066e1ed440e85f584fa0ce605882d0866f319411082710c6a0904626833118c20c6463c832f108e22ec3dd400b918a314c10e827b103a1ed445d8e7280130ce419b800918c2002c0118013118a3134629821d044209941888c730482192c3008247065e0baa19cc00918c2002c0098c4d04423194138863504820c6463c8339103a1ed445d85f50bda193c63b8e7392261a3c73947bb98b20f5c163822107520e2c3c182ef18ea183473945f598b231940048c610026088400582710c6a09041eb88c5067220743da882505721f9c3ea831718720c6419b8c4d18a639c461a80b7056239ec7154339866e029c4628c4d18a6087413e85f30d1a39c445943378012318400580a700262314629821d0442204c40a87b50f7222ec40f827d0bde1a1c3458c750c760904188831918ca39cc63c4009814e2314629821d001220543dc881f071a09e2004c0a7059a002c00988c5189a314c10e82c718b2088412382491ce20cbc1988009186a31940818265056231cc63b86f50d1a09f440e881f10421ed43dc87bb104a232c41882b90d8a0f543c383d307160b3c752871b048218fc63c42cd918a3134629821d058e17cc2fa864b04fa31cc40f882104ca1ee43dd8c65102a20c4166400b918a3134629821d058e002c6308719103e20843dc87bb102a20c419b85f50c9631cc1328c65059b0cc41668244866f23140058c610e3220843dd8831103e1ee44658815103a1ed445d8825189a314c10e82c718b22cac5938247049239c4197833106720cdc0048067186a31940818265056231cc63b86f50d1a1b1415c878707aa0f4c1c582cf0be21c6c338866f0aca14d43b2888f116b24044714719918a314c10e838d1d31002e05388c5189a314c10e8ebb001631d414c868b016e09f47488c3480173aec1198237014e008c4628c4d18a608741108b29165a0a446158ec7048e0924738832f001630d417382eb017e0e2c3bd860d0e321c8413c82b118f2208463b87bb0d1a22d42fd861f0c5231cc6388e9b1d1e1a0c3594ec784662314629821d18b2088440988150f6a1ee4412881f1d3209f41c5868d05ce31dc1a382b118ca30d41eb8ec29d77029c4628c4d18a6087462c85f30c9e192c13e8c7718e6207413287b518ca20941eb82b71d7631d41488c2b1d8b044c1684ebb918a314c10e80a70be609f440e87b5104a3164626864b18e6099463283d7057208cc163869f053231ec06b8c4107be1a8c56a49998d1a31da48ac99918811ece3d9800e918b31644628c6507ae3aec10d8c59054e0a9461a8e7d10261ed441282b90dd624547154ec382260ada48acec3047624547624ec3922a088476186350482013c15289929d8b1a5435a499398560b1c62c8c350262044c4c94ec3918a0a7c138499987be31ea165c21b06620b2a48ac2a518b2231463283d7051630ac119828d058e30d40988113122a0adc41287b5102639f4626825b054638ac38889989cfb018473e8248918b0a9c4624ac1902623c441282b6918b2b0418f8c79118a3b0634a89138f0631d2462c8c50622318418e8c39027a08cc1c5826518e6095c626864b0436316411082891d560a9405380bb102a30d40988c2b0f720184089891300722b4e3db800e958309946398c5918ee1bd4462838b058e08845698ac10e2218ec34a824100260a22569c26518e6316463b86f5058e0a34145871118560a9461a813102262662462c8c518c20c44153826518e6316463b86f5058e3b04146827f0e222b4a760c8c518c20c4474e48c584ae31341328c730c9623143da88131d553afe0f98c40918b3b0475288c51d393a9612b8c4d04360b1c18f831d18f230e438d813d059d3a761638a10918b2314197826518e60b1c62c828d051608cc63a8c2b0df63afc74e8c38918b3b041328c7304ae3134325821b058e316411082cb1d2a0b242f885f70e3630e40048c7900a60c8c125863f0482204c146828b0f6a31d461588c50df63a92760c257189a0994639864b105e1ee440a8eaa9d7f211c3f3813d007205541d4819507aa0e22755c21b1d553af61528c349cfb)) (q (ReplayFast.packedGroup 6 0x20740048c4904320a7c15682ab1172314a3dac2b704f3231c4044247848e31940048c4905fa08aa074c38b048e31940048c4904320e4462982fd0456201c478881d0f6a091c632800918920bf4629822b100e23c410c82ad04f23132072c0e5002603a2417cc6500120bf46244305848e31940048c4906060c1461c882f18f10d5e32b872506ae1e643ae482f844e20ba45fc63d0e8122e663b8c3510bf1a34058422b8012312410c822a85d3018410c82e9049217b42f9822d0f8a02c2174c2191026205447888f3100e207c11685ef016108ae11682890456189c63c82e918e9212e0388552908f14ec29e8e5a90832334425482f82860c6c74140b1816209f23ebc5b70a311f1674588068f77089c18a872105d51ee6450885e8f6f12cc40347b5933209ea38cc48d092a169a365c6370e811b1e0a185f9809a05aa1b9c4910b4d0d2e32b86188667107401642c787ca13f41fc4247848e0b1c14f8246859b02c41b942c798a60b3440388f1103a0b1c05882ab1869091e12388f1100e0b360048c4904320a2463c8315066631d4313822d045e26dc017804302860b346384333844e1c8419983150012312410c8b29165a18dc174822b045e26dc31686231c4631c4639834d07d201542898bdd081d0ba631b8009189200bc021803f007631c461c8c2b07d2144c75b4289843218ac185822c848f3134113824705d20bc41898315187231e41a5828918a6244c63d85f90ca331dc19ac64f0d1a0cd22fcc3dd1d5217de3cd87aa85133b040048c49043200fc115880b11c21f6414485f718550a2605d8289051e244a2fbc0091892316401f8ebd0beb02a408980ca869700246248219189a0e2c1a544118c5e09ba123c81d102600246248219065e091c12285f30c9e001c0308c77186a09f41548c5285d3313411382e905ce0024624838b04320d2e2fa8279903a204c13d82790be6001c12442e9903a089c0048c490432005401581390292050c61c803f069617dc17486010e4e1c8463c862b061e08c440688cd0fd2244c0048c49061e00fc5948b2d02b213ec27e8c711d3610422fbc38b0012312410c827b0be90d2e0048c491026313410c85f3049201841a58c348beb0e44629449f90920ea21b9c21904f10d2e1528eb318a50ce637586b2848f00246248219065e0d241238c4c86670c541a5814705d50b462b68552859b144c0b942cb843208aa0cec6231c41019602a8e5080133164004825718ca0f5c032823304b631cc4628c53043a08840ce8c2b052231d437d82b90f06209463c87b5103a1c6474c8c6107160d5439082e8833b3164004825718ca0f5c12d8c73118a314c05682cb103a1ed441282b90dea0672165c009118a314c163c21d058e09f2032c8c518a601943458c750c761a3463b86871d521ad2163c68d033b0ab463b40658012096c63980650c8a067463b423b8df60ae2032c00904b631cc12b8c6518b20f5c74e8065063231e430f875f033a31dc37a82b90cde20a447088be833b0ab40044065918a314c630838d1d3a08ec62c800904ae31941eb825b18e62314629821d04f620743da882505721bac37a86fb18ee31d434786b4801707840ef802c80132314629821d058e2cac626800b06b60994639864b00ca0b0c188819d068e002455c88b907160f141e3827b155a2b0c40f817f0ea21ee419f8815107639c43e287ff03d900260058065062208dc004829118ea1e0c750400998b231044628c53189a002c1328c730c96067419a87b5104a002410e8c2b015a09f440f87b9102a232c1248e7100b230d40f982cb18ee1bd415d86c7021e128408642cb989a002c1328c730c962314629821d033a30ac05682cd04f90676005806506220b2c4628c530d1a31dc3458c750bf20194626800b04ca31cc325821d052230ac05682b1186a018473888151d8e1ee409c81430f6e0672032cc4d00160994639864b118a314c6308065103e1ee440a8e71186a3acc6308c4d118a314c10e800b04ca31cc3258065103e1ee440a8e71186a092402c88cb103a1ed4412800918b20ac463b86f505761b1c08784a11d7e0432032cc4d00160994639864b118a314c163838d00c90b2e4628c5304421a2c3468c7518ee18ec1684065843a09ec13c85f7000e00341248e89059d002e4628c4d18a608741638c65001601946308331048e20543dc881f105e0e3416585f704f501966328c5907ae0192168c2410562013c4c9406580ca0b1c199831918f20b44489433386662aea168c2710c6a0b44347870500ca1ad2168c065001609c46328009118a313462982c718b231dc34682d1066a1ed43ea87e7104a0ae415b810f122a38ac55d8239062e0c6461c80df1cf50cd610e8813103a0924003827c86670ecc1d688b885a30f5c62c4065801631944628c4d18a6087462c806518ee1a341688247049239c419a800700b209f440e881f0f6a1ee441288cb07ae30d44628c5318ee1a341198009043a0b1c62c82b9056e38ac087829118f630ac62081f307be043455b84a10d9638dc74942d1918a314c63b868d043a316440988150f6a1ee4412881f04fa02b461582911c5609de1eb82b880cb08cc0058c65118a3134629821d058e3164032832f048e20543dc881f056230d4058827d0d1631d41488c2b02620f5c08983b3132d01964628c53043a) (ReplayFast.packedGroup 6 0x17662e085d88f1717143c541e78b8e079a0f6c5c703d91e362e2878c8f2317143c844b18b8612c2257c5c3095d12a62e184a8895b170c2564231843208c244ac8ad1129218e4568862914323cc569485b91e6216a404c8f3101121ce46c88728fcb23643f2453591d214d244fc8e911cd224647c889090df23e443748939202224a426c84d119d227642688c290c3213443044179142105a440c8a111011f8645087e08fa322843e84843919a210a3f4c8cd0fd117ee47885fa8f6723c43d9489b91e223222fdc8b10bf5226645b85fa8b1b22742c648979136163244ac89f0b19224e44b858c912322642c64535912614d2431c8950a691ef64488534882f218c20b400f8f7a003a793c74b1e4b1dcc0eb8e348497192c10d824a8ba717042e941e98b8e07a2791c5630bab17042ea45158ada16ec28a478f8b8a1e3a573c74f15cd23162e688c4910b082c44242e7844e0b9a758c0411d61217e10e885e960718fc581487d8b9621f2120c221048110261f48408881f0fa4207472989ee1ca20a5c4f9029517a62e485e88bcf17242f345e58b92179228ec4f30a39145e27985168a3713cc28d446d87da11b2205c3e908153c8605c8e1e881b0fa420644b78b9612da2f5c5c90bd5108e1f584228973172c25c44b58b9612d225dc5cb097512f62e584bc8f3f17343cf42ed844e0bb2177c22705dd0bae11382ea9c47089c71141f78b9e07da78fc57111f931ce3a98c729e3b15c471e4f1b8302071a78cc1e70b1212aa713c5630b82069c7288e269e2f3acc3b24f1582fa0d0a462c75711893c4e2e584190aa53af60e481cd02be3af2079c5cf01e53c4603d8e5b87de113a47ec5c91cb5222e44588fc9327105423f8439132621ba2ebc5c10bad3b3e0bc8ece9e1f1184786c5b9092d3c2e16983249e130de40b38ecc9e0f171c0bc81e89027204c1ec4f05829a3122781c14d039121a647488689e0339440cf4eff8d7a199c38a4b298ece238c47fc9010b8a23fc3c548e18b9a2ca2418c8e110613bf63b98ac2918f231c77dc5250a4638d277cc1f90306173c07e813503ee0224049845783b2115a77bc1f90306173c07f81f70b4a1b6c25c4ef58b9208042f44ef38b9a1b5c3cf854d020212ea778c74f0ecd219606484828ff721d4432450189da14022f1c5c90bc506a60d487fa9d93171c7644eef882a10ea3dfc00f11421efa457c5c7115d3bb60bc81a29dd7171c77541e183c211942d34eeb8a6607a2716c5c71c593ba6276814d0a053b9e2ba809f026e04d405b80e700a20134227854f038d3b9643587f49dc7040471f488b915a222a43ac90110e906a648088d0833f06a4292819e9dc32b2c4684edf8a4a148c1a1451589e61452405c4f31015235e46c88d69dbb213c1ec4edb80920cb2767c7710e9638d228cc4f30a3123de76788f69c6b171471a4ed18ad23b4276ccebf0ec93b5e0b4816100593b5623085a69da71d9418681a2916715844f8873511653a4e2e085af0ed63a4a3c4c5b30f113b460d183350ec93b3e47c88e48f131dac3a584ed0ab61cc43c44e759cea1d8271ace3503d13b360c3856f03913b2e27687310a053b260f48ec7903a0f62762c56f18993b0604f8e4c910b17243d385e88f13140c442888b11f222b4472890311fa1d843c486ed0f093afe33b88e49d7b024c044802c9d771cd43b24eb789da0fc427f48b5916a0cfa41bc901106d3ad64728764916b22d441b4eb39596238a447c901111e14d2755c7530eae1862754c58b15853a96395876490af17242b885e290ab215c42a4ea1920e21ee46c887a9d3b01f40d34e2b8b8e38aa718c74f06c238c274cc5c10e9e1dcc749c78b15ba175a28cc1670a313a462b2866d0ecd174e2af84df0ba5391607f8e449d0713dc2d34e7d80fa03a273dce25005939d6297843a9ce71dac5614e2b8ed638ac7164abb820239123ebc4f30fad22be55d8179115e07a4402c8571009396e2dc85e4907723a441d4e51914e1fce47487f29c731a8c70d4e2b839e2b0a409c81311fd31d63bb87750c3131ce27b87750e5131862e084d30ba9313627985bb0a31312627985188a2b0ff428a4c3589e61452455c8ad11550b9e0a182e697bb38e40d14b2b8dbe1b8c30c4b298db21e7a593c35f067d231e2e285d7114624043fd88ff118d03ce0ed80f303ed244e2ae84ed122520fe42b883e922b24544424add91462b2e48088fe958717143a8878a9577158c2eb4ab788321152556c8f911ed26de2e381d703d1266621e8997910a264e47c8866910f23a4443491591f2240a489c5030346232e44288f90fe1231e0f485330f15231632a879e9173061c0e44803915a200a459c765103f22ac45688ec903b1fec409c901109d11ae23585a68d77172435d422f808608ba405c5bb07fa145a3fbc36f0ad2069a328c2830c310cd64768305915a1fda123c81f11e6209c15b422b8c7a3ad2074c0e918c2002462482190456313414f82ad0556314c63b8c3510be2084470880b048d08ae0748c610012312417a830518a60024624822b05d2201c61a88f105621942182c2a718ee193c755881311e2201c0748c6100123124123c2f5045503a60048c490432091c40388f11026207462680e918a60a9473e8c3481d3207462680e9060a091c40388f10012312419a82e911652076123880711e2))) (q (q (ReplayFast.packedGroup 6 0x15ec71a504584fe0e7a142c2850c31410e41f890aa083156c39885b31f4140fe0be8ed0a07b2b9c7598efca07710cc69d4e979d2e209a81ccc83185e0474655503781460dfc0c38e4ca00316bc39990010bad27c64f8844ca06b229c44f8ff986ce3bc457386670e563fe2819c5710d0611320bac8ff114505be0ba801502dd40c63988764a05b05f439b902c9e8b15647a24e5b821612f24ebca171cb6275a817c6db0e2940b61af8912a05716442f15029848609c27ffcf7b11453fee19f88370fdd27c60258e7893af275c7fd8a171446287c51085ab1ffe0edc513876b13e2228c45288a715962ab444f8a250e621d2c3c287610f221a7c33386bd0e213ffe5108a1f1ffe26f24ccc7331331409e31f873ea04b1cc47ba50239e52408640f89f0a00b1b5c25a4ffb942e3fec72dc9bd143e080c4fb820b1cb6284c5129005203f05e479383ab1429396e2d989bd0aba27dc4be8a250e62407403d807d143215c472d501d8e623d9a80dc07d0cda3dca80cc1d71146405e7378e2ca02b20f441d88031d532414754501383ae1dcc46350118e961d92807c24d04d9403633e86810c31402e127826aa01318dc803c68f0c31400640f8ae69ff7287c4de8a21200216cc50b89d713e2228c45288a715962ab444f8ffb144a400c802c3b7144d400e3b5874b0f0a1d8437687909edf3dbc0d3500194423ffe4f888a7113e284c7948a249ffb03bc0f34ffb8e6228927fcc8a70fe6228c41b817d0346069c0a6807b065209c4161824306813fde0eb8f06959b162c77549d98d46286a4ebc9d913ae158c56649d98aba155c4ec4ff584621b8643088108dbb1b8436e86189fe718e42064ff1900a14a40f34fef8846154a7f6c17f1e493dfe2278f7f08a93fae47a87849fd303bc7aa4f438b6211fc7a184fe9fcf13fc75f87609fcb1dc4449410383b6040c0fb486390c623b27f1c17f1ce61d4429a89049fc339dc4244fdf80ea108a7eec6090e813f6e05186830ae63f5c22880651f613f6631e84089faf1a0c22a4fd591da22ac2eb4fd38e3e1d027e8c3610ec93f3e20c84b4919b03cc4664fcd811a06140e34fcb8b76313428b872b07de3b3a7e4c8ab0bb13f1e22d88929f8b01442054fc38b4a12727e0c63d081d3efe20a8e9491b716ac2ab84d307e2236a7dec40f0c721272083c103020e00b27a4c4611e913eee36d84ba9f73093c03c4fb7813a07127dac09d03990b8617087289f6707c42d34fb18a76153c0e54faf8d06114413980551f5b190473c48b38e9e22ca7d5c3251cc60cb27d4c18303993e9e0eb8e2c895f1dac36187910a5e12ba7d2c06d04d93e8e1f7872b186926661b687648a030fc42d889990a013e8676c85029f3f1d2c35e87909f3b0144206488b91161e127cdc6db09693e662548f979d421e42465c8cb0a053e5624185870f093d8e2d981530e6e140a21ec5670e5614741f7843d1ec610e2752cea518913e4e03480a49f231dac7c0c74b1f01233e0bc80ef119d3e3e0528f8d803a05aa7c5c90502fa14d27c4c87b10013e1e0a989129dd31cac7744f8586da068c7c1c5330ec93e0636187909db7011c76d4f7f8d0239e216bc75505ae1ca27bec58b0f153dee7378acb1d533aa471648f38ad623ca7a9cf531be13de63b5874b0f213dde1ce85a69eeb2b0c7598ae68f7b13b422a845108260fbc3de867709fd3dce7ac83351de13dc602380a49edf1f244854f6d8c6238cc7b5c6090e7d3ce637384b8932f265c27f418b83163ce27b4c7ff10f2233a7b3cf59066a2b9a72dc55d09da05e42e3874f15ce238c472888f0cee104c72d84fe9ecb3d3c5614f638a621d7c0d34f618ee63d7e3a5878a9e0b1cac7824ef186ce3bc27aec419096d3d6e1f88e4a9eb305f41b381a69eaf1d2c7494f55882a12aa7a9c04b08153d463368e7491d302843418137026a114402880b701cd06460c888e89e9f242440181ec9e9b040425c4f4b820204d27a4c6db0971392e2d5873113e2392c27f4f4795ba175a7a2c3f10a0211f47a1c8731111236e2808677114a175244ac89512111f1e25487010f8e236a7a0c18900593cfe3a58f3d8ed61e2a063c0c700593cee29a89050f213ce616a814a9e6f18f42064f359d7e13fa3a4c46109691d0e3a486010e853ad62ae87310b66140c48986770a663ad2214c74f0aba13b439885b315ce238c472888f0cee10a427f42799c4209e41604f3388b612aa798c58909553cbe2d587311e5b175472585029e5706240a54f19932e10e2465c8cb03413b3e78c87609d33227c74c8ecf07de1cac28e47e78f661f9a794c73115cd3c6629784369d9f19b43b44ebd9cde228c1674e9990d2227c33684370a5e1d9a74ac45b0951392633382729c8f01542064e2f8c661022450c033029e020445087cc95a7011c0258516920301bc2a948f98e56053428d48f38b6e178a478c72b0d3e1e12474c18b0059239e23e84a911b321d443648cf8b863c62466c56f1d7923260eb8ece9187158474c48b78aba38ba117c62d045d02c610d80b09163087c74a48ad8ade391a2edc1fd1c9107ae2e381ea848b086c12242cf8b82176a164c21f059d09f610f82c88493086c124421d843a09f213dc21d04f50fde1f283f687f30f941fc43fb87ca0fea282c4ed0a0908b610c822c8957170c255450389da140a27fc4ed09fd) (ReplayFast.packedGroup 6 0x4086046802c98c338947c280de925301340b949258b6e15ac2f348f9889a09a4227405f8702017c1c389be918315842eb47d38d3e199c38b445d8d062ada02fc8c107de42a484b856307b613ec1c0837b06b6017c494892512fe28ec5148b790e9e05f43e98a2f11462294453856d101620dc44f87f31e0a28c45738ef11eb2068c2d484db0e5a11741a148c1a152425c2b183db07020dec1ad88c1021e28ec5148b7902fa1f4c51788a70ada227c3f98ae711f2068a5f6c5ad0ba921662d68c608d43045c658461f816e03822fdc0bb01c1117643785c10c3e192c42c845d0ce211f445d86a10bf52de62b184e100fa0b3c7288f5891830e0402f897e90bb0f9c3248417118219c23e9c5630bae0b3c4bf85ad09c228c44058a2e8aef158c278c5af0bad13be111822104dd0f86333907080bf40841c089f9077a017a15fc05300ae145a02fc38106f628a41c08a3b2152425c2b1902107b60e041ad904707c2017c15f8f5887c305f485582bf8fe60f844fc405f8e9e043c2b1835b13f20f8444f876710761d3c0be856306b6017c2bb84f10bae230c4518acb057d0f864828efd075e28aa02fc925125200cc3a7817d0ac6170427d889f0a6a1d94324805f085a187c51780810ada202c3e98f05146222742d486710bae228c452872d10b10afe1ad834107aa160c277879107c20afc4148831102e21721f0cb7907c22fb215fc6f5057d411e1c08a3ca0430e041c389bf2152425c2d790b1204205fc3a785610b820f6c27d835b0bae228c4538e6f106e1fcc1a090ab0fce069a81fc17f0e9e15848238fff9ffe175a3f3c0331e0e07b42c281d503a6016c29a815907ce1f9a810c37b070228a2782c89f0fe63c12405c56d0a2a202c395814d207d0d0610d821f068119ae33590208b0319ec36a87148953160425450b1870228ea857c7e902b142a61ed90a907c223ca856c80110f61ffc2e380ef082a14d42c084aaa15715a40d150a98d760f6a853c56920353c162b48ae71e0a068a81fc74f207d429639086caa14715ac2db90a1986a312402a816a9d4b1d3c2b48fa703ae1ffc5ee889f029a3a9284fc27f01b60a6284ec27f0529426e1288664a1331dac759c7651d661e4284bc381146d06362a7818d096e4256234802c8caf1d7432b8454a12715b440550918d2611b283ec56d08a93e1602680510a2d278636a82b2913303d407c802c910f0254045802c8483013c12043db910e0f6c1c08a37110e0e0451d907d13c2221c1c0837b0e623e14514485d859239a41a04859806621bc2d785c10d46136422e847d07f2216442e85fb0fd21dbc0ac84f10276224222ec58108b61174447889900be105a840c5630bad41f64439080a0f336d408e8ca2a043134c2d785630b82389c0d18033085a10cc447858109e211f435088990f8205624fac0a10269278e338889d102127861c0888707b60e1c1bd835b13c627844ef89db13ea1d3c39890210ec941d63b98174a0e7168c24b50718a7e153c229506f854609ba82bc0a1089d3e168108ae69167188c71087b70491223631e8452910f221c837838707b627d482b88b30e6a16ac0a985030cee239444687c91f0922ce8379057110e0e1c1bd835b11662702834c0a120d138c677e90431c61415e1c383db110e27d4837837b06b61ccc2d785d7114e227c3b2874f14913b4e2eb88a7113e1fcc7694887953a41bc1c38887070e274c1bd8a4f0b56155c1ad817d20ad41be1ed906f15451b8637083f69e570764795506f87b60e1c4e783db06f62a6439a835b07ba05f4525505f85f20cfa7ebc1d90b4d3d8e02280e09e83116c2564cfda0f241d47d343dd82a641c21edc3db07b922de2b88fd6910f2a740a989d287bb41cc1c3838106f60f744e988b70f4a1e9c4434cf7831a3d02443c743153a28ec5278aab154e15740a987510e6e3d8c3b585b319c6220c4438acb11f61e443788784916f0dec1c0838720e60f744e9835b153a28ec5278737153a28ec0a9855d210641fc5458a7f20be22343e488b719fa1d0c1f8843519ed27ce2ad856513e533f63a18cfc87bb41f4399838107ba41ba847c17d02f227ea846c74f0e962942845c8630ecd42262b8845499ef33dc7178d00a10f1cc476c50858db21c3a841c5b90bd141f6840907d07021d0c3988d52a1030e0451a507f8ae217aa83ec3810e8628d41c0837b1452156c3d387a507020d6c3a78a3d0b661cc43b5876511c623945658aad0f221e1451c86ef0de236ca6fcc3f10e6237e283dc3f11a753b6676c84fea0f305fc71850778f4a354a816c153205941d6401883ca0e70e1c1c0816ea0e316cc489506f8e86354a657c117195d2f760bf8bdd1c5941b63a79040a0d73a043ec50698d061142833c13f032527d62b089f4a0cb05e45ee8f06a0c7015473c4f3b882a3cea830c57b0bad2b7656e85d493eb156c2b489f4a0bf16c4281505d8cb2195c2a95059a0b212da82dc4d50a01416615884b49a5318fc3a24d0f90de120a685cd0b1a1d05d60ba85d49a170be468542418c760a441204d0f9a1e34a282bc1a31ca2175a82ac74b2081414e2ad87350b623e82828c76b0e663dd2827c7331e2f1dac78b878aa09b1d94825c81f0ba941262b4889f0fe61d9c29981a2a00315a4800502d8b6640b27a1c3f11e85343e17a8d0e9a170c2c68550478afa)) (q (ReplayFast.packedGroup 6 0xac458e82e9055a2c822f7c623045a202441385cb0b9e19342f780b5816e02d22f7c623045a202441385ef0d920ae22f7c623045a202441385ef05761b2637f8bc916b20ba45d7464d8d1e172c2e682af0cc21ba437582b9057617be08785ee80b3001410782f100b20a3c5a3900f168a188c1168807096616fe2df82a3167916fe325824900c20aa459b4059800a2d04107823305e20a743268809104e0bc402c810f0576193440384b309062ccc0968b8880b30bc402c82b90c9a201c259848318361bf460544838dd6172c2e6869705461ba415486430caa120c37d8b5d0d4e2eca241cbb10d4e2d6a02cc3d505e217342e7827f0c9a0f5c40387c509660a941e982a716be0cbc5ed4005800a0a94178820f16822c6c5a18005051e120c2df8059057209fc36483d507ae1f12364c6c90f6e19323e2c5cd0b92173c14f83d317562dd41bc82148d9317342e7864f17d61fac5ae832f0de20f4c1ea82b88c9b086411782cb045a0a2401f86230c4e2cc22f7c3d50b92173c1eb864d02362d342f78b548c9b17242e78b8517f217be0df82148b7f043c02c82ba89070a3c1788b4300b20aec059c11702460a945ac40598dee1bc4604400585e2083c5a08b1b168608cc14a8005100e203c2598e8b11361ee43e885ef0f8a010c059805908622f24346885f043a2d640038b3b05562eba02cc5cb0b9e120c087811702462d6405b810d00b201cc59d8bae89070aec04086f7000e2f241c7c68d043902ce3e280430c5a1a7c5a1838f084a278c059438f89060fdc1c784830b96172415d810f0b7e132c2708b170d5e2c3a2dfc5cb0b9e16fa241c5cb0b9e0e3c15d810f090616fe5e48b2d0d1a217c10e8b59014e434a241c5cb0b92136c26284d716110e3e2e585cf0dee2f24596868d10be08745ac80a7016b049c86940b38f8a10941fc83f709da16c42df8b1f0d1a217c13d821d016a02cc32686f7090621b41c788928c9b16fc2a385390576193459a844c8c9b120c436887511261dcc36486c50c9a12aa59ac5cb0b92136c2628683162d2c7e5928bcd17921bdc15c83d704d22f023e2cb390d1a2f122f7c00505e201442498639081a10943e289e30bdd001617882cb000a08b22f7c63900a2124c2068b350d1a3ae417885c90b9e201c4068e8b0fd2087405380030bde2c7c0b380e1021e0adc15d83d50dee08445c390b916591f16178842513c62cd4346803516961f141654b3596ae2cd24f1c6230dea19144f1822c96970bc401a82cb101e1f445a54b658dea19143384b4b96962d5e5e486f702460aea5a5c42500a20874053800701022d2608780e096732f1442f821d16ae001c59d82ab175917be02884931d72103427d85ef166b2c942248bcc8bdf08740068158800b18ac311862d0be217bc30d82f1005e000c0028035007e2ce410e882110622cd45b58c0306362fc41c682c8966b124c2068b1f00ca306485c8b34963f2c7c2248b6c9687086441488251d023a2c11782cb045a000c01a803f0c3617bc311862b0c4e2cc4147821d16732f145b28bd70926144c8314b319662304a58dcb41041e0bc459c86eb168620a474082cb163608b25a1c5cd0b920ae45a583d50f592ce62e685c90f522d2a58dc62b1692188c5a2862d168600d401f8b1b173e2ce25a0c20f04660bc45a08be3052a2eec5b3880709663a2c6008be7055a0ac45d482e916a53006346885f043a2d4c00382ab16762ea25f1cb41041e0bc41478be30c4e08b440384b3054a0a7c1538b5317522f9c5f5c06116752f6e030824496df1fac122864f00c22f9c1548b5296cf08642a385490a9614e411782cb05122f6c01f8beb092601945b34b3196622dbc60f8c01173f144c85f46a780c20922107c2330d4e2e7c107500f8caa172c2e6868f0e0a1ba25cfcb9f21ba2dca5cfc2950b9a17245d1870b0f5d2e761bc81cc9677193c124420f84661a9c59d8b9d173e083c80750df8dd6430286ec3df1745083e1d685c90b9e0e045a7826d04e6088c128804516e604b410781b5065a0c9431b872105de008c01580e121b71aac30c500f846617342e487ad17452e8605b810c973b1a7c14a4b4f86ee403a353c233167617342e485cf051e2e7c5ca827f05061a9c5a783d507ae2dcc5cb83d317230de41084b4f851e2e7c5ce8b950df60ae4414881717421c4415482a3169e2e4486cc0610c9609225d0cba117451a9e353829f17212e862e685c90f511a9e2e585cd054a2d3c3538ba10caa1ba43848ba28d4f1bc432780610d4e046c5cd50d78b92173c10948c78b5a231a86ac671113a206a869c0690219179e01d82ca868b15cc2f3433d82fe40541a2433b867a14cc19d41ad835a419a868c3270a260c92867c63b051a1ae2865c0ad2195433601d8e20a1971a3415d8e9704394326030864b0d4f0aec73f82488bdb17b42f986a699cf432467383091ab9432617b82f519a5431e2b9820711f93af607784cf1d7a07aa862c57304120722861c72105d5187e02281270c3d430634786b28da71b4c20f84b4a17f1124319804b081d42f62af82cea177157c26f8174a173012c31984490819375e6ec8d9b0df6375a85bc9530cda250a759c74b1d6542d62128684a16718fc18f8744a16300540705097865a050c17750718026008c0b6504b802200740b64f2d8aae3cb2823d04b0ecd) (ReplayFast.packedGroup 6 0x1aa430c4f67972a08cc7b2cfa501492d3e1198b4e9eb71dac0ba4f598e9e3f427a0c3f11be111c655686770b6a156c39884ff08e22ffa31fc63f0e8111c623887849e6b134c0ba4f2f89b62fb2796c221064926ae26989aa9e37017c138409b813608e41354f0d8ad2069c3b3807b0cce09c2728ce5121013bc656981c697eb1cc45fa4eeb82f23c9255bc571156d3b1e76381ec9cc323fc2928e609db3116c07781e71f1212aa752c1790e963a94750ce6f15963a8275dc17906de2e8c57388e311de39bc42a8eba9d931fdc08b81ec9d8705e41b7883d106e0c14401884f0fee3aee0f6811707b12eb6119817d0e9e227c41d8bad15ce0cfc0a6872b05860caa5eec17d03462f743f7858b15962b0a75cc74f02f20dbc47188e511da39bc41b8aad060a3c1c19f8b430b160b0c0a687850e560caa752c36f0ad2238c3f78765061a2d0a47fc74b07b23b24427858b11fd3a867af858b1e0d39a64098f609c9715a41b787669bfb2f5c6fe83610cda2b926fec5650b620fc439a8fe69bf71d8447bc8f70f09375e33d867f18e92ba63a7874b15d13676399873115ad32d61bb823304d530861f584f50aa5307e06a80d90059306e2b7815f1e352fc62ad8bf098330b6460a44a39b3632d42518da0982b06040a54c13830a01e2605c70b048209ca604c22704460d625b7c18716de0732601c6331cf130062ad8eba9367137426c84c313652ffe27685b11121252e4a5894d005924be498892f0059265e2b285b507e21cc44cb8436810f059c5f14085810a00040434b9d830e2e723b1c7630a461da2280c4d50cda14025fdc6db1f9d2fe67508f4097eb16c42ad866d07e22fc679a876897df075c7f24be7830e02741bf81cc87c3156c39884ff0ed20fbc1f04b398ab62ce25f1c3851f6d2f6e19683250e420bba43ec10510f92f5e2b285b107e21cd476c4bd381460e140e24bcd82023d725e4c6db1bc12f163a587730d863e623e3c6a30cda135422d84150f8d2f062da83f1210d2eee5da8bb78a7617925dac10117671b9c25d4bb18b8a2b2c44785831ebd2ebe2f2853b0a7e12dc2d281f6975b05f43a78569113e1fcc41d8b87034a0d0c333807b048609bc138823307112eae6ce8dd697531d2c84c43dd8e6e0f725d3c55920b52e8e2b48f668abf157c7ad4b9f8ad23dca5cbc17f1ec914062ac8500972b0e045a24b918b563cb25c4c695219d155e2ab8e4a970f15a47784b358ad23d6220bc3e7082d27ce31e8b34835b01ac0d6422f8ad227ca10cc219045d1e262e28788966f15ac59b4b7d85b631ca1bec37d030e43125bdc4bb0972108484a4b7584122492168c4f305a12dce03784410845239e22d88e6859b0b341964b6f8a7a0d625b6c75121752dae4818b67955a1e125b0c56b0b6e30d25afc3ed07d62d7608084b696b70fa41f68f0c96b30fa41f5857120ad2d5e1f486130c0615bc28b8c3502ce1d025aac77f0b4d2ce63988b3896a737ec6d686f11bf92d36775878a872f0e5c2d34b478eb22d1a5a5c3e907d6027c2ba844e968f061c2a94b45846609ca5a1c36f21552d06119832681ef03dc23484b6967b430435986910f3d2ce62d9888b0a052cde2db8516966b144c2074b338ac23cba598c3671d492cbe161833c965b15ec2c588ae964b0cb431b82cd864a1c8439f4005859a001450b4b2180a218e475c4b1f8116402a584c6d50d9e18623e2c24d06b11ed61ac83d2867b1d4419e421b843639a22dfc03b0f890b361668b0907aa1ed2166c2cd0b7d2c7640787d100fd2c6e04087d1101d2c265c782cd87aa0b32449c03b01521f1632682308f6f01b403482b280b305740c54005800a032402c85ef84660a4a02cc059000a0bc411982a5053e0a9c2f78b9516a62ea44498be68bdf1edc1ea82a5053e0a9c1ef85ee8f6f2dcc152829f054e179c5a68b750f8a2e222f7cc2116c22edc5f58e7f1d85120e3a88fec816b1bd415c4059890617bc119800501920bc42e685cf052609fc1e9829f054e0a941a380b516120f5c5ca80590f6e179a584cb9716aa2eac449c5e70f8b1edc5f547b58b92173c1c2821089070014119848321ae043c17882cd17de2e8c3da85e68d9316bc80945ef8b32172424185cf172217ba326d06b019517be1198005019215242a58359053e0a4a2dfcbff07ae2fba2ccc59b0b3217342e7904507a5120e5c782cd8b9a17243d6420f96f60f5c5be40b597ce0f5c5fd40b380ba2cea02cc5cd0b9e0f4c14f832f16de2ea2002c20f04660bc45a0800500b200d41658807101212cc7458827016a02cc14e8b47201e16fc5a240b38466083c5a0800500b20bc401a82cb100e12cc7458809104e02d414785cd0b9202cc15b82bb07aa1bac24187af184102d603d8219052a02d416685ef201e09ba2f7c5cd0b9e2ed402e824504920cbc2f9827b07160f4c1ea82b70246302a166c2ab0b9a173c2f78b5f022e0b3415b838b071a0f545fa835507a517be2e585cd0d1e198437486eb0576045c0918b58816b2f4c8078bcd1cd20ab45d34059800a2d04107823305e2016414a82930bde2f4c59980b516be0ba45da85cd0b9e098460a8623045a201c4048e8b104e0b341c5838d17ea0d541e983d505721bfc60540b58b96173c05a45ef8b96173c80785ef179a2cbc32680b516b5193680782e9055a2ec22f7c5ef164a)))) (q (q (q (ReplayFast.packedGroup 6 0x3f646a948f791ee462e1d189c291ef23dc1b283c3138123de4e886a30b6a0f0c4e0874f0d7627342ad873111ed211e42386d70b22164c25a854d0f3d3efe25f8fbea30715843a581791d422cb445191831c6925a61d3918b12d23cfc48488ab146e34e62b084f092d3462c1d38d3912d215cc47e8a3093bf16cc7654969874e1aec4b487311efa26fa4b4c969225e277a8c5d18b23230e9c51e518f877e0e228c6c0db026d462e1d183c722e92ede2dc8bb70e9146262b985e4880b10145b051858e9e05fc19f883d1156200c8c25187a266238c4768e6f1156461671691838afa175a8c0c7430b46164c7e984050c6e125a826c561209945fe3d09082a2fb05e41ee4f838a4a3e0a69cc3a71a7245ee1d18a2a917f145c45f8c489a730f1c69c86bb074e16d451b85610bae228c5658f3f147945e60bc81e69f4719b42b2889f1f4614bc74850458586411269ccd3922ef0e8c8bac3a7145534e68b78d390ba21d0c1ea87311aa60f1c3d64d399a7245ba8b9c7a10bd545b62ad8a5122862a026a3c4d51d9d34e63a187311aa645b423783a7145e28dc1f88d391976102431988831a8e2b2c3368f3f147245c63d08a3ca2db45bc8b687310e860e9c1ea89bf06de3df46988a3d07860e228b6d16d22df0e9c51a516d8e621d0c1ea8d53074e40dc51b916d078e1eaa8b6c7311aa61e846a187310b62156c51e8a290e962dac1b28475210d45ae1b2836b06de276a8b4c3c30f5944a68948cba9bfb0fc465d4afd95ca2b6457e874f1bf93b3e2d883f10cda3b3a88ac385222932ee2ad85b109fd0b460c282d098bb326462e811119751176051845ca2cf05fc47f515781de116c8ab40e38516038a446c57501460e141198fb1059a0cb47d5888ca2cb2b4c0e551638c721022767c5651d9d45860c3837f0395457e0c380a306fe393a8a6c45b01de45328aec90710f63fa27f3c55b1fcd1f6640b87d8a2b709341375159829a0cb2432c29505261a7c432515783da3e248a64ecf89fe222433b886b11ca3b3a72fce5f0ec9455634d846ca02f131423f4ec786ca05fc0758ec691ef23dc3b2858b202e238a8a9c0ef08b616d42e381d70ee207ac89e87fd22a314a4448514f8e622daa8a6c4c509553fa626b845b1fd13fc643b887f1fe2224245ac74b1c6d105e1b788b5082d450e3a78bc09d8710a480e47d78ad61f5a75dc5710832113a20bcebb06de05e42b485c70e9e3fec8a18ec30ffe0d0c19f8e2d03da018438d858503a603bc08b82c90fee2e7c41987ef0c96105c447514b847e0a52199c3eb0665218e1698862a2933fec7544f9590de2ab47ca514786da0d9c567486386ee0ca23e6c4ed0ad21f343b2841310c53c462b58f85221927c620c857113e22ada3e6c5690eca23944768677060a13fc78881a6866f0cdc3e64fa3913e21a43b48fa3086d450e1b78179228545161bb8d2ea2871d3c7fd885107b125ce1d1912f1efa1cc44b94f7d86de15a43a58f7ca28309341bb826aa27f1b6c38848478f421b5c2f488470bc544f62e3845b01de131476c81e70a4e44ee44887fca2731e8442b513787de1cac5b043358ad201f433681a7066a1d8a89ac6830e21003e03181d303aa003c3f48154a2671d3c1b28764a26318bc3424bff88b62ffa895c8511ff70dbc44f87f310762e1c5738b430fee0cfc1a1871b027a3fea65ac24d19693fee1648e8904353b46895802c916b1d3c0bc88b5061a0be47fd90aa916b1d3c0bc8ae7116a3b423dfc7bf103144be1b781790ad2171c3a5876b0f163a84482890911c61fbc40187650fee068c39887e6a25b1d3c2b4884f10a220dc44f87f3067e2b9c17d81a2a2570644129808b01f6108403c512990f622223a0c6050c2a1d027eec5fd1fb9449e1848d66a24b180c3098740a1e717f48794ce399c6341437d8d0096ab184c30783ed16a9448e301860b0d09448682e86849f43156c7d0511f8b8e075c3b88470a23b0a7c13648b585ee22d288dc3db07c53eb602b8faca23301f462248978a6a225a88bd015067d3df63b288e31cde2b2c7be8f06a22b08cc1965097a12e0c9a889c3bb0f5144462ff86010efd443e7478b60a21b15ac3eb8f37166d442e3788dda85a31074168510984a609aa883c221044a0a4a243c273201a38ca240c4810af2121a882c0f9049e0aca6c9c2f71b2538ce139826b0cb638ca881c3e322030ec43d450ff84660a7287ec11303cd43ee0a1831305d53b2e2ad8eca9b3f367c6f286f71bb143e631c86930d6539d62b2866d09aa39d21fcc0430c5a0fe43dc880f043143de34a86b2a1eb18bc34290f38c0e1aca350cc450d423492878c7a707c538463c18e10a1df1c7c3bf4ed182f23b42876c24f04dd43ae2ff860d0e8143a607784aaa1cf433c3654b6b8ed62daa872c2910d6d438e2ff860d0e7d43860288e78a1bb433c84a4ffd82f23ff286bcd511a4a1bd46a44feb8ee22fbc7f54b6b96d63cfa29cc5390b4d434e390863ea19f180430686b2a18b137469f4bef8b8e2fba85dc4c117d93ebe0508faea1330d8482748f791ee1d92071c0bb01c5413e3a5904ea12b18dc39f4ea98ffe3aa2835c3670e9e227c41d8ae7067e1cac1618328a0c7108425e505b827a0b2282bc6db1e99403e26b84151db13fb6084802c9fcb0c246b84fd1852a038a7b2cf6504e53e963a18cf09ee7) (ReplayFast.packedGroup 6 0x192c1648e890491055e1d1856109e2229433b85af12d2055c0a681671d96296a0abc96902ae0d9451f41578ac228fc8c2918705861cac1c28328827300cc007896907aa0cbc78483a302720f0c16987ad1a56158427888a50cee16bc0ca82f102ae3b2c54f4157916204f441987c102ae0554020855682730e8c3a64033801e04e43e6803313aa0f1c09c40338ac213c445388a3106e39bc09c803312d20bc4477856102f21fcc1b781a71dda171c3a79023068104e6019827d2316158427888a31cde229c4b482f1074628fc8118426806704e42f883a300661d361e68a6284fb0e8c0078a5c80670dbc1d1856902f20cbc375896905e20b4c45c84f1114e227c3f98eed034e00cc13e8d2b027a22c441988350f8222740ac87310aae1d8c3b2862108661d3433848b9801e0f0c552482d8fde1fda3f3c73b0e5117c68c583c313a90f96020882c84fb003c1ea822f879a1eb209cc00f12d20bc41ea85c70f6204e4237822f07ca462c1b781790ad20e8c69985f10b661cc475a827d1aa517c64b482f1001e0e8c2b48a5d09e2228c4538e6f084d0d061a087e6884f05e43f987f706de42ac2b485c7147e24cc57943e587aa003c3d8896907ca0f344ea422f827211bc1ea800f0f6225a417885c7071608bc213855b0b661cc46a989a106de05e475a8d3304fb05440a78315063e34ac68882cb100e203c3fc87b904fa0b243a7901d0be2421c21483f6884f0e2c17889a1084e22e42b4817914922a643a78adf09e122e62b4817906de0bc42e385bb0f9a13c445188a71cde1fcc85581a7029a424c45c8a4312822bca45cc4df1d311f361e38aa4884f15a41b783d5149a2a844b984f0845f0f5400787b10f9a25a209cc3d5001e1ec409c84fb0e62354c86e8d4d045e109c3518ae2845f003c4b482f1071608bc570822f07aa003c3d8813909f61cc46a990dd1a9a25a4351899e845f04e427d83d5078622e209cc9a3045e109c1ea800f0f6225a417885b5133e1a8c6a686b7219e462c1b781790ad20e8c52e84f109b208cc4538e271a221fcc01a82cb215620343f48159027204f41778d2a95e71d3c3f3422f934608bc213c3a314ad08be4d1892d07aa003c3d8896913462b8c3518d4d084e1d6459e873d0c5e354c6a4875f045d2b8e1d18a5e93470f5400787b112d20bc41c587cd13462b8654389c9148a158427881790e9e2b7e7fd88a693470f5400787b112d21f344cf86a31a9a1adc2da89a106de08cc68888ef0e9e3ae47488e4b07f2199c69d86392182435a4d0c3c713a9267e1ea8aa1149a27442b084f106ca25ce4538bad14451f361e1842793aa0f961b7822f86ee34ca007c96905e2171c11781950ae60f943a58f3f1206241433b889f0f9a13b42ad85b30e623b2c27f800f0ec21d940a6835b10c607240bb8535084e2f4c52147cd8ae61d2c3e686bb0bca164c2ca8a4906ca05fc2419117143e411452d47cd9e120efc496450187ae34921f2c22f032a25a417883e50a0225cc00783a3147e13ec2b9886314c6058c3d0907f21062954205907b14ad14061f2822f032a25a41788973001e1f342b98b9d10c605341d18a5f0a0223f452b4501874601ec280903714a926762b988fc92e70f9435d892d8746296a3e6c3a3147d0f961178573032a25a417887cd001e23bc47e83e491df0f1c52843e58ae60f0c81b886302c62a3427d8a8108160fc469a8be709ae2642007c7310b66156c27685c70e9e0d940bf9133210e410447183e5008239bc41b888f1c5a07b41a0800e905b04f413e882d02a922e63d5919b1519218e1bc88b88f9b1aec1e38a9e845f25a4178822f0f9a218c35d897290c7462c3e6c22f1e7e241441d87f30e9625a417887cd06de05e47be912f21561cac1a0814d10c624b23e6c969045e1f3435d89cc8f9b3cfc482889f120619dc3a5855b0b661cc47658765226605341ad89c11e16105e11989bc845f1f3420b90830f4208bc467c3a314c508be3e684171e3e1aec11790830f42171c4678179077e2a7c5408ec314a1233e3e6841721061e844ea44178f9a0f5420b87c98f56420a3b4c2b51a49105e78f89690b8e1aec11783c715c646741b7817907461da43e48731079a105c19a8ec31339105e56f8417133d1f261b78f1f15e6268480d84e3228a2b823b4c36f074605e478f8af515f6268c03e85b30e621fdc3f787f10f9239bc43a867711de13fc3b48427085e233c6968af895c70f1c78f86bb045e171c8ce817907462bdc52d85b30e622eec5718ec315e92bde1b783a302f23c7c4b48af70b661cc452f8bbba2da295257bc5b91e3e2bec579914509922eec57b519d878e462a8b6c36f0cda2fc43b488ed060a1fdc21888f69fb303ac09a4f6d8c5a08c2696c6e7176d23de6a18f6d1a791f3647b8a8d11ee25a42e385b50d7627541b7817907462a7c53187311a5a15c43e6874f077e2942696ca9f0e622a048b683f106ee34c47ec8d2ca3372aa454f91998d461cc46a690dd1aa5465e712846c91ef23dc1d183c714ad23de4b485c711ee0dbc0bc85690746465c3d0907f124a34cc1bb83c714aa296c7618a3ea32f23dc1b783a302f216d42e383c714be0f3451f874f0d76296c3988bf514aa46562b887cca2530fc48948fbea3273e14070513788fa44dc3c248f791ee1e8483f8925138e27341f887311a76)) (q (ReplayFast.packedGroup 6 0x27a625982489347189c11649a1983e04ba4cfc05513e525ce1b2836f138125a68328eed0afa3942499c5171e6e312248ac74b10a61d9c2bd8fd490a71d2c59441df82ba077a164c56105911fc60bf81ec8f7b0d941b58a288593213c4298acb11560b222abc72b0fad13fe0a69064886f1d7c381442b86d615848c382f923090f860808fba845f10dc72c8e90810f021c499800f013a1fc409b40e78d5e0a72043c00f14ce0f84043800f0b8e16d449980e70aae25a427687310ab608bc48a8d4707e22b9457e84ff02fe1d3c4418bc11fce223c1ad842d085602740ab840b18e108be39885b51482027c2ad84ed0ae6171c0bf874f0f7a25cc333822e92d30f840078a6a81cf021c49985730b6a0f8400791730bd6155c5748a6b0e62156c4b48a6507e22f047f3835b0cce02741388135026e09cc05b82af01ce302c38840e782ae039a4b4c5730b6a027c4b44973813e1d943b0835b0cce3b042a7908892d3156c3988ae90b8e2904539817f1ce61ef448286671095155e04389330ae62f9a21cc415097e10e21f0c6bb010f021c2ab422f9fce238c1f7888f0826113a043c00f14ce08bc0438973133e003c2d7856114d625a4537809f0aea13642ea8b33114a229c0a68677113e071c0e2835b07c1267e3d8800f13d627bc8cc89ec92e7021c007893312e6299c2d785610b8e29ac4b48a410e62027c2ba817f0e9e1a0c3de49739266021c0078a67001e267c0c38a2d14d625a41d2809f1d8215d452981c706b605344b99040933f061c00783791d8225a2499c22f001e271247bc6390c6e30d2477c7331eb122e63d68d32810f08bc0078557138a158427888a7113e15bc2b08087145a1ccc7ac8be7148121fe026816c90cf21fc40281e68fe3036c50b445f8ed61d2c6fd422f845e24cc007845f11fa420c78f853b0ad61eac3f8873114de299433688f709922ed453447f191fa15ac535445f801e299c007886714d61cc4117845f14a624cc53788b906ce29043f8907f07861eaa3f8c7f109aa299245cc22f001e219c22f8a5311de22e4539874f07862902433c6bb045d1fc67678a6488bf003c11786bb14d624cc537845f14ce1cc42d984ed0ee2075c0bc85c70d4611c459c8feb0ffa2394433819b08b2116c0f38e7514d203ac7ae8a6488bf1cc42d984ed0ee2075c007893314de15a40bc810f0b8e3ad453386a317ea11c449e89391fd61ff43f8845f03ce069c02d88a0845f08bc2ab49758ad20d9c3a7908a92e308cc84e40e78466039a499c00f126608bc2ab897122fe1aec539876b1482409453549719266003c4b8822f0aae1aec4998569001e23bc53987a120fe29045358a6722862992499c3bf126608bc2ab917f001e29cc4648a52926708bc2ab800f126629cc3d085e920fe3514533859314ca12fc7798a689267003c46483bf14a523be007822f0aae1d2c35d8a67117315a40bc85c70b6a29ac3988bc1232a29922abc00f14d908be2e88569032a003c27885571146229c44f88b9045e29bc3d88b8b11de29cc1e18a411e522b9c5c38a6b0e5619b428a8a6491df2b2c2b481790b8e3e443a58a69111e11842098b5c845f22e4007822f06ce23a61df8a40845f15a427888a70fe6227c4518e6f001e24e40bc85c70346069c1178a4120023ca4579422f8ad213c445385d11172227c4518acb001e08bc1e18a730ed61d2c3c88eff0ecd22e600781951172294a2afcc1f0525155e477800f138a155c1b69001074a29042af8a528aaf003c4778a2d1266294c2ab8a65001e299c47487b114de13646a248e981421a0c5a288e88abf45a46994557801e2714533855f077e155c4b8c367148124ce00788b891df23bc4b882f101420e24399835b0b5e158400789c52102229c44f89330eca294c4b9c74b078629ca4b8c56106b6003c4e281790b5e420445387f3034e01ec4998a5312e2290481f83c714e525c61bb8a2c926716bc00789c52102228c737817903ae3f640f348ef801e24cc4778a6712d329ac2af8a6492670d6c39985af001e299c4e28a6509a605e48408e27114e01ec44f8763142e10cc09b8d431a6a036479b48ef91de003c5164915801e2992477c4fb06b6003c53283770aaf16bc533893d1272271452084d302f242043a788a3114a229c826886f113e1fcc2ab48b983ae17c44e24833906623b2457c9051097227c3b048359e7e24544ef4833915634e23e6c899025d19ae03a884a85af1cec16b45f18b5e22ba2abcb870e5a1cbc335455580d200b2213c55b20610f963988d46868315945e042c9a0c23d7a0efc1df183109f67de849882af025c0b181c48067164471f400f92d20bc41ea81e5001e00cc3c38f3f0f5a24244558d3902ae0f4c1c5827d139e292c1b283851a6509f679f8909115634e4482874b02f244bc7fd897082af0cbc79f8909115634e4481867705e2055c0ca8f090592218c667827d0aaa0e2c1698a991a5616cc39883e509fd0b260a689df153109f679f8909115634e409c41579e7e24244558d3905e2055c1698d2b043e44bc4e741579e7e24244558d3905e20e8c4ba912f13d100ce0078033154a003c01983c702730e8c52e4033806625a4178813903a6055c52841d38746158427888a7113e228c41b8e6f0e9e0d940e94157878e055a0e9c17f230a461c71683430ece07b439681d300c2) (ReplayFast.packedGroup 6 0x465e2ac850293270fc44c95195808e05c28c7c2072115462e1c582eea30f15bc61a42c780820b1a8c2c4fd1a7544b66a9912b9a921d7c699502b884a029241bc83722553c161038086887710ec74e483782fa44b21a1c837113e3e0c1a14e7582ce1f5a6f6c17d1e09200663b84331bd912be402890b100221ec07784ae90ef15c48158fce8ffb21dc3fe8e74a2ff33dc2a951738ab63c5e398874b1e2d3dde1088086976b2ed4706439b87363dda21ec045014a068600d80e0833310f40a6819f03421d7c0cc516d841215cc1c181671f8e07127a1c5650e623d0a8b5c38307c545a604b81caa28f05dc7c1835b0391451604e81caa2870fc46d248ff82f20dbc47f4e718e8637a22f8c1d70be117ce2a6844e843b193c346821c816312cc7458e710be602c26c3c17922ad314e6c3843318a544be31786b29e0316ec1fe84969c9b028c72645d79e02175a893c73506da3e8288bc0b901c1444e0c181f69b3b322c0888c3a968f17345a34affa32e169a4cdc99b0e62262a56dcd9d15fe1cdc56d50f9844608941594afd83022bf25f3c573040e2f9a0edc1db03ed38467088e169feb005417743f780863fd41fb4cd399a60c348934d5d8616357274ac2f91acd070e0e181b30aa514be43a8acb1d2a14bc3c84e59812e058c11c8e588bb313642ec50e98f4e41fa7abc5611ead4386109800ea1af05e43a78e51074e44aa7a3c5611e8e3d82578c17d06ce068a433caf110ce228a857cad312653f1e2db8ad3221934c606b80dd005933362608bed1f8e228a664cd3119920c046664d3185fe0c3469850ad8c66103a84ec47508620fda845c5730bd541ee31990e0a0cb1abc24d4d61801e263a675cd6106120c2c17a8cea9ac3419417b830d1ac1419666882f919b1418608a8c8aa09b34946588113191d208e1878629046213f4857880c9037206c411821d8492001c10e4e9d8ace3a72823c575066600b4047844ea08b07640fb503784120d126b1c751222d33b609e815499b733b466d82f71ac533b618482f519d9409e18d8e229d830e1c7604faf8282078a760cec1206e081404f8e4d030a06047d79027183e2d644a84faf9d82081404f918d0ba20f6c0e28faf22260f8a81bc205013e04bc1ed8e4d030207141ed82ab04d608cc11a8172a0630e945305027813e4072760c09f1d8240761108223070e09aa760cb4b040a027c60d901d183e06141c38ec0a04b15848235023913204d280ec387013e08140978c1b038a059444c501b8402395a802c5610cda174c40f87609de33bc46de86f31b693bc637b86f51c01216e2b781651de118860eb817f03cd086e310821b07ee216c40a45319dae1f5a21dc5250a6210ea0ccc5670a62066421d45198ade14626e5c20913ad359e6b38d6105fa372a6b3c2f305ea359a7ffc561059d0f761b483dc9ff71cc47be4fed8ad20dbc3b24557829a155a7f5c7a51249032e01c80ca9fc70eb48c74fd987aa45ac4f34fd58ea20d0a7e5c5ad09b617627e3c5c30b5a3f1a7e4c14102d530662798c189f7b028c55b4fbb87aa021a252c05f07110d2629384a511210b7e16f8349005a08d41374baf81fe2ebc10085910b2a12dc7cbc54f03ed3e463d390829df73bec3c58905121214d4401858503cd3bee2c585831616079a0dec1ed03d614c429985890b163e5c258407180e201d42a981bd0711334e678830b19a534b61028be6865334b4194484b8b5e15843a58f3f02ea2dac48286f910952bc60eb87731df60b3a296cacb1cde14b2577caf10d862bba7c4c5af0bb114862678e7b114614827aec3db07112ebe1008bae85c31d541704f51891243e279bc5651f953c161b38f0498c313cc630442982fa10a2405c36710153cc626590ac831b06240c64f2d8ab64072785c5c51fc5232e2ae88ca932712fc4c94eb588c61a725a6c7210e8d219e0eb8acb1cde1dcc5a6457982fe3ad2290c0ef099e3c2c167857d0af214840f58f8921d112b6077886709593b567bd8ed48a5b07ac0f6858b0a593ca627090bc9e17133c2ec8e7b11452b364518e6f15961e34566878e9e13107c43e4ed591461762769c6370e8d3b3e18087849d97321c08e8cb89d731fbc3f98e6f114e3ae2761c8ab10063ae6840857d1e0d2cb62b181790ea23ffc596857d1c693ad63a88e349d333f244844e8984fe17ba741c0ef172d39ee43a8e6f01de39d60f681eb0a623cc24f2c17903d927768a389dd06c22792071c04f01c539667d582729ca30d941ec4e4f964a0a6a713c6af093937ee0da82709a5b409c1924d2b89ca0b3a638c66d0e0107a67c181e88f8b061c1bf87c4983313dc3a24c13844e3cb2605c08f1c9d2d0e0bc8b4297f713e427b82ee8857093c60941d38856074a5fac36d0e9615842d78ed297a7118425c4bc18b963b52203c4070a2d2eee2308bfa976b1e0c7034bad891a12d2082c1051fd92e9e03e8f50973b1cc43b04b6f8dce11847e74b5d8c321df47414b4588c24012599c41907c1055e1c2815696532e74431807b029a2e9a57ec545030a39ea0e7c1cf03cd2bee333870095f306040ae81c695ef1b0c5344af586ce3c147544af38142463228ecc490a3a15b47474ae9849a09aa572c6391cf12b862608d4495bf15bc7e68517080e00b254cc37f16de09ac4f9c14300a7014c0b949ed8a0234ca4f5c1270525))) (q (q (ReplayFast.packedGroup 6 0x14e629b8538860700d4181819b163a08c2583c4e109ca2c1a75bc5591d6d375663684311ba92c1658284dd09b226a2582c9a509ca2c127a2c59109693a561f88a2e9abb3a546ae4cd98c621d12669ccd305fe0bf41808cd89bfb10947f9439787320e5a1a5c75506952b760a1816c904716bc2b08add1ef114ae3988dfc869300fc411421b8a560d2201bc0370435212e3b5884a922b158448a4f238b663c8a370c0430dc12bc62b48af08eef0794819469d8eee1a72215c08d085518a62b58fc68c4b189484e42c78c520b1a5afcb5f01bd0316062915495bf16ec56f4a99953205ba5d3c565174d3c9e0be906a97631d2c5d84ed9898a3b62791c55b210d26662b4899892d3158c4b44d6382fe358a788c5b11e89039e06d80e69e0716dc7884ebd84da06fc13742e18ef60b8273fc19b010539261eb86fd05711b8631686e1043138e62b987b09bf30144590849320fa3fca123c68d048e09ea203c5bb080d26d626089b49a9f0ae473f87ea987f1094211494d9aa235143778d4c925f08cc1c2826a92570e148a2491f84663eaa0cbc60f0c06065a213c3e90e561ccc398892b1f0e253206fc427075a037a213c93f187e037c48f895b0032184c01580270c0600844a889231a9e257c3a58f3f074e2414495842706b60dbc1b2891b125e3f5416982331acf1cfc1934d4f878e037a213c89f0fe6109c4a68fd5202a246a61fc0df123e256c00c802b004e00842b0893f03a613c449788a315963cfc1e1895e96eb15cc106491f923e037a5aacb3706422d8248fc3c5123d2d2e1ad8f0292ef1d3c0be888e92c730d41918516922f006401580270042245c4a5496180f639224a4c3e9003200ac0b591250a35245e398895a81bf037c49b4789870e3ed20cbcb5b122e0fa41f685b90931037e4ad91b30716252406f81970ac2254c26685af0baa228c4538acb113e1e241d2895f124624ac1db80190c2600ac0138603004224bc1c08233212e2f6c395873f02ce2b9c48d47898ee63e020cbc95101be254c06f91b30716252400c802b004e00840cb87891236252c3b88961077a1e947f591ad123e258c1058947122216d489e49618b6e15ac2e484f50056009c5aa81e3040617923c4cfd51299065e4b0891b09f6184c301873f0e621dc400c802b12c205b42ad80df23662524307860b0f122d2c3d286e912be1b0c75981971e4e25dc6a74b4b8c1e180c4b189470d6638e23c4c7310f1234243d2895e92c73c748918943216e1324700496189f6184c30191b30e7e037c39889610e6208244a4860f0c161ba44af86c31a9d25861049076922f036c35a40df81be25442d78917123646cc4a489611222133c79188a31cde359c4b14961803200ac013802112c21d3c3a5892f076e257a4b0c3e912c241a44a1496192c20eec4af4961898e158483a4917a366252448b8b4b12c215844a184c70776257c3a585af20e9258e1dc891e92c3037c4a8491781be25444a48911237646b42b08ebd123d037e8d987a701be08247c890e9128e46cc5ba8df91285037e8d987a71292184c301900f01be082c83f9083124a1cfc4a389170772258a48bc94307d212fc39883f11bdd037e48d8ffd0032008405280df201e46cc3d3891712c225de101891e92c3006401080a507d200ac01389251286252c48883f100fa30fa48bc96112ee245c1019118a01f46cc4a4911b04163ff406f891b128e05e40eb8943201e244288dd1b30f4e249488d91b2a37b1e9c1a251bb877246ca8dcc2b507b146de15a8e5092eb05f44ba4df992b60fa43098603129a1cfc6fc51b58402420a06fc3e900320fb401380dea3670e8c49f506581b641925abc5bb16ad3c063578f00a363080435d50338ba2084206fc5b9092e037c24c4ffd87d20fac81940df8d5e037a6b3c1d71ff935766b38d5d0602359a74cce991df946be28f8890a35b075c48f513d82f244f28d5c86b087140ee81d8d48a3531dcc361878ca34f15bc28b4fd58b6e2d5a7c3c56f1fa93dce1b68f868fc31ab47b940f18fba1f84066800101e146960b39092973b15643368b9c8ff7044c61244ab882a0fc422d84390ff612aa291c4f10a463cf2162c751058a3bf28a4c17d1d3a2ec43f74e698e9e05fc7528483229120de1b3817d0e9e39a441b4e5d8e9e0d9415a8e911cba394221dc10b1e910c1603e866d09c63a4447588ed10d60c1421d519f877e28527a9c4d707e23d4c07450158ad23bb42ab8764968705345a14b278b4a125a162d0430589211e3d08846858b05f41628b269fab059c28d4af582f22bd2773c17f202a3f5276ecf7b06c63b720dec4d103793b8e7718a191e3e46948748ee70d6e286c511919f12f946968d391a5142d469e50b91a3218946960078a24a3470f144fb4ee79e3e3b9a862c3a314293c5e0c184af81fa07da0dec6c3095e03bc0de4ee39dc6286241bc83707b13b8e2b885e51e2e1bac78f86b70b22286c35190c512fa34fc2618ee314393c5e8d18a17144641fc3d08a250d7626f4513836f0ad23c5c50f51a394323c7c50d85b5144a41fc35d87a70f4a287c5118a2723431cc43518b6aa33f13743518d3ea33b161429a4d87882a361a798c74f0fe205fc79851978b66465a813c721204d3e3e0238f8ea33702dc70f4fb5840a3ed234ec6cd0d39466604e82129843008401581931841) (ReplayFast.packedGroup 6 0x20c0368b51007e01845e5823b100e12cc86c825d174901b604180d1005e2efc11485410a6e27ac0368b77037e0a4c02288f91f2501b6041806d17aa00fc279804b1f8210940308bcb0c462ee411d8811052e22745d28b65060501b6041817b00da04ac5bb406d82f600fc0308bcb0c460c3c118880f0f7201b45e186cb058d01b604180d10b42167427a84f900960a5c5d2822300da307c063417b807e01845e58623061e08c40bd8bc305822e9414bc0611796192c041804b1022227440384b301a208a42798bb90d4e2d4414b840f084a0adc37f8bc6852f181431c8555052d0b06041802f04ba2efa15bc6230c9619c20bdc0d1007e01845e58623061e08c440787b9100e12cc041802f177e08a4163842504ba2e9432586a716a205ec7c98045052505ee0178bbf0106097403082291d7a2dda066c083008e3faa041cbb9164600d411d8809104e2f1c091808317a21bdc15d408396462f1c01a823b1022227440787d101062f2c31186ff086a19c41b8864b16a20abc5d2408396462f1c09180350476203c3e884f30caa020c3138223002e2e9402e8081084a10c48568bc281072c8c5e38123006a08ec4048827101e1f443dc80cd01a208a427985410a6e2f3c14b86250dfa2f0c160863300a2020c1ea840f1efe065406d821716ed03365918bb9006a08ec408889d101e22043e887dd100e12cc2e88b190b3a13ac279858f0a6e2f1c2f1812302f62f2c15b842508622f0c31990ad08120144237849d167e1c2c89880cd0c86196c003824917490ade0178bbf024600d411d880f0fa2020402e825f174905ee09180350c461bfc21a83710ce219d42738081010a13a432286490c8e15a422d817b0a6a21e4258423b9c420b2c315862305e22f5411d8bca851306ec8ca4037886600da11dc4f709e63362116c1bf16ed03465dc84f3005e2efc1ed8bd904762f443cd80d117aa2f643d587830e0e2f3a068c4f3005e2efc0308bcb07b6285c31180d1045a20343f488070ff22c642d0859f09ee150429b872b0e7e1d0c1d1863d06420c545e188f916c62ef41cf8043158a0adc564423b80c22f2c31184f3005e2efc1ed8a1701a208b4408889d101a1fa440387f916321bd432289e30cde08ec144872b06420c545b18bbd007e0ade09e83a319da0564458842917450a262798bd50e62287a11dc4f3157e08ec3988bd4847713cc3a140d1805e2efc27c82f105ea0c2c5de8bd5068e430a030cbd9005e2efc27b84f300c22e9413483db164600d40688bd10166205440482cb1c420a24178861b0e8a2f52068c7090bed0186017825f177d00be0308ba517720f5c068802f1012209c11d82b68ce70f7c5bb462789ee13d4317900687bf285c18dc3df17b108ee5dc831b04762d4218dc11704c22c8a11dc65b17720f5c11184f709ea0ae411d862f0c321a3c5e886f7178d08ee5dc83d705722f3c3788302805f0bf401740d197720f5c17e8bcb0c4608b4404882701a208ec5e740d1863603445bb431b89e6010c01d8bc316422cfa068c061174a189c591806d17720bf45e58623045a203c3ee822309ea13cc27c80d100962b94590802d178e11bc59f80a702420332068c061174a189c591806d17720bf45e58623045a203c3ee83d7044608a427a84f309f22f0c3398b3f0526275c04b802d0636029c0684673808a3f1c5b186730d9710bc5e3467397720bf4311822d101e1ee40308ba5044613dc27a89e3058e2f445ea86612011189e1ad822900f609ca2f3c435178d0dc602d811701010c6e23b8bc686070abc5e8408389e601448568425178e048c042406185fa13cc017880f0fa2018431686270c56188c5e18bcf17aa2f2c59090bf167e2c8c01d805d1cfe020403f84250336267c5b1406186362cfc1b88331177a089c03085550bcd01865bb831b167e0184022802f16a20dc41988bbd09ee0cbc27c82eb100e12cc1ad822909e63f1c353864b1f562f2a030c02f01062f0c0218b5100c20c6c59f880f0fa22c8c181811717710c0e1818b1d00fd0dc6017880709661fac122864f00c22f441588b50863700bc40688430452032418d832f16ee3ff42798371032a0a4c4eb431b96ee179c1ad8229063613e427b8673177a0bac196804709e63ed218dc229005e179c4068673177a210427b84f906360cbc177838b1ffa0ea218dc229005e179c40688430ce62ef406484f306361b2c5bb8e4f1ffb0f5c5dc4e4f86b608a41b881951c9e275a365c4f714221b2c14d431b89e613e4023831b02e519ce121835b0b42167c27984f90a861514161833106b20e7c3398b63008e05b40da8b768ce713e40a68bdb1451179e121835b045209aa041c811113a203c3e884f309f2020c59f803b1ffa179c8078b228bcf13dc27990bf1796192c5e385e7084a19c433986f90ebe2f3c84a8bd48bcf1674279858f0bcd403e02e8e7f060601fc5b1819502d93ff6025805516462d8c02e83031cff04745dc45e784fa102a041c811113a203c3e884f300a22f1c2f38bcb217e42b45918425006a01740418e7f163b065458e8b628bcf13cc5908bcf00a2192c37c86710cde10943af8fc117a900be01784f30c5a189c5e18bcf1642179c59f402f846200bc01a803f16462d8c7f5cfc716ed155602284f509f202dc2aa4fc789e613e47dac1b502d92c7627984f910fd)) (q (ReplayFast.packedGroup 6 0x1b6c4f4c7ad0e25276e113822119d50c0e18189c4933f134c85e45d78ac6175a4cac6db01fe12e425d85a51f2d243e2ca839e91f31d3c81248bf8e3a1d72458c205070e3eda422c3ed108922061f583ed096a037a43cc3eb07da3e6c06f48618b623ada422c3eb096e037a421c6db01be2c2240ac5c317fd204640a881119c120566c9881185fe0bcc66f47558c2a1d5401682e30e511fe60c081728fb713541f884808bab15842ea47cfa30626fa3e5c14903c51f060da87b3808e05aa3c8d07918f51e2609181171d951d7e2fe8f6a8d9700740a28fee8ceb07240c08bda8ce71684482466f804642c2323c743199118ae2b08f588127081404981c48c4f061460546258f5617a20e7c4b5096e1af407581cf0f2118762bd8eb28bef1e3c77087008bcf082c35d45a18fe63c9c0a68af08aab0e8453045058dde1bdc68f44ff82de2b7419344fd8e6a300475f850489d70e148b444e996c2391c3eb44e789ce046c0918c2e89cf30ec08c8caa89633474620811d1919129616e8728882f16ec5e044118ed62e5a1a8c3510aa50f7e347912e85773a5c15d43db8e7a3122197d0a102dd0bb60088f8c858f18fc887423b858e3572116c779065e28ac11d822d14ba1de4530877905da0dc62b0873310663d62197c3a5045a28dc1978a3b1a72228c7378fa7079a28a2197c23b077a0e944fc431b863626fa116c23b0f4a164c81b822d137e1de418dc3a513850b1e0db8cea847708ec18d8a2c845b08ec1978a2d076e1de41978a2b047628b41638a37077a27e40eb87a5147615a40ca84a514520d9c1168a350e6239c2116c7750b2613fc116432f865e0ef4163877906e20e9452e43718ef20dc41d28a6114b627f41b6917c86eb0e944fe4371865e0cc63d288f2865f08ec18dc779061f0e94529430382a629aa163c23b0ef20b1c52983a514590b1e1638779145617c41de89f8858f0b1c3bc83a520020bb61db8a3e858f1de481842c186da054c39a8cf0852f18cc3188c34849707f41a2423b8ef245da116c56b117d05ee31d841082b718ec31b8cd2827b08dc14982950d620382068c8131ce503361d38a108197081c7db408386f2072a036d0950655018627b84f30e7d014e3ec90d8808318ac118403983e604ac106403183e60842017c02f172600c4119802f172600c401c8bb9063a2efc1eb8672807300e40188bb9005e2e4c2d0859f09e62d8c02083d707462efc188831f073e2f543c18bcf05222c8456384fd178501060208031005e014c5c9404196c600bc5c9803100da0c645ea8061177e0f5401c802f172613cc3c18bcf052201040ca89d716ed010601c802f17261e0c5e784f316422f0c27e804117b200c4178815b0fda1f0443088451d620dd4237875f21ca1c2c5e5406d80c200c427b84f30651018627983da8073018401c8031005e2e4c279823307b609641338bbf179601b418c8bd50ebe2892036cba5177e150c2a28bbd06b20cc4509406180720f54018802f172613cc2a2853704660f6c11c806100da0f7c0e6406d89e613e40b6406196462efc018802f1726151429b8b630396066c20b405b958202ca01cc031005e2e4c11c84f309f201b40b68bb9006200bc5c98061005e2e4c13184f3005e2e4c5b185a1167e00c41888bbd0b3e0e7c18f8bd501062f0c7d6846f027a087c01c806d17720884591811d01a61f5402d80cb16ed016e5dc8b3f164604745a8805b01521ecc098890e819713d427c81f311320832041c4fd14b60e8c535406d97722cfc01882f1005e2e4c0ca806d16c600e40418311177a33b43f487db0f9e08b4591811d0196001c03f4083977200c40178061172501b60178b9300622ee418e8061977e0f5c029c233142d00c60178b9309e613e402984f909ee167c2d08031073e0bac1a383ab17722efc1eb8b6305fe28b201fc4f309f2151429b8173039500c627b84f905da00fc197806d01062efc1a78ba5167e2ee40178b9304ca098c5e58b23023a00c40304083977a00bc5c985430a8a0d6c1798359019a0964591406d977a00bc5c985430a8a01b45918083177e0d64179825b01a1020e0178b9304822f3c1978bb904ca0d3c5e58ba50df618742f3805d0c964354125403f89ee13e41768bbd005e2e4c279803f05e60be40418bbe807f13dc27c82ed177a00fc59f806d005e2e4c0bd8bbf04ca03420bdcbb907ae01b40178b9301a2096c5d28331159e0c6c5bb40d1964600bc5c98241179e2f2c2f380d1157a08dc60c878317a903462a0853708a901b65dc802f172609045e7826717961bec0368bbf07ae09645d2864b0662353a036c02f04c62e4a01fc4f709f20bb45de802f172600fc591825904c62e945df833105e628a201fc4f709f20bb45de802f172600fc5d2806d04ae033603d802f1726151429b8bbf018e2d8c0e5819b137d031e27984f900a501b60178b9305e6095c5df403f80622ee408e84f709f20bb45de803f066201b45df4083a1662f52036c07b005e2e4c27985410a6e01b404184551d19020e5e5864b00ba2f0c219808113d21f2a036c02f04ca2e4a01fc02f172601845e5803f04ca2efa030c05d005e2e4c279824b10321f44040842508663a345e1403f977200bc5c984f309f2151429b83d705e62ae44ca8acf046a1e240b889db03362d8a017c02f019a2d8a017c02f177e) (q (ReplayFast.packedGroup 6 0x1cd430e4b01890628320e7c413039d2b661df8a1293df2dcc5834443a0ba110c21142c1947a27540b782c0902b075c40a49e795b227ba4eec9dd13cd2b66580836d15b13d8e4fc836113f531e66508c79023a36ca297c76b0a5e15f42bc4b519476274c0a98b509e6f059c79b4f158e9e3c5278bc3d51e2e274a7acc6c313953d564dd848313853d2e1d389be9cf70ad44be477f8c0e18243bf435389a239ea1a8c35306a1235646a87029e87119406b8bf8932716c44c94f338b8a1d447c58e729e4f16d45424c23823604846114c85823e321240ece51103a1fc278bcab913753c3639587311cea262a77dc4bb097214ec2c885e49637289400789f6833b00d421a8b1b03391ae631d82910d713be64d589b89baf062482249b58c5e3aac6eb4829857220a44128e811d1626d231fc71d0c7d3bde0968f629deb0ff47354dd79bae1e7a480c06b12012c9e2ca8b269d4716547e1437389160dca45dc61307da2cac45d4b0589c62c122f9c53d0be52cfe4ea807d15012c1e0e081b10aa50f760bc83dc8733173c8bf43598e3e0e6434c40d383220d62067c7490a7638f2001c0cf0006034a2cfc5430b3e1e7a4cac1fd167d22f64798fac843b3a2c10e40b39d4602ca45dc3eb13291036212840c856f06fc10b4249806a19340ce40018c46192c15b88bb117a12cc4048249000238824dac38f000638824d2c9a51363136c58349ab936a26c2040c007010102c60588807043126964d284d9135526964d884df13493ba631c8f9c9dc3194c03382489d673acc4e64ea789663a9a57bcaf714e52cfe0c18b3e9da313544d74ecda0ae040436d84bb1d7f164429d85e29d6f45cc5454eb393a645cc4ea4eb19192273a670ca710e6229aa4ecc9d914452a660eb913a8d331a643bf48158ee6205448191a8860f093454c42fb85f60c1c19f4aef81b604ca19ac4f319c10c16182853306692bb65778aec9d2f1e9c42b44678986119a748cded12093186119826e977b0b4c5de4bd186fe15bc5e88ecc81cb03942dd8c609cff16ec28c4e7d84663af26fdc1b71bf539c60da82729cbf138c7d14e5b9be23f146514e598e9e0d9472f4e4f83fa267259fcb3f0495391e1df8a4c9b3b3e3c3144b7b91022dea5e1cef907d62f0a1c1c2092379024e1c18092833b00d40ce40618c62018218cc31921a5364e1058f90982b188c8664a6b93d629aa368c56f18291b3636886cd0dae037c30c42df89de0b7a0ccc5650331353e1d190d6890f2e4c2434d2b870a396268fc5c51df52e9e2718ba69a0f0e047b34afd8a962bf24bbc56912ed33fe25f8f4299e3054c89347fba072367408b87fa99db16dc2b5829d052a02ec8c94ce19c4a464a66fc07d099603a266cc569229130de0898c368107061c0414cc98ea62382202c73d0809326610386ba880f05a42034c2f88ca424c1fe815f208d306622d8c189787180c3098bc2983312fc7aa4c1582ca101a0adc4e31cf903de07b815a981707e478b4c0189e623dc7574bff82be3052255c559097e12aa4b7d0651e3e25ba5fcc5b91c4d157e13f81df070a157a5f1cbe302ba0e1404e815717263d2c09a889981be22625ecc6db0e912f56822815a97732ee4193445d8aea11725e8d19922c12f3e2698e989797058c11e8324978f1abc84f4bc390860fb472d80de977f0a7c1354089830a02240e6455f813a2e4c2af40338066215a5dec23316822ee67748324974b042c5e94b93844608841354b7799fe341c37b8ce496cb105425f88751e652d8e3d08e3c92571ac486d45518a7a154449544eb82c613aa5a8c4fb0e6e3e92595c6e701be2caa59fc59503ed2c8e356867f0e2d2c7e35787108f9b2fe47bc40cb84660e1410380cb013a2c7c0ab815d183e1f3258ec667049a0dfc04e827083df07bc2d344a98b861d3c1b3866d09923a4420a88e312ea21d42544ab983ca083400749eb95720eb452d81d7076629241dd89ea96332c9414a4b09846643fc2fdc5fb05292b960c281cc8127058c0494acf829a22c2564c20522d52b1e64c8c890236328a0d0c01103412b1637d8d3c8abf08cc58f855e958316e42b982090bc92afe2d087fe957b40646954ab98772281a4f5ce2b153d276e2c985a3093108e61c28239012e09aa40fc81f2265265625e80de92df3a34073496d8d560a0c14c496b8e9e40d229fc74f06ce3c32257c2011dea16542f5853f095d259e36d887692cb0d948b3491d87aa1ddc007481395860d8c4094887853a0a4c47b90f68e833a3c4b1452f8ed61d440bf8ac312062414556883b0f0a3b3c82f44678d861dac2da86a308b614bc43688f5226d09062dc8bc0831f24d41d1893a82f745ec516415b81fe211477b899513d62ae4120818f0e82221c36d80ff026221145e984b916f6119c06c86b90c0205ec0ad8637069e0bac67547418e82276a0c7c0ff108a27ac1208995175e063c1ad891d12d6259409684ef0cce0f444b6891512dd2596112829312c9247607f884513d609040c78ef7132a07fc1c480ff108a221c09889671da109061108241110e04c20c7c9eb01fe211448e818f157a09b41358705110e12ec2a68c08957b093448ec0ff13d63bdc422891d0446221c09882730e0a2dec4b3c0d914212476136826b0cce01ec443896712da2e7c48e4ab982d61f04026813093d726540ff8baf07a2) (ReplayFast.packedGroup 6 0x20d44ea4169880e0eb41738157090e412c833814d0136178418d82330f4a1d743d389eb0b920c9c7fc86c9212e2fec43f8b950c02154c87f912108261a7c1bd81690ee22ce45804169880e1e9c17383ad147e29841b38168890f101c1d682e702ae172418d82330f4a1d7404d85e11842177c3d389eb064a0cb45ed82cd17f6438c243801d002a05240a391110aa602942d38413083211642d984ed20020dec2f787710c8e28145068a0b141e13445e246478b8e2a647fb45ef947e29841b38fd886f713b44e989bb138627042ad8b0a8137055c119831b0e5a1e9c20b904b20e2026c7b88e671c660a7c44b84fe81370c6c20b87a71e3e0dec70f809b053e17ba20bc2331632247c88e41578f4e08242b9815711fa0dee119831b1612433c86e909685cf101c18d82e707c608241dd8417080e0b9c323831b07c608242db856b0776080c1d6837a8c8f101c18d82e707c60eb41dd82090c8d0b9e1d6840706361e9417386470ad616dc35d8203082e0dee1d2837b1f89191e4f587431e7a27ac1d28fea85cf101c10486bb080e1e9c3d289eb0b662b041738a31147228f48d08a3a85cf101c3a1831b04121e941d682e7046a1fe473b82090c8d1fe60518e4d0ff20712560cac1080d39de0a68f8a85cf35741738cd29b6316dc2b58db1002639da7c5c9eb074a3b6c5314417882e28f26d8c5b70b9233b46d888869a130bfc684427d9d1a125c148827c9e7b0b0420bca29137e105c51d42c185822aaa76fc55b115d2b960468ae49db72b7441a8751149d2b7656e8f3d106a240c51d8a7f0cee1cdc8cb4add8b66294451e8aab06c21cdc7d046c984660c6c19683271db63dc428a8adc882f39cc482889f0fe620ec20b440787660eb41dd83b9080e3ff41dd83ad077216bc76f86c91e8e101a76fc3ad07760ee48078a0e90673f1c5314387870e20ca4d0ca4b154a2a8c51b8e7321323e2c1b089050aca20ec53d8edf0d0626827b1ca0d1ec63e6a804c97b201226020b4c23306360cb40a6906d13d605a428ac2330636425c28a90cf16113fe61968143064d3d7e453889f147e29844e185610e9e3fe233ac1670ce919ce3398f5ea003260c4c89001131d403e5288a631f4e39bc4518d390d9140264c8903f131d3a662d78e988d932a8c5308a0d0d922aaa457c74b0e6222bc79f50078f4e249240acfc3074a205272bca4f13a60b145554bcd874a24da40aca6106e228fa1d7c5e713d6082c72b8f1f0b222a2c5e683b9152a205450643878b5e0e9451e901313f10dee53089c314c62bd44fe431ba1520c6c1d7837b00be0e9451f431b86360ebc803805f14ba0eec1c3500780be0ebc1d2837114c10c6e1d7831a870f0b14552431b87020e1c18d50038ac615a4551500192f223244bd4ffd9412292c2418aa4880f298c5308a5d147e40fc4fe423d847a004c2b585b7080e39da7f7c025002e0884112910701c21abc14a4feb938628fc8168a2a96032aac5808a4e9fb329848b98a629f8f0e9451e483394c2270c531883314553f1651f83a514513f0e52e83a5146d3f062d788f89f6f16942ca84990522125a7daca3b22e628f27d2c55d0a053e7639290fa9f37158482748338e9620ca780c5b50f0926662da8b66875f42a41d78f00906720cc4cc4f01870e017c1bd83b11e020d6c5fa89bb1412283c2b1904e9e032aac50689d3149e2cb45514bf59f161584780817906e22fd45284f8b954a292c82889ce9e03275484c89c09cef464c4434db1a22e3002243c3190e42121a6b3c2eb1ab92df639d8b7c915b037c08088ac97ab164c46249a1814640a2044c8b1013a03ac044815f134123c648488ab133d22fe34786e88ca30a7414c823f0ca122ee19688f1052922b630188ba8857042421546cb87da2f3406f44578ade22b4275902081ef03dc21084568857108421540e5a34a15d42dd83fd0a2a1b2c24c91811e0203922fdc5fb05391bb63768db08ebb1cb445f875d0e4a0c9a30ac2270c0a088430a8d668e5b18243af90968a7f3114692811d191d105e29f82431dd103de279841681e703cc2a7818901ed03ce07f80f317a91b06119832a8d7f3de480186c10d7e1cbc3968e769e771c1c8a588428a7f05f429f4f158e564562617c56f1f1518761b6861c8d970fb4617459b8b361b2a0c6c84503193ba61b38f1493bb3f644ee4b05821e2c1266cc4931dd1218e1b28cd88ceb218c33a4c2f8da230ba27ec55b09f91b2e27c86ca81e302a4078496f8d7625ba55cc3d515711d56309875481370e0404d41078216037c0834897847a0cb40268292894f15640bf875109da17142538f3a8c43198438a44a782fe13b40eb8559082a14d444b87ff094e18827cbc9c9138e2aec4e54ef39de6168c82b489189da16cc4484f7794da003c5044e7f83ca3dda5d3c72b0e6239fc4f5419989c601f444f88690fe606645d34f738e6a3dca7c6cd3b08f635325b2cb6510d930de47989ea932715644c94c2d986e30b2386ce2f22c61c32667cccf230a354a299c4151fd2455c43d8533120e3cf27c5c1b5215d10e630f8c8e833f2d843eb83ef029a067c21c4b0b8b8e05fc3a78b0b1f4d3dae0eb8a529e6315940778f309dcb044c0908cc4833f3b940cf4f6786da1b0c30e4f2780fa138c63d4af795ee29ba678c5b31e4d01ae035806f1c8518762b4874b19e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24cc0b380cc833315ac2db8199033e285c4de8a19060a0ebc1c38a2687632b6450a43af942e286c89c8a230d6e276415a84dd1b5d0c160cf8a17033226f450c880b14260e8c8cf419f83323b8c0f6820313ed06660f68199033e0ef44fb419f937a285c2b585b706de067c33684e3056a0c1472f878311a9067e2b58a1706de01f40cc856503da0cc455a8b63108e2ac4559819f0e562e8c1e68aae86630f248624199944e07b44fb8199137a288c2b585b70662285c1c3c3a3142a2b641bece911ce50cc61019006833326f45138199120a3cfa0ccc5b7033107b60f68a1706620edc19881ed142e289c1be901f13790df63a5876b0ad616dc1c1837d0412288c0b38ee30cda28442b287330ec223f447289d91332286a198c1ed142e15ac198838704123b8c21285651426289c84c8a1111fa45b21c3c3310ad616dc50989bd15ea289a198c1ed0662285a0f6c1ed218a0dd61e38a2683db43140f6817f15b107b679f890b10aa07b47288ad883db3cfc484880303da03bc07589050fe60dd41d3800f03ca043c2db82b5022e046c0898a231e2e28745088f4902ce11747818c2f18550dd60bc8ec911fd0b0616082f8850b0894142435f9de2371470a86ff1c150c6e1838dad1b6e1bbc6dc4307860e1be43798dbe860f1bb46d742f996a61bdc37e8e0e85831bd437f8e0281e715bc079409b876a026a0f3c3cd144d05d639887371475026e2d78089076e0efc50a809b13ed03ce0b291648137404c513408987660ee42e983bb01120eb47fe8a5c81130ee41d9809b075a022418d81e70af234e445188a71cde16841d7409b8112026c1028be2811303cc2e98fc30112174c079831b07620ecc4d040f3860e16bc1dd8a3d0ed603cc1d98a2881e70c1c17c89bf0ac6022404d8b2d0ea227e40ff80f3146605d426384c105810c1e1d6835f06ea0ed417c83ad060e20cc1c38e5714c10e1e2b083a5209e0db44e1435f875a0c1c17c81e5070d0c1e1d685d306bd0be604d8205013a463417c85af1d820eec51d8a2f147a28c42b0874b0ed63cd217cc09b040a027445882f91a5a15bc18342f98136081404e918d1d820eb41dd8833179a0be404d8205063602741dd8ec1203a22c40a684a71db617c44f542f990661dac2d786150c020be230aca4f148629142b0908d1e6918063b58361158629fc4788a8a85f31dac5618d63120a242417c889f115618ac53f899f151517c60c188cc8ba7022404d857b8636082c878457993a628342f88a60894f27e47b18a0e882f16ec8c34089877202221d7c57b13850dee00a802b0286034a0e7c1011131032e5af80ca81130eec044837b082e0ecc04d85e713d616cc2768aab0ed628342e38aa7149e39cc3a8817f12060eb453081d7075e224453f8459094e156454a81cf1e15105e04d87a9159215e21bdc3b301360c6c2e980890bce18544f583bb16be032c20b814d06f6423441a904106ce29422e9c5d30776022404d831b0f522a945048ac90ed6273c464867314ba0eac52545d3877602241d6809b0ba21ea4564831b0766174a16bc77505ad174e0f38d39114639bc2b0896b1ebe15ee7d389ba83cf27044fd85f1147d022604d831b01120f8c105820503ce0eec51d89f9146e1f3c51e41e781360c6c04483e3041608140f3857b0af32a8c5558a0d13a616bc59690130af115ee04d831b01120f8c10583b106bf0edc40a41e781120eec04d831b07c6082c102873303ce2fd41d5835f154a3ac452e435f9eae20ca0f3ca0b141e212c504408983ce28ec04487a50136082c2f389eb03ce156c51c8a3d0b661cc44578b6b0cda1a8c160ca2f15e628c20f3c0890f4a079c04d85e713d60c6c5558aa70ed61cdc160816f13a62d441d2835f0af329841d58a4e8583026c2f389eb0b663b048638a7f15161a8c445886083cf026c2f389eb0ab60c6c3a181e70582413c17f883483cf026c2f389eb17ce423404d8ec1159e2b72044c7a9076e1ea4044809b0c2e22b2044d1010af23f0c04d831b147628e44fc8a291456249c2d7817f03ae1d3c2f889bf040a3b0451785d3200a228c3988e6f13d6079c2b780888af3440440a423d847a26944d48ed11371145667382fd05fe0bcc668448798be0bd46234407857e3e1414e42e78af615e211ec9b1047905a62b48168847b2c1458684d7162905a61b6904e82af218478a88da827b31746168117023a322204dc3b3080e026c4798407013604f410186ba827b101c1d682e70136121c2e4856b063608cc0ab87a7047a36c420281690f4a13cc300851502791806119831b1a0e44840d68e328a2b1804580880b0a29180651f880b14c1145652888c913f5121e3d3823d063608cc0ab8b61212e14543048e6b1a0d05a6279823306360c945ed9093028e448468341578ad6082433a413d93823d544ea409b880e0c6c04d82e707c6080c10489eb075a0eec09e814d02ae1cac2d9837b211e17bc7d28913110639bc7fb8a0d06ce27ea0abc23309fe225c0238bbe827b08cc5ed82cd123e008c00a911d0279026e1dc8487075a101c173815720e23ebc8259067029a026c2f085df063608cc3d2875d0f4e27ac2d984ed0b9205a439590e321de0dec8478fa51196244c441807b15962e5471980611e26169c22c86010ee22fbc5028a0d14163e045074601947e0d9c530437b93a6) (ReplayFast.packedGroup 6 0x29341b3917284170aac09a420984fe017a102c2fd060235ba0ffc637169907ee09090ca83df150c2a4871883cf36146c786f71b21067e5cc8b9b0b4d065e0cf819703ce13142678b1483cf3be40cfc9b3033e133426889ae833f26cc4d684e5161d065e58b89ab09b62c42049c09301bf07b449d4093874e249a044d10700bd00ae14a805e804f032424240218b2641ca00cc8790c06182c00c86cb0d0a00ac30786b312b6254c4a386a31cda250a00cc95b004200647ea8951004e109c1d18093126e0efc498402783da24fa00cc02b00420fa400c856b166e2d844a483231b62017a00cc6030056183c35981ed0f6200ac0f683e90032009c0708217128e3e34647402b804216ec5ab81ed01be172c1f684f507d600ac2b587491c8221e471e88fd032e1eac106879303dd00ae015808912a2256c0108b57123615a406f83eb175a1af427888a315963de4373895e811300842dd80df07d238ea015c02107d20fb42dd8498804321e401086030c1e1acc0f380888043067c5ad8879004207ec8914021833e2d6c30180df13e2250c0cf8b5b10f2251c00c802b004e008448b895b12a6351c4a54089833e2d7c06f80190c1e00ac30b83eb0c0616e45ad8e410d6a022408387ab0c4a2dd471e41fb8c06183c359819f01be0fa400c83ed004e2d6475d8e3f13e22204154815104ce3f420cfc87903da180c3d889510c261cfc00c802b0c2e245c0cf89531222139470641ed8112017a0f3c0df0c26185c1f5860316561d220cfc1cf1089054614c805e829f0a6c02f40cf88c63ab424b409b839e04ba049c561103e34e2033c76b0aba13b41b18ee71e662f747158b9700ce194c0a7815103aa1efc353405f83fe07b451181e7144a017c5108ee3033e19b41f28565115e286c51387a52105017e51281fb13ee081451381e70136284c0bf80cf137a017c5088e31075a285202fc05f013a079c45881ff12462484049815d204508161dd81e683f70ee40f340cf83ce026c509874f0ac207ec4fb83bd03da288c06780cd144d07ee0be83670e9e3b0c75c8969166a23b441e81fa83ff079c02f820b040a07fc51089bd013627dc8478ec31d72284c476883d144a1d3c5788b3503f72e1c5738ee900f6199c17d82431e3507b651281e703da28847ab83bb144d07b62bd805e83cf289450b81ed1442079c50a83c513ee017c78289bd033e3fec1ba41ed944a079c50a8a171eae289c1e489f703a60f0c50941e78746285a067c05f099a136426f8a1d1436391450c40cd8b5e3d6a02fca25019a288406781e71426026c109805f143e16ac1e883c1144e3d1c50a41e7819a28840f389f7207e289c06783bb0425079e06780cd1442017c50f85ab07a2289c4618386819f07b451381fb03da289c29080cf12fa03345108b8b03ce284c0f68a270ac2082455e8fa71616288c737841311462d147978a1a83cf079c0f6c74b019a28842b08e92819f033451081ed142e026c50980cf144e40fc1dc89f6819f033451081ed142e026c509897d019e286c26d856117da229c44f88a31cde1e8c4778a1107020f444fb8fa7220628520f6c0cd03d9033e06680cf03db0f543d6800f066227da067c209019e28645dd80cd04122dbc3d440cf819a288450b809b142625f42708b79137a285c04d8a130e9e15842d782cf114e227c4778a11174e401451187a31eb6289a066c20912fa033c50b83af144e1dac51280cd033e1d2c0f68ee3060a1e9c51183e5173a286c4718bb715963e7a182c0cf12fa289406681ed1dc60ebc513874b033e0c1450b83f11e460d6c1f143af944a08244238a23019e285c3d2897d019a067c0f68ee307ca0c168418a1a83db372c50b40cf819e0c145118e7b075e289c512819f0ab61cc472c81ec875f033c18283d50f0e1eaa182c7a1144e28940cf917307460d941d840cf92fa082418286db019e21dc4798a1b1432287c26b83f10e1a37c2182c97d144639ec6da84dd09c6286c78e8a18841325f450e8305075e27dc10484a7144e28942bc8f1d14323cc41db4579894e289c4be83af13ee287450d91530a430f1c50a44a792fa0ebc4fb8a1d01de28943b58b9714261d2c71b919e8413082450b897d075e27dc50e80ef074628542538a270ed62e5c56c44a78412285c18283a3142a28940cf87310ab61e841e18a23142639ec72c43b7879a284a1dac36f22e50ebe1048a1707460e1a104c3b9060a287410483bb1dc610544fb8a27144a067c2b284ed1e160ecc509420992fa0f54182820913ae03345124387878a2852182c97d14422874267838711462b2c1828a27075e28547b08a24875f28744be8a210a42468a1c3cfff144907b60f68a12860b25f450e8a210a4207ee1e889f683db0f0c862405f944225f4182805f142e07b41d183c1142907b6510830512fa017c69c88a31596285c5098e730746289c1e48a1480bf0bc42b081fb013607b44de8a13143638a402f896a860b2884508838701360c121c3ca11074e285a182c371142507b60fd809b137a284c5bc880b1431067e50f80cd033e1aec100897c833f287c066819f163607b20cfc9f7143e03340cf81ed942e179c4be419f943e03344be8207137a287c1d18a1506ea066679f8f7d120a1cac3f98b430fad03360f689f7033203341dc8a16819b07f477184250b6e060c42d856b1c9e)) (q (ReplayFast.packedGroup 6 0x454448140e38db60a9442287a71df612e423484bb08422f4c5e4884701c604c410382010abe21943568819903226ea356c22510f227244e389d51e7e0e9c48189bf0cee14ac35689cc90f30e8c43c820914c521e61d1836f033245cc1048a5a90cb0e8c1048a608d5b0e1c781455f94e229cc4ff89c51192082452940e38db60a9442287a71df612e423484bb0842153c29d8bd31792211c11280e3103e08cc305855f053e1b24135870b06b61ab443288791d6624b414d807d01d2135c440ceb715190a6e14d8a8090f333842d54865930e262c4c4898f07e24234791455f8a9e14ec1c284eb0abe3ec240fc3c5041a077c275802c81c71b6c15288450f4e3bec25c8469097614ec5e9884701c607f440f820922ee261240fc69b1c3e08248b083d28d3704640748115103e30c2071c6db054a21143d38efb097211a434d85910976107c210853b17a62f244238225041a0f2c1e2829f07122774135884b1d1e038c11a802d10ca1e2408c8c5690cb27741c4898710ca05bc5b0872b22ee16aa432cf2b0a2e1c844cd8dd51bb91ea6619811b18ad046608c87a884730e1411c908b04da1c2c2fd46cb83da083430c86cb08ba0e1411c81b5221a3eaa42dc73b1ce9212e21382fb0cfe1c42405c80b140d0c7618e8a6a908b12ec75f84b89067002c1cf4789903e1e24004482386ba293a40fc78918450a1632a828490171cc42ad880b13f644cc1d188e313fa2b2c73983c7141d0b4e169805e902b0dbc40a8f57141120661ea8a0f032a08441b78815a2e6281c2b585b706fa27ec405c3a3077e27f23fcc4bf1be10da61b5836913a51f863f086f70dfa38623f0ce070de2382a3e7c1b5042d1efe6d5842f1b6915de2858742822b046c08a8c26823304642bb47a99d96048c64244cf8e0a1c2c267464d8c9a38823d2c21d100d1e3668e8c8d022632b2266c4d9099a2a0a36ec24d05650d3e1a782b28d87057c0164685829600b2165d07f0d0900d601a82ca8aef1e24765811119290ee66e08db30df236ea09cc13914d90be61d18a5881e31b7401982f901e203f406d813104ce3bc2078c6dd00660be48da83b901e229b42bb84df099a299455d8a688aef0be48da83b901e229b4539882314e103c607882f9236a0e9c1198a3681e31b7401980db0f4a1dac07e846f01e2137c266813303f23e5c2bb88a315961e32078c2f901fa11bc06d810f03ca3314651813101e2099c40c86c31c011e9611991908d87096486c8d7e85f30ee417c431b954a1b0c54842f98dba1eaa0fbc3ed03ed0b0618d82c10df60be236ec0fd03da15e436e80db040204c413386ab0e2e1e6c3d642c5948229cc4e28a2d058a294a2d5ca4114e62714538903d14a514c633282fa863b29c414c8a7284ff0c741888f2a806707b4537803315523d5c5534033954e2aa455080330b6e15ac27985c90f5609fc1258a0b074e28e428c81670e7a145c1c2823321a20b0c2988365149a061c8af91210c0514c61d18d631c8e297a13fc5b70ad627441be85ab149900ce550827f0065017e298805e880f101c02f40198032017a3d1ce2700bd1df67db805e84fb09f402f475d9fde017a27ac4f500bd17ee2fd805e8e6f22ec02f46c18d82017a396d0ff00bd1c3679d805e8ddb3d0c02f46dd95de017a365ce7d00bd1b26630805e8d6f2f2c02f46b5977a017a358d11500bd1abe744805e8d5b33b402f46ab963e017a253c4a700bd1aa64b7805e890b121402f4675978e017a329cbf900bd1946591805e8197032c02f464792da017a315c91f00bd1866497805e884f109c02f4617a0ca017a30ac86500bd0b7e16f805e81cf039c02f461392e2017a307c88d00bd182e65a805e8c072d3c02f43b7876e017a300cb4100bd16662cc805e8be31aac02f42918522017a11ac23500bd0a2e145805e851f0a3c02f40dd81ba017a146c28d00bd0a0e141805e85030a0402f40d781ae017a119c23300bd1686354805e8af31abc02f429d853a017a241c6b100bd08de11b805e852b1ab402f423f847e017a149c29300bd035606a805e81b3036402f427f95362aa413f83a314be0efc14a427f8ae61eac71e4033806615ec2bc8a0a806707b43d58cf115521dac55085a10af62a242d58a4d074e120c7158f7b172e28e452f858910da03ac0778a9300be00cc13f823314fa135c43245e7910e017a2d5c3bf15c5036e06d805e8a43148402f45a183da2a843d5898d154e2aa42d085ab040e27422d5c5a1211627422d0c74b0b4241fc84185ab14de0dbc544834114f9174e1b783408b57249454d45a18402168454d8a6f0332282a2d0ca6f1ff6282a2bdc1ed14dd15e61e28ae283b7076c016455f82ba00b22a4c31d063e146a10ec4b3043914c6119837706490a1634b82fa80330064142452180321942082c019020903de00c80f689eb006469844578032115a267c0191369034e00c80d2873300641cc44a7803224aa242c0190abd0d2e00c834a884f00643f043ed803233da1f5c01915f90b7e00c82de87d3006429843e380322d721dec01915bd0ede00c8c1e832300640c8400b8032002a1d8c01920190ebe00c86dc870f006476b438180323aaa1bac01918e90cc600c877c8647006472a43058032394a17dc0190c3100b600c802c859f3cfc8218ee8853745cc53f42998b66453a14acaa713a2) (ReplayFast.packedGroup 6 0xb3c48288530486227c3f9883b0cce3fb419f872b05861b040a681a500f61b220d1c3bb149e274c3a8836302fa39cc485883f067e0b0c48287f3120619dc2ae84ed1e66104c1c187870346069c0a6807b0d821cac45b886105350eee4b99172870701641c18a8519e20eb6545855b074e28c43c38f3f1102240c1d1835b06ca19dc52b86b514890eae0c1855e87070e0c02c83ab13920e9c5188e75070a3f6a1d5c059151615ac2db819906fa0e8c5018a450782295a1c1c6bb00b22a2c53a85650ad616dc1c18c2f1e7e0e9c4828a31113e059c73a80830e5644cc522438380b215ac2db89c906fa0e8c076ca45077e295a073c6db108901be1fc8d1080b301641d6898f075a0e0c073806f032a01641dd876b130a1e34076873120023dd41d58980875b039c1c183ad08ae01bc0bc874b0b722214792867514a5115e2dc888501ce115c53591b113fd115e2dc888501ce115c80d89fe88af13ec30b43ad8b7222140738a708707039c1dd85b9070601641dd89908707221453940e787760164073806f032a16e44c78991112e0dbc8b9898b0ad60e8c162c37d1121039e1dd80e7074619d453140e78af2036c073872d147619d42aa40e7877601bc35482010d5a039c119881480df0b1403783ad07060e8c33a89c287070e0c1d6c6ed058a01bc02c83bb218e263c4c88f3f074e240c482897f0cee227c1d189831e1a077c4c783ad1316156c2d9917322660d6c35a8980875b2434368802d030a115a1c1c05912f10b1602c85b91b260e0c4bc406f80b22714863898480b301bc35d83bb00b203b472782c519c20f141e585aa858b01641e2806f0d760eec02c8e4f04fb0e8c101ca5b14c629841da89c280df1cbc02c80ed1c9e1e9c037843b04120b1413e820301d10b161d18a5514b2337c4e1406f8f4e016407682c5041201bc402817a80df0164727872f075a043c052875d0f4e01bc00e82c503e22062425c3a314c20e8c51f89c306fa298a17cc2f914d120661048283079615e414e86ed07da393c2dc85c9054e1c44389867f0cf609a42f0884b17b613dc43f83230e76122c5b0480580b2393c397810f1f1e0eb44028f650a2a1e2433f8e9e900b03b472783cb07111e9e2bc802b058b01641dd80ed1c9e0f2c1e2823305890eb62bc83ac8e5f15e402c83bb01da393c89a83c507960a9c1628653846600aa162d17705890eb606e881884fb271403e8a64840729a42658a6481db080c7c8405980b2043c0718bbb03da15e41d6802b0eba03b42dc84610ca6037413e8bd91e921b6c08286ab02be099c1d9c2651f610eb608785b9111503b63d386db041a2eda02cc0ed00b227fc1d383a313f21cbc4fe40ed8b720e0c74b878d076620141d680ec900b280450689bb13f601f479640ed8b720e0c1d9878d1d2e0eec07680ef100a2aac5278a610ea238da402c8050ed622d45cb8a3e900b29444ea8b3f1e59016607680ef0776217402c87f1100a242c739857923220e8c3098a6290bb03b407783bb14e61dac53888b514a62e5c474405981da03bc1dd805914a2293c1d388b5145228fc397c5790c25016607680ef07760efc8bb88cf00b207ae1d18a6080b3043c44b8f3f116a242449a8579100607ac0e88233115a016427a829c81db03b43978a4714d20efc17c472f8766291a076c3bb152e2a540bf85b90dd63cfc484880301da272c1c18a69074e26dc51985790c262962076cf3f1212200c48287f3113e1d443b5817f0b8e0d9c7ba8b97170e207c74e872f01da217245dc0a3116d22c6104802a915b0de4119808d221122663338fe6912f3c5c55c86ac87770eec44b87a10b720f44445407980f200b244bc5b922721e8447986178c2e3a34073489193060f044c0488d99a62cdc3a1478d8f4e30da3c4ccd31aba05bc0a190a28c43196c310439d873a1a62273c78d09ce320c0908caa89cf046c830411989ce347465681171881045608c80090f120452445c5e316ea17a214dc29b14f1221e7da8a348d5b1ab4507481f82f215a48ce8f06822b045461840f382ce03cc8864819846a0a7240ac36f1d4a3ed40cc916e901726fc103897e8d5b205450645ef80fa3d4a2afd173169620d2071c8470db60a945e484bb09723bec5e988450a7610842c8846901c63bdc356855f175e0f2c1e281fd014a0a7c11a8ad3053a1c2c136835b1d660e8c2f78a5a8abf1ab407186db054a12e42348591097610845e98efb1792211c40c855f101628322afc8470db60a945e48efb17a612ec21084b90b2211a407186ad1032157c103881f155625544ac887993a62a7403383a3149e0efc530481f903e21e44e389d5110e273240fc88b1391157e36d82a517a6211c5e48efb0976108425c859108d221143d380e30d5a2064678807b08b2104c2a7853b044a22345468a8b0abe0e9c0eb8a31103e295a446c88d0746082452a488d911a26445558a9f09ae15941f88f190a5522361d1820914c2221c52d4819844a30bc31483871031222e43c8a8a9033219440c88791e951ab607186db054a21143d38efb0972164425d853b17a62f244238a6714e229cc532874b0d5a27fc4438a6b185e27147758af511d2294a443c52b11062b2c79f46ad8db621143d384b90b2212ec210853b1df62f244238baf07960f140fe80a50b562b4c670455f8e961dac2e38f3f1c6a))) (q (q (ReplayFast.packedGroup 6 0xcb41beccd305f10dee1ca83930e310de62688a90847b065c6f0823c8213108408484b680f315142a084f900f10d364f58ad686670b4c51642f985a607b451642d3834e0e8c1e38a2a834f0b4c0d38a3905f227e451e83d5146e28ec3d58f3f001e2054483890b137e202c46b88550ae60ad48dc8e3d14621a8c2da84dd086e2daa0d3ca3d05a628dc031813b145e016451884d705f227e419985331466038c4798a351d2a069a169c2d314790cfe27885230a4a3d3a199c01122e10be61e2917685a73d5c51d42d18b5a176209dc01111e604ea162c01111e6044214dc02306f50a661b5882283f71bdc0fd428583da166213ec7270739092e094919a8473010c7b64237844a0a1210fc34d1f39080e609809283ab089c39082fa82eb16dc5034113898a0fc4089811d022e2d9423f41118276018c00880590222038c0ba89cd1392271c1f884d7034f396c6f880c922c607520bac13b00c6004402c8175034e2a742f78a7e834f0444031810f00221e1c44b80e78216039a0bac063021e1e1c02c8a8b112e0e8c1e28a56822304ec031805902ea04440d38a75151610543a583a310c603b20d3c1a714fe0ed453c41b3877e290a0d3c787082a159c6c386ad034e2a742768f330796293a0d3c4150e960dbc1d18863068229241df8a5a822327344e489c713a60fc42ac81110a5505d609d805914ee2a3c54189cb152a1d2c2e9413b80c6043c00883d520fe069c09d820d02ea0f1417c413b874e06cc0d386eb02ea2a3c54a813b146507567d6814e8367004442b85a900b20eb454241a7802241fc0318059034e07f43b583a3094206cc0ea84c514ad075625083bf036613145228e83140506ce0878db507ae377c0df8c7b20f2045c0d08ba11989069e008907f00c6043c1ea820d078a1e1c13e41758022259a088c88923562224439888310ea0fc42d8901702223062033c55d02ea0d8c6b183e7043e019a0d2c3a314a9020e1f887f880c700443c380630106463c25781a38d5a26ea041c06312f6263c008808312f20dbc1d19173131616dc2b582c4810715cc125818303fa16dc2af898a80c7020c0d3806300221e1c8c78fbb11e6068c40583691d65068e00888f3231e27340d283ba8107069c03189790346069c03189790ae601644c480110dd63cfc482889f036616dc73a816710ae1cac3148987010615948998980836704ec4c540638e963a844718e4b0cce0dbc0bc87ef2156066403d801111e6171438a86bd1ef224144848803103e2794783841307ce018c21681d5211225044508a78834f00444aa8959131e463c4798878822712ac0898992833305e4750882c82eb38ac2c28f3282ab08dc01540f3884e1482008c1a700b206640ba81551cea1aec2b985b7193203cc0088fdb02ce216c2db85730e8230bc886832501063fd20d3c199070a05d2079c025044208948c9829280230e0c2da876b033205d40aa86bb1cea1cac2db84f30ae601642e480f300220afc7c281a712062ab43c282030d3e06cc0a786b701c603141cd42038ae613aa0d3cf3f1ce6293a008c19902ea05542e480590f0e15cc2db885b03be00440b383db09e624cc005802d034e106c45d41a7866211ac17d40f38b6e39d402c818706f23f6c079401182ce004400d89330666023c16880830cad05de2c9890e82ab05540bb8a0d0332255c3b5817500b2069c0ef83bf149e08cc0658d2b131e17ec5cb870701d603bc5bd8a94834f05d40cc8a0d0706016453081a717ce263c8a98a95046609343658238834f283453081d71c56293a0bbc3c503d505560aa83c5033205d43758383027624b20aac17503320e0c1ea80590dd604ec5038f05001e0e141198d2b0bf61c2c7388b2482771dac79f8903120e1f94482889f0cee1d2c1788573032a1714276855b106a1cc48b98299115e11c42958cbb029a0d6c1eb86a502760fd423a847b02aa1fb444e86710c9214d40bb91470396081c03d81250c1e261a0bac1990ae60e0c3c38203034e45bc0ba8835074e053479f8fb512061ef433b916101463a5465d41a7833215cc2db85e50b6e080c1c185b5033215cc0d387d7166e1cac1d38b6b0d3e101c16941a78b9206642b983830b6a080c0fe81b705360cfc0b285b7034e043c02c8f3f074e241c4fc887b1fb617ec51782c71fd21c7c519833501c6054219fc72b0d3e2daa14dc19902be1f040b281fd0406069c2b9838300b22d841d389f905a63cfc3858ff3120e2adc22a887b05350b4e0cc81fd0406069c087838300b227e479f890710f617ec747845d11760a6e51984132299069e0cc8203034715cc0ca83a7101625fc0078c9913f20eac51a4199834606643c383d5034e277414d83a71452221c2db856b06f90a6e0cc8202834f06640d38203874e28ea0d3c1a303321e1c1e588150d59068e7a58199834606644e981a7236226ec1d189c312321dac1df8209138225cc6b18e2b1dce2e5c16181d1048603ac10141a783461aec0cc83d5041a0e8c1e289c2833306641e581a68333069c0d187870d5a06641df81ea834f1dac0d1856b0b6e1e1c0d383c50d5a06644ab8a4f06c6358c7158ee7172e0b0c0e8824301d62194101c39f05661dec38641a78f0e212a0d2c787106a0534169827c8347068c3c383a3077e080a0d1c1a3153a2734524874b12e63cfc3b5856902fa) (ReplayFast.packedGroup 6 0x4961e88124819707b4361406783da29c40f581ed0196019c53841df88c204ee7e781a4824b07b402c87c881971adc0f68a71078a283424287870da22a9c1df8a4f1dba274c4ab8f7b109e1f8c46883d906b60a6416980cb0c261abc11981df131e1a7c06481bd152a10ac27a8a8b09ba1c0c4b0812480cf0f1c55581ed0f0e04ec3d58aa7056a263c1e28a0d090a463c47983bf13a62a740338a4e82770f145068485078e01645558a8b00c604ec00881a509ae14cc54a902f11e638bc7a08a9c890b121435bc3c7155512161df8aa3149e121459689d2890b0e9c16984850d6e2a8a368caab00c6016409d80111516069426b8db4810f07b404346cb932e3bfc89446c7846609ca32bc1ed12e629041b389c4866707b453442c583da294a0d9c151052618ec35941a58d9606940d983c7150106ce16281b30d9629fc00786c6858b069436541b38d961b4452a8657036607f410089c7130e1dac1628a7d077e0ad44098a4283671b4452a8a010666271c53f86cb1cd206ca199c1ed14021b4452a8a7f06661b2c3b58f3f04120efc4818a43155a0d9471591730afa29e4119838502ce1cda368c3a30d9707b453246c7878a280232bca7f1eae29ea199c65706651b0e00887aa842f07b410b46b783da079410987870f5a35843b58f57074629841df8a4f045e2e5c08d8d248d6b0fc423791631a6d1ab687985c921ba18dc2db837506691aa60f687aa8d4b0114024829c8d3b07b453484d114dd0eae84b83aa8d2f0754182468b8c3e0974159453783da14da33ac1ed061d19c60f683a71309195e0f683a714c919366e882f71a05192614082928a2314441808d08872309b4151802a83ff0e4458181ff005518a60f68a668c2f01643d08011151901de0c280768c1f06040ae81ca8abb07c47d4450183da15742808e7f074e069c1d1848514b915760e98f5714a20efc467450183da079487042c983da07942ae850104261ddc164803303ca183c30b83d7122a1bfc37a8acd1ffd185e0f683d907a612143de460f813a0b2430783d906d6182c0d3460f87ae2c7448a450183da1574164918300661ebc0f280870a0227b48dc900906fe25e22aec1ed00661ebc2ae80870ed226422aec1ed03ca084c3bb81d314a207b41df8a63013a182c2ae460583da1ec22fdc3b91bfe1bec702416d870a05b2197c13f065d17be18482ff1ac917665c88a6a8ba71dd466445c5a12a1c7c38e88e0813707b404d83c7076916ae1ba87ac82e3077c0b845998db21c4a04dc09b1309161631881d48aef0e9c17c4567878a0e8c4c1455d87420cca2a1cd5905ea365a211c54308450f9e295870f005618d41f3432982da0ca2193cd5d064d105e0bc8f7287d715bc7c283ea806f30e467a8cf9006e33720b5c16b082e05ca1aec68b0c960d741d2827a86bb20847458817104a1fac1ae82b88aab1bf4692454580761932078c21101e2085a298c6050c221acc29543dd82222a7c4ea83dd141d07362b981cc88bf1dac3a5873308be1af45d4878f12062414556889f1d9e1f4c3b0445f8e261c5434f866708bd14466f4830d19e511d66fb86fb1be50c5e18b89f288db3eb478f8e8c862b0c54852445d88ea2a12211c54109ee14c21b4c1b70d8d0d861bf86c685cf298c7ab8a60845f3b542be82e683c719b42b2822e835f3dac4ff416582ca1b0a09eca4114a633f44ff4105951a245454540e586d229c41b689c4817f0a6453883611481026e031899080eb01d467483091abd01d617b82f519a901c619087430a2208b427985cd0a8a01d40a88e25009a08ac87580930056098c13282570c7e0f341c481b702be0f44016842b00e20acc1e3879b03c6169c236846f08b901d619087430a2213cc7ee822b21d608b42bb85cd012618dc1c083c7079a0f441c481bb035e06dc0af81650aa6157404d85550ace1fec082807502ca057c04d851109e600b421184651e3e03942d387b1017e04f22b3d0eb01263f7487386d9099e1fec23d84511fbd15767128faf005a169c38c842b212115564bd8d6113091516190853784120c3e18782f8818700b40618e648a6b1f846e18dc50dde36d20cbc1971a8914ae1108225005514962d98bf08a4729bc53384c314d1148612783b689430414831802c842b0854622447b820a2dea235c515064a0be222ecd3b1a92311401b8d1488af1b6c21bc10b09750eae1d58d6705f110b62c88593118a0f9e1ba869d07b70e043cf43d5859a1d0a193c32705f10eee34b868f00550ed64c183a3076307b44c243ad9ac225ea0ebc1d70ee622547b04171811a00b201fc03f0a8214dc132826308a9031e15a8a6a807f05c40f683ad018e015c2798fad0c82088427b84f904661d1c1d88271007e05b41da8adb17d230745fe8c0d0dfa1a0c4f343b18b3a13e42c7809109ea12720b8c1ed075a031c02b84f31f5a1904110859d09ee13e42c78b2104661e8c2f88747076209c40518171076a2b6c5f48c1717fa303437f89e6875b150429b825b04b21152063c23309ee13cc69480c703da0eb413183ba876b0ed416943ad83da14dc2a084530c6a13dc2798745018e0eb41ddc333076b0ed45b882ff17f90ed6180830d16d10eb629b854104ca114a187c3a7061d0eae1c18ff90286357417c439d9eb227521cdc32b19d60be21cac25905650e4e0b391a68707)) (q (ReplayFast.packedGroup 6 0x1d1470f8f2105e220cc15982c3048600d47128541005e21f413d88211d02067a01ac611052600ac2d08033032e19bc01883ad0eaa0eec34385df08f6079c13d88211d0200d426e84d115d6280c19e8b12806b03a401a8d70842b17242db833480271844149860d0056065c0d0866f00621d5434883bb166e085400980b710660acc175825f0c550856018820d0ae600ac1dd82930b42065c0d082151f62181c2279130842b181c12f82b3021a3aec89841978be200aa018c02b0be200ac2d08605052619bc01585a1075a1d541dd8031047a33146da8d45022e084c63d83c5056e1a145ed867480630aac149866f0eaa0eec30682b30062466c1758cdb05f100c6178802b05260eec159875b0c1a18443038427094e18640188197042a344468c8d511a2a1e9401a419f8a723dfc4d380e9006a067a3aac3bb052600ac3aa86dd0eb717c430f4755877e1d1e8a086748e8b013430686110c0e02dc0e784a71c3d1d0669f8d410de234722aacd450aaa353239bd06903491cbe34181a482e3025c0b846a7998e32946c186a70fb2000a394c3d71bc5114e22981a4899b133454384c315211c3e7538b3a8e1b0a7431b84188ddb04cc27383ac8da70a94149412f825e1fec1d6464b8c9622ca35ac381038511b60c181db9bae076a1e9cca3198a37c46b880a90c5a1512020c30b00810d3635d846c85a70694169834d0d6a0f4a338c4330349180611983888afb3a140d24419853a43dc14943b5956e0692048c09103490ec620c81a4875b0ec41da83ad0da5159e333866d1f7a06921d6c567078e26444bd83ad041a19c41698233070a38ac2be876b1ef623d410486130e6e1a7c0da87850c321cac1218b2f0c010eb62b383ac8da70efc4c040e381c638b22b8c57103491b4642b81a48d870aa4149457b8af21aa2166c57b15c60f1c01940e39bda1ffa039c8f3036a06fc1668743070500e60718073007200aa2d5c1fd231107b60f685aa81e307b4078431d83da0c720bdc1ed02f504f60f6813c835f07b40d740e583da039205fc1ed017d08560f6821480e307b4038452383da148a342c1ed0f9d04e60f681388ccb07b445c462583da3dda2d4c1ed15ed168e0f689dc856f07b415b403183da00c2274c1ed19c112960f68aec88bf07b45e8418f83da063a181c1ed060510860f6862487c307b471c400583da0012109c1ed042508460f68210841b07b4106438983da0e221e9c1ed15a90ece0f68a6c862f07b4520430f83da271216dc1ed12790b1e0f68938838707b43d6417383da1eba093c1ed13fd026e0f683d280e701cc01c913e80e7038c36d807304b60aca039c0590072038c0a886db0442013c23d80230202038201cc039024e026a01cc1ed00721c2c38288450202038c03981f300b221dc42381730526092c04d85910b2616542d486d3096a08343ae84270a9a3ec40e1839f0f8a0f4a0e1c1ed034a0d1c1e982db05f20e9c0f680670aca0be422f8a7282e707b401c870b0e0a2114080807303e6222c0f680390e161c1442281010556038c03981f311e6211c2c885930b2a12d4106854f0a9a05cc18b81b7073e1ed20b9c1ed00721c142c884b50e1601cc42281f302020ecc106412780721c142c884b508421c2c0398877108a23cc09580e7036a3dc2073c26704d20e0c13482671cc611aa04dc1ed00721c2c2f1853b01ce0f844454039807240ba039c5eb0bd214ec7a2403980721c1c34f84a500e6026c20f82ab0975026e20f8609156e211c332875b00b206941198271058e0d6c093407383da129402c8039156e026c2d0863b051a168c23485a50b3a022438385c9084e01cc119823504e20c3c182869705c21c9417284e91eba05cc01685731f9a10840e14073846607b4187830505ca08d4016807316f5168e0f6809b01121b4c14a85a306620c3c11986c28b471b4c04d80890e0e109c25a84210a9a14ec252828d03da08cc11a830f0b460b9423d462785b620ca2d1c729106605dc15f8742894b1b0c04dc0390522026c052c2ab04dd026e01c8ab70e0e211c25d84b91df6108420f85910b46169423484ef03da109c2a6854f05220a3c14a85a119b2069402c809b01b20edc1038273014a13a45aa8697061d029605284a50eaa3d72052c743064207540a5409b884e14ec148828f052a1a7c02c809b2326387c052862708d62c9474f83828c4f07b41ad8627060a0e6c187872b00be07b4033831d1d66004403e8ba314a1189e0f6835b00ce01641a3831d211a00445468341153d02960f6854f0a761a7c0e5835b014a1d0c18782e1024f07b417c806700b20c748468011151a2f5c8b740a58a76153c568403980b200e4022902f0e0e029430f866f0eba2dea052c127025a3bea01cd02f0d86012438382950da20164313803913e202947c98421097500e602c85b70ad600e43a08d9c807307b435d80391bc1189e361804901121c1c02c86ed0d7616dc0df81b1036a30bc3eb86271f9e0c642d284690d091bb6361869f04660be41d381ed108e0c72368c6c31d9a1c1c146810107291b0e071829282d307b40b489c482bf057c2dd816509ea3a1a35bc1ed00b227a226bc52b0926022201fc4f3007e3a320cbc10b032d12160f68a72813f027c0d2442b84660ddc19643d988a2069214ccd491a8a10bc69d40a3814606920f5cf1f0349) (ReplayFast.packedGroup 6 0x6942b283c7005615e4113894502ee0f1405285e9010e253c4fd8a0f09a61d3c06640a5852600ac094812d01d243e2041c29301aa0364015829500260bec198808310660b9401640838056022c074910480db0a4c052802a806b0a4c0158031006a23cc5908737052600ac0188035095e23cc590803900ce0a542bc8013010604a403680e1031e0bec2e9809a810717a404381751406020c502406d82ca0a4a01ac067052600d4082806d02cb04b43a3406d834a019c01580310af2021c1e5806d0db6040436e4105805600c42bc8b33020a021c1e58a09140a2b845014105852600c4096868322b500d6149802b006200d40d280a5814a04b434180e90e2902964fa80a10d0609bc1578714806b019c052802b0526109466c8031020a00d43828298806b1c5401a82610415041603380a500560a4c0188579025a063c09c809b1786195c0748715006a199c082825f09a6377a074c70501c70ab413740e18c422782052c02b00620a542bc801305261b641e88ef30ba601b4043812921f20acc31082fa80db28245028a03133e16b4263845b114a21bc30a4035856603f404d4031859a004c149802b01b6035489780311dee09bc156835e806300ac009829301b644bc0184033a0763112018c2cd003b34946a286ff1a91004e1dd80330566004c30386110c1a00ac21382cd0526129c01885ff003a04b413080a10d160d7c30281a50d76019c39f8b250cda334c169401d877600ac009801d00660f1c1e886110c1a181c2538427006217fc149813500da2cf429e80a5040e23cc2f18b210069029610885510ce901b601586070c22183421386050066004c09a801d07760f1c1e882b305260354308860d0056181c25384270b9a00c42ff85df00da441412f83b709f23abc3e583250ce901b600e80670066004c09a85df0bc2081c1dd879900561a4c7a683c70566090c1e886070c22183421382cd0526035425385cd00621d542ff80c90d3e09cc1ad8389220a0edc27c8eaf03a21f2c2cd86c108a21cac84a83ef00da029407089c91e0e1ffc6f68a4481c3120426189cb01c6291a052c86d10e239bc44f81e880db280c4fd8a050b6a1d3c261847f10da0d0c438403380560a4c3ad80a50c0e1844149801301fa0404094802b0c1a109c16684a7006603a407040338c2218340158607094e109c2ff8605059a1aec033873f010e280c5038a050e62130c6a1401d80260eec3088293003a44141db401d805618343088607003a005427c85a1059a00cc005806d1d5a129c2e485cb02e61334608406d802600ac34983bb1e9a0a4c0158611003a005434880331066125416c838b0b42004c1668031021e0eec03682b302ca16dc0ff86a906be097c1be416582e613345bb81e71b6a382c7f281a7048d01b6149802b092a168400982cd0eb604a4155826f00da05cc070c4cd1a8901b6149802b092a0592019c02b052618442d08013002a008c01887550d260eec0198595092a0384036809a82cb1aa4074d07f21e901b61668015003a062407e8c0b00da0acc0b984b916ee0d7c266825f01d2382c6ef819b073900ce27c875500561a44349809b0b9e3f5a018c755005600c427c8141028600cc1428eac81c318443ad812d03ee026a019c61100560a4c01884950066004c00e804d0d22050c419813f0eaa03842de809b00db03f410081da8067004c308802b052600c40a084f90d22173438c86930b4e00740268143106605343aa83d100661d6c09482ab00da03842de406d8b6e019c135835b010e281c83689fa80670f4401582930062050434884f90d2617342d3806d0026181c308860d0e32109c00e804d028620cc1dd8033056501b62878b208067184400e802302821a4427c86930b9a169c3038033077618342ff803504ba01b4070c1610ce901b639f84fe806b0b3409a82110bbe2cf42f9913106bd00ce04e8165026a081c2de403180260eec149804d0c22073c29082b280270a4c01586910062065c0368b2100260f4433785a10c221aa401a80e1020e2654838803280db15ac10a403380560a4c2d087550062065c00983d10c1a1aa433783c505de00ca01ac02b052616843aa8031032e004c1e8860d0d5219bc1e282ef009a0144019ccdb166e05b40bd40138526065c337802b0c1a1d541dd80130d1600cc1758035041a06d428a82f88067065c1dd8013052600ac34580310c1a1a44019820d036a07041968215212900ce0cb83bb00260a4c3aa802b0eb60acc34582610cde00c42d0860d00da0bbc1e38032818f13742688a828067019c3548925212a44b2009c293032e19bc018802b0b4218341d68755002601b417783c700661aa44928b21212a067c87d8ccf018e34920cfc6a90d3e27b418e406d80560a4c3aa8031032e00d40d085a10c221834348819f01361aa44198925009a01b20cfc031078e1aec0b6c293032e19bc306802b0eaa425484b832b009a05b201ac66f0b42183417582f921ce342a009c293032e19bc018802b0c1a1d54348820d0ae608540098273070a0bac769823b05f1004e149802b0d2200c40cb820d0ae6085459081a10cde1684308860d0eaa0eec00982ef01361ab487a823b1d762e84159825f212e05ea009c29300561a440188197041a15cc10a8b21034219bc2d086110b921a4c1dd868707160f1c0098929009a)))) (q (q (q (ReplayFast.packedGroup 6 0x2cdc07a86748883017c16a8429040227f40bc80670ad201ec09587f717a61fd452c886b08821bdc37a8eef01411106214805f05aa08044fe806702562f4c52c836f1a9e128c51f83770ce9101e02f8067058a0dbc8ba8a57073a15ac35185b7126a110420382c11b3e0a5c21a8b55081a111417d873b18e60c4c3eb444585d60b02220c6eb11ee1acc21ac233002506b62b585b709e60cb42028b37186a066e07a873b01b6191c09882fb079a06b40cd441d8d3e1072214c6bb073b0b541ce820108520b3402c80390f42295c52c8d450bd612fc2b84429873a017c52d80670e6210a41e78367147d10a602f8a5b05aa0e7410080670b66049452b83e50d4615c41e78a3f15ce0734472857f16cd0e7602f8a5b00ce27f42e38731058a0dbc1ce8a3f174607342148570873b019c33a89fd00be296c39885b3058a05e41b78913029a10ac02f8a5b13fa019c162836f001e171c1ce85dd08810e7602f806714b627f4162836f0b8e0e7421a8441887e073639884ed0e9e2b9c5d18f2311c601ec21483ef039a25da21ac0670bc211121cec06714b61cc41ce80590072178c52b8a590ae2105425f86ca873b019c02f8a5b0e6216cc16685e30a7a15c433683e514ae0b141b7839d17e21e7c1f78775212a00821cec6bd059a1b9c52c806700be15c41a9c4a9087d0b56033805f032a0b141e889fd041a003a0e6c4130669017e4e1844114ba0734166803914b2017c53187a100ce24d421a83cd0db20f4451f85d313fa3cc42cc871505b2109a0e6c9c300be298c0338435039a29641e889fd01de0b1415a881d087d073616289c308822974033839d147e159c16a8a570d46073421a82b50e06237442a8e5085ab270c033843505aa0e7451f8e5d05890b564e18435088229742dc85ab00be298c16a8a5913fa0e7451f806706a6213c8db82c4873b017c3a642d587621b9c3a441cd9386110452e843509ba1314166803914b1017e02f87870136270c2208a5d0ae6060c0fe86bb14b6157c03341bd80b20b3202fc067058a017c1e589fc80bf270c2208a5d0e9610d40e680a300be016401c876b14ae29648ae878a80bf270c0e6844114ba10d404b80a3011a24d42b982cd037a0ad43368a591cc20dac515805f036a059c47e8a5b1652295a02fc6030d62017c31890b505aa0e7401641cd9386110452e84350e9615cc0e6916108920b340de82b514b2159c730836b088d11264e1844114ba10d402c80390ed6295c52c878b01de241c43d824d18321cbc6fd41cd830e0dfc0e644418882270a223c60b1455110622383cb0881111e03385d113fa10d41098445801e0b12220ca3f0ba2110207ac0f501f20e1a21ac067088a298c21a8f5714b911161e68435147e11060e982c4887f0f3451f443d8db60b3221ac087013a019c162800f13fa10ce07e8134884b021c4ce440b8af20b32173c23b0aa5074e52e82e714ba019c0e9840a883b036c24d441b844e0cf2207c3b10975102e1e889fc88130fb4016823b1f71100e098813701fa0842200c10102610ffe11e832d0a2d066e113819a87fb0ec425b43ad801e019a087c10f20550436087810c8427043c1094217821e085a106c10f041904de09b83ac826704cc1d64135826a0eb2050c0a10759027e04f83ac81b7036c1d6412982520eb204ac0950759040608083ac81fb03f41d6420184020eb2045c08b075903e607c83ac81f703ec1d640ff81fe0eb206ac0d50759036606c83ac825b04b41d641f983f20eb207ac0f5075904ae09583ac877716d47ca43b78a02019a0ebc5c703ad0a6e17887888197032c0e141138b62044a014c029053506262c7818886d30c4c1b4439d8dca3c221bec42508110d8e212840e8687109420541a588aa069219ec44d03490cd622781a48663100c0d2432d87fa0692195c44503490bce22081a485df10fc0d240a181420692175c67d03490b6633c81a485a710040d242cb87fe069215bc68103490a1622581a484f711240d24247888e0692047c08f0349026604c81a4847b15b40d2423b883a0692113c41b0349085604982fa841715a44b5420780720b2a0ffc3631ce605f47b741f784120e7a0f4cd6505e6357a0b6c16d18f5079e3758604839f3c7470584c90349027604e83ac83830dc418b41a794c63df44fe41a18dfa1bbc6d0419f8542045608a813182620eb20cdc5cd0eae154a0cbc5ef032e0bf466a40c389e6152c1f581810186053a0cbc5ef19dd063e61d84b1023e322a0c4c59d007e125a0bdcc53085e10d462841779b1636242188c5482eb444c187416d9c0210cc6f8416598fe10cc6fb41058c52136c1d940e988a219c2070cf1d034903360b3845e814b0d940334087840e0eb2009c2830025020e119867480e7310c6578d2280db15d40d24033847e0a54015403180560a54018803300da09cc039908a80db00c4019806d04de06fc845406d855a1c54018c06d05f200c41498059034219bc01c802b0e0a23cc0418b211252097c446406d80620a4c02c81a1007200ac14a875d002601b438288f30106097c32d8fab009a00d2041c2b3078a2e82036c03100660e141498059034200ac14a875d002609cc136804504a200d617d83310c4d00ce0188293005601641e2820d11e641fc59081a5087a00ca018c035077e00c401a85810106019c018803500da) (ReplayFast.packedGroup 6 0x35342bc80ff043e34ec31684310086311413c826913d9087e20680d9080d0866692807f04ce08d46228123086204dc69d80db0819081e34f8001003a0b3439786511a4a01fc114802b053a081c69d8431043231144048269104e39246994207971e2e3403f805106c6103435d85bb01b6122c27083970271000600e8001059a15e438b41258c5212fc199411b81061b4a000c01d059a01fc6928401052a03fc0008137080e0a64050400180fe349407f82cd08020a5438a8d4905220364688811b0002028468a82af0231046e206829881ff048c08d8121188a10e465840b58792017a059c0ff026900762aa801d02221bac05a90c1225e1a4c05940b5803a01fc2378d250dee354432a80b5040e34443708d3b092609ec092420784ce0a4409240b3929a019c05986eb00fe133487984b5016a0ec2092c53f026d04463178631058902d603380b30dd601fc27184df09aa42d4543862f0c6610746a640b380fe1aec2f485eb0b2216e429d85710cda132426a8d4915062a1425a87310caa354c318820680ff351402ecd1d015a087c1498d0d016a34d408882cd1a2e017469e80b30dea350413b80670cda1b84237861f195a0ba41568d1280bb02b410f802b0c5e02b410f82931a1a09dc088805d005602d469a8219101a21045c08b850752004c1c5836d0c0a1aa435981250b721e5406b848d0f96169a02ec0ad1a1a02d469a8219101e1f4440384b302220b340218b7f17060f5c15a8d2f00ce0d74333826904be3104689805d00fe3b844ba824486bb044416680b51a7a02cc33680a0822302b468680b51a6a18b410f8d170dd634740158219100e226c0888d3d1a8a1c1c6a0868d0c8a20a4144c6c504b71e1c0654111815a087c015870b1a8902d6056821f016a03a60158493052502d610f80ad005602d431980ad043e03a41498051081a1cba074c21f015a0a4c59086bb022102d610f80ad1a1a34f468e802b052618e42498051081a02d44f18d451a821c1c86040b5815a343418583091a86019466540b39a7a31040748d34815b02b4059829105621bb2059cd1d0466087c68b8d3f0166096413382631a2634f42028d2f06ba0be2059c0ad05620462056cd1d04663504056829106ce074c17c826504ce096c697882f1a260f5c05940ad9a3a087c68b8c8d085202b41338263071e34f46978e8b07ae209405a421f843e0d84376842905520a221b0c21f0da61bb2144c28d04ce074a10fc2a5043d09de178830b05ea0c2417e8d431a4e332c6978361204d087e05d822517022e1408c8277008a0bc41458d0d06160bd418482fd1a86349c6658d2f0286087c01682890a16240213bccad1a3a0464145828f1a1a34fc4d18807101212cc41382771a262fac1538d4084ef09741308d2f080a09da214c4b1026d101e09b80a1012a1032202c6fd1589100600e83fd8e2e0b321cec72f05990db668b838d1a4d0d9e3a085051a421bf46a543538786017a1a1cc25187604dc0908c40831f063c09b42d781762d220e4c15d03020722162cd4d0f06354a160c3bf00bd046608c81348377050c0dd83130f65074e16081a78e220b32038c3b10669017e33a806700e20b140e98a3f06ee017c52e856306de16bc27888a7113e1fcc0d3872b05ae01ec2eb814d08550b5e03882c503a6182c51f41a786de3e0c3b187f70cce01ec363417d88c20ff20a9c0a1026904463028d4480e30b5c03881110dd615c40d3815300be065433a83cb041a02843054153947e0b5c2b8811100e2019c0a986eb14c6017c0d38b350fde1fcc1a1885104022b2c02f836702fa1d2c2b486eb23721e3c5d886bd094a104c21b4343947e019c0a9805f166a1fbc0388a631d4227f216bc07114c60444033866d0dd61aa44798edf14b50b56025834282a7054c16241a78d5217aa0a9c153145601c4531806705aa017c03d860b147e39a44fe82010865066e2b885e482a7017c033836f00e2298c3a5811105aa066c52d8f670e6a054c30e905314b2069c35e8a5704022eda16ac19b14b601ec088807114c6017c0ca80670e960b1415a836f106e28fc3058a2b02de3d9c0a9905309fa339452c8a5707de15ec787419b82221bac03886a911e504460388a63059a044400882c4822323cc166807114c6017c0ca8111058905e62b4889f0fe640442ab8eec80e30e7403882cd0f4223ca038c6eb073a019c02f80710d7a1b8c3738a5902f2066c1968ef5095228fc3018674833705e449a839d00e215ac2db8c350cea101439d8b2a82f301c41ce88f30f2e1e4c49a86e714b21b7c35e86eb05aa019c02f8a570f8e1a8c26181790d662cac33a873b0fce0b5c3eb8a3f06260d9c6ec41798ad616dc14b82d301eb02841ec4071873a16dc37580f50ad60b540bc807114ae1a8c0cd84c314b206b6080840e8337019c02f81951c0623dc35983cd002628fc30083671bb501c60bc8429073a16dc07a82d5040215ac2798935065a2cdc61a841d00e206b46f2867511ee066a0d6c05f05aa08041ce8067126a0db40d68a2a82f3019c07a805f02f20d4c52c4179873a16dc37580f50ad60b542e4810117a63ce452b85a50d4613546008e0281eb017c16a8429040227f40bc839d00ce24d4162836f080e036c22084010262296407a86f71a9e10fa07ac0eb0ad616dc03380f5065a10547d18f6881eb)) (q (ReplayFast.packedGroup 6 0x19c39980410cda0164166842509c6190402b8363080e00fc0d5822b06323f7485a8cf905ee37320d5c99d00b20b3421284e30b923b146ff81ab20ba42d2020c233003201642dc85c90c82015c203803f0442028c0f586d103fa1aa4116804107020b140e2800b0ce9071621285b90b9200fc12085a706e611940868114823b3a8c0a484f4808316e42f88463093a0a2c36f8eb48073118c10a40199f5a09542db8019007214740db9188807300fc3208057081a09542e48407046618fc16283191fa6088433a800b03ed00667d682550b6e08cc3208057081a028c17c8407007e088400c872f117a0bbc03386a923122d1c399822d010e02fc020803900ca0c640e5881107d6048c08e8c9a807337740918da280333eb412a85b70466190402b840d01460be42038221038a1b441389189034a019c0438fb10e6600e40328ddd017e19d41708018838b019c7d682330c82015c203840d04aa071403285b701460be401f82210e660b342e482f90cea0e9c31486a323120694043823b09ba002c7578e04838b028c0e2839103950956033823305f20e9c11982f90e66190402b840d0146101c11083b30c520e941b8805f062e0dfc8b0806505c20064138872f059a181426c8e0c8033094c12a800b00320d5418243478c4a0e9c0e040ad8c82015c05180ad08190af61d383b2815b02740518267015a138c12282cd0af244fa01cc7a100720aec30b8011098a2a5a15dc629098a0cca15cc30f090a0b3c18b428980ce29ac274852484b71e5404d421d97fe00b20fdc28b087d03060a880c10229067e1c086a882f713941bc41218c623a7a020cc6502f60d1c6358c570dee0b341dc8121005601043d482a104d604860bd834718d631a43448c570dee0b343898041024230a43d4828b189e0aac625864f043a206c412884d05120ae20bdc04118ca1ea4155827082ef05dc1ec404182f6313c0cf8c69051a09cc62b8041059a0d1c63586f718c9067e62b8041059a1bc437d8c6b068e319a020c19f04e21bac15d817b189e01041468c6903f630a400187df0f8617b43ee882b0faa226c6378c57068e31ac34486c504b60af20cfc1fb02f6313c0cf8040857705ec6278041051a31a40fd8c2908f23192020c1fb18520a742bc834d008211ac19382bb00ca203c63187dd000611dc632434d83f60a746238c570dd630a46258c6f0e161c1c6338c6b0c461c3c0038544808305ec62781fb053a1a546148c470076315c020880f0fba17d41508c32808307ec614803b182a01046338c6d0cb6161215dcc47090e0c9c11c806518c507ee0bd8c4f051609cc135865b051e31a433380db044a1e0c636863118ca019c3b188e50cee0a0c1a682fb03aa0be4235873b029a01944ef845d18c505ee0bd834703f609c213ac73300cd07ee156817b98ca31ac62b817b03f630a20bdcc5704ea0aec0bd812918790aee6358c650dee0aea1dcc70b18dd0d36623830b090e16146364347869a315c6328347059a1bf46348291188e0ee423780db0926138c3708c628773315c6328347059a1bf41ef8c68869b315c6148c6502420ac409843478e1231ba0bdcc33189e217c635417782f605da197c2cd0c0a0d7a186c5c909e61aec2db8fb285ff1c8c34c4287850e017a08fcca71902047c70641a1878a017a0b5c69b026100de7ee8433059a182423781a100422c9c24d832f05f2037406d81d3086e198433a828b073e00dc5d5830105fe338c0a1816a806f098c1a383d91c46138c01b830d0bf50cbe32a82eb0342126c21982cd05f2019c39980db09c6381470486f10771068621b832f0caa19643a48433059a09940d082f90cea02fc18083a7078616a43548e1c865f074c2fe8433086e08d417c844503120b3432e865f088e17242dc834d0aa60cbc6268363034a10741318430865f06ac197444788660b3422082f8888b0b3421c844180ce18143998bb51c2e1be470d443f8552045221cc5710ad60d8a21bc53700550ee617c8433059a3f740338733077236cc32c8655074e10da219c67b0daa074a122c4cb048906866cf81a1086510de3a4869c8867442c6cd443181ca2eaa215c217000110a610b805c883b028c11443bd98360ef2203c06d0ade0d8a202cc3f0aa5063e10b818e88033f8c02f43d799ae34041848d7286db0e141b643918a9e06c40d2438f8e5e0db605186c686cf028c19a435d9f562c941c881d285b300e416684dd00fd089e2db857116c2258c39d873d00260bec11382d906790d0e261845b08fa239c437841311a62bec0d242e99162017a14bc297081a2cdc5aa900b070d0a5e2db856b0e7a0a5c87683e884ff1abc02f41c98ae201c20e3c3c700bd060e01c82cc82fb080407e852b1bae04d4045802c804b03f40994017804a005c5a4808882c7082402f410b821605f2097c5e31e4e15c2083c5e500fe138c2b84103841200cc01a409989ea1922047c183020601b40478af9038e058c5a48107025d023e0c1810300da02640478b4903b600b4369827f03910b9e309805e858b061417342af8526082409c4299899a01fa13cc17d08c2042408742778cbe30fa122c4e1152108a611381a4843f19ac0864219862e2e7c187418f80fe0d0c0c78123026d081e0d283d904de08f47d6401d820204ca000c001003a0b3403f8d250ca21cbc10c8d11040e) (ReplayFast.packedGroup 6 0xa4c0698146829303c4000414781b604660d5849a821f1efc6de409197be2f843798be480f32404087405d8792084a02bc21300fd014638a82cc80970acc14082090322026a01fc4f30a263bd47ee8005028e0c9201cc05707960f442e7805d03ba006401c826f0316014401f80e909ae124c06b849109160a941f6807900961adc16681dd216a417429a84390c09012e1f685cf065603dc177840903b20c8a01fc0390316014400c826f03ba1034397803f056603f405b8b48807f0b341e8828101a62d2429a817d02e500e61e885cf03ba0064009804b012213cc08c90b90292103401f841901120a4c369823d05e6103c38a82810732031435a83ed005a16dc01c411989e6012c2e781dd0032004c07484d7174a0a041f6811904d2052c82e8b7305f60e6438e8725064d04660fb81d28123012c2e781dd0032004c0e090bf06c639e4112828103a6108c12382f30122123c24483ed005a00e60ec803880af01740ee801900ae07041528119009642fc1b18e7903a6028c05084930309046600c81c1054a0824137818b04d641ec02880db06c604640c981ea8317006414e80d30525015e02e801900ae09ac0c580e904120a940b580db02321aec0c9c20d0326019a0c5c01900ae09ac13784f303ba004c0c5822504120a94069816b031e014409a840d047a0bac177806705f6064c10885c90b6e23cc1a8809b07120e043ca873b0fce0da4624419380be0dfc1c2821d05f1062e13781dd05260acc02880b7081a2d24397812902020b3435d829881a70a3c152816a80af077400c804b00ae0a4c15280d3081a07140518185841a139a069c01900ae0a4c104805f054a0a04044829d03ba004c1f7832d0af22f4c16680d304da0d6c33a83a30c060ccc18b8067082a13243a781e281a712242dd804b09e609a40a581851f5e062c04d834b01a600a413e802d0b4e023400282ec831713cc2e6838112023a6c1c3822c830b09a40a585bb009613cc6248185013617341c08901005a11ac0a3c14720ba07520c2c3cd0696034c1ac87cb03aa3a6c0028fdc80af077400c8013029203a4249848b04120a940e984b904d2015c0a5c5070a120e0a02bc269065a035c06d849309ae0064074804b09e6052c04d834b01a61f2c0c284f5011a2404035820d041e015c1b041858052062c171803705f5052e06d85cd0702240427a810f03024174202414980960774206861f01420b5c159405d83ba00640098223030a07ec14f802b03820a4c07484f3081a08f40a487b704f60bcc3598715049a097405180a1041a2d2435d805d00461ad40828193041e154a0a4c185055600640fd829f00260934128824f03ba0064074840d081e070427982930446052405c80d5017a04642e485b711e62bfc1f1825a8233084c08c414983ba088c17d81c1052600ac01682071bf2153c2a6821502920b94060414985f6017c04d8375029605243f38229874a0be20a5c05f05f6052c16e82f900ce08761d0813c842b050c0a08513060a31cc04d420781d21034015872f0d6507ee028804b03db0a4c150816a838b028409841858446077400c801304a2093c17d829f07a20f140e0829303f6035405e81850e3e07b20c2c2ab053e0a4c02881dd01d2103420781c100560f44111825105f613dc2e7830d030a0714359825f03861c520f6c05f0446094417d824d04861c9c19381ed0ce907ee02880190026088c17d802d03f60e1c33a41fb9e560b7433a41f78af601020f6c38500ce0e8c15c41dd8c7218cc0e9418580a22d2405c8afe8187061419880c2838b14342878382838300ac59082928357006414e418f853a00ac02882d682bf0e8c0b14123881a014420c411f890a18a42338332823b098c63c40f785d608a2060c00b06090066119801905f2019c33a83a7061e15a41df831721320f1c2424085831e100a03bc1c1076501ce1c483c30ce9015e1d984c70665010638a835f059900fe11d8091049e081a01cc5530b4e0e5c3ce82fe8033010400c823305f2190402b8407007e0884060808500ce1ccc08e8363023e16ec762815f011a03dc38b81d3038617343cb80390cd601dc06d8dfb00e503de11980190c82015c08e8363044202140608ec502be023402085bb006e101c01f826515ca03dc09181c303da00e406d83730aba084a01cc039022a1d4c335412385f2019c3998e0d1b8e37a46408675024602fc06d82e10071047611982f900ce1ccc04280c10082047439782cd0c0a383470d86fd1b8d047611980a30032021401b80c100820be43208057080e00fc11081a50a8e08ec0d587170d56070c0f686cd18e604741b981fb02a106ae22082cc810b0304020801908de08cc17c82910af2021408fc2cd00ce18143998e0d074e137c1d94085832a028c03386050e66047c6408ca7010a0cdc00140c184661d0c056c019015a15e42898019065a0b34020823305f2019c18c8fdd0c0a3bd4336864c815b08cc320822b0e863f4c31f83190466006401b80ad0b7601043208057080e00fc0608fcd01ee19ac08a80db06e6084c0ee867481ef173c2cb821301b61272056c041013a02b407b85cf0425030611080c101b6035c27a83bd1e56084a060c2211d46030410e40f78082006402b803f044202740568b0713de03dc1094039806e00e424e404180320164166823305f2))) (q (q (ReplayFast.packedGroup 6 0x234004857301a7037c11482330c1e034c80584f4811b00240a78005011a0e8c012830f02ba31ec03e800101c2085a0aec02509ca138c07083b2812f0e8c002408d811a053c01281e7030a16e42f283d104190236004814f004a079c03381850ae20f340ad89c11cba0c3a004c14f0cce009403d821f0336138c0d882b50432099c012814f0362004c15a80df0336138c00482f9043e07a41358097011a026427c81811ff2057482e85850649026604c802c8363087c0a780250336138c120826b17be099c00482f903d2079c2dc9189036a06c47d5905d055e0e4a120c0050746053c012819b09c6087c03d86670433019c0c2807f041a0f3c10c419b843e01ec0a780050cce009405181e700ce06142dc819b041a0f3c1d18218843f01ec0a78005004a081415a821f050a028c71e842a843f009410f85b911e638f42f48a6b0ae60834033830f07963cb418b421f8ee2010c09c83cb0b5e0f4418b8b6d090908160128db509ca138c070813882b7056c01241f39dca00920f4c5c90b9a05ca0bdc2a902d5053e08b81bd004a0e740a7827b0489053e0de8025029e085c002813900ce0e740de80050cce0e9485e82f9114e227c43481e9074605ea0f4c56f1e6d05ee274862b029a0b320a7c39d000a04860de802500fe138409c4117837a045c0124005804a00140de81a1022f015c109839d00ce1384312404380860092002c117004a001427183b108c2416208bc005038e009427184d1061a05ec54b85b901961b42084c2130c49010e109800080430064146849a80130bc40048d6506160bd46ee81211b91002617882fd040a04840f4400582c60014004802b0d3e18bc01080430a85008601282b50342071c1608127090a14bc18b4009800a053c012829100320a2c3be863504ce00840c5800900860ad408b82c10342071c18b812708221212021c2f11b360c0474f8db2800b0be4119814f05f20374333802503e6058c015869f0c5e12342f88005056a0b0406f8317038e12143a885f70d7a0ae45d68109083e00d2002c69f05f200142378bdf1ab23694381862d0472010c1fb88d3101e19dc3dc83fb0b6615641828bb883e7058c07441e184660be20a7c14f004a0d4414680190efa099c03089db031604543c884b103e6084c2e485b904820d5c2f081e1043d0d460b18292829f126c00c8163029d0d362b8833c866f0dfc18b42cd8bb20eca00fc6eb003d036e37580da80bf1bac45f405980b20b3201fc6eb007d017602e805e82471bac09140c18182017a0cfc6eb033d0cd61c782cc844f089c166432f8dd642d2081c05f02060b3201ac03500bd0cb6375870c86571bac20c41b38dd606ca019c033059900c6166803100bd0c9e1ee82cc85931bac16443238d2e017a0b8c17100bd0c6e1c5877e86330e2c1d5430d8dd61a72182c37b00bd0bfe1f382cc85ef166416642f38ba60b32177c581059907860f0805e85db0e2c3e542eb8b8a0b3209ec38b027906be1c581ae85cb1bac29842e3885a0b32170d08505990b7e22b82cc85bb1bac291406380c60b32079c0f30599004600882cc82730e2c09c42d796fa017a162c38b17f50ae637585a8855f1bac77a429b899e0b3214cc6eb18010a5637585e684fb210c166427b88760b32138c6eb084109ae37583e084c3109c166425f8dd644ba12dc38b1f5d095616f805e848f1bac879423b8dd63d42115c6eb219d087637590e6842b1bac59e400b8016017a107c3c100bd08263bc805e840f168416641fb8f420b320fbc707059907ae38282cc83c71b6416641dd8dae0b320eac6cf0599073e36a82cc838b19ec16641c18dd61ba20d5c2950599064e33f82cc83231c2c166418b873e017a0c2c6eb0d5105ce375817281370e2c04d417d874e0e8c17382f8828f370c3c18dc6827f121474c831682370d140da81bf234e046c17c87430a21046e119835c803f007c0cf89008233099c14e40db821a087c00f819e81070e14592406b853a0544104808280b315e408c403f8ae20cba012c03f00ce009402c85b9084a0b3406d81470d3e01ac00c828d0efa276c041839f078e0efc18c857b0c022d84368810f063a19b4394406b80d6036c078c2a7052501ae035807b004a016406d842500ce00fc01c80410d520f341e3805f0cea0e8c187831704660a4c14f826d16aa13a45d1406b804a016406d803f02620ac402086a9078e046a012c025007e051c2bc860505620102012c02501b604c4099809d04210096033803f01fa036c0a38579004a0714166860503f219b41e88e0101e2137c157403f80ce00fc06d806b013a034c11982f90cea0e9c1df807681a70a4c0f682090c3219d2035c03f028e15e430282cd01b618bc237840304ce028413090b50c86195432c80390e92276c462806b02560002035c3d30d4e137c18d40618b1e167424c403f807e099c06d85b9007e006424c8461028e15e4166811504660be433a83a7078e0ccc2d482b10af6073a023c571066900fe06d8089028e15e42f8862f05260a0410480d304d205f40cf8425008e018401f875f216a028201fc425008e16e435d856b15a601ac100802d027e00fc28b413f80d615ac2dc85c90a263ebc09f89db1782110c721404787060a6c02382f9029601ac1f4417d884a16e447986d1216a0254134875f029713fc1c140d381b6) (ReplayFast.packedGroup 6 0x7fc167885300f6090c33386c8806b00d410083b2806b049c1d98067006612143b58087061e00941608657062e3dd4754817909d100ce01281c6805f0b0c6b14025805e009447980350cce00cc1798040804b009401a404180ce0e8c2428edf14d500be01a8025010e08040fd8067074600ba01ac00b006900de31484c1066500d6002803504e609bc1ad824303da04a40718039034e0f64147834f02ee0e8c1c68629062e0cec41e88ab1006267c7d383b30402049a01ac233003d00ce005801f006a13bc01b827d006608fc8374037806e002c01a804103a5010e18b8fa7024d0106002803907b213bc34f820704c204c406486b9051e0e8c139826f02ee18a41ad834f0486198c1c685b5062e12ec19d8333024a20e422d8d0e806f0014005803509de007c075810101fa04a407981cf00721dc41ec83a30c52049c0d783330b6a171c22d8ff1183100d600f8035025202240e280f2806b00d429581eb21f100d600f8233038a064c00982fa804b0e740338025025200d410381eb21f204e41d18f570536121201ac00b0cce007c01a8619000a019c2b2821107960f4432b908d0ece238c4768acb11563d845468859154900d600f829f0ca500960338565003e1cb4002800b0322021409881390ee20e8c0fc81010c5206bc1998125181e333200fc01f05f2002c012822902c6071c0d0821100ce00d401b88f3080201041398191005501062b585b7012600645b08b37057e43ac7e48322806f0014678832714d60c3c20b8126806b06ac0aa402f861e12144648126804b08a4012402985820c5a00fc229003e009604382f900ce0e9c16080768043121409383b3045e0c5a00fc229038e073c01c81a104220be407280671fba2d84193848514d60c0c82a400b825a0084005811903a5002e0028021003e025404580a1013a002c09680890256019c2b28025049a0f2c159821117121a54017826d0c5e06441a588f30502012c01480e6805f0d6c1bb82f9209e0e8424240258016019c010801f013a009413480510386080404d40258ee208a41d1830f062e19cc24240218042007c1198228804304b4078401f825a0d441608005025a04ac050801f039e07540458089012a0274133826304b2058c0a881f70c76103401a85a3021e32fc6bd90c91bc5007e002835104ce09640e98b890565002e0e381e3013a0f3400581fb11e60bdc179805105d609a4133831880170f441084009851e05ea002c0050012007c005801901460f62005c0430012007c010899d036a06fc1c185b907fe002c012849b09060f52012c0090086267401081b5037e0e0c00f85b907fe0b2c1ea4021803e002c00283d900721b0c0b5401f8016001400f802103da09ba010c01f008200942718043001215cc71e899d036a06fc1c1819704060be41928721004200e431e8b2b0309008600f8043001226740df81b500820094271819705f2002c24d8b371649007e02180090ae638f44ce85b90b9200dc020800b004a088400c80210efa126c4ed80610932191c5e0848308ca067c06d81150092007c0178394801300dc0048042803f010c2e48041003e38f2021c0370086079c0204037806e00e400c82a701d101060058058806f0f44005849b0af600dc00c804101c2017a020c00500160164020802509c6043c65182b103e5017e002800b006e010400c849b07a20164085805f083601b40a44037800a010400586c30016009402c8ac7052607cc1028162805300a4604802c805f09dc58385e100f1002e00582ad05620a9c03481bd0b7203740028025006e00ac137826d01d2020c13881bf001206841e581f1005e09e402f402f80d206f42e4800b000a009432f834d09c60c6c38c802f058a0e345f9408380160a9c01b80e9000a0ab413780690b721e6c1e8811b001100de03481bd0b721724005801905220624119877d019e3c3c01b8229038e0702034c00500d2102c1fe81c303c6002a034c00b0106010c0128069056a0ecc0ae83d103420f2c09f40838f3605ca034c06902e608140d0406980161e6c10280b4801700140e9849508160a44012800b17a62e940ef874909c614ec02b85e500120aac75e400b800a074c205804103ce00140e9840b0082002c04687950309002e034822300d2093c128800503a6124c14880dd0016026461f81d907b2028c0044069800a074c148828f01ae009413782b300d207d4086400b800a074c20585f1090601040cf829101ba093c04c800b028a07640a082291c86020c004408d800a074c205804103d2009438c81ef0a8213dc04882b501be426c2534009837a16e404b8024800b001400485b9037a019c046838506fe16ac2b982f91c7a06141d382f9027a071a046c009037a16e4012808d012f0834083408d801206f40028269004a023404b84e301a60ad40ad830e81a7009462c83a300fa0c3a04bc009037a16e436883d1030902360028009037a16e4134808d0da202d40c2408d837a16e401284e3016a06140978db5056a0c3a004c0250012085c00081c303ce0e7408b812101690026002835b0cce00941c2837f05f2019c399876311da22ac004839d1e520af2004c067000a0d6c33381e7074e0c5c1d9815d1f8100160128005029e023404b81810766139403f80090ade06e431582288013025c004800501a602320c0c097000a)) (q (ReplayFast.packedGroup 6 0x2914051916106d6061c02381a500ca0be42758e751805005e005800509c6137431482b5018e001403386290dce0f342078ec7148900461b280d0801f002c00284dd09ca138c0638a870762041c2c8905880170044002800f001604140c182ba8023003c005801d00220ccc0c183b105be015a008c005003a002c0088017001e1214314802100ae049c07780670f9a1af401c8025229a104c0518046804b00140058017001e18a422d8021024e03bc03385b5004a121443d89071ce600a2012c4850e96049c0eb85290a3e149c68f4021800a003c314801d0022002c0108909115600947e583b2804b001400780df001607f40d0808f0451008600b800f00410076002800f0c5200741d9899f11462b2c0058057002e008624281a11dfa009200ec0050016004400b800f090a18a40c18333004200740188a6b0d7614cc2ed40318226450a010c005001e060c1998629001623cc6da811314d500460028017001e1214314800b0002060c3b5833308b601fc010841500ce1d2c7cc86bd0072002c033800f061e01f4106801114d62d843958ba3004b0f2c18b402180ce003c005800100fe083400b848501be004453588f3003a089c0b482f8803b00140058039003207dc0c74011801e005c24291730796195a000c21708520002007c3a30582002c0b180230342008400b85770022019c0188a0f004a003c00e820c8063008400b800b00ce032c01881088023008400b8a4b14a200440184025802e002c5528a0f03063cc454b40218042019a011c2330aed0086002800b0ba2005c010835b06de0dac17c80231eae2a344ea8fcb114a19dc119801d02ae2a7c1e580cc804700841b280171eae2942010c561004223b445584f0804300842e880170e660be41d18023123a06840d14023802e002c0d08213070a1992010c561002e1d8c3b28667211a0e9c30182f8802b00140118015169100761ce836c802f002c00b81fb00ce0f4410986251a72228c73781c7079a0e8c021401787a200141e681c70016005c1098d2502720e8c07f8f89062e4064093401791e60014179800b002e078c00e802104c217a45ea80508043001400e81e3004a060c0e382f3079a002c00b82e10056054431a804f05c62d241a2802100461804116918b06510096002800b05020a9482686a1051e1a945a4401d85e6002c10685730039008600282f30016005c0f1879f0eae0984010802b05fe054402780bd1691008600281c705e6078c3cf87570016005c13082e10b3e173406282830502169c1ed82ed04b618c431a839a803b0014005801703c6178c17b80510b262314130400b8016007400fc3a3038d002e00e801f004a0084504800b0759008607e8020804b008400e800b00c6019c00780fd141d0086002801f001600945468aa503061aec0998067152e2a7c0648cff0041009600f8025003a018c09c81a0804b007c00e806314120074031800b026a01ec04e8033139d007e002801f151a00945418035006e280c01084c7045e219c0764037800a00d400f802515062a3401084c7217a228c56580050796068477e8a44806b03ac07e8005003e2a34501852d11460cfa012c101000a007c5468945003a002c0998135008a01ec04e808b1392009450180338332019a012c18d03b5007e005801f026a01fc26980a0803f0404012801f0b5a281454b803301d614b445188c100cd00ce2d690130042134c11782c1148d009600f85ad01fa0f2c0d08025152e00845e78a46804b002c07e8dd7004a10f4099804521f22dea010c00b02a5007e0058048803b001400580330c520c5c00e83b30b8216b401b819500b20ccc00f845b0042049c01a84850ea203f40d0817500821dcc0e88903235e41d2010c0050c520164199801d0766007c01983170042019c2b090bb114639bc7d381c6804307940104059800a00dc00e83b30c52002c03f84d3013a0e741d8857c806f0014314801d076616b4019831700160c3c84088a70fe6019c59a807b006e040409a4037803a0ecc005803680833bf40d0401d800a00740648033062e18a400581830d76019c1998a6b09d233fc2b885eb03f612143b580411eea0c3a020c0050066002c35d8a6b03060ccc00e80c900ce18a467f85710bd607ec02082f9090a45cc1ad833480831214033855b017e413a00ec00b003a0014005813301d604dc03d86290666010435d8a6b09560282025c0051bf90126260807e80670f2c0194041876600de00f807e80670b040338033006b00d41d980050c52002c03f801f09a607740d64035801607ec0004033800a06bc09385c70c52002c24287731ec2240c46383b30d7611c45354025801602ca00fc005006d002e00f80250016071c01985d103860b9c13f8233040e036417781a104220e145c9900b020500ce0028025006a0104043820100c6012c033803312ba275402488f30ad616dc02c8a51074e37b417c87ff0fe203ac005813101b203540be8233052e07dc01c8226809300d40208063010e00cc4ea836f004a080402585c7153e012402cc025058101260028a8d14a24234024404b800a060c50189bb140a283c2e1835303f627ec479806706ca1d3c5038049868215c40e640418082282401a80250092071c55240498f0e0eda020c3d1154a00d40fc8025041e273c8018067074e0be43b5836f1496) (q (ReplayFast.packedGroup 6 0x244005833c805f02cc0178291002500ee03384e90baa2d841d940178076005c017c62f04ca039200bc015005e001c0218dff005e004416d82c7000e16d401d869f009a039430d804f05e20ddc1c28067062e0c3c0368ae711ca2ab400b404f805e00ec02685370525013600380430076005408e402f8076025c06d804d009e000c07182930bfe1a3c12b8233046a0acc07c80fd024e08a41ad82c1038e030418b802f0909013e026803b011e005470b8dbb009e0be411480510c76098c12b808318fa360402d8e1280a30a4c6b983d7050e0bd46e781bb21f609bc1298254809f0134014803b002a0d6c119837701ca019c01883170c722d843a78a6b068203d2026c03b00930e8c1d3827f05f100ee0248029000e0e8c01d4049812e012402b804d002a02946ff404980920a4414780150026017c31c83d9010a028412e80431afa35bc6c68cc3016237ba024c291002602ca01dc067012e005401d80350092013631780ec8093385c01ec1c7004900ee01d803d0c5e03d201ec291007900ee148802d8c7200f200ac35b0e56005433380670ec6239413280e9019200ec016808d007f10d4059403b800e010c03083ba805b005413280e901921cac1ad866700ce1d8c472802d0e860be401d86bb11e6021c039802480770e9c01483b300c201141dd402d802a1cac1ad8667005a019a00ac01500ce00ec046874305f2074c35e83a7005201842da807901420f6411e83ef034a040c1d8833280770c7c01d8637007b004c02f403b863e00541ad806703a600ac395801b006a00b63b188e5155a003c173401b814241ba00ac01500360234035401b863e03a200bc785001e1db43b78fe10751005600b83210e86024c02680c90e560d6c03380070022005417c80ff008601842fc801b016e02ec05c83bb06fe06dc23688e504521eec1a387630316039c1048104802f0324395835b00ce001c0088015008601842da83bb11ca22943b180350baa0ecc2e480170eca40443a78485062e0ddc3a1822d09e62cdc19885b700b9005e2b880670ad2156c1878a6b01460e148b082f9166e1eec0568074801f1dc41d1802900c23c02006c63700bd00260b683d8800f005c014400380060a3c14680e8800700f4311800300920a3c0078ca1007a0c2c1478003000e00f400782a70c46224c03b8c9e8007001c01e862300ee003c001802d182a00ec40787d1001a00fc0048c76801b001c03b800f001a0024400400d800e00f403b802d182a20343f486230a8a003401d800f0c72012c078805509f6002467d830902b100b6147800f0012327a001c03d051e0a3434a800f044a01a404580a1012a014401a86230d3e321c6608c150a8a03a4406880f014e00340578cc311be1f7401683490616000c6548f1102861ce438d8cbc807b1a54034800700ee0a3c146800f1ada32446b482a31aaa013c01e8cb2809f003c146804f00a304ac1b0404f800e01dc146800f001235b201ec03d00a617d2003c28d001e35641478007001e3252003c03b001e013c00380a90c9632e41508d78809f188c2a2404981521512007c051016a013c34a828d051e01240348c931aae003c31180cf112632dc0958d1a819f0c2c17e82f51b52366418a8d948093013c147828d00a201240078009192e356c62d8249000e0672027c051009e03cc05a8da70032033c333906e81e7014405a804f1b4e006414e800f025a042401980f300ae1aec0664109801e028205ac00f085e199c1f780f481030ec41a640698c72017a01fc0810a8900462bb803f002e010c008806900c202d401081a90466004c2da806100420e8c469816303420b0413f82e710de0324059805f0c2a12041b686370b120fc473a8a491c5a281a05ac66706da029601a8066802f003c1d1803f00d20e9c17c83850582366c0528016803b0eb400e405d9c4a03fa020c6390122020c09d403f8746003c0d0820d00fd004601f8213002201040348db507a2070a01fc06900623492008c13900ce01a401f8aa50022292c1078108807f02d402e8624801700fc0054005800a063a083c00b000a048a082c005023e002a081c343001503fe0028b4881e7001416a40f1800a0df2076c32f001503a600580050659039e2b3800a81cb002c002832a81c700140d9800a81c30b2400540dd88ea002a06dc00b000a0b9206bc00b000a0b72069c2d100150346002824a819f0c1c00540cd800a2a1a065c6bf0015031e0058005053103163ed800a817f002c0028294817b0f9400540b3800a097c005409b9de2002a04ccc710015025e0058005048d024611d800a811f0014115800a811b002c002821c8113002c0028214810b001430f40838016001486f407da14e002a03cce6d00150196002806480ef1bd4005406d8cd2002a034c2b50015018e37d800a80c31a8c005405f800a0ce40054059800a2a1202bc4d50015014637f800a809f1be400540498de6002a022c4d90015010e26e800a8083139400540378e02002a01ac66d001500ce26f800a8063079c0054029800a18a2012c18500150086381800a803b00145014017800a2912007c00f002e08341e8800b000a137400b89c9001e083431482b5151a019c41b83cb1489005e005800509c613742728a870c520ad4063800f03fa280c00b8a8d00ce002c0028571076218a42b389651cc2) (ReplayFast.packedGroup 6 0x102fa0012000c0050012000c1d183a700160a4400980db016600345b0800701aa036400082f904e605c40a5400b80920012003c011000b001424283cd000e00141e88484800f001c1d98127062e00142428015038d001e0058317024e003c00380d7003e0062003c007062e002c093800f0002019c20985c70762015c01a807f010e0c3c32b8bf712e9003e00385b500c2019c3a78413024e05fc2e3800f06660ec42b2803500fa02f41878a6b0b6e007400b400f800e049c00284851db206bc0e3400b800e0c5c093817f001216d400580d70666116c00d801f01de003c0d7877122ae1ff410d84ac801f0014007401f810e01fa00dc12700330014242831700ce0c3c0e380011f4e2afc114400b800e049c00485b500c20004002848500ce0c5c2e680df003613cc2b585b700321aec043830f0cae2cc46f682090ffe23ec00f81d10b16169c0638785001611a46ec872b05f2015c5b083e905ae0b4c07d83af0975007e002848522f203ac5d94019800e002400d85b7024e16d40308317000a1214033874f02fe037c02180190aca00d403e830f003a1d8447188e511d639bc55683bb11ae1e14010858b21f9006600385b700ce0b641068019003b1cac399851905f1006600380430b6e15ac030800101460ed402380f7056e01041ba8e050032019406181ca8037001c00485b5062e019c3a78a6b09d202f42b8801b05b208340738fe707de0d9a00dc0670e9e006c03d809f17460c3a00dc1c9076a0fbc44c40178ec2238c472888f155a160c3c24015800e406406940058f0e009400380610f0e0014479831c8017001c03085b50e661e12004c005000f00a41d180290022000400383a705f209fc1738233025a004c0598272800f001c014800113da0f440124007803a00a2002c001000e001401883a3001234cc0d082108013001c1d382f9000200c400280611bce001c0088233013a00fc139400580ce001c0028001074e0dbc1b2800905f2273c525809d04662ba2004c011000f0ecc002c0090746019c0048771000a011400080310b6a01842ea88a3114a39bc5658aad223e3d843c2872b03ca08a453584851f4e001c18b82110eb2353489581110111002602280010062377c004806705b60b1c005800f838e1212005c5b5008a1754453889f114a2ab44518acb0ac201843b580cb1d9e127a004c067000a071c0704005801206840024009800a16d402280670baa2294556800100c21dc41d283a30f0a1cac17c84e9000e0c3c1e5820b062d001e7c3816700320e0a002c0050746049a002c5b5008a019c2ea88a315960b044fd81c71ce6283a000c0050cce000400a835b00ce001c018800900520ecc03085b5008a23e470d83170e660ddc17c40078012019c0028667000200541ad802900c216d400382f90e661d8c472886f0cee2ab43c28587001629ac2ad8503061209946ba400b96c215ac2db83ef0032009c05f400780ce002c2b585b7000e00942f1400b85e2000401480610b6a019c0028667002a0d6c53584e90512156c3b188e50cee2ab4281800f0f0a0ea43b688491d0220c411c905b1aea0c446e94007805201840028667000200541ad8b610fae15ac2db86bb1cea0fbc3198019029a0c4c05f80d1061e041c015904918e6032411b8871081e035c2404005802a00040028e1103a61e6c0124005800e000400c802b000a074c03380350035001e0008015001200a4030800704c6002c5358b6100ce00c47088e1b02ca1ccc11e854905f1002e0038263001200a40308001002a13ec2748df507e20f62003c0150012002c5358b610002001a005c001001200a4030801509f613a46fa8d7507e60fd4033800b05e20ddc1c28317061e2b9c44f823111f6203400788410751002e014806109f613a4033835b05f20c24682906d066e05ba004c02300020e8c174400780ce00c47088147006a018c06e83f91aed0006000800b03c1000600086bd007200bc000809b002e0054018802516c2007c27440038c72020c01c4001805e005c34f801500120a3c072861b0c7209d417c80010006057c014804d0b6a327401b8d6b180a37ac60385bf0f02235c23980ab0b19000600884e9000e010c00040098012002e13a801680130a4c01782f9001600cc016803b00120e8c01e403b802204b403f403385f2002c0178017002a00b401d8057006603345b080590e62019a01dc01101e9002e01780170d3e0054014800b010618e4025803b009b015c02280d701020eca01dc0290b6a019c274803b114a22a443788d70c2a026422d823d06660284038404b8016020c31c80290b6a0a4c06480170d3e0054021804b009a00a402182930192005c34f80150902019c27487311f0e2d8410b803100dd002e01485b50526032401780170d3e005400580430096013c43784810c2a0fbc22c845b06660ec425e808508a608f4274404f8052010c2da88a5007200ea025c0290086012c43788d30132019a025c029008603142408a6b07de00067c38b610001002e06d8017002a002c01485b5009e0ccc02b829301b2012c06a8101009a00a402b804b0526032434f80c50c2a29ac22c84a1097a058429d851a809f015c22d8fbf11b21852005c0290b6a00bc00b801500160ccc06b845b00721854026c86f114a00ea005c13b0762)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32338 : (runProg 6 (evenMask 217) (s32338,get4 s32338 0) p32338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h62 h64 h78 h84 h87 h88 h95 h104 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32338 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z812,(R (R Z5064 u14 14) u78 78),Z812,Z812⟩,⟨Z1771,Z6640,Z1771,Z1771⟩,⟨(R u113 Z2508 113),(R (R Z7836 u64 64) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3694,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u87 Z1071 87),(R (R Z5164 u14 14) u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1966,(R Z6883 u64 64),Z1966,Z1966⟩,(R u84 Z2670 84)⟩,⟨⟨(R u87 Z336 87),Z3881,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u30 Z1320 30),(R Z5783 u124 124),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2177,Z7285,Z2177,Z2177⟩,(R Z2861 u64 64)⟩,⟨⟨(R u107 Z542 107),(R (R Z4756 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u84 Z1450 84),(R (R Z6270 u16 16) u104 104),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2306 45),Z7559,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u62 (R u30 Z3165 30) 62)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3521,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5097 u14 14) u22 22) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1828 107),(R Z6708 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2525 49)⟩,⟨⟨(R u84 Z186 84),Z3756,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u87 Z1186 87),(R (R Z5183 u14 14) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1996,(R Z7025 u104 104),Z1996,Z1996⟩,(R u62 Z2742 62)⟩,⟨⟨Z369,(R (R (R Z4130 u14 14) u22 22) u78 78),Z369,Z369⟩,⟨Z1349,Z5976,Z1349,Z1349⟩,⟨(R u43 Z2212 43),(R (R Z7340 u16 16) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z587 u16 16),Z4853,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1520 30),Z6340,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u109 Z2324 109),(R Z7649 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3581,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z934,(R (R Z5128 u14 14) u78 78),Z934,Z934⟩,⟨Z1867,(R (R Z6773 u16 16) u104 104),Z1867,Z1867⟩,(R u113 Z2558 113)⟩,⟨⟨(R u65 Z232 65),Z3799,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1227 u20 20) u22 22),(R Z5439 u22 22),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨Z2051,(R Z7152 u104 104),Z2051,Z2051⟩,Z2792⟩,⟨⟨(R u65 Z437 65),(R (R Z4153 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1384,(R Z6056 u88 88),Z1384,Z1384⟩,⟨(R u107 Z2232 107),(R (R Z7385 u16 16) u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z609,(R (R Z4909 u14 14) u78 78),Z609,Z609⟩,⟨(R u95 Z1610 95),Z6412,(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7683 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1025 84),(R (R (R Z5145 u14 14) u78 78) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u109 Z1918 109),(R Z6833 u104 104),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z295 u78 78),Z3854,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1293,Z5657,Z1293,Z1293⟩,⟨Z2067,(R Z7228 u88 88),Z2067,Z2067⟩,Z2830⟩,⟨⟨Z495,Z4224,Z495,Z495⟩,⟨Z1417,(R Z6168 u64 64),Z1417,Z1417⟩,⟨(R u43 Z2248 43),Z7442,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u109 Z664 109),Z4986,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1670,(R Z6474 u88 88),Z1670,Z1670⟩,⟨Z2480,Z7759,Z2480,Z2480⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z822,(R (R Z5068 u14 14) u78 78),Z822,Z822⟩,⟨Z1778,(R Z6660 u104 104),Z1778,Z1778⟩,⟨(R u113 Z2512 113),(R Z7840 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z172,Z3712,Z172,Z172⟩,⟨Z1093,(R (R Z5168 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1975,(R Z6900 u64 64),Z1975,Z1975⟩,(R u49 Z2682 49)⟩,⟨⟨(R u87 Z345 87),Z3885,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u30 Z1324 30),Z5797,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2196,(R Z7292 u64 64),Z2196,Z2196⟩,Z2871⟩,⟨⟨(R u107 Z551 107),(R (R Z4760 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1462 u124 124),(R Z6284 u16 16),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2310 45),Z7613,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,(R (R Z5115 u14 14) u78 78),Z883,Z883⟩,⟨Z1841,Z6721,Z1841,Z1841⟩,(R u49 Z2530 49)⟩,⟨⟨(R u1 Z195 1),Z3761,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1190 87),(R (R Z5189 u14 14) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2017,(R Z7047 u104 104),Z2017,Z2017⟩,Z2764⟩,⟨⟨Z381,(R (R Z4139 u14 14) u78 78),Z381,Z381⟩,⟨(R Z1356 u94 94),(R Z6006 u104 104),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2218 43),(R Z7351 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2942⟩,⟨⟨(R Z591 u16 16),Z4871,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u30 (R (R Z1540 u14 14) u22 22) 30),(R Z6356 u88 88),(R u30 (R (R Z1540 u14 14) u22 22) 30),(R u30 (R (R Z1540 u14 14) u22 22) 30)⟩,⟨Z2329,(R Z7671 u88 88),Z2329,Z2329⟩,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3601,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z5132 u14 14) u78 78),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1879,(R Z6787 u104 104),Z1879,Z1879⟩,(R u49 Z2578 49)⟩,⟨⟨Z247,Z3818,Z247,Z247⟩,⟨Z1275,(R (R Z5461 u22 22) u124 124),Z1275,Z1275⟩,⟨Z2055,(R Z7178 u16 16),Z2055,Z2055⟩,(R Z2811 u23 23)⟩,⟨⟨(R u65 Z449 65),(R (R Z4164 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,Z6096,Z1388,Z1388⟩,⟨(R u107 Z2236 107),(R (R Z7391 u16 16) u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z614,(R (R Z4913 u14 14) u78 78),Z614,Z614⟩,⟨(R u95 Z1614 95),(R Z6428 u104 104),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7691 u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1035 84),(R (R Z5150 u14 14) u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 Z1931 109),Z6844,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2633⟩,⟨⟨(R Z299 u78 78),Z3861,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1302,Z5671,Z1302,Z1302⟩,⟨Z2075,(R Z7242 u104 104),Z2075,Z2075⟩,Z2834⟩,⟨⟨Z505,Z4445,Z505,Z505⟩,⟨Z1425,Z6194,Z1425,Z1425⟩,⟨(R u43 Z2252 43),(R Z7468 u104 104),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z5007,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6486 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2485 u104 104),(R Z7768 u64 64),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z826 u78 78),(R (R (R Z5089 u14 14) u22 22) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1782,(R (R Z6672 u64 64) u104 104),Z1782,Z1782⟩,⟨(R u113 Z2517 113),(R Z7845 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3718,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1140,(R (R Z5173 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1987,(R Z6940 u104 104),Z1987,Z1987⟩,(R u113 Z2712 113)⟩,⟨⟨Z354,(R (R Z3980 u14 14) u78 78),Z354,Z354⟩,⟨Z1335,Z5819,Z1335,Z1335⟩,⟨Z2200,(R (R Z7306 u16 16) u64 64),Z2200,Z2200⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u107 Z558 107),(R (R Z4767 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u95 Z1503 95),Z6296,(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u109 Z2315 109),(R Z7631 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3237 u31 31)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3557,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z907 u20 20),(R (R Z5119 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1850,(R Z6736 u88 88),Z1850,Z1850⟩,(R u113 Z2550 113)⟩,⟨⟨(R u1 Z206 1),Z3765,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u95 (R u87 Z1194 87) 95),(R Z5214 u22 22),(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨Z2022,(R (R Z7067 u16 16) u64 64),Z2022,Z2022⟩,Z2779⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4144 u14 14) u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1362,Z6016,Z1362,Z1362⟩,⟨(R u43 Z2223 43),(R Z7360 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u62 Z2958 62)⟩,⟨⟨Z596,Z4879,Z596,Z596⟩,⟨(R u95 Z1602 95),Z6384,(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u45 Z2334 45),(R (R Z7675 u88 88) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 (R u84 Z969 84) 87),(R (R Z5137 u14 14) u78 78),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R Z1886 u104 104),Z6811,(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u49 Z2590 49)⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3826,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1280,(R Z5595 u124 124),Z1280,Z1280⟩,⟨Z2059,Z7191,Z2059,Z2059⟩,Z2818⟩,⟨⟨Z474,(R (R Z4172 u14 14) u78 78),Z474,Z474⟩,⟨(R u95 Z1392 95),Z6118,(R u95 Z1392 95),(R u95 Z1392 95)⟩,⟨(R u107 Z2240 107),(R (R Z7396 u16 16) u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z618,(R (R Z4917 u14 14) u78 78),Z618,Z618⟩,⟨(R u95 (R u87 Z1618 87) 95),Z6438,(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,⟨Z2435,(R Z7726 u64 64),Z2435,Z2435⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3674,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R (R Z5154 u14 14) u78 78) u124 124),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1949,(R Z6863 u104 104),Z1949,Z1949⟩,(R Z2651 u20 20)⟩,⟨⟨(R Z321 u23 23),Z3866,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1307,Z5716,Z1307,Z1307⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7255,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2844⟩,⟨⟨Z509,Z4493,Z509,Z509⟩,⟨(R Z1434 u20 20),Z6226,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u107 Z2273 107),(R (R Z7478 u64 64) u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u95 Z753 95),(R Z5018 u124 124),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨Z1742,Z6508,Z1742,Z1742⟩,⟨(R u49 Z2492 49),(R (R Z7822 u64 64) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5093 u14 14) u22 22) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1815 107),Z6684,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),(R Z7850 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z182,Z3735,Z182,Z182⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5178 u14 14) u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z1991 u104 104),(R (R Z6981 u64 64) u88 88),(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R u113 Z2725 113)⟩,⟨⟨Z360,(R (R Z4050 u14 14) u78 78),Z360,Z360⟩,⟨Z1342,Z5903,Z1342,Z1342⟩,⟨Z2204,(R (R Z7331 u16 16) u64 64),Z2204,Z2204⟩,Z2893⟩,⟨⟨Z573,Z4834,Z573,Z573⟩,⟨(R u95 Z1507 95),(R Z6326 u104 104),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u109 Z2320 109),(R Z7645 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u95 Z3244 95)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z923 84),(R (R Z5123 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1859,(R Z6758 u104 104),Z1859,Z1859⟩,(R u113 Z2554 113)⟩,⟨⟨(R u65 Z225 65),Z3774,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R Z5431 u22 22),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨(R Z2046 u104 104),(R (R Z7112 u88 88) u104 104),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R Z2785 u126 126)⟩,⟨⟨Z406,(R (R Z4149 u14 14) u78 78),Z406,Z406⟩,⟨Z1375,Z6036,Z1375,Z1375⟩,⟨(R u107 Z2227 107),(R Z7381 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2970⟩,⟨⟨Z604,Z4894,Z604,Z604⟩,⟨(R u95 (R u87 Z1606 87) 95),(R Z6402 u88 88),(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,⟨(R u109 Z2357 109),(R Z7679 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3320⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨(R u84 Z1018 84),(R (R Z5141 u14 14) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1890,(R (R Z6823 u88 88) u104 104),Z1890,Z1890⟩,(R u113 Z2604 113)⟩,⟨⟨Z285,Z3830,Z285,Z285⟩,⟨Z1286,Z5613,Z1286,Z1286⟩,⟨Z2063,Z7200,Z2063,Z2063⟩,(R u87 Z2822 87)⟩,⟨⟨(R Z484 u14 14),(R (R (R Z4179 u14 14) u78 78) u124 124),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1410,(R Z6148 u104 104),Z1410,Z1410⟩,⟨(R u43 Z2244 43),(R (R Z7428 u88 88) u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u109 Z657 109),(R Z4961 u22 22),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z6446 u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7755 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3375⟩⟩,⟨⟨⟨Z139,Z3683,Z139,Z139⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z5159 u14 14) u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1959,(R Z6872 u104 104),Z1959,Z1959⟩,Z2660⟩,⟨⟨(R u87 Z332 87),Z3875,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u30 Z1314 30),Z5734,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7278 u104 104),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2852⟩,⟨⟨(R u43 Z519 43),(R (R Z4733 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1442,(R (R Z6245 u16 16) u88 88),Z1442,Z1442⟩,⟨(R u45 Z2299 45),(R (R Z7506 u88 88) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3147 109)⟩,⟨⟨Z808,(R (R Z5060 u14 14) u78 78),Z808,Z808⟩,⟨Z1755,(R Z6548 u104 104),Z1755,Z1755⟩,⟨(R u49 Z2500 49),(R Z7832 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z813,(R (R Z5065 u14 14) u78 78),Z813,Z813⟩,⟨Z1772,Z6648,Z1772,Z1772⟩,⟨(R u113 Z2509 113),(R Z7837 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3707,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z1072 87),(R (R Z5165 u14 14) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1967,(R Z6885 u16 16),Z1967,Z1967⟩,(R u84 Z2673 84)⟩,⟨⟨(R u87 Z340 87),Z3882,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1321,Z5789,Z1321,Z1321⟩,⟨Z2178,(R Z7286 u64 64),Z2178,Z2178⟩,(R Z2866 u64 64)⟩,⟨⟨(R u107 Z545 107),(R (R Z4757 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1451,(R (R Z6271 u16 16) u104 104),Z1451,Z1451⟩,⟨(R u45 Z2307 45),(R Z7565 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u62 (R u30 Z3176 30) 62)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3525,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5098 u14 14) u22 22) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1833,Z6713,Z1833,Z1833⟩,(R u49 Z2526 49)⟩,⟨⟨(R u84 Z187 84),Z3758,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u87 Z1187 87),(R (R (R Z5184 u14 14) u78 78) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2006,(R (R Z7026 u64 64) u104 104),Z2006,Z2006⟩,(R u62 Z2748 62)⟩,⟨⟨Z372,(R (R (R Z4132 u14 14) u22 22) u78 78),Z372,Z372⟩,⟨Z1353,Z5978,Z1353,Z1353⟩,⟨(R u43 Z2213 43),(R (R Z7341 u16 16) u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2930 113)⟩,⟨⟨(R Z588 u16 16),Z4855,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u62 (R u30 Z1523 30) 62),(R Z6348 u64 64),(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u109 Z2325 109),(R Z7650 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,(R (R Z5129 u14 14) u78 78),Z936,Z936⟩,⟨Z1873,(R Z6777 u16 16),Z1873,Z1873⟩,Z2575⟩,⟨⟨(R u65 Z237 65),Z3800,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1254,(R Z5442 u22 22),Z1254,Z1254⟩,⟨Z2052,(R Z7161 u104 104),Z2052,Z2052⟩,Z2795⟩,⟨⟨(R u65 Z440 65),(R (R Z4156 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1385 u31 31),Z6076,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2233 107),(R (R Z7386 u16 16) u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z610,(R (R Z4910 u14 14) u78 78),Z610,Z610⟩,⟨(R u95 Z1611 95),Z6422,(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7684 u64 64) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1029 84),(R (R Z5147 u14 14) u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u109 Z1924 109),Z6841,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2617 113)⟩,⟨⟨Z296,Z3858,Z296,Z296⟩,⟨Z1296,Z5659,Z1296,Z1296⟩,⟨Z2068,(R Z7236 u88 88),Z2068,Z2068⟩,(R u87 Z2831 87)⟩,⟨⟨Z499,Z4232,Z499,Z499⟩,⟨Z1419,Z6182,Z1419,Z1419⟩,⟨(R u43 Z2249 43),(R Z7443 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z665 u78 78),(R Z4988 u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1677 u88 88) u94 94),(R Z6480 u88 88),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R Z2482 u104 104),(R Z7762 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3491,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z823,(R (R Z5069 u14 14) u78 78),Z823,Z823⟩,⟨Z1779,(R Z6664 u104 104),Z1779,Z1779⟩,⟨(R u113 Z2513 113),(R (R Z7841 u64 64) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3713,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1127,(R (R (R Z5169 u14 14) u78 78) u124 124),Z1127,Z1127⟩,⟨Z1976,(R (R Z6920 u16 16) u88 88),Z1976,Z1976⟩,(R u49 Z2688 49)⟩,⟨⟨(R u87 Z346 87),Z3886,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u30 Z1325 30),Z5798,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2197,(R Z7296 u16 16),Z2197,Z2197⟩,Z2877⟩,⟨⟨(R u107 Z554 107),(R (R Z4762 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1466,(R (R Z6289 u16 16) u64 64),Z1466,Z1466⟩,⟨(R u45 Z2311 45),(R Z7618 u104 104),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z904 u20 20) u22 22),(R (R Z5116 u14 14) u78 78),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1843,(R Z6725 u104 104),Z1843,Z1843⟩,(R u49 Z2531 49)⟩,⟨⟨(R u1 Z199 1),Z3762,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u95 (R u87 Z1191 87) 95),(R (R (R Z5191 u14 14) u78 78) u124 124),(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨Z2018,(R (R Z7056 u16 16) u88 88),Z2018,Z2018⟩,Z2770⟩,⟨⟨Z384,(R (R Z4140 u14 14) u78 78),Z384,Z384⟩,⟨(R Z1358 u94 94),(R Z6007 u104 104),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2219 43),(R (R Z7352 u16 16) u64 64),(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z2946⟩,⟨⟨Z592,Z4872,Z592,Z592⟩,⟨(R u95 Z1599 95),Z6364,(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u45 Z2330 45),(R (R Z7672 u64 64) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3602,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z960 u20 20),(R (R Z5133 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1883,Z6796,Z1883,Z1883⟩,(R u49 Z2579 49)⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3820,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1276,(R Z5472 u22 22),Z1276,Z1276⟩,⟨Z2056,(R (R Z7182 u16 16) u104 104),Z2056,Z2056⟩,(R Z2813 u23 23)⟩,⟨⟨Z455,(R (R Z4166 u14 14) u78 78),Z455,Z455⟩,⟨Z1389,(R Z6100 u64 64),Z1389,Z1389⟩,⟨(R u107 Z2237 107),(R Z7392 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z615,(R (R Z4914 u14 14) u78 78),Z615,Z615⟩,⟨(R u95 (R u87 Z1615 87) 95),Z6430,(R u95 (R u87 Z1615 87) 95),(R u95 (R u87 Z1615 87) 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7695,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z5151 u14 14) u78 78),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u109 Z1936 109),Z6845,(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2636⟩,⟨⟨Z300,Z3862,Z300,Z300⟩,⟨Z1304,Z5680,Z1304,Z1304⟩,⟨Z2102,Z7246,Z2102,Z2102⟩,Z2840⟩,⟨⟨(R Z506 u78 78),Z4450,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1426,Z6208,Z1426,Z1426⟩,⟨(R u107 Z2269 107),(R Z7474 u104 104),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z5013,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6488 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2486 u104 104),(R Z7818 u104 104),(R Z2486 u104 104),(R Z2486 u104 104)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z827 u78 78),(R (R (R Z5090 u14 14) u22 22) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1784,Z6676,Z1784,Z1784⟩,⟨(R u113 Z2518 113),Z7846,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z178,Z3719,Z178,Z178⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5174 u14 14) u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1988,(R Z6975 u88 88),Z1988,Z1988⟩,(R u113 Z2713 113)⟩,⟨⟨Z356,(R Z3991 u22 22),Z356,Z356⟩,⟨Z1336,Z5822,Z1336,Z1336⟩,⟨Z2201,(R (R Z7314 u16 16) u104 104),Z2201,Z2201⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z559,(R Z4800 u22 22),Z559,Z559⟩,⟨(R u95 Z1504 95),Z6298,(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u109 Z2316 109),(R Z7633 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3239⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z920 84),(R (R Z5120 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1853,Z6738,Z1853,Z1853⟩,(R u113 Z2551 113)⟩,⟨⟨(R u1 Z211 1),Z3767,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5215 u22 22),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2041,(R Z7076 u104 104),Z2041,Z2041⟩,(R Z2781 u126 126)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4145 u14 14) u78 78),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1368,Z6020,Z1368,Z1368⟩,⟨(R u43 Z2224 43),(R (R Z7361 u16 16) u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u62 Z2959 62)⟩,⟨⟨Z597,Z4884,Z597,Z597⟩,⟨(R u95 (R u87 Z1603 87) 95),Z6388,(R u95 (R u87 Z1603 87) 95),(R u95 (R u87 Z1603 87) 95)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7676 u88 88) u104 104),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z970 84),(R (R Z5138 u14 14) u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1887,(R Z6812 u104 104),Z1887,Z1887⟩,(R u49 Z2591 49)⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3827,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1281,Z5604,Z1281,Z1281⟩,⟨Z2060,Z7192,Z2060,Z2060⟩,Z2819⟩,⟨⟨Z475,(R (R Z4176 u14 14) u78 78),Z475,Z475⟩,⟨(R u95 Z1393 95),(R Z6124 u88 88),(R u95 Z1393 95),(R u95 Z1393 95)⟩,⟨(R u107 Z2241 107),(R (R Z7397 u16 16) u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4918 u14 14) u78 78) u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u95 Z1621 95),Z6440,(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R Z2456 u64 64),Z7728,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z5156 u14 14) u78 78),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1950,(R Z6869 u104 104),Z1950,Z1950⟩,(R Z2652 u20 20)⟩,⟨⟨Z328,Z3868,Z328,Z328⟩,⟨(R u30 Z1308 30),Z5719,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7256 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2846⟩,⟨⟨(R Z510 u78 78),Z4529,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1435 u20 20),(R Z6236 u16 16),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u107 Z2275 107),Z7481,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u95 Z758 95),Z5023,(R u95 Z758 95),(R u95 Z758 95)⟩,⟨Z1748,(R Z6510 u104 104),Z1748,Z1748⟩,⟨(R u49 Z2495 49),(R Z7826 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5094 u14 14) u22 22) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1818 107),Z6692,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,(R Z7851 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u84 Z183 84),Z3737,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1146 u94 94),(R (R Z5179 u14 14) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z1992 u104 104),(R Z6995 u104 104),(R Z1992 u104 104),(R Z1992 u104 104)⟩,(R u113 Z2726 113)⟩,⟨⟨Z363,(R (R Z4052 u14 14) u78 78),Z363,Z363⟩,⟨Z1343,Z5956,Z1343,Z1343⟩,⟨Z2205,(R (R Z7336 u16 16) u88 88),Z2205,Z2205⟩,(R u49 Z2902 49)⟩,⟨⟨Z579,(R Z4835 u124 124),Z579,Z579⟩,⟨Z1509,(R Z6328 u104 104),Z1509,Z1509⟩,⟨(R u109 Z2321 109),(R (R Z7646 u88 88) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u95 Z3246 95)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z924 84),(R (R (R Z5124 u14 14) u78 78) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1862,(R (R Z6767 u16 16) u88 88),Z1862,Z1862⟩,(R u113 Z2555 113)⟩,⟨⟨(R u65 Z226 65),Z3793,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R Z5433 u22 22),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨(R Z2047 u104 104),(R (R Z7117 u64 64) u88 88),(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R Z2786 u126 126)⟩,⟨⟨(R u1 Z411 1),(R (R Z4150 u14 14) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1381 u31 31),Z6044,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u107 Z2228 107),(R (R Z7382 u16 16) u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2982⟩,⟨⟨Z605,(R (R Z4904 u14 14) u78 78),Z605,Z605⟩,⟨(R u95 (R u87 Z1607 87) 95),(R Z6404 u88 88),(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,⟨(R u109 Z2360 109),(R Z7680 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1019 84),(R (R Z5142 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u45 Z1892 45),(R Z6826 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2605 113)⟩,⟨⟨Z289,Z3831,Z289,Z289⟩,⟨Z1287,(R Z5614 u124 124),Z1287,Z1287⟩,⟨Z2064,(R Z7201 u64 64),Z2064,Z2064⟩,(R u87 Z2823 87)⟩,⟨⟨(R Z485 u14 14),(R (R (R Z4180 u14 14) u78 78) u124 124),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1413,Z6152,Z1413,Z1413⟩,⟨(R u43 Z2245 43),(R Z7431 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u109 Z659 109),Z4979,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u95 Z1657 95),(R Z6466 u88 88),(R u95 Z1657 95),(R u95 Z1657 95)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7756 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3376⟩⟩,⟨⟨⟨Z141,Z3684,Z141,Z141⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z5160 u14 14) u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1962,(R (R Z6873 u64 64) u104 104),Z1962,Z1962⟩,(R u84 Z2661 84)⟩,⟨⟨Z333,Z3876,Z333,Z333⟩,⟨Z1317,Z5739,Z1317,Z1317⟩,⟨Z2155,(R Z7280 u104 104),Z2155,Z2155⟩,Z2853⟩,⟨⟨(R u43 Z521 43),(R (R Z4751 u14 14) u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u84 Z1444 84),(R (R Z6248 u16 16) u88 88),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2300 45),(R Z7530 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3150 109)⟩,⟨⟨Z809,(R (R Z5061 u14 14) u78 78),Z809,Z809⟩,⟨Z1756,Z6560,Z1756,Z1756⟩,⟨(R u49 Z2505 49),(R Z7833 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3467,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z820,(R (R Z5066 u14 14) u78 78),Z820,Z820⟩,⟨Z1774,(R Z6653 u104 104),Z1774,Z1774⟩,⟨(R u113 Z2510 113),(R Z7838 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3708,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1077,(R (R Z5166 u14 14) u78 78),Z1077,Z1077⟩,⟨Z1968,(R Z6889 u88 88),Z1968,Z1968⟩,(R Z2675 u124 124)⟩,⟨⟨(R u87 Z342 87),Z3883,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1322,Z5791,Z1322,Z1322⟩,⟨Z2179,Z7288,Z2179,Z2179⟩,Z2867⟩,⟨⟨(R u107 Z547 107),(R (R Z4758 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u84 Z1453 84),(R (R Z6272 u16 16) u104 104),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2308 45),(R (R Z7577 u64 64) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3545,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z5099 u14 14) u22 22) u78 78) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1837,(R Z6715 u16 16),Z1837,Z1837⟩,(R u49 Z2528 49)⟩,⟨⟨Z189,Z3759,Z189,Z189⟩,⟨(R u95 (R u87 Z1188 87) 95),(R (R Z5186 u14 14) u78 78),(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨Z2008,(R Z7035 u64 64),Z2008,Z2008⟩,(R u62 Z2751 62)⟩,⟨⟨(R Z379 u16 16),(R (R Z4137 u14 14) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1354 u94 94),Z5980,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2214 43),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2934 113)⟩,⟨⟨Z589,Z4868,Z589,Z589⟩,⟨(R u62 (R u30 Z1526 30) 62),Z6350,(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u109 Z2326 109),(R (R Z7667 u88 88) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3586,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z957 u20 20) u23 23),(R (R Z5130 u14 14) u78 78),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1877,(R (R Z6778 u16 16) u64 64),Z1877,Z1877⟩,(R u49 Z2576 49)⟩,⟨⟨(R u65 Z239 65),Z3810,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1255,(R Z5455 u22 22),Z1255,Z1255⟩,⟨Z2053,(R (R Z7162 u64 64) u104 104),Z2053,Z2053⟩,(R Z2809 u23 23)⟩,⟨⟨(R u65 Z443 65),(R (R Z4158 u14 14) u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1386 u31 31),Z6084,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u107 Z2234 107),(R (R (R Z7387 u16 16) u64 64) u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z2996 u124 124)⟩,⟨⟨Z612,(R (R Z4911 u14 14) u78 78),Z612,Z612⟩,⟨(R u95 (R u87 Z1612 87) 95),Z6424,(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7686 u64 64) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3652,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1030 84),(R (R Z5148 u14 14) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u109 Z1925 109),(R Z6842 u104 104),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2626⟩,⟨⟨(R Z297 u78 78),Z3859,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1299,Z5668,Z1299,Z1299⟩,⟨Z2069,(R (R Z7237 u64 64) u88 88),Z2069,Z2069⟩,(R u87 Z2832 87)⟩,⟨⟨Z500,(R Z4318 u22 22),Z500,Z500⟩,⟨Z1420,Z6184,Z1420,Z1420⟩,⟨(R u43 Z2250 43),(R Z7447 u104 104),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3075 u64 64)⟩,⟨⟨Z724,Z4992,Z724,Z724⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6482 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2483 u104 104),Z7763,(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z824 u78 78),(R (R (R Z5070 u14 14) u78 78) u124 124),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1780,(R Z6666 u104 104),Z1780,Z1780⟩,⟨(R u113 Z2515 113),(R (R Z7842 u64 64) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3715,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1128,(R (R Z5171 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1979,(R (R Z6926 u16 16) u104 104),Z1979,Z1979⟩,(R u49 Z2694 49)⟩,⟨⟨Z348,(R (R Z3978 u14 14) u78 78),Z348,Z348⟩,⟨(R u30 Z1326 30),Z5807,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2198,(R (R Z7301 u16 16) u104 104),Z2198,Z2198⟩,(R Z2887 u104 104)⟩,⟨⟨(R u107 Z556 107),(R (R Z4764 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1471 30),(R (R Z6290 u16 16) u64 64),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2312 45),(R Z7621 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3553,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z905 u20 20) u22 22),(R (R Z5117 u14 14) u78 78),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1847,(R Z6730 u64 64),Z1847,Z1847⟩,(R u49 Z2532 49)⟩,⟨⟨(R u1 Z200 1),Z3763,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u95 (R u87 Z1192 87) 95),(R Z5209 u22 22),(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨Z2020,(R (R Z7062 u16 16) u104 104),Z2020,Z2020⟩,Z2773⟩,⟨⟨Z390,(R (R Z4141 u14 14) u78 78),Z390,Z390⟩,⟨(R Z1359 u94 94),(R Z6008 u104 104),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2221 43),(R Z7355 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u62 Z2947 62)⟩,⟨⟨Z593,Z4876,Z593,Z593⟩,⟨(R u95 (R u87 Z1600 87) 95),Z6376,(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,⟨(R u45 Z2331 45),(R (R Z7673 u88 88) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 (R u84 Z967 84) 87),(R (R Z5134 u14 14) u78 78),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨(R Z1884 u104 104),(R Z6800 u104 104),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u49 Z2587 49)⟩,⟨⟨(R Z270 u22 22),Z3823,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1278,(R Z5494 u22 22),Z1278,Z1278⟩,⟨Z2057,(R Z7186 u16 16),Z2057,Z2057⟩,Z2815⟩,⟨⟨Z459,(R (R Z4168 u14 14) u78 78),Z459,Z459⟩,⟨Z1390,(R Z6108 u16 16),Z1390,Z1390⟩,⟨(R u107 Z2238 107),(R (R Z7394 u16 16) u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3007 43)⟩,⟨⟨Z616,(R (R Z4915 u14 14) u78 78),Z616,Z616⟩,⟨(R u95 (R u87 Z1616 87) 95),Z6432,(R u95 (R u87 Z1616 87) 95),(R u95 (R u87 Z1616 87) 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7718 u104 104),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z5152 u14 14) u78 78),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1939,Z6846,Z1939,Z1939⟩,Z2645⟩,⟨⟨Z305,Z3863,Z305,Z305⟩,⟨Z1305,Z5710,Z1305,Z1305⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7247 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2841⟩,⟨⟨(R Z507 u78 78),(R Z4458 u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1429,Z6216,Z1429,Z1429⟩,⟨(R u107 Z2270 107),(R Z7476 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z5015,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6489 u64 64) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2490 49),(R Z7820 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z828,(R (R (R Z5091 u14 14) u22 22) u78 78),Z828,Z828⟩,⟨(R u43 Z1789 43),Z6680,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),(R Z7847 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3722,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R (R Z5175 u14 14) u78 78) u124 124),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1989,(R (R Z6976 u88 88) u104 104),Z1989,Z1989⟩,(R u113 Z2714 113)⟩,⟨⟨Z357,Z3997,Z357,Z357⟩,⟨Z1337,Z5828,Z1337,Z1337⟩,⟨Z2202,(R (R Z7319 u16 16) u64 64),Z2202,Z2202⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z565,Z4826,Z565,Z565⟩,⟨(R u95 Z1505 95),(R Z6304 u88 88),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u109 Z2317 109),(R Z7636 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u95 Z3241 95)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3561,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z921 84),(R (R Z5121 u14 14) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1856,(R Z6742 u104 104),Z1856,Z1856⟩,(R u113 Z2552 113)⟩,⟨⟨(R u1 Z213 1),Z3769,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1221,(R Z5218 u22 22),Z1221,Z1221⟩,⟨(R Z2043 u104 104),(R Z7108 u88 88),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R Z2782 u126 126)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4146 u14 14) u78 78),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1369,Z6024,Z1369,Z1369⟩,⟨(R u43 Z2225 43),(R (R Z7377 u16 16) u104 104),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2962⟩,⟨⟨Z602,Z4885,Z602,Z602⟩,⟨(R u95 Z1604 95),Z6392,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z7677 u64 64) u88 88) u104 104),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z971 84),(R (R Z5139 u14 14) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1888 u104 104),Z6813,(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u113 Z2602 113)⟩,⟨⟨Z276,Z3828,Z276,Z276⟩,⟨Z1283,Z5609,Z1283,Z1283⟩,⟨Z2061,(R Z7196 u104 104),Z2061,Z2061⟩,(R u87 Z2820 87)⟩,⟨⟨(R Z480 u14 14),(R (R (R Z4177 u14 14) u78 78) u124 124),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u95 Z1397 95),Z6132,(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨Z2242,(R Z7405 u104 104),Z2242,Z2242⟩,(R u107 Z3041 107)⟩,⟨⟨(R u45 Z633 45),(R (R Z4920 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1625,Z6442,Z1625,Z1625⟩,⟨(R Z2457 u16 16),Z7752,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,(R (R Z5157 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1955,(R Z6870 u104 104),Z1955,Z1955⟩,(R Z2653 u20 20)⟩,⟨⟨(R u87 Z329 87),Z3873,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u30 Z1312 30),Z5721,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7272 u104 104),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2847⟩,⟨⟨(R Z511 u78 78),Z4533,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1439 u20 20),(R Z6240 u16 16),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨(R u107 Z2277 107),Z7484,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u95 Z764 95),Z5042,(R u95 Z764 95),(R u95 Z764 95)⟩,⟨Z1749,Z6524,Z1749,Z1749⟩,⟨(R u49 Z2496 49),Z7828,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5095 u14 14) u22 22) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1819 107),Z6694,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),(R Z7852 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3738,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R (R Z5180 u14 14) u78 78) u124 124),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z1993 u104 104),(R Z7022 u104 104),(R Z1993 u104 104),(R Z1993 u104 104)⟩,Z2731⟩,⟨⟨Z365,Z4070,Z365,Z365⟩,⟨Z1347,Z5960,Z1347,Z1347⟩,⟨Z2206,(R (R (R Z7337 u16 16) u88 88) u104 104),Z2206,Z2206⟩,(R u113 Z2921 113)⟩,⟨⟨Z581,Z4838,Z581,Z581⟩,⟨Z1510,Z6332,Z1510,Z1510⟩,⟨(R u109 Z2322 109),(R Z7647 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u95 Z3250 95)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R (R Z5126 u14 14) u78 78),Z926,Z926⟩,⟨Z1863,(R Z6769 u16 16),Z1863,Z1863⟩,(R u113 Z2556 113)⟩,⟨⟨(R u65 Z227 65),Z3794,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z5434 u22 22),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2048,(R Z7122 u104 104),Z2048,Z2048⟩,Z2787⟩,⟨⟨(R u1 Z414 1),(R (R Z4151 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1382 u31 31),Z6048,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u107 Z2229 107),(R (R Z7383 u16 16) u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2992⟩,⟨⟨Z607,(R (R (R Z4906 u14 14) u22 22) u78 78),Z607,Z607⟩,⟨(R u95 Z1608 95),Z6406,(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z7681 u64 64) u88 88),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1023 84),(R (R Z5143 u14 14) u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u45 Z1898 45),(R (R Z6828 u64 64) u88 88),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u113 Z2612 113)⟩,⟨⟨Z292,Z3832,Z292,Z292⟩,⟨Z1290,Z5616,Z1290,Z1290⟩,⟨Z2065,(R Z7209 u104 104),Z2065,Z2065⟩,Z2827⟩,⟨⟨Z488,(R (R Z4186 u14 14) u78 78),Z488,Z488⟩,⟨Z1414,Z6156,Z1414,Z1414⟩,⟨(R u43 Z2246 43),Z7434,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u109 Z660 109),Z4981,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u95 Z1658 95),(R Z6468 u88 88),(R u95 Z1658 95),(R u95 Z1658 95)⟩,⟨Z2474,(R Z7757 u104 104),Z2474,Z2474⟩,Z3378⟩⟩,⟨⟨⟨Z159,Z3686,Z159,Z159⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5161 u14 14) u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1964,Z6876,Z1964,Z1964⟩,(R u84 Z2664 84)⟩,⟨⟨(R u87 Z334 87),Z3878,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u30 Z1318 30),Z5757,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2175,(R Z7281 u104 104),Z2175,Z2175⟩,Z2856⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4753 u14 14) u22 22) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1445,(R Z6256 u16 16),Z1445,Z1445⟩,⟨(R u45 Z2301 45),(R Z7555 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3151 109)⟩,⟨⟨Z810,(R (R Z5062 u14 14) u78 78),Z810,Z810⟩,⟨Z1768,Z6562,Z1768,Z1768⟩,⟨(R u113 Z2506 113),(R Z7834 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z821,(R (R Z5067 u14 14) u78 78),Z821,Z821⟩,⟨Z1775,(R Z6655 u104 104),Z1775,Z1775⟩,⟨(R u113 Z2511 113),(R (R Z7839 u64 64) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3710,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u87 Z1082 87),(R (R Z5167 u14 14) u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1969,(R Z6895 u104 104),Z1969,Z1969⟩,Z2681⟩,⟨⟨(R u87 Z343 87),Z3884,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1323,Z5792,Z1323,Z1323⟩,⟨Z2195,(R Z7291 u64 64),Z2195,Z2195⟩,Z2868⟩,⟨⟨(R u107 Z548 107),(R (R Z4759 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u84 Z1456 84),(R Z6276 u16 16),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2309 45),(R Z7612 u104 104),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5101 u14 14) u22 22) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1840,(R Z6719 u88 88),Z1840,Z1840⟩,(R u49 Z2529 49)⟩,⟨⟨Z194,Z3760,Z194,Z194⟩,⟨(R u95 (R u87 Z1189 87) 95),(R (R (R Z5187 u14 14) u78 78) u124 124),(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨Z2012,(R Z7036 u64 64),Z2012,Z2012⟩,(R Z2757 u22 22)⟩,⟨⟨Z380,(R (R Z4138 u14 14) u78 78),Z380,Z380⟩,⟨(R Z1355 u94 94),(R Z6005 u104 104),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2216 43),(R (R Z7347 u16 16) u104 104),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z590 u16 16),Z4869,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u30 Z1532 30) 62),Z6352,(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u109 Z2328 109),(R Z7669 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3598,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z958 u20 20) u23 23),(R (R Z5131 u14 14) u78 78),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1878,Z6783,Z1878,Z1878⟩,(R u49 Z2577 49)⟩,⟨⟨Z244,Z3817,Z244,Z244⟩,⟨Z1258,(R Z5458 u22 22),Z1258,Z1258⟩,⟨Z2054,(R Z7171 u64 64),Z2054,Z2054⟩,(R Z2810 u23 23)⟩,⟨⟨(R u65 Z446 65),(R (R Z4160 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u95 Z1387 95),Z6092,(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨(R u107 Z2235 107),(R Z7390 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z2997 u126 126)⟩,⟨⟨Z613,(R (R Z4912 u14 14) u78 78),Z613,Z613⟩,⟨(R u95 (R u87 Z1613 87) 95),(R Z6426 u104 104),(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7687 u64 64) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3653,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1031 84),(R (R Z5149 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1930 109),Z6843,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2628⟩,⟨⟨(R Z298 u78 78),Z3860,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1301,(R Z5669 u124 124),Z1301,Z1301⟩,⟨Z2074,Z7238,Z2074,Z2074⟩,(R u87 Z2833 87)⟩,⟨⟨Z501,Z4422,Z501,Z501⟩,⟨Z1423,(R Z6188 u88 88),Z1423,Z1423⟩,⟨(R u43 Z2251 43),Z7451,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z746 u16 16),(R Z4999 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6484 u88 88),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2484,(R Z7765 u64 64),Z2484,Z2484⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z825 u78 78),(R (R Z5072 u14 14) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1781,(R (R Z6669 u64 64) u104 104),Z1781,Z1781⟩,⟨(R u113 Z2516 113),Z7843,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z176,Z3716,Z176,Z176⟩,⟨Z1131,(R (R Z5172 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1986,(R (R Z6931 u16 16) u64 64),Z1986,Z1986⟩,(R u113 Z2708 113)⟩,⟨⟨Z353,(R (R Z3979 u14 14) u78 78),Z353,Z353⟩,⟨Z1327,Z5818,Z1327,Z1327⟩,⟨Z2199,(R Z7305 u16 16),Z2199,Z2199⟩,(R Z2888 u88 88)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1475 30),(R (R Z6292 u16 16) u64 64),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u109 Z2314 109),(R (R Z7622 u64 64) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3236 u31 31) u64 64)⟩⟩,⟨⟨⟨Z35,Z3555,Z35,Z35⟩,⟨(R (R Z906 u20 20) u22 22),(R (R Z5118 u14 14) u78 78),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1849,(R Z6732 u16 16),Z1849,Z1849⟩,(R u113 Z2549 113)⟩,⟨⟨(R u1 Z201 1),Z3764,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1193 87),(R Z5210 u22 22),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2021,(R Z7066 u16 16),Z2021,Z2021⟩,Z2776⟩,⟨⟨(R Z400 u88 88),(R (R Z4142 u14 14) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1360,Z6012,Z1360,Z1360⟩,⟨(R u43 Z2222 43),(R (R Z7356 u16 16) u104 104),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u62 Z2957 62)⟩,⟨⟨Z594,Z4878,Z594,Z594⟩,⟨(R u95 Z1601 95),(R Z6380 u104 104),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7674 u88 88) u104 104),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 (R u84 Z968 84) 87),(R (R (R Z5135 u14 14) u78 78) u124 124),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R Z1885 u104 104),Z6808,(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u49 Z2588 49)⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3825,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1279,Z5588,Z1279,Z1279⟩,⟨Z2058,(R (R Z7187 u16 16) u64 64),Z2058,Z2058⟩,(R u87 Z2817 87)⟩,⟨⟨Z463,(R (R Z4170 u14 14) u78 78),Z463,Z463⟩,⟨(R u95 Z1391 95),Z6112,(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨(R u107 Z2239 107),(R Z7395 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z617,(R (R Z4916 u14 14) u78 78),Z617,Z617⟩,⟨(R u95 Z1617 95),Z6434,(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7725,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5153 u14 14) u78 78),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1943,(R Z6847 u64 64),Z1943,Z1943⟩,(R Z2650 u20 20)⟩,⟨⟨Z309,Z3864,Z309,Z309⟩,⟨Z1306,Z5713,Z1306,Z1306⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7251 u104 104),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2843⟩,⟨⟨(R Z508 u78 78),Z4466,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1432,Z6220,Z1432,Z1432⟩,⟨(R u107 Z2272 107),(R Z7477 u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨Z752,Z5017,Z752,Z752⟩,⟨Z1731,(R (R Z6492 u64 64) u88 88),Z1731,Z1731⟩,⟨(R u49 Z2491 49),(R Z7821 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z829 u78 78),(R (R (R Z5092 u14 14) u22 22) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1807,Z6682,Z1807,Z1807⟩,⟨(R u113 Z2520 113),(R Z7848 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3733,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1144 u88 88),(R (R Z5177 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1990 u104 104),(R Z6979 u88 88),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R u113 Z2720 113)⟩,⟨⟨Z359,Z4020,Z359,Z359⟩,⟨Z1341,Z5843,Z1341,Z1341⟩,⟨Z2203,(R (R Z7326 u16 16) u104 104),Z2203,Z2203⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z568,Z4828,Z568,Z568⟩,⟨(R u95 Z1506 95),Z6312,(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u109 Z2319 109),(R (R Z7637 u88 88) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z922 84),(R (R Z5122 u14 14) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1858,(R Z6747 u64 64),Z1858,Z1858⟩,(R u113 Z2553 113)⟩,⟨⟨(R u65 Z221 65),Z3773,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),Z5237,(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩,⟨(R Z2044 u104 104),(R Z7111 u88 88),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R Z2784 u126 126)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4148 u14 14) u78 78),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1374,Z6032,Z1374,Z1374⟩,⟨(R u107 Z2226 107),(R Z7378 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u62 Z2965 62)⟩,⟨⟨Z603,(R Z4891 u124 124),Z603,Z603⟩,⟨(R u95 Z1605 95),(R Z6400 u64 64),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u109 Z2356 109),(R Z7678 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1017 84),(R (R Z5140 u14 14) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1889 u104 104),(R Z6819 u88 88),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u113 Z2603 113)⟩,⟨⟨Z283,Z3829,Z283,Z283⟩,⟨Z1284,Z5611,Z1284,Z1284⟩,⟨Z2062,Z7197,Z2062,Z2062⟩,Z2821⟩,⟨⟨(R Z482 u14 14),(R (R (R Z4178 u14 14) u78 78) u124 124),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u95 Z1399 95),Z6144,(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u43 Z2243 43),(R Z7427 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u45 Z634 45),(R Z4960 u22 22),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1636 30),Z6444,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7754 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1062,(R (R Z5158 u14 14) u78 78),Z1062,Z1062⟩,⟨Z1956,(R Z6871 u104 104),Z1956,Z1956⟩,(R Z2654 u20 20)⟩,⟨⟨Z330,Z3874,Z330,Z330⟩,⟨(R u30 Z1313 30),Z5732,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7276,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2850⟩,⟨⟨Z512,Z4592,Z512,Z512⟩,⟨(R u84 Z1441 84),(R Z6242 u16 16),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2298 45),(R Z7485 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z772,(R (R (R Z5058 u14 14) u22 22) u78 78),Z772,Z772⟩,⟨Z1754,(R Z6545 u104 104),Z1754,Z1754⟩,⟨(R u49 Z2499 49),(R Z7829 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5096 u14 14) u22 22) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1827 107),Z6696,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2524 49)⟩,⟨⟨Z185,Z3739,Z185,Z185⟩,⟨(R u95 (R u87 Z1185 87) 95),(R (R Z5182 u14 14) u78 78),(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨(R Z1995 u104 104),(R Z7024 u104 104),(R Z1995 u104 104),(R Z1995 u104 104)⟩,Z2734⟩,⟨⟨Z366,(R (R Z4124 u14 14) u78 78),Z366,Z366⟩,⟨Z1348,Z5964,Z1348,Z1348⟩,⟨(R u43 Z2210 43),(R (R Z7339 u16 16) u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z586 u16 16),Z4850,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1517 u94 94),Z6336,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2323 109),(R Z7648 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,(R (R Z5127 u14 14) u78 78),Z927,Z927⟩,⟨Z1866,(R Z6772 u16 16),Z1866,Z1866⟩,(R u113 Z2557 113)⟩,⟨⟨(R u65 Z231 65),Z3795,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1226 u20 20) u23 23),(R Z5437 u22 22),(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨Z2050,(R Z7136 u64 64),Z2050,Z2050⟩,Z2789⟩,⟨⟨(R u65 Z434 65),(R (R Z4152 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1383 u31 31),Z6050,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2230 107),(R (R Z7384 u16 16) u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z608,(R (R Z4908 u14 14) u78 78),Z608,Z608⟩,⟨(R u95 (R u87 Z1609 87) 95),Z6410,(R u95 (R u87 Z1609 87) 95),(R u95 (R u87 Z1609 87) 95)⟩,⟨Z2382,(R Z7682 u88 88),Z2382,Z2382⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1024 84),(R (R Z5144 u14 14) u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u45 Z1899 45),Z6829,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u113 Z2613 113)⟩,⟨⟨(R Z294 u78 78),Z3847,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1292,Z5654,Z1292,Z1292⟩,⟨Z2066,(R Z7227 u88 88),Z2066,Z2066⟩,(R u87 Z2828 87)⟩,⟨⟨Z489,(R (R Z4188 u14 14) u78 78),Z489,Z489⟩,⟨Z1416,Z6160,Z1416,Z1416⟩,⟨(R u43 Z2247 43),(R Z7438 u104 104),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3067⟩,⟨⟨(R u109 Z663 109),Z4985,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u95 Z1661 95),(R (R Z6470 u88 88) u104 104),(R u95 Z1661 95),(R u95 Z1661 95)⟩,⟨Z2477,(R (R Z7758 u64 64) u104 104),Z2477,Z2477⟩,Z3380⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3688,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u87 Z1070 87),(R (R (R Z5162 u14 14) u78 78) u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1965,(R Z6880 u64 64),Z1965,Z1965⟩,(R u84 Z2667 84)⟩,⟨⟨Z335,Z3880,Z335,Z335⟩,⟨(R u30 Z1319 30),(R Z5776 u124 124),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2176,(R (R Z7282 u64 64) u104 104),Z2176,Z2176⟩,Z2859⟩,⟨⟨(R u43 Z531 43),(R (R Z4755 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u84 Z1447 84),(R (R Z6269 u16 16) u104 104),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2304 45),(R (R Z7556 u64 64) u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R Z3153 u126 126)⟩,⟨⟨Z811,(R (R Z5063 u14 14) u78 78),Z811,Z811⟩,⟨Z1769,(R Z6568 u64 64),Z1769,Z1769⟩,⟨(R u113 Z2507 113),(R Z7835 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32338 ok32338)
