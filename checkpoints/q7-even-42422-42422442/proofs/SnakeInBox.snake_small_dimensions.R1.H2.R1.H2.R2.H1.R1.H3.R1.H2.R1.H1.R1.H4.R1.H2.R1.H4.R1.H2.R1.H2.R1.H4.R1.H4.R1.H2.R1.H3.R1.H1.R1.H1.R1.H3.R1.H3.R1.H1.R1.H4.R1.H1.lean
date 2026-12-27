import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s18697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855301938875533361192) (lf 57349) (lf 57349)) (node (lf 59926672416805) (lf 91269397528596) (lf 59926672416805) (lf 59926672416805)) (lf 1826967) (lf 1121531563521933528)) (node (node (lf 11476885643) (lf 131956428636256) (lf 11476885643) (lf 11476885643)) (node (lf 12953460905) (lf 6494019616045590200356) (lf 12953460905) (lf 12953460905)) (lf 1843423) (lf 3424537)) (node (node (lf 10671546515) (lf 14161182740) (lf 10671546515) (lf 10671546515)) (node (lf 106115691389105) (lf 107764756545596) (lf 106115691389105) (lf 106115691389105)) (lf 136904835915945) (lf 3408225)) (node (node (lf 15436415143) (lf 103363220307976) (lf 15436415143) (lf 15436415143)) (lf 130305886822541) (lf 62129856913457) (lf 139648178307096))) (node (node (node (lf 4630683653) (lf 1409068) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125901) (lf 1098968479770247204) (lf 130303739125901) (lf 130303739125901)) (lf 14564368585) (lf 17114816747)) (node (node (lf 10671480967) (lf 123159127523406) (lf 10671480967) (lf 10671480967)) (node (lf 105565532782744) (lf 103365099356196) (lf 105565532782744) (lf 105565532782744)) (lf 1925351) (lf 3309861)) (node (node (lf 7969714099905612644488) (lf 1044957720908464176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11953940561512800755716) (lf 16846266603) (lf 3408241)) (node (node (lf 26940786647049) (lf 882793497290637324) (lf 26940786647049) (lf 26940786647049)) (lf 16175079631) (lf 16443662515) (lf 9372080980121890029592))) (node (node (node (lf 11208302727) (lf 9298276000423524368428) (lf 11208302727) (lf 11208302727)) (node (lf 7449485355) (lf 828759099197292592) (lf 7449485355) (lf 7449485355)) (lf 1007643) (lf 1139548161054703804)) (node (node (lf 1450125) (lf 9298077857433082495048) (lf 1450125) (lf 1450125)) (node (lf 1126003272882405530) (lf 103365233573926) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 15638241445) (lf 3473729)) (node (node (lf 1279072875734794252) (lf 6936606350433440595976) (lf 1279072875734794252) (lf 1279072875734794252)) (lf 13893181639) (lf 139104127639725) (lf 3219847)) (node (node (lf 128104447402121) (lf 6494019602851450667020) (lf 128104447402121) (lf 128104447402121)) (lf 1990867) (lf 139104933028053) (lf 139648580960286))) (node (node (node (lf 11342520455) (lf 116561655005256) (lf 11342520455) (lf 11342520455)) (node (lf 1450033) (lf 1071964474192019524) (lf 1450033) (lf 1450033)) (lf 8389369941) (lf 1148553160883421374)) (node (node (lf 5704425477) (lf 9298276037806919712880) (lf 5704425477) (lf 5704425477)) (node (lf 12953575583) (lf 8560118009296671146032) (lf 12953575583) (lf 12953575583)) (lf 16577781927) (lf 3490125)) (node (node (lf 123708011454623) (lf 8560027915313891016712) (lf 123708011454623) (lf 123708011454623)) (lf 7181279307) (lf 69826438324303) (lf 92369177608216)) (node (node (lf 11611234443) (lf 129751768203276) (lf 11611234443) (lf 11611234443)) (lf 729111) (lf 17114783987) (lf 94569274638376)))) (node (node (node (node (lf 1204357) (lf 9150503887250951602216) (lf 1204357) (lf 1204357)) (node (lf 33538124849165) (lf 8707655917696434176020) (lf 33538124849165) (lf 33538124849165)) (lf 9076798002143725928598) (lf 1121531562716496056)) (node (node (lf 5167751181) (lf 136355548954736) (lf 5167751181) (lf 5167751181)) (node (lf 1080969475564863656) (lf 8707628904894762926116) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1843297) (lf 3473693)) (node (node (lf 31337759301641) (lf 1004406082002976804) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115557171361) (lf 130854501072956) (lf 106115557171361) (lf 106115557171361)) (lf 136905372803273) (lf 3514795)) (node (node (lf 1384489) (lf 720654015100207116) (lf 1384489) (lf 1384489)) (lf 12322848423038629232654) (lf 1657386792662138928) (lf 123155503644696))) (node (node (node (lf 13221568645) (lf 116559775957036) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 828753601639153702) (lf 103915460010125) (lf 103915460010125)) (lf 15101272217) (lf 2072701)) (node (node (lf 10805698701) (lf 123159530176596) (lf 10805698701) (lf 10805698701)) (node (lf 12819341483) (lf 134151425392676) (lf 12819341483) (lf 12819341483)) (lf 1876069) (lf 3162411)) (node (node (lf 7969822190145161560200) (lf 1062972120223285308) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 117111478853765) (lf 16040943819) (lf 3178869)) (node (node (lf 57727112224777) (lf 10738565132) (lf 57727112224777) (lf 57727112224777)) (lf 1679561) (lf 68727597867123) (lf 9150341752166807830558))) (node (node (node (lf 13356032135) (lf 1687630) (lf 13356032135) (lf 13356032135)) (node (lf 4228259855) (lf 1071953479075741744) (lf 4228259855) (lf 4228259855)) (lf 2056413) (lf 1139544861982818492)) (node (node (lf 1450145) (lf 9372026963314640552008) (lf 1450145) (lf 1450145)) (node (lf 8389107757) (lf 7231916403891613597738) (lf 8389107757) (lf 8389107757)) (lf 16443547845) (lf 3178821)) (node (node (lf 10551960982613777399822) (lf 738678308946083848) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1646665) (lf 139104127590573) (lf 3506557)) (node (node (lf 101716168319113) (lf 6789194529629104635916) (lf 101716168319113) (lf 101716168319113)) (lf 102762974726248130400632900) (lf 1135043461982863572) (lf 116558836432926))) (node (node (node (lf 11342651529) (lf 139651399532616) (lf 11342651529) (lf 11342651529)) (node (lf 4362477609) (lf 1099005863165591656) (lf 4362477609) (lf 4362477609)) (lf 1024093) (lf 3293443)) (node (node (lf 954846693886673028) (lf 1004393985495842824) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139650863194270) (lf 8707709976285125509168) (lf 139650863194270) (lf 139650863194270)) (lf 66528037642343) (lf 3490127)) (node (node (lf 15101075617) (lf 8560036922513145774088) (lf 15101075617) (lf 15101075617)) (lf 59928551661581) (lf 140203907735787) (lf 94568200896536)) (node (node (lf 26941055131685) (lf 792721504877281294) (lf 26941055131685) (lf 26941055131685)) (lf 581655) (lf 66528306077753) (lf 116559507521576)))) (node (node (node (node (lf 80273610948740) (lf 8855392010868080934952) (lf 80273610948740) (lf 80273610948740)) (node (lf 97318390292645) (lf 129752305074196) (lf 97318390292645) (lf 97318390292645)) (lf 5973385241) (lf 8389615723)) (node (node (lf 11610988677) (lf 139654620758136) (lf 11610988677) (lf 11610988677)) (node (lf 35737953443865) (lf 8560081973902582349860) (lf 35737953443865) (lf 35737953443865)) (lf 193520556818520) (lf 3408159)) (node (node (lf 10330573028832560988180) (lf 14966620196) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 869299194305118384) (lf 134155988795496) (lf 869299194305118384) (lf 869299194305118384)) (lf 9150666052579048063144) (lf 3309923)) (node (node (lf 57727112241189) (lf 81373255860236) (lf 57727112241189) (lf 57727112241189)) (lf 16040714443) (lf 132507192107185) (lf 9298059816646293913624))) (node (node (node (lf 11074183301) (lf 138550008840236) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 792727003643379754) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9150593986187708924056) (lf 14020088513050675347516)) (node (node (lf 1171593) (lf 138553498501216) (lf 1171593) (lf 1171593)) (node (lf 12819259563) (lf 93469628776486) (lf 12819259563) (lf 12819259563)) (lf 7047258149) (lf 3162419)) (node (node (lf 1302683) (lf 15571083368) (lf 1302683) (lf 1302683)) (lf 1026937276964864197) (lf 1941613) (lf 3252619)) (node (node (lf 57728185999369) (lf 6936714439023520940044) (lf 57728185999369) (lf 57728185999369)) (lf 16175079625) (lf 68727597867093) (lf 109961766567966))) (node (node (node (lf 40133852209157) (lf 2031736) (lf 40133852209157) (lf 40133852209157)) (node (lf 7449436199) (lf 1098979474886524984) (lf 7449436199) (lf 7449436199)) (lf 2056395) (lf 14093884496544365527102)) (node (node (lf 10403094675) (lf 9298239989218691383372) (lf 10403094675) (lf 10403094675)) (node (lf 16980091053) (lf 8560136020396645777450) (lf 16980091053) (lf 16980091053)) (lf 7047274535) (lf 3342661)) (node (node (lf 8191210140627843104910) (lf 1044923083607834632) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12101532535098123534404) (lf 8855504637150434525356) (lf 3408255)) (node (node (lf 128105521160329) (lf 96766418878476) (lf 128105521160329) (lf 128105521160329)) (lf 134704470204565) (lf 2023543) (lf 138549069316126))) (node (node (node (lf 1006739467) (lf 136353133035596) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446957) (lf 15839002732) (lf 62126769446957) (lf 62126769446957)) (lf 14832804045) (lf 3227913)) (node (node (lf 1237015) (lf 1004392886252634124) (lf 1237015) (lf 1237015)) (node (lf 35738356228145) (lf 127555160834096) (lf 35738356228145) (lf 35738356228145)) (lf 66527500509225) (lf 3473749)) (node (node (lf 10773348923201055662084) (lf 6789194527430081380360) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 12249124504285601103884) (lf 1144046262788374758) (lf 1245208)) (node (node (lf 33538124898341) (lf 765699907515662356) (lf 33538124898341) (lf 33538124898341)) (lf 1827033) (lf 13872496543863466033208) (lf 139649252048936)))) (node (node (node (node (lf 2483101701) (lf 9150666016837537234984) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 792723705108496420) (lf 95119232770189) (lf 95119232770189)) (lf 8120901705) (lf 16980599027)) (node (node (lf 1171471) (lf 123158993305676) (lf 1171471) (lf 1171471)) (node (lf 106115288604825) (lf 101166076067876) (lf 106115288604825) (lf 106115288604825)) (lf 1594336947366314084) (lf 3522847)) (node (node (lf 101715094446217) (lf 1004399485335765034) (lf 101715094446217) (lf 101715094446217)) (lf 869298094524989600) (lf 9150666052578913616040) (lf 3342697)) (node (node (lf 31338833174537) (lf 792721504743063564) (lf 31338833174537) (lf 31338833174537)) (lf 1695949) (lf 16175177961) (lf 9298086838244058185752))) (node (node (node (lf 1105927) (lf 136350985551916) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 1044928582776586282) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 680011) (lf 139105067245805)) (node (node (lf 11879424137) (lf 139654620758136) (lf 11879424137) (lf 11879424137)) (node (lf 855787295240175770) (lf 96768163708966) (lf 855787295240175770) (lf 855787295240175770)) (lf 7852564549) (lf 3350935)) (node (node (lf 1279055281267048460) (lf 16376389748) (lf 1279055281267048460) (lf 1279055281267048460)) (lf 1026937276964839556) (lf 62129722466349) (lf 3424633)) (node (node (lf 128104447402149) (lf 6494001588452941152268) (lf 128104447402149) (lf 128104447402149)) (lf 1080987069697327304) (lf 139104933028083) (lf 123155906297886))) (node (node (node (lf 79791760605869319544422404) (lf 123158187999296) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228177935) (lf 12617777212) (lf 4228177935) (lf 4228177935)) (lf 6510321741) (lf 140204310388927)) (node (node (lf 7748434236364146507923) (lf 9150666037728258162766) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592287) (lf 107763548586026) (lf 4362592287) (lf 4362592287)) (lf 15638257863) (lf 3457353)) (node (node (lf 106113677910169) (lf 6125057697579801018376) (lf 106113677910169) (lf 106113677910169)) (lf 15638012101) (lf 1957999) (lf 86871619387416)) (node (node (lf 8560118009301034123400) (lf 103363488743436) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9002984002601856041108) (lf 13798732086666477846630) (lf 9150512888952648220702))) (node (node (node (lf 11476770955) (lf 138552290541646) (lf 11476770955) (lf 11476770955)) (node (lf 11879686313) (lf 6789149506826970382372) (lf 11879686313) (lf 11879686313)) (lf 794719) (lf 3293453)) (node (node (lf 2080563207) (lf 14966423564) (lf 2080563207) (lf 2080563207)) (node (lf 1441187619047669808) (lf 103366441533496) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 108807751488355205487591464) (lf 3359067)) (node (node (lf 125355601207428) (lf 8560117987306438590472) (lf 125355601207428) (lf 125355601207428)) (lf 15906611405) (lf 1144045712696983758) (lf 123155503644696)) (node (node (lf 59927477723179) (lf 1062937482922655764) (lf 59927477723179) (lf 59927477723179)) (lf 2023635) (lf 136905775554793) (lf 123156577386536))))) (node (node (node (node (node (lf 1161938600137375748) (lf 7527172394363048755240) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 33538393350157) (lf 93468420816916) (lf 33538393350157) (lf 33538393350157)) (lf 2023623) (lf 1121531563521933496)) (node (node (lf 13624500363) (lf 136354475212896) (lf 13624500363) (lf 13624500363)) (node (lf 132504104607913) (lf 6936741473815424745508) (lf 132504104607913) (lf 132504104607913)) (lf 1827023) (lf 3375389)) (node (node (lf 10671546503) (lf 127558315409512) (lf 10671546503) (lf 10671546503)) (node (lf 106115691389089) (lf 8707908141265799938108) (lf 106115691389089) (lf 106115691389089)) (lf 136905372803301) (lf 3440993)) (node (node (lf 126455112851590) (lf 127552476479496) (lf 126455112851590) (lf 126455112851590)) (lf 130306960629901) (lf 62129722695729) (lf 109961363914776))) (node (node (node (lf 9463472261) (lf 105564659515436) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511141) (lf 11007164452) (lf 103915728511141) (lf 103915728511141)) (lf 16711885013) (lf 2089211)) (node (node (lf 13892837519) (lf 136353267253326) (lf 13892837519) (lf 13892837519)) (node (lf 136352328261784) (lf 8707908128071660404772) (lf 136352328261784) (lf 136352328261784)) (lf 1990887) (lf 3162407)) (node (node (lf 7969822190145161576596) (lf 1062972119417978928) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11953940565910847266820) (lf 15906726091) (lf 3457393)) (node (node (lf 57727649128485) (lf 1044923083876270092) (lf 57727649128485) (lf 57727649128485)) (lf 1843407) (lf 16846315699) (lf 92369580261406))) (node (node (node (lf 11208351879) (lf 1572928) (lf 11208351879) (lf 11208351879)) (node (lf 4228259879) (lf 846773497706807344) (lf 4228259879) (lf 4228259879)) (lf 104576584825608356753915930) (lf 1139548161054572732)) (node (node (lf 11879587977) (lf 8855365006862502707272) (lf 11879587977) (lf 11879587977)) (node (lf 1548349) (lf 129753513033766) (lf 1548349) (lf 1548349)) (lf 16443613413) (lf 3506497)) (node (node (lf 1302559) (lf 8559919828922833928200) (lf 1302559) (lf 1302559)) (lf 15503794375) (lf 139104396091621) (lf 3375485)) (node (node (lf 101716705222821) (lf 6936741460621285212172) (lf 101716705222821) (lf 101716705222821)) (lf 1728659) (lf 136905641205973) (lf 109961766567966))) (node (node (node (lf 110511187370119) (lf 131954818023496) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288703017) (lf 13154648132) (lf 3288703017) (lf 3288703017)) (lf 761941) (lf 9408965512754617893054)) (node (node (lf 117108257235091) (lf 9372063014101892137072) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114341567) (lf 101166881374256) (lf 17114341567) (lf 17114341567)) (lf 15503777959) (lf 3359055)) (node (node (lf 12953329817) (lf 90169080578056) (lf 12953329817) (lf 12953329817)) (lf 1053955576194228362) (lf 8523735147) (lf 92369177608216)) (node (node (lf 15772000427) (lf 81373390077966) (lf 15772000427) (lf 15772000427)) (lf 679959) (lf 17114783975) (lf 1376296)))) (node (node (node (node (lf 1138823) (lf 9298077839840896450600) (lf 1138823) (lf 1138823)) (node (lf 59927477723173) (lf 96766955749396) (lf 59927477723173) (lf 59927477723173)) (lf 6510288981) (lf 1121530463204868280)) (node (node (lf 9887797121270128132100) (lf 138554572243056) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 20536246323) (lf 93469494558756) (lf 20536246323) (lf 20536246323)) (lf 1585320401457348696) (lf 3490077)) (node (node (lf 31337759285257) (lf 1044957720103157796) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115557105825) (lf 134153036005436) (lf 106115557105825) (lf 106115557105825)) (lf 136905372803241) (lf 3539297)) (node (node (lf 26940786663461) (lf 720657313635139596) (lf 26940786663461) (lf 26940786663461)) (lf 12322920488879339945998) (lf 1657386792527921200) (lf 136349643374616))) (node (node (node (lf 10000375941) (lf 123156845821996) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 1062940782262845478) (lf 130304812884133) (lf 130304812884133)) (lf 16711885001) (lf 68727732084797)) (node (node (lf 11879440525) (lf 139652204838996) (lf 11879440525) (lf 11879440525)) (node (lf 12819341467) (lf 6494019617145101828134) (lf 12819341467) (lf 12819341467)) (lf 7315726437) (lf 3457327)) (node (node (lf 253979) (lf 14161510460) (lf 253979) (lf 253979)) (lf 125908377247941) (lf 16040943787) (lf 3195253)) (node (node (lf 31339370061833) (lf 6125057699778824273932) (lf 31339370061833) (lf 31339370061833)) (lf 16175079629) (lf 66528306159701) (lf 9297915704756752678942))) (node (node (node (lf 7305658333200028598407) (lf 1736788) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449485327) (lf 1098975076840013872) (lf 7449485327) (lf 7449485327)) (lf 1810587) (lf 2089087)) (node (node (lf 792721504878035080) (lf 9298276015816687157320) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 1423205656265465900) (lf 8560081977201117233194) (lf 1423205656265465900) (lf 1423205656265465900)) (lf 16443547813) (lf 3195205)) (node (node (lf 10551960982613777367054) (lf 747685508200841224) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 40136939708425) (lf 139104127393965) (lf 3539325)) (node (node (lf 128105521160357) (lf 6936768482219049484300) (lf 128105521160357) (lf 128105521160357)) (lf 102762089264516544363790356) (lf 1117027414004498644) (lf 123155906297886))) (node (node (node (lf 13490135177) (lf 116561923440716) (lf 13490135177) (lf 13490135177)) (node (lf 7583703081) (lf 15570567272) (lf 7583703081) (lf 7583703081)) (lf 15101305045) (lf 3514795)) (node (node (lf 116558434312338) (lf 1004399483054063624) (lf 116558434312338) (lf 116558434312338)) (node (lf 1581121) (lf 103365904662576) (lf 1581121) (lf 1581121)) (lf 66528037642313) (lf 3375445)) (node (node (lf 1008911880453079192) (lf 91268592222216) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 12249124504285601153092) (lf 140203907735783) (lf 94568200896536)) (node (node (lf 33538393350187) (lf 6789149494732342476814) (lf 33538393350187) (lf 33538393350187)) (lf 974871) (lf 66528305946681) (lf 123156577386536)))) (node (node (node (node (lf 1089541) (lf 9150539916047970631720) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 130851816718356) (lf 97318390292621) (lf 97318390292621)) (lf 6510288969) (lf 8523833459)) (node (node (lf 13758472325) (lf 139654889193596) (lf 13758472325) (lf 13758472325)) (node (lf 66524816023593) (lf 8707655926492527198244) (lf 66524816023593) (lf 66524816023593)) (lf 1013431976714764448) (lf 3440927)) (node (node (lf 10330573028832560988168) (lf 1004396186532397094) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 869299194305118368) (lf 134156257230956) (lf 869299194305118368) (lf 869299194305118368)) (lf 8855486620552901755048) (lf 3178857)) (node (node (lf 31339370061863) (lf 738678309214519308) (lf 31339370061863) (lf 31339370061863)) (lf 16040714383) (lf 16175194345) (lf 8855355973274968883224))) (node (node (node (lf 13221666949) (lf 139649520484396) (lf 13221666949) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 828755800662409258) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 761931) (lf 14020088513050675216444)) (node (node (lf 11879587983) (lf 139653010145376) (lf 11879587983) (lf 11879587983)) (node (lf 12819194011) (lf 6789194543922755797030) (lf 12819194011) (lf 12819194011)) (lf 7852630117) (lf 3195197)) (node (node (lf 1269907) (lf 15839518828) (lf 1269907) (lf 1269907)) (lf 954875284611965060) (lf 68726792478797) (lf 3277175)) (node (node (lf 97318121824421) (lf 8560027917512914272268) (lf 97318121824421) (lf 97318121824421)) (lf 1843401) (lf 68727329300565) (lf 112160789856286))) (node (node (node (lf 40134926082057) (lf 2064508) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228210703) (lf 12349341752) (lf 4228210703) (lf 4228210703)) (lf 2056347) (lf 14093884494345342271550)) (node (node (lf 12013707411) (lf 9372026965513663807564) (lf 12013707411) (lf 12013707411)) (node (lf 139101174472877) (lf 8707709972986590625834) (lf 139101174472877) (lf 139101174472877)) (lf 7986864231) (lf 3293511)) (node (node (lf 8191210140627843072142) (lf 1062937482117349384) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12101532535098123534344) (lf 9298240007368015970476) (lf 3473791)) (node (node (lf 6789194545579406164104) (lf 101164465455116) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9003002018649834406084) (lf 8523817079) (lf 139648580960286))) (node (node (node (lf 5033271307) (lf 138552156323916) (lf 5033271307) (lf 5033271307)) (node (lf 62126769446953) (lf 15973220462) (lf 62126769446953) (lf 62126769446953)) (lf 16980353237) (lf 3293449)) (node (node (lf 2080579607) (lf 1004399483322499084) (lf 2080579607) (lf 2080579607)) (node (lf 35738222010417) (lf 129754184122416) (lf 35738222010417) (lf 35738222010417)) (lf 108807751488355205487820840) (lf 3490133)) (node (node (lf 94569275629700) (lf 6936768480020026228744) (lf 94569275629700) (lf 94569275629700)) (lf 13758980293) (lf 1080995317913796814) (lf 109961363914776)) (node (node (lf 24741897609229) (lf 792721505279934484) (lf 24741897609229) (lf 24741897609229)) (lf 1777863) (lf 113643491687329514818043960) (lf 109962437656616)))) (node (node (node (node (lf 4630585349) (lf 9298239969427482083368) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 846766900637040676) (lf 130303739125925) (lf 130303739125925)) (lf 5973286937) (lf 16980599019)) (node (node (lf 43432789794827) (lf 136353133035596) (lf 43432789794827) (lf 43432789794827)) (node (lf 136902151184553) (lf 7231970443788607258660) (lf 136902151184553) (lf 136902151184553)) (lf 1892581) (lf 3178789)) (node (node (lf 101715631349897) (lf 1071979318270083114) (lf 101715631349897) (lf 101715631349897)) (lf 1613893) (lf 7449976939) (lf 3178861)) (node (node (lf 57728185999399) (lf 828750301762093068) (lf 57728185999399) (lf 57728185999399)) (lf 15101190345) (lf 1085498367919587504) (lf 9298239960631389061144))) (node (node (node (lf 1006706695) (lf 139649520484396) (lf 1006706695) (lf 1006706695)) (node (lf 3288686631) (lf 1062942981286101034) (lf 3288686631) (lf 3288686631)) (lf 1007699) (lf 139104664527069)) (node (node (lf 1155209) (lf 139654889193596) (lf 1155209) (lf 1155209)) (node (lf 1126004373065187498) (lf 6936804525309719674918) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 15906709733) (lf 3375425)) (node (node (lf 1279072873453092876) (lf 720652915320127496) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 1630279) (lf 68726792233005) (lf 3449251)) (node (node (lf 97318121824393) (lf 6936723446222775697420) (lf 97318121824393) (lf 97318121824393)) (lf 696403) (lf 136905641320661) (lf 131951999451166))) (node (node (node (lf 9740205152083657170950) (lf 131954281152576) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7449403407) (lf 1071961175657136190) (lf 7449403407) (lf 7449403407)) (lf 8389402717) (lf 1148555360443678942)) (node (node (lf 1220629) (lf 9298239990318203011150) (lf 1220629) (lf 1220629)) (node (lf 8523358271) (lf 127554758180906) (lf 8523358271) (lf 8523358271)) (lf 15638257831) (lf 3375437)) (node (node (lf 123705863954585) (lf 6272631650169745866760) (lf 123705863954585) (lf 123705863954585)) (lf 15638143177) (lf 69826572574799) (lf 8264852997332330070040)) (node (node (lf 8560118009301034107016) (lf 107761535320076) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9003002017000365523092) (lf 16712130803) (lf 9150539910550412492830))) (node (node (node (lf 13624254603) (lf 123159530176596) (lf 13624254603) (lf 13624254603)) (node (lf 12953460909) (lf 6936723459416915230756) (lf 12953460909) (lf 12953460909)) (lf 778319) (lf 3391763)) (node (node (lf 10268893331) (lf 1004396184921784334) (lf 10268893331) (lf 10268893331)) (node (lf 1441187618913452080) (lf 127555697705016) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 108807751488355205353373736) (lf 3391835)) (node (node (lf 125355869642884) (lf 101164197019656) (lf 125355869642884) (lf 125355869642884)) (lf 15906480269) (lf 1974385) (lf 131951596797976)) (node (node (lf 59926403964941) (lf 10738630676) (lf 59926403964941) (lf 59926403964941)) (lf 1728663) (lf 136905775554745) (lf 131952670539816))))) (node (node (node (node (node (lf 1106053) (lf 9298059825442386935848) (lf 1106053) (lf 1106053)) (node (lf 59927477755949) (lf 6936768486617095995412) (lf 59927477755949) (lf 59927477755949)) (lf 1630359) (lf 1121531563521802424)) (node (node (lf 1155085) (lf 138553498501216) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 7231889378995314442276) (lf 16174686377) (lf 16174686377)) (lf 2089183) (lf 3391773)) (node (node (lf 711652314142883974) (lf 1004393987374891044) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115691323553) (lf 127555966140476) (lf 106115691323553) (lf 106115691323553)) (lf 132506789388489) (lf 3473761)) (node (node (lf 126455112851590) (lf 129751499767816) (lf 126455112851590) (lf 126455112851590)) (lf 8707854107422429315212) (lf 13577312605488510992432) (lf 112160387203096))) (node (node (node (lf 10000343173) (lf 112161729380396) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 765703206855852070) (lf 130304007577765) (lf 130304007577765)) (lf 14564368537) (lf 2056435)) (node (node (lf 927828394254614662) (lf 138552290541646) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 136351858360472) (lf 127554355527716) (lf 136351858360472) (lf 136351858360472)) (lf 1990891) (lf 3211559)) (node (node (lf 7969822186296669536392) (lf 1071979318672736304) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 117111747322053) (lf 15906726059) (lf 3482023)) (node (node (lf 31338833158153) (lf 1062937482385784844) (lf 31338833158153) (lf 31338833158153)) (lf 1974479) (lf 9224480056519836713138) (lf 92369580261406))) (node (node (node (lf 13355835527) (lf 1638472) (lf 13355835527) (lf 13355835527)) (node (lf 3288653839) (lf 1044931881311469616) (lf 3288653839) (lf 3288653839)) (lf 1827037) (lf 1139548160517701820)) (node (node (lf 1319049) (lf 9371873840927309676616) (lf 1319049) (lf 1319049)) (node (lf 4362575917) (lf 134151559610406) (lf 4362575917) (lf 4362575917)) (lf 15906676933) (lf 3522881)) (node (node (lf 10551960965571011592206) (lf 76974940848136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 13490512007) (lf 139104396091597) (lf 3391869)) (node (node (lf 97318121808009) (lf 8707628891700623392780) (lf 97318121808009) (lf 97318121808009)) (lf 1744981) (lf 139104664461525) (lf 112160789856286))) (node (node (node (lf 10268778629) (lf 136352864600136) (lf 10268778629) (lf 10268778629)) (node (lf 4362477613) (lf 1062977066146562152) (lf 4362477613) (lf 4362477613)) (lf 8389369933) (lf 3162371)) (node (node (lf 117108257235077) (lf 9372081028500401651824) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200686117023) (lf 7231970450385677025328) (lf 140200686117023) (lf 140200686117023)) (lf 9076870068535266164902) (lf 3440975)) (node (node (lf 15100813465) (lf 6494001586253917896712) (lf 15100813465) (lf 15100813465)) (lf 1679437) (lf 69826438291535) (lf 8264898033328603856920)) (node (node (lf 128654404575370) (lf 747685508603494414) (lf 128654404575370) (lf 128654404575370)) (lf 778263) (lf 2039929) (lf 109962437656616)))) (node (node (node (node (lf 1204359) (lf 8855364989270316662824) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 103364025614356) (lf 59926403915789) (lf 59926403915789)) (lf 5973385289) (lf 2056315)) (node (node (lf 11610988683) (lf 139654083887216) (lf 11610988683) (lf 11610988683)) (node (lf 16241811602) (lf 6789194542823244169252) (lf 16241811602) (lf 16241811602)) (lf 1585320401457348696) (lf 3522845)) (node (node (lf 10330428896601853558792) (lf 1062972118612672548) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288670369) (lf 129755526299716) (lf 106115288670369) (lf 106115288670369)) (lf 136904835670185) (lf 3162467)) (node (node (lf 31338833174565) (lf 6051198665889813790732) (lf 31338833174565) (lf 31338833174565)) (lf 12322920488879339913230) (lf 132507192107241) (lf 138548666662936))) (node (node (node (lf 11074117765) (lf 131952938975276) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 1098969579281874982) (lf 130303739076749) (lf 130303739076749)) (lf 14564270233) (lf 68727329366077)) (node (node (lf 1171597) (lf 131956428636256) (lf 1171597) (lf 1171597)) (node (lf 12684976283) (lf 6789167522324991524902) (lf 12684976283) (lf 12684976283)) (lf 7852597349) (lf 3211569)) (node (node (lf 10671579283) (lf 14966816828) (lf 10671579283) (lf 10671579283)) (lf 117111747289221) (lf 16846250155) (lf 3228021)) (node (node (lf 57728186064937) (lf 6272631652368769122316) (lf 57728186064937) (lf 57728186064937)) (lf 1843405) (lf 68727329415253) (lf 94568603549726))) (node (node (node (lf 1122313) (lf 1835104) (lf 1122313) (lf 1122313)) (node (lf 4228210727) (lf 11812470832) (lf 4228210727) (lf 4228210727)) (lf 2056415) (lf 14093884496544902529118)) (node (node (lf 82814444134824463330082835) (lf 8855365009061525962828) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953559213) (lf 8707655929791062081578) (lf 12953559213) (lf 12953559213)) (lf 15369543845) (lf 3260741)) (node (node (lf 8191075032088930599054) (lf 765699906710355976) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 57729259986953) (lf 9298240007368016167116) (lf 3359103)) (node (node (lf 128104447385737) (lf 8560081960708442816524) (lf 128104447385737) (lf 128104447385737)) (lf 102762974726248130400632852) (lf 1135041812513980628) (lf 131951999451166))) (node (node (node (lf 13490266249) (lf 123158993305676) (lf 13490266249) (lf 13490266249)) (node (lf 7583834161) (lf 1071986464424575084) (lf 7583834161) (lf 7583834161)) (lf 15101305037) (lf 3178761)) (node (node (lf 116558232961156) (lf 1044957718224109576) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356260921) (lf 107763951239216) (lf 35738356260921) (lf 35738356260921)) (lf 66528037642281) (lf 3391829)) (node (node (lf 1351717) (lf 6494019600652427411464) (lf 1351717) (lf 1351717)) (lf 12249052438445024641036) (lf 140203907735759) (lf 7822194189957278826520)) (node (node (lf 26941055131661) (lf 6936741461720796839950) (lf 26941055131661) (lf 26941055131661)) (lf 103367511432038938879508502) (lf 13872496543863466164312) (lf 131952670539816)))) (node (node (node (node (lf 872488965) (lf 9150593959243499175976) (lf 872488965) (lf 872488965)) (node (lf 130304007577771) (lf 747687708834709540) (lf 130304007577771) (lf 130304007577771)) (lf 8120967257) (lf 8523833451)) (node (node (lf 13758734477) (lf 138551887888456) (lf 13758734477) (lf 13758734477)) (node (lf 66524816023577) (lf 96768029491236) (lf 66524816023577) (lf 66524816023577)) (lf 843877) (lf 3473695)) (node (node (lf 10330573028832560971784) (lf 1004399485067329574) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 869299194305052832) (lf 9150634525732254580904) (lf 3211625)) (node (node (lf 26940786663433) (lf 747685508469276684) (lf 26940786663433) (lf 26940786663433)) (lf 131405532717199) (lf 132507192074417) (lf 9298077831044803428376))) (node (node (node (lf 13221798021) (lf 109962706092076) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 846770199171924010) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1007709) (lf 14020088513050138345532)) (node (node (lf 1319055) (lf 136355548954736) (lf 1319055) (lf 1319055)) (node (lf 16845889707) (lf 6936768496512700645414) (lf 16845889707) (lf 16845889707)) (lf 7315693637) (lf 3244349)) (node (node (lf 1269899) (lf 15973736558) (lf 1269899) (lf 1269899)) (lf 1026932878649892996) (lf 68727060930637) (lf 3375481)) (node (node (lf 101716168335525) (lf 8707601870102859120652) (lf 101716168335525) (lf 101716168335525)) (lf 1974473) (lf 13724936103172250681444) (lf 113260301500446))) (node (node (node (lf 9740061028098481635332) (lf 2080894) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7449600043) (lf 1062952876890751036) (lf 7449600043) (lf 7449600043)) (lf 9224371956932425629850) (lf 115457101795695841518534718)) (node (node (lf 12013723795) (lf 9298276018015710412876) (lf 12013723795) (lf 12013723795)) (node (lf 138551351550124) (lf 8781496949281563050026) (lf 138551351550124) (lf 138551351550124)) (lf 16040927463) (lf 3408201)) (node (node (lf 8191210140077751713934) (lf 1071944681372106760) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12101532535098123517960) (lf 9298226494919463764140) (lf 3506559)) (node (node (lf 8560118009301034123428) (lf 8560136003903971360780) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8117540287063797563540) (lf 8523800691) (lf 9150503881753393463326))) (node (node (node (lf 9597722763) (lf 139651667968076) (lf 9597722763) (lf 9597722763)) (node (lf 11216124835161333661736) (lf 16375873652) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 16980353229) (lf 3326217)) (node (node (lf 1677910023) (lf 1004406080392364044) (lf 1677910023) (lf 1677910023)) (node (lf 1441187619047702584) (lf 130853695766576) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 108807456308923179341512744) (lf 3359063)) (node (node (lf 125355869667493) (lf 8560081958509419560968) (lf 125355869667493) (lf 125355869667493)) (lf 130305886871749) (lf 1144046262788374734) (lf 112160387203096)) (node (node (lf 59926403964965) (lf 828750302298963988) (lf 59926403964965) (lf 59926403964965)) (lf 2023641) (lf 13872496543862660726840) (lf 112161460944936)))) (node (node (node (node (lf 2483134469) (lf 9372026945722454507560) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059277) (lf 1044925284241702948) (lf 103915460059277) (lf 103915460059277)) (lf 8120901657) (lf 2072827)) (node (node (lf 5301854223) (lf 138552156323916) (lf 5301854223) (lf 5301854223)) (node (lf 136902151184537) (lf 8560136017098110894116) (lf 136902151184537) (lf 136902151184537)) (lf 1925349) (lf 3195173)) (node (node (lf 119309428007049) (lf 14966669354) (lf 119309428007049) (lf 119309428007049)) (lf 46734412161093) (lf 7315742795) (lf 3285391)) (node (node (lf 57727112241161) (lf 846764700271607820) (lf 57727112241161) (lf 57727112241161)) (lf 16174932169) (lf 8255348851) (lf 9372026936926361485336))) (node (node (node (lf 2617319431) (lf 8265096202707324796972) (lf 2617319431) (lf 2617319431)) (node (lf 4228259883) (lf 1098971778305130538) (lf 4228259883) (lf 4228259883)) (lf 1007691) (lf 139104664527037)) (node (node (lf 11879587981) (lf 8855355999663247949896) (lf 11879587981) (lf 11879587981)) (node (lf 1126004373065187482) (lf 8560118003799113007142) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 16443580645) (lf 3408193)) (node (node (lf 1279072875734843412) (lf 6124949611188743929864) (lf 1279072875734843412) (lf 1279072875734843412)) (lf 5302198343) (lf 110016824881924623630630956) (lf 3506553)) (node (node (lf 128104984289447) (lf 8560036924712169029644) (lf 128104984289447) (lf 128104984289447)) (lf 679955) (lf 139104664576213) (lf 136350046027806))) (node (node (node (lf 9740205152083657170948) (lf 139650862661696) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7449600015) (lf 12751994942) (lf 7449600015) (lf 7449600015)) (lf 794717) (lf 1148555360443547838)) (node (node (lf 1677893651) (lf 9372026966613175435342) (lf 1677893651) (lf 1677893651)) (node (lf 69823350956063) (lf 129753781469226) (lf 69823350956063) (lf 69823350956063)) (lf 16040911047) (lf 3391821)) (node (node (lf 12953329823) (lf 6493992579054663139336) (lf 12953329823) (lf 12953329823)) (lf 8560262138234951729288) (lf 8523751535) (lf 8855148807692109463576)) (node (node (lf 1400875) (lf 127552744914956) (lf 1400875) (lf 1400875)) (lf 729159) (lf 17114800375) (lf 9150666011339979096094))) (node (node (node (lf 11476787339) (lf 131955623329876) (lf 11476787339) (lf 11476787339)) (node (lf 132504104607917) (lf 8560036937906308562980) (lf 132504104607917) (lf 132504104607917)) (lf 1040479) (lf 3375385)) (node (node (lf 10671562903) (lf 1004399483456716814) (lf 10671562903) (lf 10671562903)) (node (lf 106115691421881) (lf 129754720993336) (lf 106115691421881) (lf 106115691421881)) (lf 136905372803303) (lf 3318163)) (node (node (lf 1324114368224616454) (lf 8560136001704948105224) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 130306960629957) (lf 62129856946281) (lf 136349643374616)) (node (node (lf 33538393350181) (lf 6493992585651732906004) (lf 33538393350181) (lf 33538393350181)) (lf 1827015) (lf 136905641238713) (lf 136350717116456))))) (node (node (node (node (node (lf 1138821) (lf 8855355982071061905448) (lf 1138821) (lf 1138821)) (node (lf 59926672416781) (lf 8560081965106489327636) (lf 59926672416781) (lf 59926672416781)) (lf 2023575) (lf 9187586568371679461560)) (node (node (lf 5167489035) (lf 139653010145376) (lf 5167489035) (lf 5167489035)) (node (lf 16174817457) (lf 8560054952304818077732) (lf 16174817457) (lf 16174817457)) (lf 1826975) (lf 3440925)) (node (node (lf 1253401) (lf 1004399484933111844) (lf 1253401) (lf 1253401)) (node (lf 106115557171377) (lf 129754989428796) (lf 106115557171377) (lf 106115557171377)) (lf 136904835899561) (lf 3490145)) (node (node (lf 15436406918) (lf 134149546344456) (lf 15436406918) (lf 15436406918)) (lf 12322920488879339946054) (lf 1657386792662171696) (lf 113259898847256))) (node (node (node (lf 11074084997) (lf 113261241024556) (lf 11074084997) (lf 11074084997)) (node (lf 130304812916909) (lf 792724804620124198) (lf 130304812916909) (lf 130304812916909)) (lf 16711950553) (lf 2056427)) (node (node (lf 9597722761) (lf 139651802185806) (lf 9597722761) (lf 9597722761)) (node (lf 12819341491) (lf 129753378816036) (lf 12819341491) (lf 12819341491)) (lf 133056612319460) (lf 3326247)) (node (node (lf 7969822190145161576584) (lf 14966718512) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 125908377215173) (lf 16846282987) (lf 3506545)) (node (node (lf 57728185999397) (lf 1071944681640542220) (lf 57728185999397) (lf 57728185999397)) (lf 15101173961) (lf 2007157) (lf 8264898036627138740254))) (node (node (node (lf 11208417415) (lf 1671244) (lf 11208417415) (lf 11208417415)) (node (lf 7449485351) (lf 1062946279820984368) (lf 7449485351) (lf 7449485351)) (lf 1810643) (lf 9335178535360133824700)) (node (node (lf 1450121) (lf 9298239987019668127816) (lf 1450121) (lf 1450121)) (node (lf 8389140541) (lf 6936768498711723900970) (lf 8389140541) (lf 8389140541)) (lf 15906676901) (lf 3547567)) (node (node (lf 10551960982613777399830) (lf 720654014831771656) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1035941177416278150) (lf 139104396091565) (lf 3416479)) (node (node (lf 128104984289445) (lf 93467883945996) (lf 128104984289445) (lf 128104984289445)) (lf 64327135043605) (lf 1135043461982863588) (lf 113260301500446))) (node (node (node (lf 11342520453) (lf 138551887888456) (lf 11342520453) (lf 11342520453)) (node (lf 7583703085) (lf 1071984265401319528) (lf 7583703085) (lf 7583703085)) (lf 761933) (lf 3195139)) (node (node (lf 83572884127876) (lf 1004392885984198664) (lf 83572884127876) (lf 83572884127876)) (node (lf 17114325151) (lf 8560136023695180660784) (lf 17114325151) (lf 17114325151)) (lf 1908841) (lf 3457359)) (node (node (lf 123708011454617) (lf 6789149491433807593480) (lf 123708011454617) (lf 123708011454617)) (lf 42336231399437) (lf 8523735119) (lf 9297915701458217795608)) (node (node (lf 1417261) (lf 765699907113009166) (lf 1417261) (lf 1417261)) (lf 974919) (lf 66528440393785) (lf 112161460944936)))) (node (node (node (node (lf 1204363) (lf 9150512894450206359592) (lf 1204363) (lf 1204363)) (node (lf 59927477723149) (lf 127553281785876) (lf 59927477723149) (lf 59927477723149)) (lf 8120901717) (lf 8523849851)) (node (node (lf 13758472331) (lf 138555109113976) (lf 13758472331) (lf 13758472331)) (node (lf 1515577) (lf 6936768495413189017636) (lf 1515577) (lf 1515577)) (lf 193520556818524) (lf 3359007)) (node (node (lf 10330573011789929414664) (lf 14161313828) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7121298999747529801888) (lf 129757942218856) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9150666052579048063176) (lf 3260771)) (node (node (lf 22542605918217) (lf 6493920523659648335884) (lf 22542605918217) (lf 22542605918217)) (lf 100949364644899552838074382) (lf 16175194349) (lf 139648178307096))) (node (node (node (lf 13221601413) (lf 136350985551916) (lf 13221601413) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 11141382182) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16711884953) (lf 14020088513050675347548)) (node (node (lf 10805698697) (lf 136354475212896) (lf 10805698697) (lf 10805698697)) (node (lf 16845873323) (lf 6936741474914936373286) (lf 16845873323) (lf 16845873323)) (lf 7047258181) (lf 3244337)) (node (node (lf 10671579275) (lf 14161576004) (lf 10671579275) (lf 10671579275)) (lf 125908377182341) (lf 15772246187) (lf 3277173)) (node (node (lf 57727649128457) (lf 6493992581253686394892) (lf 57727649128457) (lf 57727649128457)) (lf 1974477) (lf 68727597867109) (lf 1294366))) (node (node (node (lf 40133852209159) (lf 1966192) (lf 40133852209159) (lf 40133852209159)) (node (lf 2886000655) (lf 1062950677867495480) (lf 2886000655) (lf 2886000655)) (lf 2056403) (lf 14093884496544902398014)) (node (node (lf 10134659219) (lf 9298086866831360507980) (lf 10134659219) (lf 10134659219)) (node (lf 16980123837) (lf 96768432144426) (lf 16980123837) (lf 16980123837)) (lf 7449944167) (lf 3293509)) (node (node (lf 8191210140627843104918) (lf 792721504474628104) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 57729259970569) (lf 9298240007368016167084) (lf 3383707)) (node (node (lf 128105521225897) (lf 8707655913298387664908) (lf 128105521225897) (lf 128105521225897)) (lf 119311307415701) (lf 1135043461982748884) (lf 136350046027806))) (node (node (node (lf 7379454317793297612932) (lf 131955086458956) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62125695672361) (lf 1099008062188847212) (lf 62125695672361) (lf 62125695672361)) (lf 16980386013) (lf 3211529)) (node (node (lf 116558434312324) (lf 14966390792) (lf 116558434312324) (lf 116558434312324)) (node (lf 35738356260913) (lf 8707908134668730171440) (lf 35738356260913) (lf 35738356260913)) (lf 62129453998121) (lf 3424597)) (node (node (lf 1315075283132653572) (lf 93467615510536) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 12249124504285601153036) (lf 9372026984762366017742) (lf 8264916047727113371672)) (node (node (lf 59926672416811) (lf 103363622961166) (lf 59926672416811) (lf 59926672416811)) (lf 1777875) (lf 13872496543863466164280) (lf 136350717116456)))) (node (node (node (node (lf 1409359877) (lf 9371954888128416448552) (lf 1409359877) (lf 1409359877)) (node (lf 103915460059301) (lf 765702107344224292) (lf 103915460059301) (lf 103915460059301)) (lf 6510288921) (lf 17114833147)) (node (node (lf 918828891447050372) (lf 139651399532616) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 66524279021593) (lf 8560118002699601379364) (lf 66524279021593) (lf 66524279021593)) (lf 942183) (lf 3490079)) (node (node (lf 88520954912905) (lf 1044957720237375526) (lf 88520954912905) (lf 88520954912905)) (lf 869299194036617376) (lf 9150666052579047833768) (lf 3309929)) (node (node (lf 57727649128487) (lf 765699906978791436) (lf 57727649128487) (lf 57727649128487)) (lf 131405532684431) (lf 16175194289) (lf 8855364980474223640600))) (node (node (node (lf 7231862348606289805445) (lf 123156845821996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 882798996190953514) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 761883) (lf 14020088509751603462204)) (node (node (lf 1450127) (lf 138555109113976) (lf 1450127) (lf 1450127)) (node (lf 16845791403) (lf 8560081975002093977638) (lf 16845791403) (lf 16845791403)) (lf 7315693605) (lf 3309885)) (node (node (lf 4093812749) (lf 16376291444) (lf 4093812749) (lf 4093812749)) (lf 1026937276696404100) (lf 68727060930605) (lf 3408249)) (node (node (lf 92919941079177) (lf 90169349013516) (lf 92919941079177) (lf 92919941079177)) (lf 1974497) (lf 13724918087124272316500) (lf 116558836432926))) (node (node (node (lf 9740205152082650513412) (lf 116561118134336) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449436175) (lf 1071960076145508412) (lf 7449436175) (lf 7449436175)) (lf 6510321749) (lf 140204578824383)) (node (node (lf 12013756563) (lf 9372081008709192351820) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 103365502009386) (lf 1564735) (lf 1564735)) (lf 16577798375) (lf 3424585)) (node (node (lf 10805829785) (lf 10738532360) (lf 10805829785) (lf 10805829785)) (lf 15638012103) (lf 9298240007367613317292) (lf 86871619387416)) (node (node (lf 8560081976655523119240) (lf 8707709956493916209164) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9003002018649834406036) (lf 8523800679) (lf 9298077834343338311710))) (node (node (node (lf 10403029131) (lf 136353267253326) (lf 10403029131) (lf 10403029131)) (node (lf 106114751766697) (lf 6494001601647080685604) (lf 106114751766697) (lf 106114751766697)) (lf 1135030266232471756) (lf 3195149)) (node (node (lf 2080563219) (lf 14161117196) (lf 2080563219) (lf 2080563219)) (node (lf 1441187619047702576) (lf 134152230699056) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 108807751456828358694338600) (lf 3424599)) (node (node (lf 1026915284316102788) (lf 96766150443016) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 130305886871693) (lf 1144046262788341966) (lf 113259898847256)) (node (node (lf 33538124898317) (lf 846764700808478740) (lf 33538124898317) (lf 33538124898317)) (lf 1777815) (lf 13872496542763149099064) (lf 113260972589096)))) (node (node (node (node (lf 4630618117) (lf 9298275998224501112872) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884139) (lf 1062939682751217700) (lf 130304812884139) (lf 130304812884139)) (lf 15101272277) (lf 17114816755)) (node (node (lf 10671480971) (lf 139651667968076) (lf 10671480971) (lf 10671480971)) (node (lf 136901614182553) (lf 8707709969688055742500) (lf 136901614182553) (lf 136901614182553)) (lf 1990885) (lf 3227941)) (node (node (lf 6789122479188201341064) (lf 1004406082808283184) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 55531042086981) (lf 16040960235) (lf 3375473)) (node (node (lf 31339370061861) (lf 855771899526365196) (lf 31339370061861) (lf 31339370061861)) (lf 1695945) (lf 16577896691) (lf 9298275989428408090648))) (node (node (node (lf 4764803079) (lf 9150666019036560490540) (lf 4764803079) (lf 4764803079)) (node (lf 3288686607) (lf 11409817642) (lf 3288686607) (lf 3288686607)) (lf 614427) (lf 1139548161054703836)) (node (node (lf 1319053) (lf 9150503904843137646664) (lf 1319053) (lf 1319053)) (node (lf 1126004373065121946) (lf 101166210285606) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 15638241477) (lf 3440961)) (node (node (lf 1279072875734843404) (lf 6493884492663606050824) (lf 1279072875734843404) (lf 1279072875734843404)) (lf 12027736546106405347334) (lf 139104396091627) (lf 3187075)) (node (node (lf 128105521160359) (lf 91268860657676) (lf 128105521160359) (lf 128105521160359)) (lf 1745107) (lf 139104933028069) (lf 138549069316126))) (node (node (node (lf 10268778631) (lf 112163608428616) (lf 10268778631) (lf 10268778631)) (node (lf 11142328850567661961230) (lf 1062957274937262148) (lf 11142328850567661961230) (lf 11142328850567661961230)) (lf 6241820749) (lf 1148555359906676926)) (node (node (lf 5704458261) (lf 9372081009808703979598) (lf 5704458261) (lf 5704458261)) (node (lf 8523341855) (lf 6936804530807277813808) (lf 8523341855) (lf 8523341855)) (lf 16040911015) (lf 3457357)) (node (node (lf 15100813471) (lf 6936714436824497684488) (lf 15100813471) (lf 15100813471)) (lf 5302231115) (lf 7584211023) (lf 9297870665461944008728)) (node (node (lf 1342130966025822218) (lf 8781713105571002810380) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 974937) (lf 16712130791) (lf 9372062969021915398174))) (node (node (node (lf 13624270987) (lf 136353669906516) (lf 13624270987) (lf 13624270987)) (node (lf 16174686381) (lf 91270471270436) (lf 16174686381) (lf 16174686381)) (lf 778271) (lf 3408153)) (node (node (lf 10268893319) (lf 1071979316391034894) (lf 10268893319) (lf 10268893319)) (node (lf 106115691421873) (lf 104466221613116) (lf 106115691421873) (lf 106115691421873)) (lf 132506789404841) (lf 3375457)) (node (node (lf 11275657350) (lf 8707709954294892953608) (lf 11275657350) (lf 11275657350)) (lf 121509793800333) (lf 62129856946225) (lf 138548666662936)) (node (node (lf 26941055082509) (lf 90169885884436) (lf 26941055082509) (lf 26941055082509)) (lf 2023647) (lf 136905641107641) (lf 139649252048936))))))
set_option maxRecDepth 524288 in
private def p18697 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x442617c1b112c530b620281208de71c243794c2b8a2e29aa5c6c48102be2e32371c74f0dc5045623e85d31855043608a83e10219301e237848102b6301a615c55d0b12194c5d5871e975f18045d78b869853110421a813c87af0efc1eb4325877e0c925b6c3bf16d9309e38586c505f51c8e3928722984b11d42a2863e9847177c27e8600976311e45d84c21864e0f4a1ebc5c107ad2fc62088bf08aef2adc0d88576983f11d43224c1d890e055c5b84bb197622fb2355c7250d55306e06f813c96fb11fc5be4c198ba6183c16d8ba0982f1bb435e412988fa04a260acc010be12e8623e8ba0981b0eec06f8c0c982716f42534beb88f2116c3078bea8d171a2c38487489823118c06f80f3173104a6094814697e712145f94c0f8892112c15e4c0d8b620f32605c469083a16c45c54b7b828e2dec17c4c098902301e2148492980b2de417b4bc381322f0a601c06b1649300627d873697ff019402f801097fb0a1c18c47518ba61d425fdc7370be11bd63a786f507d92fe62f085e3094d2ec65d882f897ef169c2f846c58d8e1b125fac7530dcf1c943734bf38c2e19725f8c0df02212fbe17182cf06292fb620a845d09192fae3278bad09192c6e24382e716352fa620c8be789d617d2245c41309152f961e0845480ef01dc0084bd5859e2f525f1c53f0c3618fa5f0c4c102e92f7e24382e116350f5e23983d6977b117403d47078d761b0c3a787090d1e1c1c5de814696b70efc5ad469980f603cc38581470d8e1a625eec4530c852f6e22e841700f604445ecc7030d031cec3404bd78bbe176c2534b7d96fa051a5eac61d0c852f4e35d86c30e9e1c243478707028e10dc2464b7996f21d32396c7310e592f4624282e5029e114c32e4bb7976e1a3a310c6210c3e129a5e7c00f012d2ebe1e0861f0b491a5e34b8baf05ed2f36242862305ce198a5e5c3bf08e20f5a5e4c3bf07ad0c9619283d2978f12ec2a74bc5827e2f0e04280ca97830efc1e94bbf8e121c1a33fc6850cfd2dce09580f316e6051a15dc2bb02212e1e2818b86977b0f842464bbb84da0be22dfc5dd090a16e42df861717752e2e06f83bb17152eee32d8bb98ad215ac2534b9388fa2e4a5dbc74f0dfd2e4e24686ff0e9e1a3c3a68b928e8b11f43a24b9588d22e525d1c481174504be097809f02992e6620883bb17312ed658c8bb385ea2ec63838baf8e121b0a5d6c6ff17571d3c3a64ba98c3a2e9e23a85450c892e9637f8b18972b0b745ca4ba3884611ac2494ba18c9e1d343a786bb05e91d1622d8b750ea21d141ef87470e0212325cfc48117192e7613682f68ddb1d1c3a246d58dda1d1c36a46ef8e761bba5cdc4630776102c1e68b2316311d4623e860f16ea193c3a287470ea12e661e68111172f1bb43a3867e972b11f43078b750e8a1d1c34887511727051c1f5864e9723188c2ee8b8f890a0b8c32e4b8d884e2e025c5c3cd0dde1cec343813c9713135432d4b1f963e1d125c3c5dd090a13f425386210ad2196a5c2c5b90b7e129a5c1c7090d2d1a163a38684970311bc2494b7f8e0e1c2439e4b7d85ea2dee3478b798e9e1aea5bbc4850bba19725bac60f0c652dce09e868f0e9e1a0a5b8c0fd16352dbe211860496db11c419283d496d701e42ab46a380ae1a8c39f866c89c7138c270840896d314ac2b8404989c601225b3c02b012d2d9625d851096c712f42884b4996921a725b0c4db0e3518f631e84c30aa92cde26f852b166e061a5afc4c90b8d06f626d81bd16952d7626a857096b711ac1eb46a980fa079234dc6a90d352d662d0828c8d9f1bf43674383812e0dde1bb838308a9146e2be851a96af0d140084b55878e0c8a305c42108110126024818487a300cc1e846038c060fd4305472b826a04cc008471b8086061a33bc7410ced1ac623a86428ccb199400146678086079425081868c93199c001437d8e561d0438a437586fa0dd422a453d8e7e1ac228dc51b099e14f424c871b0e7e1c32320c641089219225a9c04908112d4626a8512969f1354288472f8e3a1cba5a6c02d045205ca5a5c04303052d263a086ac89bb1cfc3514397806a13340bc4045808a0e5c26e83468a4714842918454968f132c2d0817b00120a325a2c1b3168a05dc59cc49b093a2ce25a2c005000e060c5a1c4a103c92d0629281e4967f00d42668334967b00d419bc4cd066d1aa639f86a8967714942a84b3983062cde00581e48cf31bf433c4b35806a13340bb469f8e621a7a2abc52b03c9154e2a9849d0aad2cce3a7868e9663131431f4b2f8b42172a408c81b103216c44084b2d83b2074c260850e9657020c22a46d98e4a1b6228cc7b10f7a13ac3dd45178a32126c28b4961832e062c4b04b298902109c2494b278a5615ca296c52d03c9189e16086258c4e18942534529825e00421e8c3d109920ce2293c5290a4e1152592c42d024d2c8e38084fb8e8e1bb227cc4fb092a13e2590c685163f1d1c38048ad915a14d445846e986be0db2335c66b0dd10f961f583e50c9d2c76311865e8f531874323467d853a0a643d4457792ca25c40cd89748aeb15dc250857485771a3c3a7867c8253193c34b87090ea9047e09483f7023d0ae615d84530571152625e850e8a8315042a484a6963704c40a74b1988f2102c22b848c80f7105c245407780ee01ec22a4b17806205ea58ac0d30519) (ReplayFast.packedGroup 6 0x61a3d6c28701e6037c2318b1918661c7438082d7051e1a1465d476f85be2e52372c617059e0b8c6568bd48bcf208c0b48829108220bc37285e702ba208a333c07d0ccd179e41b846316321c0427d85e7079a037c3b545e78ed618a4411876f16321c0c34080df021e1c0427d84630796006c38e86850dfe2ccc23c83bb10721eb414b85e70256051464b86f50076303265dccbb192d31d625d8640908320bc372882302ba20dc3d68b190e0213ec231876b01be31d40958b190e0a1c8c38086850dfe2ccc23180df01e630cc38e8c97028a0b5c14782c30c060c4432084e704c214c412e8584905f20bc3b6882290771bdc364482f8dca20ec4148769105603cc06f8463077604ac23f8bbd0e3a1bfc380870316661a1427d8681028a04f41e683cb021e006c01d882f10820a5c2f386f5181b0d2c02b866f0d660b2a417cc0d105d20ee41d876a99770b0c188483b90462e4441d8c57106d32e603c81e4996f101c0aa4cb589aa12f42534cb38a5e020c0f24cb1805a05ea657c49d03c932b632284c317e630d432f4cab8986172a654c51f094d2bb60bb8005030520f60d08ae28edf03cc3b6c15d0f591b96372876d082e20f2372c41108161dba23ecaed078e282a21dc4c506690fb627584190ba611f41af833d0ab60e1c37286e707da1d4c21d864c994f1b8c1c44ca58aa62952651c12b028d0d1e1a3840899370c7458646e18dc21d521f6c6f90d8e0fb42fa835301e20a3c64d4c7b98f60512650c4a30b8d327e590848c8e7b1cf464ecbbf0919326e0268126993310f41b74c97825604f2221c35f088532561fa84070241324e19e873e992310bc285829f0c111c9e22b840b063a1c9a647c5e9149d147628e8442991b17743044c8b976e1232644c069023d321e30b8c858bba196a641c069024d3206203812698ff1b9c3824c7d81fa049a63dc3e907111cc620f873098f31a1409d446d88da2ca263bc50b0c05305660a83cc98eb169c1e64c73805e0cd2286c407029d114622883848a0f1434283833498e30b9c637c6230cb931b63738694972f0fac2f8410d972e0432635c43d0c99193e220864e98d3183c633c5d30c99319600780e698c7188c22a4c6180fa155a62fc5d30c9d0e56293839506c531762e98bea98b70cf41c44c5980520cca62bc2df18653156079812b0289314e09881548c5f183c3174b2396322c8c1e44c5188ba12340958c4f8dfe2ccc0a24c4d863a0f2c1b586df0de11c9e1e584fb0e02123236ac45f063a1b541e5466b8cd61c9a625c60f0c9d2fee098814c8e7710ac286873b06b9173e26483348b93173c24f85c8973310442d88461079a2e6427d83eb17f52d260b88b4904e931261af838897db123459183cc97b7137c0c345d988ce037c5f8831d0bb12f4e00186d2972b30fc5c1875517171574329474f8afa0e1a3a3c74f0bd91d0637c87410e8e0c6c2d383da96e700d4266817a92c32dfc248474f87ce0d423a3c4eb0bed1d0636386f909d60d441f385f48e7f0d7c1c3473b8806181a39cc43d0c691cce01983348bb32e5c1e544998bb21262398c46b09251c96012802907a91b6e1b583870dc61b6a384c4250e110f4e1df83d28e3b11e45ed471988f22f4a388c47f16e51c3e2318b8a8e0f11e4383470d858e2e5237ec47917d91bee0ca8960829311fc0a4449188f212421c4c47b07110f361dd83cc87930eec1e4448f88f2123a327c47d0c9d051623f8144829711fc0a5465188fa1942326c47d0c99195623e8654871f11ec1c7438d88f60e321c3c47b070d0e2e23d838a8ce31cc433846498e821922365c7410d951ace3a086b28d3b1d0434e46df8e4a1b7a1f6c73b07d91be639d87388cf71d1c33d40cd8e8e033236ec7470db9110e3a784428d731ae438c46d18d721b4219fc6fd067d19ce37e86728bb31c742ec46f78e7e1bda332c73f0cc9176639985d889331c3c24c46f78e1a1262369c7110931110e37c84428cf71bec22143ed8dee0fb219fc6d3067d033633d80cc988f13440be448b88f2122a0a3c47f028d30862d080d505190c9621084710649194e23e8652971311cc5c44749890a1d225b8c48716e12e062428b80965f132c5974b7789be2c9a58ec485163916961e085a481b30f0c06c44938902124a1edc3bf07b50f561df83d487b30efc1ec4663890a198a32dc4850cb5197e242865e82a7121c0a9414d890e05320a7c487029d054624381508cbb121432e4661890a19825a2c61716ed08461088b44980303ec0904155890e055203dc41708f2044c5ec807a8a1310ac284860097130efc2e28c208e93178c5c447098246049c0718bfe825f121c09746e18e121b82379c6f30e911b5636a8350977b11e45de45f3980217ca622c09f01420042606c41d08d23032621c0fd1635123623c848c98831cdc2f64c3f88fe03cc0a34c3d81b6048a36bc61b0c32129a363c73b0dad1a36363868c8e6b17d439a874d8e9e11f43a6864e987712045c04b9396fe17d2094cb9307c20f7c09443cb87760f2a1e9c3d3064a0c9c2a84c3988c6037c5cc4b7b88fe2dea347c47f05f21aec35f874f0e761a3c39c814707d617d261bc42908de12040b28492986b147c5fc4a07940e273409b8ae687af108c1eb4125818a0492334c5dd0c09000e00186fd0cd130ce22e812b0d3311fc34c4c3181e6)) (q (ReplayFast.packedGroup 6 0x2e4c30b8bf3059e1274370471b8e362a2c4e3820915ad1c6e38d81f703e226da38dc71b15411b862f08ce50dc12e4e1678bf30c2e197c5c98bf88b8b2f142e289c303ea26c22e2c1fb0b892f164eb8a9f03e62b4a5cacb9503ee08245444b95938a07c44da4b938a3e14ac1b8864496db2b6c0f88aa4966306440cb8a8e92c316345b24841981e191213bc27706211d0642887e309da213a38dc9d903e62b5a372c16718751b4e26581748c93265c0f889928b8b083454145af805a05ca2d4c3150622058c274c78b0549133e1678bf307ea185c32f8b45108219141b08c348867000c15243b9991605121b0c4730b8a2cc45e0434d952a26dc1038aa6867f067453b432f882a13b4196cb9309190c260e28172829f003c0764141898e05d209cc4df0e35044e09c84370281000e14c80030ee1014623985430b8a18fa027c38b0866123201fc4590919000e01f800302ba1eba001c0030c960a04369884d082e1e2c14d828f009e03c41f5887f172a053c0a988510896114c05180a106c22ef403d80670e061be42f885f50b4e139c0eb8051022300c41ed404f809e1744001829b007e1ebc17286d3109a1e2c14783610e3a036c5e8832e81bb00c401a83d480f7061c2f184df0cc50146140878b00ce00d4196832903ae061c1dc856b0cbd013e00182810da6213420b803f0f160a6c14788510f5e0b945de871d06c21c0c06d800500ce1be42f885f50b4e139c028814f0896114c5e483db07ea00d40274051800a0fdc20383d9179200d4224804f83ae2f6c33140038da6213420b803f0f160a6c14788510f5e21540ae8bbd0ba61bfc380870317561b7437c86810be217d42d384ad009e0fdc078871d01b62f2c1ec8bc9108e11cc429860f17d616a432682d7099e0d8400183291089013e0ae8bde807f0cfc0a186d3109a1e2c14c828f03121dc443f804f108a00fc5b68846807f21140a1887f082a0f14147845900a2214c24686ff0e021c0c5d586f90d0204440898be700f621542e9860f0be217d432685af0b52133c01f884f09ea0e74389834d109101ee06d8459082a123438186f90e021bfc4228421078a188c58e865d0ba217842f885f50b4e16bc2d483d9064e2ee442784e9007d014622c828f08e60144372885480a310542e9848d0e062f5437c8bf6809f1e2c02788470da6213414c8771028621fc19f828f0e3a2ef406d870308e210541d78741109d013e369884d05321dc40a1887f067e10543c5828f05d6062422c848d00f61bfc3808703009a01440278b330d0a1a04088828112c22f9c09580dd1866051404c8309062a192409b8249017e2742324c13f15d6021c044864919b10c261618309178925860a1887f082a116424687030d02044406d89610e8217442e9844910aa19745f3c2d718652db62108b6d01b61c724b0c41512c22f9a412cc450a6e14d44124c4590e614e4418483b98ea1c02370c2b9057a04d40f246d382d21b4a20ecc790d21044620e81108da71cc43c5461f887a0e1a2b0c35f0ab60dbc370864c8a67130c2e34439978210e45e4452997922f0406984398066039a1b8c44908960afa017c02b005e0f521b0c101188a0d82197c50d19b62fcc1ea8bc90c3e0cbc2e343618202054c0a881030a5101860338061002108b6016822c867f0a6c428403f802e1bb436e845b08f214d41b8803f06d60c8c36486f70c2204dc31a403f88720d7c1b086f50da600fc19f437186de0dc41b0883b06450db620b848c869b158437b400388b6105c23c807b0222005c1a6804f069e1bd421c83bd06da0dac29980030da52e3e3118b8e8f170a643c5877099db061c0eb4ccb82ba2fb23c5c78b19962132675c13102a110161fb840506b9332e4258ccb051e037c67587af02ba27ea675c0f30ed12fb61708314825b12942e54101825a04040a7445788ae2fb2674c2e102a1339e0808bde99cb0a3400781e499c713d4670c0570ce61c5a66fc35f071532ae14682bc989b04cc146487f81e61eba3c5c1690f1521065f986170bc2190c65586448b47168c146474f86be1d3c626478b8536210443f82990536332c4208cd50f15124e286849319bb0fd45e8c3f717a11436225844905ca143466dc2e50cb9336635682749083212c665829b053221042e48cd50efe335e2d88a74908311bc4258299051e21022f9c40f0be60f3266ac0df13f52106231840f17aa169c372877110aa037c4204cd3825630fa668c6f90be9333e2a38640999b12942a84ccb853203aa664c53b0c69331e2e988ba998b16c443d4cc38a8e08e265eccbd198a330c5638209138133160f481ff03fa270a661c1f103e6272a65eccbd151e26bc0fb8a80997b32f44d68203150533060f4820103fa2b4a65fc1f103ea2ba265ec1ed03d626c265dc031195f132c0bd411589d6045215dc0f3057630fa656c0330671136621a848c86b70d6c1ab840889af136426b840898eb1b741b74c15897a31d2606c1f103fa2b3a116c4c7045a05ea5cac0f310aa0b943d74b75863a0f2a590c6f316e921062e98c149073174c459452d857a14b415c482d800e0792415c221168120a603c8cae8f5b09dc11c476d90a216c44294003810e000a2f3c45d0dfa2c8464b40ef9052208c0b485e681d703bc00480ea8ed3037c38e45e78bce208c3b4882d10561eb43b6482f89b6) (ReplayFast.packedGroup 6 0xa544268771082a30f622d8cd1084a1bfc3808b330d0a04ac1638147027a03c461e43e1909a105416383e0803b0eb400e88469a9b1cac22a43e185ea1afc1f0871899a3116c2464c5b85b209b45bd4b5f852a30c2113c3eb19a1021e1ea8b5f1791007642984651a9a04ac1638731109a105424686ff0e021b8c34286ed027e0224043801d076a21141138273874a2122113c09d18b5077e16c8148803b119452c884f104214d431a8a710c22087c113822b147e293451181df04e600726a9c4650c6a10f41b54b97949a255c0d08a2287c30f845cb4d518256353e16c81469a9b212c662c5e50b921db453a4747852a1dc21e4c31d07911b6622f831d09d61b621e4c40f08be0f2239bccc511090cc626283308db3106436c46f1813235321a8c41908be0c741e485e906a11b661e486f109f61b6439b87468a5f14bc1b14b978df22e5a6a6c26101952d6e20f8b5a90fb21f44454d4b83d22a826a4c4bb0a1d198e2f186629a8f13ac2c44d45805a3462650c49b1941349624d8d249a87074c5b081da9a8304b43234d3f84de2bc269ec58f0cb534ee26483309a73127425085109a6f00c40bc4d3580623472699c4d716c934c60bf8181008e138a67ec2df19f9333624f8ccc9a5f07f45534d2d8af613b42d44d2b81a60af2694c4c702f1349e25e8ca10a213496250854c9a4709f418c4a4f893a12942e349f993f2293a683c5d30ffd27e64fc810b12a507560ea8d0703b50fc61f884548b4316846854d21898613141ed4d1f922a0cfa68ec4c702f5346e14383169a33132c0bc4d17851e0c42241cad7159e07f454543958c2e19121a0c48306820e5268ac2e31639344e13e83108c5f16c429d862e9a2307ac51f4d0f8936061a686c2e306212c8e18e8b229a17132c2e34d0987ea1982595c4850c462cac15f47ed852e1fb243ec5b110f9341e0208186825b127409643d388420f4a5eccc3117b20db2682c55f18da19ac2c3491d84da174c2ae82db123931b62af8cde982f305c17b438998da0e2264cc435193118c629a863098bf2ccc5d581490882317a681ca93192e2b32600c08d01220042071c42501c63002680cb65097623b267fc3ef07f60482616c49d0942145206cc0fb01b1012e07f804a8bef05040ba84cb0c7d0d161f98c2c80bb0d14025405b8776117c33d400180b6000402e45ef8bde0f7c2fb4cfd8ba6156c3298bf519bd018e07f8063024133be2f0828c96eb117c5ba46d5881a1b5265fc29b19dd244e2928912992f07a465f43bd88ba325a066c3bd01991c36095870c92c313544b04bb7808e2eda3f2c0790fc90c26013830899f7109c334462181fa1882387c41f0e1d1b9621486e4892705842494b8988422e2267cc60f05ba04a25dcc1670e6118860ac8bde8c17178c2f086211772197a1cac3bf0c1501fe22a807f07291b6e1af86da98b70d7c62d4cf7883e11ac5e044018802049a491c1c502ed1bee2298644867f0cfc49186fb14fa06844b44cf5885a0d72679c405164933c61f5814699df0a0c28581d899cb0b4c13d831896f305b42e2820b17292bb615984549253187432249258dbe1c12491c33f12ea2a440c78ab6923f108c1ea49198112044a489c2150aa11486565854d0a42196a3a7c33d08ce106c18e80df07961b5437586e30e9d1c3e23583d48c6f104438746318c6210d431b490d88522e02484c12b122523f621a84410d3101d603a8919124a095c47e49079212241c0fe820b1245241e4838205121923ae26d81b309822bb2415c0791055239e47388ea923b0be45bc8652921324a448f8201121123d626088f3805a05da34dc91d03e623e200ec69b003923c667288f311ea07f44784ce599ca241c101890899cb07fc104891e99b3136c0c049218982073401381768383070463a490b8d4219cc02a48ed89421542473c8e711da068448548e78346239a475c90711d606a449048e7835e239a645c8e50ace236a48ac4df03012416021817e91d323a448a88eb031e241a474c8e90316065447348e991d206844824c798082060a47dc04102fd01d603a88fa98eb010426d8182922f31d463c89050346245a63cc1970316242a63ac9071242064448a491b8ffe0b7c3d249138c1e04a247fc03d02f923ee48d823f11fd01d624184870482091c125891311f6010c03a80a4988b120c242858d0ae930ee095845d027505be26f8b4a803b00740b74c35885e18225fbc01902e12f9e29282150d512f4600e817097972cfc19a802903b52f163688674976f101c5ed865a9597147c2a64a87884611cc2e08bc08827104c248451b8956146a3a9c04300f519361ee83e9091a2edc0a343878ab61d4c32683df07ce123463f83868ea71d4c3aa86e7177e0e1c1ee848c92cb109403280e5024125664e58a8f041a2ba23f2c219005a025a370c7230e09132626284c90c8116a63f684eb0fc90cfe19f81a3032e06bc4ac433f867e06a40c88964899f1b8426785a892bb2a1c5658aea867f0cfc4ae4ad1841206444dc4acb952a08244e84a87950e2a840ff89d8950f07f410189b68b530b3c5a285a893ab27545688a9d03d22b9a4eac9d503d607f454349d5952207c456549b393662a744ea81ff15cd26ce5e289cd03fa26ca5e2c20904062a42267c473099d1b8613d86e09727009403746e18dc20b3c1b884ce8dc3))) (q (q (ReplayFast.packedGroup 6 0x20244078819102a119441d40a182c603fc6018299077e01ac216805d1a62060426d88e70fdd017607f806b015a0172025c487014234c4025425f82c601ac071827b075210b41da80cb04be1f3c14c8329059a26c403e8b57080a08e4292854d064e34945b2835c880b0e5c0bc84c106b90ca6035842d0652259407283d91a4e10121dcc12b082a11741dc47cf82c609ec3e74285850a31b23e7c2cd0631097e035816304f60e7c06583b5075210b41698b8908e6357418c82d30132038c1df829902f208e411781dd00fa18845f7801101fe010c3e7825f0ff61fd43fb87a519fa1ffa3e7c8e91a660cfa12fc8b511461ff43e788b90ab609ac09582df04bd304e035842d06ba0ed4056851109b6012a41dc35f0a6a20ec2474b7f8ba621522f6c41509d6122c5bf85ec921b009c2d4c4c102f111ee1e183bf01d9106e69685a909e2218a028c47300a2304c31f43538076055600a80568207243423d407f80fe32da03dc07b0ea6040c0aa410988360fa40848352805f1084017474d8c1e0b7409582c70d2e0bdc1f5874c871b1b8c5d5838c98bf118416383e49103036c44046258bbe176c2538b850c49316e217860497a3068c5e84a8d80e2022a4acca8d152e065c53c490d921a25640fe81ff13ad256648689cf04122562486c20b041a08044e5447b88f624344d7820f12b12436102890c88f72a4c4da8203153d0d1e271834682b303f40ac8b24888711ec22c844297eb11cc30b863e8cab0344073443f877e0f042e643e785b62e2a1c7c15b01fa2fea1c6c38d07160f9c635414b829605241f483eb087e11041c78bf50ca92f96311865a97930054255836917870d3c1904ba784363472388c4730b822f52373c5dd19211a5629286a88577037c15d43e581be1c421eec2dd17562ccc1f2404f8d2a013c37383dd07192e7627482a296eb0b3c5d4440d881a2dd2031c42d00c52e0e22d8cf895a307f456845d988221762529c2df0aba294a5bec4df16d10f960a4814b08820f9258fc50b0c111d363a686ba94a71bfc38ccb3317561944329844119e1136616e86bb0d861c645d58bbf09b20f924d8c2351a5208ba486c207136123f62608b168eab130c2e641cf995e073c0bd473d8c1e18d239ac6f70b691afe2ee86690c02142c150443785be157447e86510eaa2efc5c1836d086e30fa355c41717391a7616f88548c4b140c301460b852a1e022fac0f318b517ae14a8c5a8b9f07dc567451b8a96191a264cb1f0c6910d63718b33088210f463d44198d961c5212fc14904be1aac34a4367894e18945f2404f8d2a2ccc37386ff009d0ce622e8c9f187501de1fd80ff00ed0cae16183bc850b31fc246422787ea32020b8c0df0799025630b80510129007600e884280b70d9c02d40958c16197202ac4c5067100de511818b145d007619585cf003a13ac02a82c3058a208413c8171006d0156195801d0bea173c39a85eb075a10a41d18855108e0fb4424401d8bea173c195801d0e7a0b1402a8725109e18a4426828500d204ac20c845d0dfa1bfc3808bab0dba215441085d305ba089c09486530d7e021404a861301b6211c6448c99051e146c21a405580d2041c486884f0c2e0b0c142869d051e2e9c4268a4d05de255c161841906921afc02a8137069e26a453184c918e51cf62fa85cf0e6a17ac392c3b7109d17ae2f5872505ba215239ac5cf0bea007448685eb05b21c922f5c28f191217ac426472585ea1b0c5df86fd10991afe09586fd0dfe1c04599868502922f0c61d469d850a05c4529468f84f205c201bca6b006e294a2a4c7491a92152431f45f58e8e17945f94495841a291a209c70705ed089e0348285019602642098c5f0dfd05c652682f314b10156529818914d6089c0e581bf144628bc00c81fd007a0154336866f09ba1a740b8849511fd089e17a8d5b044d173e2fa87e287ab0f542e78bc88beb04ac149832b09e21064347422785ea2df411386be886b174c39285f5086a1cf2392c5d30e691bc601881728d1f0b64134868e86570cac1d988448bcf255c511818f145d0cae195884c814b032c1cf80a486570cac42286f10dfa1bfc599812b00d60a3c601811f01e2036c2f346f18dfa1bfc59987010d0a04ac035872501b630ec04282d917621bc40a44725825610b439281209abb10b4072802e8bcf179c17681469ab71b0c21b8c9c9ab30b6452e46e18dc21622195c32b1ab21e0e1d987829ab3179414a8bf38546294a5bdcb8107ea2fca440c5a716b50cae19587790656211414a82d901e60ed4440812b16f52206136888086570cac3b84bbb85b22eea6a8c0f31aa1355e09b89a89aab13142618bc0803b00744214d4f8a6e2952345c469059214ec09f868b0c6930f613c88228e8312842a745ef8e8217ba5ecc82514e11a6622d8698973b116c5ec46d98b621b62394c0f30f191bde37b8728827f119c044813e8e4b03c46a7432b85b230ca0e7c32b07b500de13681cf149900be1948725005e037401b46978d2e051a403c41519a1200e40188bd09e2201a401c4ed09d6200a00ec01d10a517ae06d85e687c31c1c5ce401d85b200741f085b11aaa0a3c14a85eb1096213461e87709aab213420a8cd10e161b1416382f487c335541f0828f05260a5442587e3109a1dc4207846116321c0427d83cd01b632226aac3e1051e) (ReplayFast.packedGroup 6 0xd3c5e4810b007a204e368867500b120460c481e713161d444d289a112760ff40d981c3096a268c4ca899b069e134401e810b0cdf016433786750d961ae4190853909e91f763ee899d132e07e44d2480f878e298a404c95303f625323fdc02712451f7e3ef8a17041228d23efc1f703e6286a254c1e719762c5c25484c703ce0ff400a80310fbe05cc0c481b3070e07ec53287f51456134401e8ce109ed0e1e51d8a39146e28945e4834f09a20e1a3faca65069e297a3efc1e70fea00c458b84c1098e05cc0e187de8feb00c40f381fb147a2c5c26081731472070c3f2c5e914651f7e5378c8f14c91f763ee8a3b03ee29523eec20f03f628d23edc7db132e07a44c947db83fe07b450b47d98fb2081c0fd8a308fb328ec0f68a468ea326644d281ef132d049e0348126803b059400e471981be2e62209c12b058e1174209415b82b61cc2206c2dd0e310a7e3a8840c822300d40884127885e0a7c09347d58bba2eba3e7c469059233223e6c0df07951f1e23983bf07ae1704543863f00660dd421d47a985ce2dea07ac03b01ea043a3a8c6eb0dc6324a3a0c2d70def177463746df82d21cc234bc15d063119f613d8cca8cc7118c0b8464f858e0bea09dc46301be04ea326c47308a9189e0958b828c1b05945cf45f981fa055c5fd45c788ea152c08645c585be328a2dbc2b9057e04cc5ac42938dfa0a4c613456f825630fc61882d71a2d158e1c985748a9b132c69b4505895e2f0a26cc181122a198a128cb0915ae0944560446188c216c43a840758522037c029807489af2ecc5de44cf81b62d6a21ac435143112b60fd8a808887126c3a04435946207cc4cc442d90fa222203bc0fb00ed106620c8cc1192e2b1a20cca8f153e07bc5414405961617a458243fd838e2f821f1cbe70c810f4617184ce8773055c6214389802e12b41a783c706460e1e20c84f68447088c184436f82c233a209fc2c9027d0d5e20a8c5c86870f7c64e415985b6183c22d841702b212345f586ff0e02175c2ea8bab0dda194431a86330ac612cc37b85b686770b6409582c70d2d0ce60ad8c42822b09b408a432d852a2472194c5dd18e10a162ee8be484bf1aec26c870717560f7c32742298aba1c620acc5d3052a2e820a6cb07154207d456b414988de05162a3810d8c3a0b4432240e38976180a024c1e70aa1011e0248185008e1022069c5c5172a083c0fc89ac815b296452e82ff149902960b28c0881430b942674075821a1032031c09d05b20524326838880bb063c0d08ab8809726041a78b00808712f42fc85c6807f00fc1d9884c807f010c0b1806b007e1e2c592811f01f6012c04880ec809700fc0b1806b04f6010c3c58b2501fe03ec0ac811f014a001c076403f8086058c035827b075200fc07880fd01f603fc60083b5019602641cf845d00ba012c3ee87d50fb21f6c20582848097032c04c804a80bb058c035827b007e03fc07d8c010196026407e80f107721eba025c12b189e123a01fc03f000a09ec048800702c601ac31080a4807f01ac0b1827b0752010c01f842d073e127409080ed001e0d8c673804b090a03441e1848917de11dc631404b82c6300c035842d0242010c076800d001e117413d80db051e012c20a806300ba0ce2031c7a3076a01d427687ba809700fc24d8163180601ac2168121008603b4006818501a21174025849f162a09ec1d4839f01b6018c04c83b5019602143e787df0faa1f6433e87dd06be0cfc1c387e504521834160406388ba01ac1cf81631806018c095848f0dfe2ccc4518435028a0f8c221889a80c710b43ea87d90cfa1f6c1af833f1632101437f833b194d012e0b18c0300d610b4090803f093a126c13d8043073e130428284bb097a03b4006818500960d5c031407596fe0cb2031c42d09ce179c1e184090ba21174147832d0fdd012e24288e90ade012c4938935127224cc2bf88108097113422282d30c8d00fe0b18c0300d610b4090804304f60ea46568179007e0d0c1ae84db09ce0a3c22e80ed0786135c24288e90fde341c196403f82c6300c0bc806b085a0484021839f01da0034007804b05a60bf408083b502c601ac13d83a9030a10b409080db0a220cfc01f805d810a029201fc489007d012e0b1804b00d610b4090804301da034406986268097058c03583a9085a04840218cad01da003c1e180d101a6012c006818502f20e7c1da8221010a058c035827b075210b40908043195a036c2448511067e0d740568403029a017401fc32908ba1f1c01f405d8dae01742e5864080bb16942d3805d1736204a02ec41506721e92025c17900d609ec1d4842d073e0ed411c89b10a2214941ae8363094e153420183fd0c32169431d84548087058c03580e3077e09ec1d4842d04be02440468c0116ae018c07f8c030532012c1698b8908e6304c1e887a9044201740218d31122a01d2025c16300d6097c04280e31802018c06d80a100961f1c1d983a9113204ac0b1839f00c6036c04283b308ce04ec34486df11420d7c1b783b511591f1e20a8338865b1054196404b80d6058c071825f180210b4048808d16ae03fc6018299077e012c3d7403f8f8a1f4401f835f0f8d00fe20a803f0e021b741b785350f990286216806b02c6038c12f8c01012202345ab80ff18060a64202827b01411f3e22e8c3b0d0a1c042474329903e)) (q (ReplayFast.packedGroup 6 0x1cf6163873c86df04c41b7473f88ba306a197c297065d1cd62d88a688e5f2b5c57581ef160d1c763878cbb19ed18ce31986ed18811c662058b2285770b9415d40d396f2034a093c157024d1c562d3828f19f51bee0e6890c8223057408846d185be2422367c44b0df51b3630e88408d6311cc5e0467f859e0b342a94675884e1802197c45d065e0fac38e466b815e0c6231bc03102ed18b666883df189514b629681e5094a0a3230fc19f157117d60e9882f03b5049e07e8126822304c430e8bdf05c20b3c0a882bd057e044466545db80060c621f1c26d07c5165e30e87c686fb0a541be45498c2e15222a8c12b0be9141619e855b0c3e319a27cc18d15c112ce33187cd095312e439a411585b60452206c40d1749125e19e826d0abe351c335873e88a7109c58f43e5813234121f1cc050ca10e260158bcf01d10e1e14a871886ff03ac4fd437d85b2054a0ddc1bb18b2047a06ec0dd195d0d1e5a98346866f04ac31b43338bbe13f4304402188e60efc54385c107ae180c5b784bf00660ffc2ef85db0caa129c36b8020864718643588ccc85770a1c0ae83168513058c5fe42558cfe2fc2129c01b0a09088e0b18c82839f108c30441c5957a068c55941bb80660cca0a9c12b08220aea088cc2107c501b60a98151080e114c66d405782821b4c320403b8da604440b9403588c60f92010c5230c7d004e28f85910aa1000601a8a2300020c245314001806a288c009800103f607bc0108a450182268a010c00103f614c40f3802107fa1d42010c1e71021005e2128bc0802700d45118013069e005c00081fb03de00844cc80bb129d008611180c11275004e00b800103f607bc01a8013004228645a689988043004c00b800100ae07ec0f38b4d0042267c17f8289016e262412b8597134d0086126825504a626544d3816f1311004e00081fb006a004c00d80210076264c05c8948807700840dd81fb03de0714127806c804307ec0f78a19129e06dc0e7824f144d004e00081fb03de00d40f38021092e13440098a191332289c01681b5036e32bc520803b129d004e01084d1092e00040fd803503ce06ec19181c3036628a44ca802d195e004c5164323806a00040fd80c1132500ee0098a4a8043062425a800103f607bc01a81e7007600841918a191332073c513802d00da06d46578a41149617a41c484f7096627ca191c03b004200040fd80570366265405589e480af00d4511403b831200040fd81ef006a093c19187170ce60cdc0dd803b00ad0cde00081ef14990c8e0c484b503ce13dc1918a191332289c01681b5195e29042f48a4a8647288c0e181b3145226542f4802d195e28b20ddc1bb129606cc4a441bb8376071450a41cf9332029c4f44021831200040fd81ef006a093c010806d149a0714511406d929e24ec05589468043008440c8712804312d427a85390a0a20643644017800207e452c40138bd212d400d81b100260c8429d85390b6a0df427c40138d9a1b3c39787170b6a14dc27c4001806a14c40f38a17004228cc00087dd146a00b41028a31038605ca000c02114660c8c51b84b5002e00d450b853103ce004c0e781c90386072c4a687d9146228e4000875100da20220e7ca3d02e62d340ba80050062009c4cb849b098227c44a6836914720f1c0e7819d030a28920e7c7e7064a1fa2010c323002e00d450b81e7051e00840b981750062009c26089f1129a33cc51c81b102161d82010c035142e14c40098035142e008451a82051462071c51c8323038a005c1478531147a1cec31685e90c82223a010c189064628dc25a8017069200d450b853103ce008400983fd044606cc51e8a39129a28942f484d1070e13dc1c4899700db1c544f8802d06fd008601a8a17064628dc25a80170692062429881e70fb228c43a8802d195e28f465884c11472160c2f484f90e2a1b2c01089f1039e01b44a6402180422d52191c035142e0c260f38b72802f00d450b81e7002e2dcc51b40178a6200d450b8309002e0cdc0c481c3038e28e425581b3144a13444a6834f063628cc0f38013147a0c8c2f48031095213dc4cb84b38e2a0dfe36581ce866f005c01a8a1703ce0cdc1fe8a38866f00d450b81e70de20c244a68035142e079c59a8a37069e27c42d7899706d205cc3698a3d078e0cda0bec03d09a206740be433790c2217c2388110864727c44a68a33023e042c3b94017806a285c29881e70fb21d44016817303ce00d450b85310fb21d440168a31195e28f42598309129a062400b8b170982133451c8a37069e160c0e786cf0e2e20243f284f8839f006c1a783230a0a0f141b280ed001e2d9a00bc1e7006a285c29887d90ea200b4184894d13e2000451b8b3f066e0dfc0e740018312079c01a8a170a621f643a8802d146232bc51e84b3002e1b3c36887170cea2024519810b00020d3c51c8811898232c2404c189036a072c5128a3909a20d3c2c184f4802f005c0f38035142e14c43ec8751005a32bc51e84b316aa0d3c51c84c102f50c2601a8a170a620c243ec8a310ea220240db8a25048a029c4f3480983ce1fd60138172861300d450b805983ce0c2201ac1f5147d004e0f386d31976132c6578cb10312004c01a802710221f6440483fd0366070c40a87f514ca27e451584d1007a0164336881989ba23fa40ac1fb13e228dc51c8a33144a) (q (ReplayFast.packedGroup 6 0x3bc3c5873f0fc2136c01b40ef8c8217f460a84730c8a247c15240e9850e166403781ef05d6249c077406f829201bc07482cf02d2057432083d1124611cc2e240e981d20edc0378149021a0a1c16789230c82111422384730f162e743fc80570bfa17fc49a8d3101760952074c28701070b3c18c406f81060a1c0b48149021a01bc1df847307a901be143806f059e0c440ae810d05ae05a40a48b7505d603bc3dc877910da022443d406f821a14fc2a18149050e0bac41581e5059e18740058007001e0204037816906060af45ac864308e61e2c07780e902fe05dc3fc83ef0b3226ca1f7c4fd15a20fbc4c6820313f913f659889bb156a07fc53d43ef95a204dc4d7819713550f56491853f0c3a0b3c41585c3106d0ace25184fd0b9505260a4877081070b3c037402380f2008a037c287062a0c6408685450a7e079404183b500de1e2c23989290c720f5212ac4951219052616781490a7e150c2a282870c3a0e942cc852f0d9a2f5c12a83110c12180c159863b07dd09560a485450a7e0ed41d2852f0bb20444086828705d60a3c3c5806f062a03bc12a856e8d9b05242a2853f076a0e9429785d9021a0a1c366406f83ca20ac181800b000e01f403780ca8d9b0bac5ce831903ca20ac07780071a3a25722ecc61d021a11cc1ea81e48b87079400387d91a3a23c22b7c311051e14fc2a18545173a1edc43f87b318722f5c2ec85a70a121ec212ac12b01e6212c12a8089108d052608682870292249c167864105d630cc16b86cd062a2d1c05f810301dd0526493814887ab001c04085c307de0f520a4c1490add1cfe3c585fd0a2905260a482cf050e332c3e441498b4e115a086c2870a8e0b4c3208ccb02920f4408684730b8a1dc432085a70e7e22ac37587d28e7f19042d38c5708ae1f22375c0f3182218bc14786eb06222ccc39f45c591661e243e585a701e6171434884fb0c5e22a249acd1f0b35186623986190b7a190a499c933155e07a455a493383fa07c455549298b86003c003847308722424210843a924f11cc491c2cf1251095612a813a90f7334c09586910d0a04ec43d491f89fe1b5a417c82f032e06544a1482f927a06bc4de4815927e26e40ce89cc809f1d5c3c08777009e1de20f6c1ed03d627620f7c81503de247c0f6882e923f07bc5698203138907be102820703de270a011c023012d19361df864c92332e5c3f0490d8fc229345178037032e2f845354037806e2932420cb4d02e6009c0654625885e0ccc5c2862518b520460b986f1108113e62cd83b51859125624a84f9143e07fc4d24495943212544cc438390220e0a358c027124232bc30140dd88e62dcc06e86b0921311cc1ed48ed83d207fc4e3462d91da2a52256c51f0b1a2d721c1c62d070608342564383935e07d44e040d78012035c1c148ed959e07cc4e848e995e6239e10689d0822f26dc54a81ed1515009608b802501cd22e6130834d040207fc4f048b594e20c2c57948ad97220b8c2888b4f0bc61982402c81b09d620122d1c2b90b460afa451c61d0a3711d428d48178f4e0b7c40b48a1859a0c4a420c16300ca047a308c47108462f02111c223034a06ac548422395c2068454b40ff84da213a07dc16500d210a414c82230502210407f80fb0bea00c439880ec8a3b184428e86348c5b20445498acd03e6273a201c2f70d761b0c5d58bbf0c590cae20183f506551f660f28cb3026a11523a8c7d90ea101fe1fc807e8e6733dc3998b5a864312d400f8320913719c40aa45b9893623b2009c7db0025152e2dc85a48053152c014422b898e08ac58b47ed91121fb43bd4899883e10e243ecaeb13de091456045c3800e319225ec423097a170c30044bf849a28ba25ec4bf097a2f02430cc170c69217e0b58a589083059464443c18afe1cf21a1c2f517420d0c3614055878232d2014c02900a920ee26a83c1097632a21f8c5910a3e15ca1f7c3ef07e120be0f589d6902b205441789c103f2272a417c20f03f62b1a40ac9cf159a07dc5744811902207fc10381ed1511204640889b503d22712408c1ef040226b23edc49b093a15c23e6cac5162206744c344c98a8204320a7c007029d0ad615a8aec88b7124422d84c8886b1f6c21a43c98b620f2212fc2dd04bd115e20584568e7b11a439e406d85ca01b238cc4110f991aa60ff8bd08ceb116438c46638bba19d2317c4110cc5167e0df8cd88087167c021452f810614ba2efcb4b09421aa2232c4650c5d173609a8b2a839f126c25185df0a02073c2e6457781be1e0227cc201040e264a23ec47d15ed06b627c88110aee06b40d58968902313e44b38ab3035e2af227cc4f9102206540cb8978902313e44b8819d15c113e60c9819b033225d20e2c1c509f225640c9819b1521071640881c5033e069c55b481194f229dc0d68a7c89f3062c0c884f8831f25ec0c78a988c7b149431e4809896e2fda3f4cb1b080e2f323f3c2e1014633aa3f2c2c505ed0d7e076801101fe1c220efc09d03bd018e1af80628fbb0b1448c4769880e31c238ac1030fc1115e06f84568ca7159c16d86528adf0b3c32042238532088a230c2db08c10d761468c0e82e3104423186910d2613ec34081710e2a2fc2195c06b06b9052e195856e809f02742b382df009e052a315c62b18511cfe16b8ca285db1c04342876905da1cfa3e3c471123d) (ReplayFast.packedGroup 6 0x8c46a2823482e30b540ba817103222dac081417184620f540c8407585da0e543b88075051e0bac21385dd18e21afc2d3887f187101d637b82d702e20eac2ee83b108a6177463887a50f8601d43e2417181e605c46694395872a0f1407582eb028605ac66a8770872b0f1407585dd05d631c40b589fb01be1d5a176c84f05da0e5420985dd0c1a0eb40b2852114e2214c29a884688271774311865b093612741d18572872b213c176884d0816118c24687050e461c2c362842f0bba31bc5f282d70ab209b417c828f0c12139c2c4437f8826214a176c32908b60bb45a282d706fe0eb43e284e10f090dfe1ca837f0eb10e565a282d709c21dc2176c45b05da0e541d68784872b116c17687570ef2102c24886ff0e162ccc362839485db0bb428483ad0f891426175816b05da037c1e280eb0f722ef438586c50a1227dc16a858504da1eea2c2c2fb13e60a4413c87a28a130b1c3df42ed81e60bb428481711aa1142609580df08c6142409e85870d051426163888485db03cc0958c3305da2ef222dc45b0ee22d141b28485078a037c1bf8b9f08de0e8c06480b501d6278c5058901047e1114501437f81be0bac1e2816b06fd1386175812b006a30fc0a980f318660b0c1628171052205ac41b868f0ff1116e22d85c50fa2177416385090eba1d6c13686f717ca0b5c2ac82f70a6a1af436086ed0e4618c427085848a130b1c23180df0dee0b5c2848c29109e172e136853510c117162e5878d0256118c16385cf027a213c16382d904da0bdc2e286bc8b9f0b64284c6850d7a14222e5c45b1aa203cc2e581711161172e3a08c5e88b7118c20584910dfe1c043858b330d0a13ec36283950b9618bc38c80df0fa20b1c315811306d2116a1cacd5105b2173c3cd826d072a0bda2e7c4130ef5172e20584910e021bb4342875f0eba0b1c29a86310b96171637686dd0a6a171431845cb8c56116a2e2c3c71aa5170e0af84e48b0f2ccc6a8438b8b0e1c7c39086e30dda1ce41c5433b81e609b419d45a9825617aa2bcc2cd0cf904fe3768685027e11043e7456f849209742c3454582561dba182caeb060a2bfa2a1c2d1114514fe163840384d2100a297c4c10996181a284c0ff05ed13fe4ae84fd905603ba1c6c5670719104e16c826d08250b7e22e86d084e309c43f2422985be08a2272c769163501fe3118131090e0b9c638807f163913862d384e70cc5120e402881e888b14bc15a44318aba157c46f44198a5e11521f9c897114e227c455874f109d0fbe01685a8872b0b1c3bf434793022a840d48b048567276458381fb15ad0a2605185f8829305240e2419382ba1f9a096c61d03562f52027c12d0b32013a06ecaf7155206844c3404f809e0b3c1448299025a151c0c980dd050e058c033890c832703740968547009e0b3c1448299050e05044ae40dd825a151c02782cf05120a641438141105603bc06e412d859e1904143804f05120a741a38473025a064c1d282b30b360f442bc4347850e013c1678289053a064c1d282b30b3619141ca861b0af10ace320849b0946249c2e54193859e19040278289053a0a641da8c150a2a249c159419182921f82086c16305323222027c10d059e013a074c5430a8a2a1c5eb80330a1210ea033c90511f6032a027c04f00ce00b4037cd1d195e1902033c19100ce013c14380bf1431019e02780bb01d20a1c037804f00ce03744ea83470322256c0d783af07aa150c0c983b50fe50d1e074804f00ce03740c881eb017e286a0c9c34918e6064c0f58a9b069e02ec4af4193950a0d3c05d895a832303a4037804f00ce03740c881e903fa02fc51a419181d20a1c037804f00ce03744ea83d50a860ebc0c880bb03260ed46398347069e1fca1a3cae503e22b220c2c185012f00140058096858300f42688ce283230a1c0c881a9126623ec0c9c97303e225b206ec2870fc203740c98af1035202ec4bb41938346068405d898281bb0a1c5528a95035e02ec4b1406781d2000c14380670631018603081d6809f01bc143804f197a2082033c0c503b5013e0378067168e013c3678104809f019c265805701d20a1c29f804f06321e2c0da858f0c32037425383f307ea1392027c28701d2019c265817b004e0edc02b8005168e32ec0c4806f0af618a40ae83d105720c0c0ec8bdb074a02d40c98347009e0b042e78973140a042c56f4347904e20cc2b38af483270bac0c982750d5a1acc16589ef047e2b5412589ec8583263c49f810b139107b639582c080cf2dcc3208d3500cd041630e82c081ab064c57585cf13a1019e02b83b50c8203a414389090f160c64301816902ba10c403380d5000a347206ac06f030e13841d2861d17aa1114223844b068e0b0406a810480cf0a1c320805701d207640338d1c8357112c160419383da2b5c10189c68293064c0a481c103562b8c0c58abe8357063430f419395322a540d5819312c6070453f419f82922a6454a81ab12c505260a4897b033e25da0a4c1a5107903be24180ef1a962baa077cc0d03d62a52074c06f050e166407480bf01760c64077814912320f5620c83d507de07ac1028a8887df2a4c0fc8a8087ab1064660820b1a0505260748287017e0c642cc8c150f1613fc23986d70c8903be0e588f481d3166432083b500de0a1c0f780e9063217f407781cb054903be3208319182a))))) (q (q (q (ReplayFast.packedGroup 6 0x48c0288b9f0b820f5c54383b30042032444c803305420eb4062800d066a141c59f849b19d90146427806310a601442d3870d10a9014623482c702562d6c06d813d00a22152031c85308d60ecc37b8b29017e0eb406485dd097a14841df83a309021114163846900c6036c3878b3f04660e0c41040638256173c09e405185ba0a443a6404580c6011407c85c10846308c2398be307ae03a430e8050808b033c0318045109621343d7812b08ba2a1c18d85c108e6044c16e825f025210f442782710c3a20842a182d1108e191c298848f124a0daa089c8550b8211cc21185dd168a321c30b8bf5097a1804321851f0e920a9c2a584a681fb03f4427406382460d8c06780f90226018c42a4123819e1eba031c2850ada1ebc095884d08ba048c1638879075e018c4394123909a117409586f705ae108c38382f5051e323433485bb170d044e067884d0f5e0dfc42741058572313415f40fd85b20f8207cc0451095038607c8cde819f044c0678b8d076e213c04882ab0c1e214a067c113008a212c06780e10122213422e810501fa055c1448b71025e0b5c09182f506861aec361860f17562efc452848d07be194a091c28f0e110416426845d020a0b6c3c684030ec5041621182db0f1a183c3a282ab0b4e213c2858343051e181c2e8848f175a312a067c107008a044c4258423077e121c098884d02460b0c048861d08e617041eb8a87087214a43238033019e0af40828d5506ea148c21d844517ae0d02091c84b01c2056442940e187ae170423983bf090e04c430e80e10c8618fc168852301d20f4a089c32910a903e663f848e81ef093c56b40f1864e0f62070c4870262165a051c5230a9d026e69d831d160102360af82a313e90116022885080ab112c5ee404581460edc02a80450f5e026c42682ed05ba2c6437f8b33194603dc07c83dd08c604ac09486130c2a103405186290226038416182c5175220844238255011a169c4248675073a2112070cb190dfe2ccc65180f10e021a142178bb5077a0a3c091409b86ce1eba046cb190e021b74231856501360ba4070813717a60c7c37440458146044c09385f9183a0b5c07e8c07085e121c178828f008a2084162808c808b151c0a2825504fe111c2fd85fd076a1024022859a85e3055c21780b118f9049e05183b70226015460e82d7024e215442987e30a7e2132089c0a3076e1dc405181130c3a037c4268b9b0b4e309412a8b190e021a1406f83b5108e1c9c3ee8834824b037c506411381460154429877110aa0b1c23180df0822213466887010d0a13ec37681130e321cf41b483af108d028e05181250c1a0154051812505f22e7c1d18575019202d41e280eb05e2282c4f1824b14250be6051812500aa18345cf83a3019215d417c826d0aba2bd217cc3c501d615dc1368a0a824b213c02a82f910aa1574426840d0f5d048e06d812502450be619b842f014618a413682ed05b615744268b190dfe1c2c5d586c507ce194417c85d70baa185414780fd08c60ba406d815702450cde3b8805510aa028c31484630822213458c86ff0e022eac27d839485e3037c3bd42918c1e1a0c346829085db015442a42e996321c0427d840b173612a41e5429197561d2c1e0865082872c841e640a38286015405182eb11760a440b2884f05b609b42ae82ed05d2296c1d1857485db05941d1838f0aea02dc52442918146050c3c6884f074622941d6889d0e9e0ecc44a41438146050c163860f0556213a0a1c05505d60bb40a182e9052205946ac429180aa213c148878e85db0bb41d6884f0fa6227c13683a3071e14d41f288a685db0f141d183ad0f1e0ecc1f94291825611fc163805508c60eec06f8411066e00d4079813d0b4e16b42d986830d0e1a2434686810dde1c8c3a58c31021e1c6428e828f05e20a44026831b0ffe1cec44b834b069e1bd42c484d30931028e02a82ed058e22ec458840b16321bfc3808bab09f60f8c05187d1081a0fbe2ae884e814717e40ab80a30aea29cc218888a87c7118c427878d072b0b6c2ae8b8b0ca2175c2ea861509650d9e42a8363909a189c42942ed909e214c42a855d05b6183c1f142ab8aba0b6c1f1425585a2333a02ac05510a1064619e86e3189105e6277835482e30b144104121867a1b5208dc4e5016601de63882e7080e314a02ac2ed076e015203aca27148a06744a7405580ea0bb402a828f0dee0b5c373842f0bba05c430085bf00ee023416282c704fe20c2046cbb5109901de17685dd0c4634f417680750c4632142b6842f0bba1b9c02a81710c0216fc2b585690dee12141e28077011a1b4a03bc2ed00ea0bac3118c8500aa10bc2ee86e702e218042df86f7078a01da048c2c710a501de48a85690ada1214048811b02420aa41558076824306441b3823882370b54486825516d60f52048c11b017e0cfc0488233055208e2048c2d50e290236265843f02f101de311848504660ebc05f80bb0122023423b836300ee115423d812086cf0ebc05f80bb012211dc222847b19fd05c63118c850dee245428185fd0b1a16543ea82a7056219040b8817507aa20c43f082c715422bac0c58ac082e308c41f7823480ab188c642856b0ad215b437b86e70bba12141e28c350b2a16342818c5b05d6189402a817102f30ebc23b844503220aac1b38363000e02340bc82328323) (ReplayFast.packedGroup 6 0x95c584415b818227620acc0c914b1051e08a8ad6810b0214583823906d22cfc5804143833a2c12097c393164d01ee0cb818b032a2c1403d8aa0816702cc4f7412583e6276208ac241161103f629b853b11a503e624f84a50a9d026e07386551a5502360ff8a1a808b03fc04d8045011a1b7c426409b81fe011408380fd003a216404d80eb024a215a04dc1e701f2107c2358731075a0edc05f80c9013503fe07f82cf00a103fe07e80ff008a21340f382d51096037c08380eb02d227ea07fc0fd109a079c36f82d48147355405140cf832a29fa022c045109903163fa81730062047a04dc1e701fd01fe1828a58808b01fc07e8051008a1b9416783ad0dbe1dd442583b301361dca022c045018a059c067829d174611b442583b3076e06ec42981e70aa62f6443788630a76326a067c167085204ac1d68bb91096033c1d983b7025e0454447887310ce0fb41d18878822b183c08a868b10e104be445811511110316095877f0c1e0eb43458774808b03143728757059e0112062c0c50c421eba062c1e70dbe031409781430aa605a45388145828e1e6c29d8792828704bc3bf87570eea183c1b787cf07620e8404c87430ee606443bb412f825e11b2062c84b08c6079c0a181450efe1df43ba877b104a183c2e980890db215840628772828f14dc29c8794828b212c1d8877f0efa1dd43b984650de60f220a1c84b08c60eac1d3877f0efa1dec3b9860f0ba616c420784eb0c6504be0b0875681ff040c65e8d55167501fe07e888703ce01fc3c086e502ce03fc14e8ba308da212c449887507660edc29d88690376154c64d40ff8dca224c07f889081fb208402880fd109a1b7c166808c81fb03f4426411b82d2339207ec0510ee203f441041158c1e174c0a1840f0b62036c319810d083503fe1d686df07660edc43a884b10d21b6444640fd82ce0b3452c40af847e27ba046c1070119025657c8091861a2962046c84b01d6049203fc01d10b901ee37d898080a30074421404582c2296200ec115003a05c4097870b0d8a014407e829505f60994410801d80f60244046804501fa041c17582a300a20a5408a812f0dfe2ccc6a887af003a0bbc08d8ae2803b03f40288295020e007402281db01fe0bac04a807e812301445bf80fd052a045409786ff1756215448e865304e6213a046c04501fa041c17582a300f6014414a821e80f7024408a812f0dfe2ccc07e81451aa2188c022810705d60a8c38586c500a20a5426b82fb05ae0984057823d0492090c3f187af026201ec55689eb15760234514414581fa014414a8145058e331c10b812f0dfe2eac45d891d0ca6213c1d288a4828b014407e8295028e135c0a282db1175051607e814502b221520a3c01d01fa014414a88b3183222c207ec0fd058e045409786ff1666056c429861d058a208409582c30e0a1c8c38586c50e061b1c37c870109f6014422e841505b2077c0a3884907d20fac1cc884704aa0bcc1d2884f04be169c2f4858b0a620e7c323884508e60d44425425f8bda0e7c42242558be22eec2d38255109d03f608a845d02b604ac07e8115025e1bfc599815b0256077c139415b82b61eba10fc2d115f1085e163801d1161056e3b8815b022a04bc37f8bab00a2174c3298289109105ae2b3884882bf02ac4f7415b8ee20ee442a4115803a2132074c35b0a1d01fe0b5807e812b185c16884e500ee095408d8131012a0b9c15e80a9165e330a057c269043d023610b80af1a8501fe175874717e50076028807f011a212c1be805105d6023400e8770819f118c233886a811b0ecc0288115011a033c0744115811a033c1db87ba819f056c60380510e4a0cb43c183b700a2045442740a589d6033a046c15b08de02941db808d02be056c23783b3008a152403f884b0eb2037c28c80eb141d057e3e0808d82be056c3d4807f109601fc028804505d603ac2bb860b011908ce06f87708287103c2d8814282b7214c028815b00fe0b1c230884a82b701440ad826d04bd056e12f812b0466056c16c8729028e1a4c340878d00a2103c06f8b5e84bf08cc45d85c30fa108ce12f82710466056a138c05104db0bac00e425f90aa056c0a2825f06721eba12fc5c30eb108ce0a2877082b701fc42540e9822a1ec2067c55b0b121c7c3718bab0a0901fe02882eb00fe00743d7815b00fd03161cd877680ff0ecc028872504660a5448e807f00a21c941198295075a0edc067841f08d60114175825f1702152415180c9018a2bec074841a84bf014414a85510f8101fe3928233075a014414a891d08d601fc42a4233875a0edc028877b0eea1dcc1d184970eed087e149805083b72ec4028416586d20c820abc21f0c7905161c38050827b118c38c413789621aa2097c6fd00a101162f28044824f0c8c32040cf819e1cc2091c4ed0905033e1db80ce822727bc1228aea819f059406740f996e61c72067c15f00a2213c1d680f9109e057c16381130eb2033c3c24113909e0cec0288295058e11a43e2853504da193c35e86850dda18c431a85a7099e18aa07cc7d10e5216a43c640e98c46107c1b087330b7a11ac1df84811796076c0ec871d176e138c26440cf85b209b423485cb05ee110435e86850dda04f44408630812b0b9c04a4063847e2b5a028c851008b01141db804501f2014423580a480a3011407c846b05d6)) (q (ReplayFast.packedGroup 6 0x1ee292861d0fb101de26180e280831f7c4ce401980f62c1c00e8091003208445758041031206e40db8b051302160c03b823f13b2081c13a86af0d5a19c433b813913de2cdc00a8aeb160e081c1a98a8d0692021203bc01900f60104048821115d606d458480770632092c0574077803201ec02081b9160a2c1c04882110b362bac2c18288808301ec48a807b0032024458480a7042200e61258aea8033024403d80950166006401c84df00822da417180030621010655080f704722cda01cc019016602545758b0900721eb412589ef0152176a01cc09500f602445758b090496199c4f74019816606245508b07012a2bac1008091003a01ec41182390186137c07b8b6917b604e403b80390082260400c810710bd03de0c48b0715d6080425b801d0af602ec07b40c3812a00745508b0715d6080441182391612092c0c840b3812a2bac03d89151612092c053c90513dd0256550809505022c1c00e80c102c9025603d891515422c1c05380950182276410680b2816308344ec40a7961201ec5508b07014e02c42be8cd9160902c6583801d100202c413f8822816308340ad40a780f62a840588af90b3e030c1a34091960e01ec04880a702b22bac2c18b0503723362053c091160e01ec0538aeb0b062c140318b6113dd029e053828102290256550809500f5045656b8b07154207d400e8823018208da05ac915161102be05a89ee812302440578ad700f60a0457582411612018c09c89ee81ef09c44c0409181222b5c03d811515d5024607b80af00f6024426f8183000a09ec0b9409180f602bc07b8287025e02cc048827b15f223ac58281b113021fec14984cb080a20fa097cb09160e2b5c0fd815e81ef2c1c56b807b154207d407b8aeb04621f840d081a31302070458240f795ae2a840578b0703ea01ec04a80b384f61f8204ac095016306940d380b0815f007403d80af016606cc397882300c6064411a40b3815e2c1c56b801d154207d44118279046102be56b807b014e2bac059816f015d02ce053814715d502c65828c751301029e03d891515ae2c2452c8257016501ee03d8189160e2b0405880f715d6065409789d903962c142558583048a27bc0cb80a70399072e575824513de065c0e58311048e2c2426a82e30b262da20cbcaeb0472087a097caeb158204bc12289ef04be2bac560823b03ad04be5758b07032e15ec2bf8b0909aa04bc08941c983ce07920cbcaeb031209144f781c91542065c4c081d10cd507260e58268832b03dc0ca8aea80ff093403f40f781620a0403d40b1803a2b04583807b031203dc58284ab02b22bac2c181c913b2081c122882313de08e411a80b1039b24b44958981002a0b041a4804b167a2cfc238837303bd07260e48159047a2baa0e4c0f702b22bac560807b03ae072410c821681ef00745608b0700f60734285850101ee2bac151857f161207fc4ec82071046076c11a408586ca0212031c06315d50a8e03d81cd0a160a2600e885a84bf086410fcc610541073600e8ac1160e01ec0c480f715d607fc4ec8207104608d41238b0909aa073435782750af6076a0e6c01d01ee2bac5608b0703fe2764103807b0312208c11c81cd1302091c58484d5007a072c12f8593165907fe07b8aeb158209140c841c983fe2baa0cbc4b70402007413840f7803a2c1c03d81c7154203dc0b2c9d9041a30f2053c1c90cd5006600c890b101101ee0ac8ac1014e01ec582821f15d6065c5838583003a2004255898102ca0a243f0824716120a8c4ec8235002a14ac12282c113de012c266856317f22e3a151c19705550a265758b0703ce1cbc10389d9105223ca0b2c981160e12ac5758583054501ee0ac8ac102ca260437d816513022c1c57582a700f61f8411d823882cb029c575807b160e0afc1238b0905120d241ac8b01058a27640aa8bc502c90b16153807b05570aac3f042bf960e2bac153807b0fc208c41238b0909aa076e09781da8543091c58440a795d62c1c2bd80a70bca0a8458284d10956065c12284f313de1c4c26e80b115d6065c26888ff13010a8657582470b262c22053c0a7043f087c57540a795d6029c5828197160e12ac2bd8981057e0ed41d78b3f1602012c15042bf93022c1c2558aeb05470074550820104e300645a440a795d62c1c00e82a304e2260412289ef160e2bac15386fb0fc2029c11c4271854e1f842bd803d048e2c2413a86af0d3e2024550827104be2764155c21903fd0a9e0f382070402276447a8aa0854701ec5754027804e3462150c01b05810a5606c8bfe82ab00f40aa42938ff62484265860284b705d40b9849d10590956224845081ef03dc12d8ac104aa2c22148c301195503de05580f715810a262608b5082ef06040bf849b000a05da142c17f0302002c5a14273853a0c620e7c1cf0c0509c626a84c10a2909b61008b0284d302a418c42658a3e164410a87d90c3a188c3ed854e81ef03dc4f7425f8692226a12dc52b0425094612d89ef17ce09420afc9d904ae057a12ac0ab04a9084e1098cb884ab096c4f7423f84322daa11ecac10477091405389ee843f02c40ed4217848e2c2463081da83bf090c0ef41ff84762b5a0efc2b515fd06560ca8ad683b709144f741bb816a296208ac0af02de0454575419584762b020c8c9ef01522962061c0c314b105c61258b0882cf) (ReplayFast.packedGroup 6 0xa9204ec091034606844a8409b81ba13043e64047803e1fe2017c27b059a0c52015c2cd17d9009e1668310804b0b34012827d1a1a009c1668d130049009e16b80e2804b033401282cd05c609da012c2cd019a0b8c5c88623003e09ec1878027013600c4004802b004a08bc11c866103c60fd46778bf9181e3552013c2e30c4613645c8801f0156027c0238027038a1d8a013cd19004e16840d68c0f005e039a023c101008e009c0d680e7073e027204fc7710c4613640958699008e027c080c1c50fc5027e1cb809f1a120f62012c0db01360094018802b047214c44b081010efa1d843bd84ed04d6088c4ba41018256117434c836d008e1aac38287ed0e4615ba07ac41b0fde22242778864813f156422e839707b60f641b88421047e0924503841b0fde222404f8864819b033420b87708157145c456849b115a2d8c05540e7825611743b1841701e61a641b68c510e0a1c8c124825d109e1ff46a387f2813b02743fb40e382561a6416f878e819b1174073848c809b0a74038401f803e013c42580e3009a058c66280cd10a22e4442a40cd85be214a026c28716321c0c34087010d0a1bfc599840b0466052c3b8401f9096038c58c86ff003e0f44066401f81ea212c0838101003e036c08680f50b92058c42580e316321c0c36386f90dfe2eac084810f05c60134147876d0bdd013606d8163023e01ac450804c821f335c44941098c96174c429869d1895040607a8850803f03d442580e302020f444288b7f109e007c3b8410181ea212c08081078eda2e6a080c233109501360b185c90816036c086811f018a0134083842d078e0404447886702460d52083c51714a22884534841b034e1fba080c40b085a0f1c2d8886502f21fba07acb911096038c58c80e78dfe0336066885481c7010c3d740e198ae1e32066c229109d02862a68027023d01c60b18ce4803f038c58c87030d021c0427d86850dfe2ccc095840b01be115c0798c55027604f419785ab021e03d40388353003e19b429e866505160332021c04300a1027e24584ef0dc10016002800d01cd02666ab89fa810f25144e981b113b9010e310804280db0fd42f0808680c70a345ac812680c331dc285828303aa132c0bd86b1000a061c65f404380a2041c17286f700861dc40ae81010142121c09887e91636064c675855907ee0fec04c806100c6211c070884880c3212c3b6845680870b9437b815d0202028431182870576143466d806d19ba0a945ce85e1013e1d4c21c8d0b00860182031c4710a4e018c21c410780a2041c3b883a5009e042442a8bbd0dfe2eac0b5885318d22142084c15d17be0fec1fb82e1050e121c68d8a5d149a0a6c6988243145d041e028811102ba117409882e10af2064c67381510132027c08382c3021202645de86ff10aa0e3442441098f1a1dac427878f0f0e14dc133855d0715041e29685a281f714040e740f78146348a073c35f01cd035e00780d681c3116407040f1905e2052074c2cf0259038e5de87030d021b1c37c870109f61bfc20b847909d62fa408483bb01be04f437a834b021d030e0c08148816b0d3445c88e7116902ce45c88e9069902be31688ed022d00060008a708157108407840a380a2028c5c88051059e0edc059884f111e0b0c1d680a3076e0144057853507660e8c05986df109634542ac8865015621da059c0510dbe172442980510dbe212c0b48cd6815f21c436f85c910960ecc24980b301f6145c401889d015e2c42059c7b30eea04ac6058872815f21ac2d8887081570c7422f833d0db502a64fd880f14e9028e24482c30089025620880df021d02464a78a4503522862042c3bf014501fe04480c113bd018e650857280970abc20c40398ace1e5a00cc1590376006457580131302007443e8039160a06bc4008581016900660dd8aeb13de05c443e8039160a2bac4c089ef031224ac00c806316fa2ddc4158b370722276410d8aa1049204dc57f86a1012a19cc5ed837906a600141cf843b009500e64f78aeb02e227bc0898ac109aa006428f84bb15d624b4495806316fa2ddc59b839104922bfc15880950cae19641bc8bb715960244074401380720a1c01c8013125a24ac00c807f014e2b5c04281bd015e2a841a380ab04f627640f987e0810b0064495892d002600e403f80a7010a2b5a053c525042a2ce4489854f08ea01ea042c9ef02ce01fc48a801280ff0a0401cc07f0026029c01c80a915d501fe0618b090166062401c857b15d6260400e801900fe021458240c3818600e2059c03915d627bc054c0c302e1011e079841718a100e60098047130200e45828aeb003204e45848581035e0074042c24115ae1a5405481e7010a2a82023caeb13de05c457589ef0026006428f84df049202cc2b840398026136c0238039169601fe00981b9037e350a01ccb09007227ba023c019008e06fc18882e30959004e00c8ac10026038c2c8807e81c72b0457582a10026030e2c7801880272b0400c80c3002601fe1288b088027098400c801317ce01fc56b401393de24b4495801904b2093c57f8ad704f6099417183790025030e5608aeb05422b040898aeb0486158c059c2e315fd02be0d98225028102a610d8694808f136c5b284bb0a2610ac28f883b188a2f5c023409197ae2e140484095890a0ad2048c6d70b4a1502042c4b104e1))) (q (q (ReplayFast.packedGroup 6 0x1bdc4414005801a03e403884710152001469080e50a9e2dcc292830b001a01a44104005845602a40388471061600344108021098a0f3c019854f0a4a022c04280d1000a04d40084021816e0a0411582ff06160034221800519d6060c01084c30106031c02a891b14b900861858005050201c423880a317821844192801707ea2e4c5c7802081cb11c43e3853307b502a61bd807080ab02a40c7819900a901d616b800d00ea2082058c0b103e20492058caa103ee26da04ac095154226dc1078aa6812b02540588b06812b082c04a407580ea037651181f1147d025610489e081070b8c37b8a4f01b901c60068821109e19fc133800d059e209445a4069947e288c0f989a8804b08c41ea8820804700341678023004a01a414c8071005b05040b9802d01cd01c600680ef1041019e0bf806702ee025c1bd83d480d300940b1808280c701ac03487f501ea145c4ea4035801605fa012c61d00460b3c01283710b6e2f52012c00d10420b3c07880230502058c18080c5006a018c05c802480c71874167811f003e18640728b1503d900d602f8005023d008e078804f02c6002c011806b00be0194006861d19661cac00f87110c9a145c03840238c3a008c078804f059e058c01a8095003d00d60068cb31682003c040861d006a047c0a784250802193201ac61d001a0c0403182bc80470034005825b009e2084167816304e6008c01a81030d2a032a01ac00d050a096c03c81e5093a1284288833f0fc5008e0b1800d10420b3c139800b04b632cc027806b00be145c07a89b300f220ac011861d03ca241c23a80351a81002e0b1800d05320a040868069000a03ac00585f481e330dc426400b9a1e2c5a002c00b000903ae0ec88fd03a502d60068821016a0c2c00a40b5801a02d441040e984162a52073c1ef046a2082070c0e10e5e2b3c0fc8af281a708dc069882081c31cbc0f5820515b903660a680d9154e07e454540d983e2082c56e40cd922224c40d488ee815b087465c409d928a26dc0d489dc812b11cc322408b8d36244203aca23015a07a451f40418fea05cc0a08be1005a0102039c07303fa082c52340739432081450f4021820e145c010407181ea240a02dc20f15e501060f780cb0bbe01d40788203040e2952013c141004d00fe4cc899d03fa264a01ac3bf08e2024c6a64027969a1d42012c7df0c920102010c0f5009900565118a71041a26a2006c00d00422132006c00d002a013c429400d801a0b3413d8d0d0139008600a800d02d203da00ac025019a00340388021109633940ae80d9012a1e243e5846308fe037c1dd827b004a0b4c00680cd06220b5c2f2862903ce0bac0958cd3006a1bac0138691059600fc27d86b50d6e005409e872d0cf212e42da859d00b619ec039808a819b009406c8095115e025401280d905a619f43e580cd012a00941e880d91072213c45985450f110366006811a812b009416983d1019a19f400f8711012a22443de8889086e1df204ac02501b20b4c33e8415012a1eba06cc02507a2215204ac09509210336012800d00e1027e0a488fb033d00961668024802f11c400b402584f6003434b802480b713ec342813b00b604f201fc12b083a334a01bc89318ae1efa012c03702d2213401b816304f60034012878d177a1bfc599831105ae334c3e84025804a2e4401b816304f60034066809f0c1e03645de86ff17560c4416b803e81b3058c3ac403784f600da04aca53109d00fe1f78650804f00fc669402584f60034188831902d2058c01382d7109a009461980950f7d009e13d8026804b00343bf80250ead033e27788ca81532afc4b581a514fd028649b892f078e240204fc0cd0fa5027602180e0812b1ef41ab87c0804f0b8c006802681231a743d74055831a258a026caa515f606944c1403f81e61a4c3408094806f003418c402b885e028430186050df6089a014c0a306310036014800d0b4e00ac1478037007e05a45cf403f8e22212c088801f0f1230443e54037805210ca017c091013a25240d78a1c80530a74015804f0006058c01f851701ea29aa006c02b04f60f44001828f00520b841818bd508de11cc425802f001a027c01b8397008f03ac054402f805600a45ea8473109611bc16686410606187428d8003009a00fc198800d008e00bc694803101510036166864104f6019c006822101d100be015804d009e000c01f8517059a015413d833f023200bc07480d903c22ffa017c33f056202ec1174029805600bc5ea847302d2058c0ae83d100060a3c04f8003059a00ac0178bd5181e00340b1847301d619041b8821b109605a413d8029003e1e2406f89ff0316280202ec10101ce017406741078fd61d843d18c570fe100a6073802908f9027e425801f0f4e1d9440b8152805709ec083809f02c200aa083c2cd013e09ec0b486df10960a3c0848107076e11b41d183b3062a0b5c0a987b50f621eec3a787b28213041c14e8770820f214c04f86df1096027c0b486df00060a942e4803f076e145c07a873510a104060738963031625aa073c97700ba2a52071c5e70fc503765fc8c6e8157127c146400d830205fc251800d0519027e4268043109a02ac04f80dd01c3215416f87ae81bb224c07087be8157213404f829d0f5e215416f88b70dfa1bfc5d5810910a9027e17182cd1722000c13d831502c6) (ReplayFast.packedGroup 6 0x2082012c98112de07dc4a24023801a0b3c02b402184b600b200cc07314aa286c1008a428017006400688210016005c4424019808600143b88855006e02441ab40178146001400b8281050e0e8c1d980190042008c01380251186203402980290a2e236427880c712f900a6143816901460034410846d0182031c4668089128100960138005002e0a1c1d180190042008c1d9828102d2028c00688210052232440e8053004a2e7c23680c711ca154c07e897e8053159c0104027804200641d18017050e05a400688210592009c5cf8c8a804f003441082c90dbe212c0028017050e0e8c00c80210046037c1d984630502009446188dd11b6236440684f108de0a5c2e98bd50b4e17ca012c6df1096001400b828707460064010802301be0ecc14085671192207447184f1075a0484469402380721e72010c0190766005c14383a30aea1b7c4258169000a003441080230592009414082870a2e003441082c90dbe05a40518021075a34ec06080c714ce29844aa89a7069e022445e40218a2e206c0108a66804b2e7c23688c70f36236c46880df053d008e00b8287074615d4051816914ad00661d98017050e0e8c2ba82810dbe05a40518019173e0eb469d80c1018e008c5cf8517001a20845338a6112aa269c1a78089100622fa011c9571a7630ac531834f0aba157c4624019802e0a1c0068019075a154a00cc3ad00320ecc00b8287074615d413081690146003441080270862008c536853911aa230405288ce803300641d98017050e0e8c2ba828102d2028c006882108da031c01280278592353a012c43114da14e4460880b00a6255200cc3b3002e0a1c1d1857504c205a4002800d104200943cc84310f421e44052879f08da154c0a28018804b0eb400688210a6e0b2400b828702d2028c652402391ae10c429c807e803301fc3ca4017800a1b7c0b48019173e13a400b40198dbe005c3c5828f109605a405180050032008c3b3831505ae054c66587aa8047006401180050efd008e006882104c6005c1d680190e4a0a3c36f884b014605a418a82d702a6037c002800d104215ec2a9802319961f5a011c0890a7228241c489ce8043008447084f1118d008627680ce8033003441082c902d2028c52c401782d200a2005c2c90089001600587e3001a0094002829d02c610bc08f8189044e00842978636800b009400280270312005c00c8981125624b421483b31a62145c0a18ac0802f005c0608023005600940028017004e058c0068821005e06240068b350de20d1467a805c805f0624066809d016202541048963121e2a2c0ce80a714fd008e0028017004e0624006882107fa34e4017809500462f1a017c027031234e400b800d07fa0014410804104260362015c01703120034410802b005e16bc552402f82da082c5b68b0f0a4a084a015c189001a20844ee820f04122c3c0a08aa4804b031c00b400582c6005c183800d0312031400280218312015466c804d0042069c0d4897a804330bc54c4005802e0c1c0138021059e0012010c017017200340b183070312031405a4017804a0b3c006802b005e00940138071053a03e429980350702005c010808f0126058c3118b8f006604cc5ff80ed192900d601a802700560a740128071005e003407c8533104206240a080af0a4a153c2628017004100d6017802b053a009c012807105fa00d4311865f0cba147c5fc84c50656012a017c00d104200bc0598163004e00ac14e8025005e017c0068071006a06244108b350da621043fa8175002e126c5a5809b085a09bc4bb8ab9033a2bc202fc0710312003423a805f166a09542fb405f801a1254410402f805e01ac013802500e200ac14e8035009500be0b1802b004a009c0388189169a0a7401a802e809706240068821109e03d469f403583120ea428b402580560a740138189001a00d428b802507523402012c00d004a00ac0c4803517c220840818079004e0a7469c81e4806b00940c4800d04b600ac14e802703120034410804b006a017c03580f500c62a741368ae680c7018c0fe820b15dd018e55182051521017e0b1802e80bb062407a404b804a00ac14e80270312058c00688211366012c19f85df0195012e0c4806b01e900d6012802b004e003403c803500be01945ff872b078601f415b804b122e035a025c0270312003463c8023088500d60c4800d067e0dec2dc8184804b06240068821004a058c0334025801a20840c4802b005a009c14e8cbd004a00d4020c37b1a0100d60c4802b001a00b4410829d004e018c19f402b83120034408809e804f009c143802b075e00d405d805c806b003404b80348057009c0158068804f00ac143818902c600344108027005900ae143818902c60034410804b0082012c015828703120034042882b00f22dac27c81e4810b0a1c041c00d12ba2082025c28702c60aa4025831680fb046414a404b805606240068285050e058c006818901060ed412d82ad076e013c0428b41000e01f406583a5075e166408c811d02ae10ec48b83d9109611dc050804a810b0624006825b01662082041c0ad10562dac27c4069801a20840b18287086900ae143816303120a74015842f0666030a010c2c3004100ce1fc83ff06ed008600f80fe802312fc52e4005801a03e40028755061629d400282ff01460b0c00f80450e6e)) (q (ReplayFast.packedGroup 5 0x20c0278252810b276c0fb8ad881072b6c0fb89dc8027010c009407d80862baa03dc043154101d6017807395ba083c4e3402f83ee01f2002c985161a2c3c4f08ac3000a00ba038c1b1161d01861b2807a802f11d403040118022005a02dc525005100ae02d802a805f12bc017405f80360d3c01e86a302f9000605e800080b7016c103820300bb010c583405b93c2081402189d8805f0d3c268802f09ed013e36484d1033a2062024cafd041e274a01cc6a70d721a94365834f04a614e4039402f869e1c5c339815480232e3c2f0800d0146188c1718d15002214ac0e48039001e0d72008c0a305c6188c5c785e10209001658985e9161d000e001804906160014008800d050e0a0401780230e35012600280430109011e47b8068805b243c4888454800b1494002800d0092013c0164005800a000c16784c7002203240414005802200340178287098e016a001c00d000a000c0174005801a017429280030092130c262805f08e6212c002804680bf0174001800d0a4a01242618bd480bb000c0068071002203540068071005e004438d828100450046116882b001a017402180bd00ea20ac0068011050e08b402ec04301dd0046008800d045a010c27e4011801a017402f8301061a0a044158183002101d603a831280f70d3c129801b10250186025806100f500e658e865d00720fe42e6407d83f2278201ac52500f900ce02182b8801300cc01a800901550216006803f807e03ba037c043012901860328007174d016e006804312b900ae575805b13a1008602180848033037452c4003803a210c00c8287009e0034021802b0042000c6868061001500fe070822d01a900ae143800d008613fc1438043017e00aa005c00b10a1006602182870632000c0068021007e0064415806e810b2964538820b144501fe0cd8c4680fb0724006406d860e0a42015c1030055014622481aa807f014401f82030119014601f8a4304122862008c011147d010e051884d00a201f41718b9100861ebc00682cf0586214c428801f100e1c04342813f077a211c06d847100da31ba03ec0430f5e0b3c429885508ba04ac307869d025101ee184838480c3000c07d806080e712ac268819d09e901be52c8d11149900860f380208077079c01d400d801a2082030c1e700c101ae0f3825a80d3079c03d406783ce03e2032c1e71681018e0f3806e80bf079c04b405d83ce16e202bc1e70de101560f383fc80a7079c369404d83ce32c2025c1e7196501160f38d1c8083079c69a403983ce155a01bc1e7197500d60f381748067079c0b9402f83ce154a016c1e70aa900ae11c88208053079c2a740278b8e) (q (ReplayFast.packedGroup 4 0xba002c01b000e003402c801300aa0c24002801f001a00ec0358042800b003402080048047001c006805900260154184801e8037001c006805900260154184801b0046015c018801f838606cc1418189001a005c0ee81f7005e00940428083137e274c4c88003007a042c030401b801a001c02c8013003e00aa002c007001a01640098055061200cc024802f0422006c14180048067001c0068301038601ac01940438086014202bc04300c500960218024808b010c069403f808624b201ac043125500ae1648884800f010c006802b008a001c01a803e80a7080402e402b808600ac006404f80860384006404b840a03a2024c04300ea0aca00cc0430031009e02180270c3a307c1bd871a808f02f4021871a8073010c27f403780861c6c226844f014e031c06480e2805b010c38d80650102012c23a861d005a082447c80468037005c006801b042201ca00dc00d000a015c1868098800b00340248005010e083c0388984800b003401b801b041e014c0024017801a06240e381b30386005c02480370036083c4c28b0d161e017c561401b93b627844ee8945137e12d41a7801b007a13443374037801a00dc10789db13ba25144df803d007201fa01bc985000a042c01b8a10802f003400184c706ca013c00b805a809f010c0128ad91562) (ReplayFast.packedGroup 3 0x1d108600440018005000600340008079039212740264001801a001c000804f000f08b4001c013000e0b8c6378b1d0bc60304004804500060e641f84009850e003459380c90732000c00a4007801a00240038003004e11d44158016800f004c06080068013004c00680190012008405e806e8013004c00682870502019c0058525105601940048037001e02040364019801a011c00c4013801a00e40094017802e00b401f4017804e01a401680348027004c00b805300f5005e0258d2e802701f40258af2801301dc014400780de0032002c005000e00240064007800e003402c801306120a0c01180170082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18697 : (runProg 6 (evenMask 217) (s18697,get4 s18697 0) p18697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h27 h64 h72 h78 h87 h90 h91 h93 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4421 u26 26) u27 27) u90 90) u91 91)
  have u81 := (R (R (R (R Z4422 u26 26) u27 27) u90 90) u91 91)
  have u33 := (R (R (R (R Z4423 u26 26) u27 27) u90 90) u91 91)
  have u97 := (R (R (R (R Z4424 u26 26) u27 27) u90 90) u91 91)
  have u14 := (R (R (R (R (R Z5115 u26 26) u27 27) u78 78) u90 90) u91 91)
  have good : Claims4 f s18697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5378,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,(R (R Z7214 u64 64) u128 128),Z1108,Z1108⟩,(R u107 Z2237 107),(R Z3099 u128 128)⟩,⟨⟨(R u65 Z237 65),(R (R Z5643 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u72 Z1244 72),Z7411,(R u72 Z1244 72),(R u72 Z1244 72)⟩,(R u109 (R u107 Z2409 107) 109),Z3434⟩,⟨⟨(R u107 Z551 107),(R (R Z6230 u64 64) u128 128),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1656,(R (R Z7781 u64 64) u128 128),Z1656,Z1656⟩,Z2663,Z3759⟩,⟨⟨(R (R (R Z984 u81 81) u87 87) u91 91),(R (R Z6855 u64 64) u128 128),(R (R (R Z984 u81 81) u87 87) u91 91),(R (R (R Z984 u81 81) u87 87) u91 91)⟩,Z1988,Z2847,(R (R Z4990 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5431 u26 26) u27 27) u90 90) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1131,(R Z7305 u16 16),Z1131,Z1131⟩,(R u107 Z2270 107),(R u109 Z3145 109)⟩,⟨⟨(R u72 Z331 72),(R (R Z5688 u27 27) u91 91),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R Z1460 u90 90) u91 91),(R (R Z7460 u64 64) u128 128),(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,(R u113 Z2511 113),Z3495⟩,⟨⟨Z613,Z6476,Z613,Z613⟩,(R Z1754 u33 33),(R u113 Z2712 113),Z3827⟩,⟨⟨Z1001,(R Z6925 u16 16),Z1001,Z1001⟩,(R u104 Z2083 104),(R u113 Z2928 113),Z5056⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5506,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1152 23),(R Z7333 u16 16),(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u45 Z2311 45),(R Z3206 u128 128)⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z5794,(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨(R u93 Z1517 93),(R (R Z7538 u64 64) u128 128),(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u113 Z2552 113),Z3617⟩,⟨⟨(R (R u14 Z697 14) u16 16),Z6722,(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,(R u107 Z1815 107),Z2769,Z3868⟩,⟨⟨Z1025,Z6959,Z1025,Z1025⟩,(R u109 (R u107 Z2140 107) 109),Z2984,(R (R Z5246 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5619 u26 26) u90 90),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1201,(R Z7380 u16 16),Z1201,Z1201⟩,(R u45 Z2335 45),(R Z3262 u128 128)⟩,⟨⟨(R u14 Z477 14),Z5869,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1601 93),Z7647,(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u113 Z2616 113),Z3677⟩,⟨⟨Z813,Z6788,Z813,Z813⟩,(R u45 Z1898 45),Z2801,(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7033 u64 64) u128 128),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u43 Z2214 43),(R u107 Z3037 107),(R (R Z5314 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5394,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1112,Z7234,Z1112,Z1112⟩,(R u107 Z2241 107),(R Z3103 u128 128)⟩,⟨⟨(R u14 Z267 14),(R (R Z5647 u26 26) u90 90),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1249 u87 87),Z7419,(R Z1249 u87 87),(R Z1249 u87 87)⟩,Z2435,Z3455⟩,⟨⟨Z573,Z6316,Z573,Z573⟩,⟨Z1663,(R (R Z7795 u64 64) u128 128),Z1663,Z1663⟩,Z2671,Z3763⟩,⟨⟨Z989,(R Z6885 u16 16),Z989,Z989⟩,(R Z2018 u40 40),(R (R Z2865 u40 40) u64 64),(R (R Z4997 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5437 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,(R Z7310 u16 16),Z1138,Z1138⟩,(R u107 Z2275 107),Z3158⟩,⟨⟨(R u72 Z381 72),(R (R Z5693 u27 27) u91 91),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u93 Z1494 93),(R (R Z7488 u64 64) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2522,Z3517⟩,⟨⟨Z617,Z6588,Z617,Z617⟩,Z1772,(R u113 Z2719 113),Z3842⟩,⟨⟨Z1005,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1005,Z1005⟩,(R u104 (R u72 Z2088 72) 104),Z2947,Z5205⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z5591 u26 26) u27 27) u90 90) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1156 23),(R Z7340 u16 16),(R u23 Z1156 23),(R u23 Z1156 23)⟩,(R u109 Z2316 109),(R Z3210 u128 128)⟩,⟨⟨(R u104 (R u72 Z399 72) 104),Z5813,(R u104 (R u72 Z399 72) 104),(R u104 (R u72 Z399 72) 104)⟩,⟨(R u14 Z1539 14),Z7571,(R u14 Z1539 14),(R u14 Z1539 14)⟩,(R u113 Z2556 113),Z3632⟩,⟨⟨(R Z748 u16 16),(R Z6764 u16 16),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1837,Z2778,Z3878⟩,⟨⟨Z1029,Z6972,Z1029,Z1029⟩,Z2176,(R Z2995 u90 90),(R (R Z5252 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R Z5624 u26 26) u90 90),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u23 Z1206 23),(R Z7390 u16 16),(R u23 Z1206 23),(R u23 Z1206 23)⟩,(R u45 (R u14 Z2339 14) 45),Z3325⟩,⟨⟨(R Z507 u78 78),Z5976,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1623 u87 87) u91 91),Z7656,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,Z2633,Z3686⟩,⟨⟨(R u72 Z823 72),Z6801,(R u72 Z823 72),(R u72 Z823 72)⟩,Z1962,Z2815,(R (R Z4953 u26 26) u90 90)⟩,⟨⟨Z1096,(R Z7056 u16 16),Z1096,Z1096⟩,(R u43 Z2223 43),Z3067,(R (R Z5346 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5404,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1122,(R (R Z7289 u64 64) u128 128),Z1122,Z1122⟩,(R u43 Z2246 43),(R u45 Z3113 45)⟩,⟨⟨(R u72 Z285 72),(R (R Z5651 u26 26) u90 90),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1430,Z7429,Z1430,Z1430⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3462⟩,⟨⟨(R Z588 u16 16),(R (R Z6348 u64 64) u128 128),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1673 u128 128),(R (R Z7848 u64 64) u128 128),(R Z1673 u128 128),(R Z1673 u128 128)⟩,Z2676,Z3773⟩,⟨⟨Z993,(R (R Z6916 u64 64) u128 128),Z993,Z993⟩,(R u104 Z2025 104),Z2870,Z5027⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5441 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1143,(R Z7320 u16 16),Z1143,Z1143⟩,Z2294,(R Z3180 u64 64)⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R Z5700 u27 27) u91 91),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u93 Z1503 93),(R (R Z7500 u64 64) u128 128),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u49 Z2526 49),Z3553⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6688 u64 64) u128 128),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R Z1778 u97 97),Z2734,Z3854⟩,⟨⟨Z1009,Z6937,Z1009,Z1009⟩,(R u104 Z2092 104),Z2958,(R (R Z5238 u26 26) u90 90)⟩⟩,⟨⟨⟨Z156,(R (R (R (R Z5595 u26 26) u27 27) u90 90) u91 91),Z156,Z156⟩,⟨(R u23 Z1161 23),(R Z7360 u16 16),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u109 Z2325 109),(R Z3235 u64 64)⟩,⟨⟨(R u65 Z437 65),Z5833,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1554 93),Z7600,(R u93 Z1554 93),(R u93 Z1554 93)⟩,(R u49 Z2579 49),Z3641⟩,⟨⟨Z774,(R Z6774 u16 16),Z774,Z774⟩,(R Z1858 u40 40),Z2783,Z3882⟩,⟨⟨Z1035,(R (R Z6981 u64 64) u128 128),Z1035,Z1035⟩,Z2201,Z2999,(R (R Z5256 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5629 u26 26) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1216,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1216,Z1216⟩,(R u109 Z2360 109),Z3353⟩,⟨⟨Z512,Z6044,Z512,Z512⟩,⟨Z1630,(R (R Z7681 u64 64) u128 128),Z1630,Z1630⟩,Z2648,Z3712⟩,⟨⟨(R Z906 u17 17),Z6819,(R Z906 u17 17),(R Z906 u17 17)⟩,(R Z1969 u40 40),(R Z2835 u87 87),(R (R (R (R Z4979 u26 26) u27 27) u90 90) u91 91)⟩,⟨⟨Z1100,(R Z7175 u16 16),Z1100,Z1100⟩,(R u107 Z2227 107),(R Z3075 u64 64),(R (R Z5351 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5412,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,(R Z7295 u16 16),Z1127,Z1127⟩,(R u43 Z2250 43),(R u109 Z3137 109)⟩,⟨⟨Z300,(R (R Z5682 u27 27) u91 91),Z300,Z300⟩,⟨Z1456,(R (R Z7452 u64 64) u128 128),Z1456,Z1456⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3467⟩,⟨⟨Z605,Z6404,Z605,Z605⟩,(R Z1677 u128 128),Z2680,Z3800⟩,⟨⟨Z997,(R Z6920 u16 16),Z997,Z997⟩,(R u104 (R u72 Z2079 72) 104),(R u104 Z2878 104),Z5040⟩⟩,⟨⟨⟨Z88,(R (R Z5451 u27 27) u91 91),Z88,Z88⟩,⟨Z1147,(R Z7327 u16 16),Z1147,Z1147⟩,(R u45 Z2306 45),Z3189⟩,⟨⟨(R u72 Z391 72),(R (R Z5706 u27 27) u91 91),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u93 Z1513 93),(R (R Z7511 u64 64) u128 128),(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R u49 Z2530 49),Z3613⟩,⟨⟨(R (R u14 Z692 14) u16 16),(R (R Z6712 u64 64) u128 128),(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,(R Z1782 u97 97),Z2750,Z3860⟩,⟨⟨Z1019,Z6947,Z1019,Z1019⟩,(R u104 Z2096 104),Z2973,(R (R Z5242 u26 26) u90 90)⟩⟩,⟨⟨⟨Z165,(R (R Z5612 u26 26) u90 90),Z165,Z165⟩,⟨(R u23 Z1165 23),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R u45 Z2331 45),Z3255⟩,⟨⟨Z455,Z5847,Z455,Z455⟩,⟨(R u23 Z1580 23),(R (R Z7617 u64 64) u128 128),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2604 113),Z3656⟩,⟨⟨Z809,Z6779,Z809,Z809⟩,(R u104 Z1875 104),Z2787,(R (R Z4925 u27 27) u91 91)⟩,⟨⟨Z1040,(R (R Z7008 u64 64) u128 128),Z1040,Z1040⟩,Z2205,(R Z3021 u27 27),Z5295⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5636 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u72 Z1239 72),Z7401,(R u72 Z1239 72),(R u72 Z1239 72)⟩,(R u45 (R u43 Z2383 43) 45),Z3378⟩,⟨⟨(R u43 Z530 43),(R (R Z6100 u64 64) u128 128),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7740 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2653,Z3733⟩,⟨⟨(R (R Z933 u81 81) u90 90),Z6843,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,(R u104 Z1983 104),(R Z2839 u87 87),(R (R Z4986 u26 26) u90 90)⟩,⟨⟨Z1104,(R Z7184 u16 16),Z1104,Z1104⟩,(R u107 Z2233 107),Z3080,(R (R Z5358 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5382,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1109,(R (R Z7226 u64 64) u128 128),Z1109,Z1109⟩,(R u107 Z2238 107),(R Z3100 u128 128)⟩,⟨⟨(R u65 Z239 65),(R (R Z5644 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1245,Z7414,Z1245,Z1245⟩,(R u109 (R u107 Z2419 107) 109),Z3451⟩,⟨⟨(R u107 Z556 107),(R Z6276 u16 16),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1657,Z7787,Z1657,Z1657⟩,Z2665,Z3760⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z6877 u64 64) u128 128),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,Z1989,Z2853,(R (R Z4993 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5433 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1132,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1132,Z1132⟩,(R u107 Z2271 107),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u72 Z335 72),(R (R Z5690 u27 27) u91 91),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R Z1462 u90 90) u91 91),Z7479,(R (R Z1462 u90 90) u91 91),(R (R Z1462 u90 90) u91 91)⟩,(R u113 Z2512 113),Z3498⟩,⟨⟨Z614,Z6480,Z614,Z614⟩,(R Z1755 u33 33),(R u113 Z2713 113),Z3829⟩,⟨⟨Z1002,(R Z6927 u16 16),Z1002,Z1002⟩,(R u104 (R u72 Z2084 72) 104),(R u113 Z2937 113),(R (R Z5195 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z5588 u26 26) u27 27) u90 90) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1153 23),(R Z7334 u16 16),(R u23 Z1153 23),(R u23 Z1153 23)⟩,(R u45 Z2312 45),(R Z3207 u128 128)⟩,⟨⟨(R u72 Z396 72),Z5798,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1519,(R (R Z7563 u64 64) u128 128),Z1519,Z1519⟩,(R u113 Z2553 113),Z3618⟩,⟨⟨Z724,Z6726,Z724,Z724⟩,(R u107 Z1818 107),Z2771,Z3873⟩,⟨⟨Z1026,Z6962,Z1026,Z1026⟩,(R u109 (R u107 Z2141 107) 109),Z2986,(R (R Z5249 u27 27) u91 91)⟩⟩,⟨⟨⟨Z176,(R (R Z5621 u26 26) u90 90),Z176,Z176⟩,⟨(R u23 Z1202 23),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u23 Z1202 23),(R u23 Z1202 23)⟩,(R u45 (R u14 Z2336 14) 45),Z3263⟩,⟨⟨Z489,Z5870,Z489,Z489⟩,⟨(R u93 Z1602 93),(R (R Z7651 u64 64) u128 128),(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u113 Z2617 113),Z3680⟩,⟨⟨(R u72 Z820 72),(R (R Z6792 u64 64) u128 128),(R u72 Z820 72),(R u72 Z820 72)⟩,(R Z1939 u97 97),(R u23 Z2802 23),(R (R Z4940 u27 27) u91 91)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7052 u64 64) u128 128),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u43 Z2218 43),(R u107 Z3042 107),(R (R (R (R Z5340 u26 26) u27 27) u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5395,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1113,(R (R Z7237 u64 64) u128 128),Z1113,Z1113⟩,(R u43 Z2243 43),(R Z3104 u128 128)⟩,⟨⟨(R Z270 u8 8),(R (R Z5648 u26 26) u90 90),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R (R (R Z1276 u17 17) u26 26) u27 27) u29 29),(R (R Z7422 u64 64) u128 128),(R (R (R (R Z1276 u17 17) u26 26) u27 27) u29 29),(R (R (R (R Z1276 u17 17) u26 26) u27 27) u29 29)⟩,(R (R Z2456 u40 40) u64 64),Z3456⟩,⟨⟨Z579,Z6332,Z579,Z579⟩,⟨Z1665,(R (R Z7796 u64 64) u128 128),Z1665,Z1665⟩,Z2672,Z3764⟩,⟨⟨Z990,(R Z6901 u16 16),Z990,Z990⟩,(R Z2020 u40 40),(R (R Z2866 u40 40) u64 64),(R (R Z4999 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5438 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,(R Z7316 u16 16),Z1139,Z1139⟩,(R u107 Z2276 107),Z3165⟩,⟨⟨(R u72 Z382 72),(R (R Z5697 u27 27) u91 91),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 Z1495 93),Z7489,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2523 49),Z3540⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z6598 u64 64) u128 128),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,Z1774,(R u113 Z2720 113),Z3843⟩,⟨⟨Z1006,Z6932,Z1006,Z1006⟩,(R u104 Z2089 104),Z2949,Z5206⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z5592 u26 26) u27 27) u90 90) u91 91),Z139,Z139⟩,⟨(R u23 Z1158 23),(R Z7341 u16 16),(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u109 Z2317 109),Z3211⟩,⟨⟨(R u72 Z400 72),Z5814,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R (R Z1541 u26 26) u29 29),Z7573,(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,(R u113 Z2557 113),Z3633⟩,⟨⟨(R Z749 u16 16),(R Z6765 u16 16),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1841,Z2780,Z3879⟩,⟨⟨Z1030,Z6973,Z1030,Z1030⟩,Z2177,(R Z2996 u90 90),(R (R Z5253 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z5626 u26 26) u90 90),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u23 Z1208 23),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u23 Z1208 23),(R u23 Z1208 23)⟩,(R u109 Z2356 109),Z3337⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z5984,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1625,(R (R Z7659 u64 64) u128 128),Z1625,Z1625⟩,Z2645,Z3707⟩,⟨⟨(R Z826 u78 78),(R (R Z6805 u64 64) u128 128),(R Z826 u78 78),(R Z826 u78 78)⟩,(R Z1964 u40 40),Z2818,(R (R Z4954 u27 27) u91 91)⟩,⟨⟨Z1097,Z7085,Z1097,Z1097⟩,(R u43 Z2224 43),Z3068,(R (R Z5347 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5405,Z35,Z35⟩,⟨Z1124,(R (R Z7291 u64 64) u128 128),Z1124,Z1124⟩,(R u43 Z2247 43),(R u45 Z3117 45)⟩,⟨⟨(R u72 Z286 72),(R (R Z5652 u26 26) u90 90),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1431,Z7430,Z1431,Z1431⟩,(R Z2484 u128 128),Z3463⟩,⟨⟨(R Z590 u16 16),Z6352,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1674 u128 128),(R (R Z7851 u64 64) u128 128),(R Z1674 u128 128),(R Z1674 u128 128)⟩,Z2677,Z3793⟩,⟨⟨Z994,(R Z6917 u16 16),Z994,Z994⟩,(R u104 Z2032 104),(R u104 Z2872 104),Z5032⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5442 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1144,(R Z7322 u16 16),Z1144,Z1144⟩,(R u45 Z2299 45),(R Z3181 u64 64)⟩,⟨⟨(R u72 Z387 72),(R (R Z5701 u27 27) u91 91),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u93 Z1506 93),Z7502,(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u49 Z2527 49),Z3599⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6700 u64 64) u128 128),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R Z1779 u97 97),Z2742,Z3855⟩,⟨⟨Z1016,Z6941,Z1016,Z1016⟩,(R u104 (R u72 Z2093 72) 104),Z2963,(R (R Z5239 u26 26) u90 90)⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z5596 u26 26) u27 27) u90 90) u91 91),Z161,Z161⟩,⟨(R u23 Z1162 23),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u109 Z2327 109),(R Z3236 u64 64)⟩,⟨⟨(R u65 Z440 65),Z5834,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1560,Z7601,Z1560,Z1560⟩,(R u49 Z2586 49),Z3649⟩,⟨⟨Z775,(R Z6775 u16 16),Z775,Z775⟩,(R Z1862 u40 40),Z2784,Z3884⟩,⟨⟨Z1036,(R (R Z7000 u64 64) u128 128),Z1036,Z1036⟩,Z2202,(R u43 Z3005 43),(R (R Z5257 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5630 u26 26) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1219,(R (R (R Z7396 u16 16) u64 64) u128 128),Z1219,Z1219⟩,(R u109 Z2361 109),Z3357⟩,⟨⟨(R u43 Z519 43),Z6056,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1636,(R (R Z7684 u64 64) u128 128),Z1636,Z1636⟩,Z2650,Z3713⟩,⟨⟨(R (R Z930 u81 81) u90 90),Z6820,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,(R u104 Z1970 104),(R Z2836 u87 87),(R (R Z4982 u26 26) u90 90)⟩,⟨⟨Z1101,(R Z7176 u16 16),Z1101,Z1101⟩,(R u107 Z2228 107),Z3076,(R (R Z5354 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5413,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,(R Z7298 u16 16),Z1128,Z1128⟩,(R u43 Z2251 43),(R u109 Z3139 109)⟩,⟨⟨Z315,(R (R Z5684 u27 27) u91 91),Z315,Z315⟩,⟨Z1457,Z7454,Z1457,Z1457⟩,(R u113 Z2506 113),Z3488⟩,⟨⟨Z608,Z6440,Z608,Z608⟩,Z1731,(R u49 Z2682 49),Z3810⟩,⟨⟨Z998,(R Z6922 u16 16),Z998,Z998⟩,(R u104 Z2080 104),(R Z2888 u128 128),Z5052⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5453 u27 27) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1149 23),(R Z7328 u16 16),(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u45 Z2307 45),Z3201⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R Z5707 u27 27) u91 91),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u93 Z1514 93),Z7522,(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u113 Z2549 113),Z3614⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z6715 u16 16),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,Z1784,Z2754,Z3861⟩,⟨⟨Z1021,Z6950,Z1021,Z1021⟩,(R u45 (R u43 Z2103 43) 45),Z2975,(R (R Z5243 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z5613 u26 26) u90 90),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u23 Z1167 23),(R Z7374 u16 16),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u45 Z2332 45),(R Z3258 u128 128)⟩,⟨⟨Z459,Z5848,Z459,Z459⟩,⟨(R u23 Z1581 23),(R (R Z7626 u64 64) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u113 Z2605 113),Z3671⟩,⟨⟨Z810,Z6780,Z810,Z810⟩,(R u104 Z1880 104),Z2795,Z4932⟩,⟨⟨Z1041,(R (R Z7021 u64 64) u128 128),Z1041,Z1041⟩,Z2206,(R u107 Z3028 107),Z5300⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5638 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u72 Z1241 72),Z7402,(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u45 (R u43 Z2393 43) 45),Z3403⟩,⟨⟨(R u107 Z542 107),Z6120,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z7762 u64 64) u128 128),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,Z2654,Z3735⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z6847 u64 64) u128 128),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,(R u104 Z1985 104),Z2840,(R (R Z4987 u26 26) u90 90)⟩,⟨⟨Z1105,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1105,Z1105⟩,(R u107 Z2234 107),Z3082,(R (R Z5359 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5388,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1110,Z7229,Z1110,Z1110⟩,(R u107 Z2239 107),(R Z3101 u128 128)⟩,⟨⟨Z247,(R (R Z5645 u26 26) u90 90),Z247,Z247⟩,⟨(R u72 Z1246 72),Z7416,(R u72 Z1246 72),(R u72 Z1246 72)⟩,(R u109 (R u107 Z2420 107) 109),Z3452⟩,⟨⟨(R Z559 u91 91),Z6296,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1659,(R (R Z7790 u64 64) u128 128),Z1659,Z1659⟩,Z2666,Z3761⟩,⟨⟨(R (R Z986 u81 81) u91 91),(R (R Z6880 u64 64) u128 128),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,Z1994,(R Z2862 u64 64),(R (R Z4994 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5435 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1134,(R Z7307 u16 16),Z1134,Z1134⟩,(R u107 Z2272 107),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z352 u87 87),(R (R Z5691 u27 27) u91 91),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1463 u90 90) u91 91),(R (R Z7482 u64 64) u128 128),(R (R Z1463 u90 90) u91 91),(R (R Z1463 u90 90) u91 91)⟩,(R u113 Z2515 113),Z3500⟩,⟨⟨Z615,Z6484,Z615,Z615⟩,Z1768,(R u113 Z2714 113),Z3830⟩,⟨⟨Z1003,(R Z6928 u16 16),Z1003,Z1003⟩,(R u104 (R u72 Z2085 72) 104),Z2942,(R (R Z5196 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z5589 u26 26) u27 27) u90 90) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1154 23),(R Z7338 u16 16),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u109 Z2313 109),(R Z3208 u128 128)⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z5801,(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨(R u14 Z1533 14),(R (R Z7566 u64 64) u128 128),(R u14 Z1533 14),(R u14 Z1533 14)⟩,(R u113 Z2554 113),Z3619⟩,⟨⟨(R Z746 u16 16),(R (R Z6730 u64 64) u128 128),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u107 Z1819 107),Z2774,Z3874⟩,⟨⟨Z1027,Z6967,Z1027,Z1027⟩,Z2155,Z2989,(R (R Z5250 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z5622 u26 26) u90 90),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u23 Z1203 23),(R Z7388 u16 16),(R u23 Z1203 23),(R u23 Z1203 23)⟩,(R u45 Z2337 45),Z3317⟩,⟨⟨Z500,Z5871,Z500,Z500⟩,⟨Z1608,Z7653,Z1608,Z1608⟩,Z2626,Z3683⟩,⟨⟨(R u72 Z821 72),Z6794,(R u72 Z821 72),(R u72 Z821 72)⟩,Z1943,Z2804,Z4947⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R Z7054 u16 16),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,(R u43 Z2221 43),Z3052,(R (R Z5343 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5399,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R (R Z7264 u64 64) u128 128),Z1114,Z1114⟩,(R u43 Z2244 43),Z3105⟩,⟨⟨(R u72 Z276 72),(R (R Z5649 u26 26) u90 90),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R (R (R Z1304 u81 81) u90 90) u91 91),Z7424,(R (R (R Z1304 u81 81) u90 90) u91 91),(R (R (R Z1304 u81 81) u90 90) u91 91)⟩,(R (R Z2458 u16 16) u64 64),Z3458⟩,⟨⟨(R Z586 u16 16),Z6336,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1668,(R (R Z7829 u64 64) u128 128),Z1668,Z1668⟩,Z2674,Z3765⟩,⟨⟨Z991,Z6902,Z991,Z991⟩,(R Z2021 u40 40),Z2867,(R (R Z5000 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5439 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,(R Z7318 u16 16),Z1140,Z1140⟩,(R u107 Z2277 107),Z3176⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R (R Z5698 u27 27) u91 91),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u93 Z1500 93),Z7491,(R u93 Z1500 93),(R u93 Z1500 93)⟩,(R u49 Z2524 49),Z3546⟩,⟨⟨(R u109 Z657 109),(R (R Z6600 u64 64) u128 128),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1775,(R u113 Z2725 113),Z3845⟩,⟨⟨Z1007,Z6933,Z1007,Z1007⟩,(R u104 (R u72 Z2090 72) 104),Z2952,(R (R Z5210 u27 27) u91 91)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5593 u26 26) u27 27) u90 90) u91 91),Z141,Z141⟩,⟨(R u23 Z1159 23),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u109 Z2320 109),(R Z3232 u64 64)⟩,⟨⟨Z429,Z5819,Z429,Z429⟩,⟨(R u93 Z1547 93),Z7574,(R u93 Z1547 93),(R u93 Z1547 93)⟩,(R u113 Z2558 113),Z3637⟩,⟨⟨Z772,(R Z6766 u16 16),Z772,Z772⟩,Z1847,Z2781,Z3880⟩,⟨⟨Z1031,Z6977,Z1031,Z1031⟩,Z2178,(R Z2997 u90 90),(R (R Z5254 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z5627 u26 26) u90 90),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u23 Z1210 23),(R Z7392 u16 16),(R u23 Z1210 23),(R u23 Z1210 23)⟩,(R u109 Z2357 109),Z3351⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z6012,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1626,(R (R Z7672 u64 64) u128 128),Z1626,Z1626⟩,Z2646,Z3708⟩,⟨⟨Z883,Z6806,Z883,Z883⟩,(R Z1965 u40 40),Z2821,Z4960⟩,⟨⟨Z1098,Z7098,Z1098,Z1098⟩,(R u43 Z2225 43),(R Z3073 u64 64),(R (R Z5348 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5409,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1125,(R Z7293 u16 16),Z1125,Z1125⟩,(R u43 Z2248 43),(R u45 Z3119 45)⟩,⟨⟨(R u72 Z289 72),(R (R Z5678 u27 27) u91 91),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1432,(R (R Z7433 u64 64) u128 128),Z1432,Z1432⟩,(R u49 Z2490 49),Z3464⟩,⟨⟨(R Z591 u16 16),Z6356,(R Z591 u16 16),(R Z591 u16 16)⟩,(R Z1675 u128 128),Z2678,Z3794⟩,⟨⟨Z995,(R Z6918 u16 16),Z995,Z995⟩,Z2038,Z2873,Z5034⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5445 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1145,(R Z7323 u16 16),Z1145,Z1145⟩,(R u45 Z2300 45),(R Z3182 u64 64)⟩,⟨⟨(R u104 (R u72 Z388 72) 104),(R (R Z5702 u27 27) u91 91),(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨(R u93 Z1507 93),Z7503,(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u49 Z2528 49),Z3601⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6708 u64 64) u128 128),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R Z1780 u97 97),Z2748,Z3858⟩,⟨⟨Z1017,Z6942,Z1017,Z1017⟩,(R u104 (R u72 Z2094 72) 104),(R Z2968 u26 26),(R (R Z5240 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R (R Z5597 u26 26) u27 27) u90 90) u91 91),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u23 Z1163 23),(R Z7366 u16 16),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u109 Z2328 109),Z3237⟩,⟨⟨(R u65 Z446 65),Z5835,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1571 u78 78) u90 90),Z7602,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,(R u113 Z2602 113),Z3653⟩,⟨⟨Z776,(R Z6776 u16 16),Z776,Z776⟩,(R Z1863 u40 40),Z2785,Z3885⟩,⟨⟨Z1037,Z7004,Z1037,Z1037⟩,Z2203,(R u43 Z3011 43),Z5289⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5631 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1227 u8 8),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u109 Z2363 109),Z3359⟩,⟨⟨(R u43 Z521 43),Z6068,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z7686 u64 64) u128 128),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,Z2651,Z3716⟩,⟨⟨(R (R Z931 u81 81) u90 90),Z6824,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,Z1975,(R Z2837 u87 87),(R (R Z4983 u26 26) u90 90)⟩,⟨⟨Z1102,(R Z7178 u16 16),Z1102,Z1102⟩,(R u107 Z2229 107),(R Z3077 u64 64),(R (R Z5355 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5414,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R Z7302 u16 16),Z1129,Z1129⟩,(R u43 Z2252 43),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u23 Z320 23),(R (R Z5685 u27 27) u91 91),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1458,Z7456,Z1458,Z1458⟩,(R u113 Z2507 113),Z3489⟩,⟨⟨Z611,(R (R Z6448 u64 64) u128 128),Z611,Z611⟩,Z1742,(R u49 Z2687 49),Z3823⟩,⟨⟨Z999,(R Z6923 u16 16),Z999,Z999⟩,(R u104 Z2081 104),(R u49 Z2898 49),Z5053⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5494,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1150 23),(R Z7330 u16 16),(R u23 Z1150 23),(R u23 Z1150 23)⟩,(R u45 Z2309 45),Z3202⟩,⟨⟨(R u72 Z393 72),Z5792,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u93 Z1515 93),Z7526,(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R u113 Z2550 113),Z3615⟩,⟨⟨(R (R u14 Z694 14) u16 16),Z6717,(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,(R u43 Z1789 43),Z2756,Z3863⟩,⟨⟨Z1022,Z6954,Z1022,Z1022⟩,(R u45 (R u43 Z2115 43) 45),Z2978,(R (R Z5244 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z5616 u26 26) u90 90),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u23 Z1168 23),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u45 (R u14 Z2333 14) 45),(R Z3260 u128 128)⟩,⟨⟨(R u14 Z460 14),Z5849,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1582,(R (R Z7629 u64 64) u128 128),Z1582,Z1582⟩,(R u113 Z2613 113),Z3672⟩,⟨⟨(R u72 Z811 72),Z6781,(R u72 Z811 72),(R u72 Z811 72)⟩,Z1887,(R u23 Z2796 23),Z4933⟩,⟨⟨Z1042,(R (R Z7030 u64 64) u128 128),Z1042,Z1042⟩,(R u43 Z2212 43),(R u107 Z3031 107),Z5307⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5639 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1242,Z7406,Z1242,Z1242⟩,(R u45 (R u43 Z2394 43) 45),Z3432⟩,⟨⟨(R u107 Z545 107),Z6124,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1652,(R (R Z7765 u64 64) u128 128),Z1652,Z1652⟩,Z2659,Z3756⟩,⟨⟨(R (R Z960 u17 17) u27 27),Z6851,(R (R Z960 u17 17) u27 27),(R (R Z960 u17 17) u27 27)⟩,Z1986,Z2841,(R (R Z4988 u26 26) u90 90)⟩,⟨⟨Z1106,Z7190,Z1106,Z1106⟩,(R u107 Z2235 107),Z3093,(R (R Z5360 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5393,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1111,Z7233,Z1111,Z1111⟩,(R u107 Z2240 107),Z3102⟩,⟨⟨(R u14 Z256 14),(R (R Z5646 u26 26) u90 90),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u72 Z1247 72),Z7418,(R u72 Z1247 72),(R u72 Z1247 72)⟩,(R u109 (R u107 Z2421 107) 109),Z3454⟩,⟨⟨Z565,Z6304,Z565,Z565⟩,⟨Z1662,(R (R Z7793 u64 64) u128 128),Z1662,Z1662⟩,Z2669,Z3762⟩,⟨⟨(R (R (R Z988 u81 81) u87 87) u91 91),(R (R Z6883 u64 64) u128 128),(R (R (R Z988 u81 81) u87 87) u91 91),(R (R (R Z988 u81 81) u87 87) u91 91)⟩,(R Z2017 u40 40),(R (R Z2864 u40 40) u64 64),(R (R Z4995 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5436 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1136,(R Z7308 u16 16),Z1136,Z1136⟩,(R u107 Z2274 107),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u72 Z380 72),(R (R Z5692 u27 27) u91 91),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1493 93),(R (R Z7485 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3506⟩,⟨⟨Z616,(R (R Z6492 u64 64) u128 128),Z616,Z616⟩,Z1771,(R u113 Z2718 113),Z3831⟩,⟨⟨Z1004,(R Z6929 u16 16),Z1004,Z1004⟩,(R u104 Z2086 104),Z2946,Z5203⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z5590 u26 26) u27 27) u90 90) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1155 23),(R Z7339 u16 16),(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u109 Z2314 109),Z3209⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z5812,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨(R u14 Z1535 14),Z7569,(R u14 Z1535 14),(R u14 Z1535 14)⟩,(R u113 Z2555 113),Z3620⟩,⟨⟨(R Z747 u16 16),(R Z6732 u16 16),(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1833 u97 97),Z2775,Z3875⟩,⟨⟨Z1028,(R (R Z6970 u64 64) u128 128),Z1028,Z1028⟩,Z2175,(R Z2994 u90 90),(R (R Z5251 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z5623 u26 26) u90 90),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u23 Z1205 23),(R Z7389 u16 16),(R u23 Z1205 23),(R u23 Z1205 23)⟩,(R u45 (R u14 Z2338 14) 45),Z3319⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z5972,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u93 Z1614 93),Z7655,(R u93 Z1614 93),(R u93 Z1614 93)⟩,Z2628,Z3684⟩,⟨⟨Z822,Z6796,Z822,Z822⟩,Z1950,(R u23 Z2807 23),Z4950⟩,⟨⟨Z1095,(R Z7055 u16 16),Z1095,Z1095⟩,(R u43 Z2222 43),Z3056,(R (R Z5344 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5400,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1115,(R (R Z7286 u64 64) u128 128),Z1115,Z1115⟩,(R u43 Z2245 43),(R u45 Z3108 45)⟩,⟨⟨(R u72 Z277 72),(R (R Z5650 u26 26) u90 90),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1413,Z7425,Z1413,Z1413⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3460⟩,⟨⟨(R Z587 u16 16),(R (R Z6346 u64 64) u128 128),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1672,(R (R Z7845 u64 64) u128 128),Z1672,Z1672⟩,Z2675,Z3771⟩,⟨⟨Z992,Z6905,Z992,Z992⟩,Z2022,(R u104 Z2869 104),(R (R Z5001 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5440 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1142,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1142,Z1142⟩,(R u107 Z2278 107),(R Z3179 u64 64)⟩,⟨⟨(R u72 Z384 72),(R (R Z5699 u27 27) u91 91),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u93 Z1501 93),Z7492,(R u93 Z1501 93),(R u93 Z1501 93)⟩,(R u49 Z2525 49),Z3547⟩,⟨⟨(R u109 Z659 109),(R (R Z6650 u64 64) u128 128),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1777,(R u113 Z2726 113),Z3847⟩,⟨⟨Z1008,Z6934,Z1008,Z1008⟩,(R u104 (R u72 Z2091 72) 104),Z2957,(R (R (R (R Z5235 u26 26) u27 27) u90 90) u91 91)⟩⟩,⟨⟨⟨Z150,(R (R (R (R Z5594 u26 26) u27 27) u90 90) u91 91),Z150,Z150⟩,⟨(R u23 Z1160 23),(R Z7358 u16 16),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u109 Z2323 109),(R Z3234 u64 64)⟩,⟨⟨(R u65 Z434 65),Z5821,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1549 93),(R (R Z7577 u64 64) u128 128),(R u93 Z1549 93),(R u93 Z1549 93)⟩,(R u49 Z2576 49),Z3639⟩,⟨⟨Z773,(R Z6767 u16 16),Z773,Z773⟩,Z1853,Z2782,Z3881⟩,⟨⟨Z1033,Z6978,Z1033,Z1033⟩,Z2196,(R Z2998 u90 90),(R (R Z5255 u27 27) u91 91)⟩⟩,⟨⟨⟨Z191,(R (R Z5628 u26 26) u90 90),Z191,Z191⟩,⟨Z1214,(R Z7393 u16 16),Z1214,Z1214⟩,(R u109 Z2358 109),Z3352⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z6028 u64 64) u128 128),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1627,Z7678,Z1627,Z1627⟩,Z2647,Z3710⟩,⟨⟨(R (R Z904 u17 17) u26 26),(R (R Z6817 u64 64) u128 128),(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,(R Z1967 u40 40),Z2834,Z4961⟩,⟨⟨Z1099,(R (R Z7144 u64 64) u128 128),Z1099,Z1099⟩,(R u107 Z2226 107),(R Z3074 u64 64),(R (R Z5349 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5411,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1126,(R Z7294 u16 16),Z1126,Z1126⟩,(R u43 Z2249 43),(R u109 Z3134 109)⟩,⟨⟨(R Z298 u78 78),(R (R Z5679 u27 27) u91 91),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1433,Z7448,Z1433,Z1433⟩,(R u49 Z2496 49),Z3465⟩,⟨⟨Z602,Z6384,Z602,Z602⟩,(R Z1676 u128 128),Z2679,Z3799⟩,⟨⟨Z996,(R Z6919 u16 16),Z996,Z996⟩,Z2041,(R u104 Z2876 104),Z5038⟩⟩,⟨⟨⟨Z87,(R (R Z5449 u27 27) u91 91),Z87,Z87⟩,⟨Z1146,(R Z7325 u16 16),Z1146,Z1146⟩,(R u45 Z2301 45),(R Z3184 u64 64)⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R (R Z5705 u27 27) u91 91),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨(R u93 Z1510 93),Z7507,(R u93 Z1510 93),(R u93 Z1510 93)⟩,(R u49 Z2529 49),Z3603⟩,⟨⟨(R u14 Z688 14),(R (R Z6710 u64 64) u128 128),(R u14 Z688 14),(R u14 Z688 14)⟩,(R Z1781 u97 97),Z2749,Z3859⟩,⟨⟨Z1018,(R (R Z6945 u64 64) u128 128),Z1018,Z1018⟩,(R u104 (R u72 Z2095 72) 104),(R Z2970 u26 26),(R (R Z5241 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5611 u26 26) u90 90),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u23 Z1164 23),(R Z7367 u16 16),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u45 Z2330 45),Z3252⟩,⟨⟨(R u65 Z449 65),Z5837,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1572,(R (R Z7604 u64 64) u128 128),Z1572,Z1572⟩,(R u113 Z2603 113),Z3654⟩,⟨⟨(R u72 Z808 72),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u72 Z808 72),(R u72 Z808 72)⟩,(R u104 Z1869 104),Z2786,(R (R Z4924 u26 26) u90 90)⟩,⟨⟨Z1038,Z7005,Z1038,Z1038⟩,Z2204,(R u43 Z3016 43),Z5290⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5635 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1238,Z7399,Z1238,Z1238⟩,(R Z2381 u78 78),Z3373⟩,⟨⟨(R u43 Z525 43),(R (R Z6098 u64 64) u128 128),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z7687 u64 64) u128 128),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,Z2652,Z3719⟩,⟨⟨(R Z932 u81 81),(R (R Z6828 u64 64) u128 128),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1979,(R Z2838 u87 87),(R (R Z4984 u26 26) u90 90)⟩,⟨⟨Z1103,(R Z7179 u16 16),Z1103,Z1103⟩,(R u107 Z2230 107),(R Z3078 u64 64),(R (R Z5356 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5415,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1130,(R Z7303 u16 16),Z1130,Z1130⟩,(R u107 Z2269 107),(R u109 Z3143 109)⟩,⟨⟨(R u72 Z328 72),(R (R Z5686 u27 27) u91 91),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1459,Z7457,Z1459,Z1459⟩,(R u113 Z2508 113),Z3491⟩,⟨⟨Z612,Z6460,Z612,Z612⟩,Z1748,(R u113 Z2708 113),Z3826⟩,⟨⟨Z1000,(R Z6924 u16 16),Z1000,Z1000⟩,(R u104 (R u72 Z2082 72) 104),(R u113 Z2921 113),Z5054⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5503,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u23 Z1151 23),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u45 Z2310 45),(R Z3205 u128 128)⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z5793,(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨(R u93 Z1516 93),(R (R Z7530 u64 64) u128 128),(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u113 Z2551 113),Z3616⟩,⟨⟨(R (R u14 Z695 14) u16 16),Z6719,(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,(R Z1807 u33 33),Z2762,Z3866⟩,⟨⟨Z1024,(R (R Z6958 u64 64) u128 128),Z1024,Z1024⟩,(R u109 (R u107 Z2129 107) 109),Z2983,(R (R Z5245 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z5617 u26 26) u90 90),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u23 Z1172 23),(R Z7379 u16 16),(R u23 Z1172 23),(R u23 Z1172 23)⟩,(R u45 Z2334 45),(R Z3261 u128 128)⟩,⟨⟨(R u14 Z472 14),Z5852,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u23 Z1592 23),Z7643,(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2614 113),Z3675⟩,⟨⟨(R u72 Z812 72),Z6784,(R u72 Z812 72),(R u72 Z812 72)⟩,(R u45 Z1892 45),(R u23 Z2797 23),Z4935⟩,⟨⟨(R (R Z1067 u17 17) u29 29),Z7031,(R (R Z1067 u17 17) u29 29),(R (R Z1067 u17 17) u29 29)⟩,(R u43 Z2213 43),(R u107 Z3033 107),Z5311⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5640 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u72 Z1243 72),(R (R Z7410 u64 64) u128 128),(R u72 Z1243 72),(R u72 Z1243 72)⟩,(R u45 (R u43 Z2395 43) 45),Z3433⟩,⟨⟨(R u107 Z547 107),Z6160,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1653,(R (R Z7775 u64 64) u128 128),Z1653,Z1653⟩,Z2661,Z3758⟩,⟨⟨(R (R (R Z983 u81 81) u87 87) u91 91),Z6852,(R (R (R Z983 u81 81) u87 87) u91 91),(R (R (R Z983 u81 81) u87 87) u91 91)⟩,Z1987,Z2844,(R (R Z4989 u26 26) u90 90)⟩,⟨⟨Z1107,(R (R Z7201 u64 64) u128 128),Z1107,Z1107⟩,(R u107 Z2236 107),Z3094,(R (R Z5362 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18697 ok18697)
