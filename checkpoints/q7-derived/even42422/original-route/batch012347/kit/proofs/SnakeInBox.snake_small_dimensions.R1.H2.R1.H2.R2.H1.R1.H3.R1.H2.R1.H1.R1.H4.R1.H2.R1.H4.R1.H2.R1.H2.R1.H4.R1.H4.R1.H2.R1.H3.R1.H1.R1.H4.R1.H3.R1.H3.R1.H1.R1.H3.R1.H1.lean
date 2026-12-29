import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s38733 : Store4 := (N (N (N (N (N (L 3589 215393 17615040304142 3589) (L 46487183 13765120637976 17624996046952 46487183) (L 15187877453 27425566796 15187877453 15187877453) (L 15195756111 16246155302932 15195756111 15195756111)) (N (L 35982468 21918923800 15966582919216 35982468) (L 93751 27413485592 93751 93751) (L 108231 17341768857654 108231 108231) (L 16808995443 16385210637354 16808995443 16808995443)) (N (L 14455020267667 42794024 8317827504185380 14455020267667) (L 13288408703136 7261745772531742 13288408703136 13288408703136) (L 17622443339984 17344184776776 17622443339984 17622443339984) (L 34560139488 6202088480577544 34560139488 34560139488)) (N (L 85667 25812597824 17624176057392 85667) (L 29180138121 25802866728 29180138121 29180138121) (L 8671741968485542 15347295998984 8671741968485542 8671741968485542) (L 201009 8598474091169800 201009 201009))) (N (N (L 75403 199021 8600948797657102 75403) (L 62738063 30089957400 62738063 62738063) (L 29672017 30109924448 29672017 29672017) (L 15195757161 15346766466084 15195757161 15195757161)) (N (L 53288587 27700010008 31717382204 53288587) (L 24608853655 32243769368 24608853655 24608853655) (L 31769177 7473268886903872 31769177 31769177) (L 33354359 16247773255728 33354359 33354359)) (N (L 14430743 32263460976 14315952306214 14430743) (L 5840188786643076100 8458426749328414 5840188786643076100 5840188786643076100) (L 117411 16520086347852 117411 117411) (L 218023 12116138418184 218023 218023)) (N (L 10351222039006754 17344202864712 16795517904976 10351222039006754) (L 53843595 17344989535272 53843595 53843595) (L 32273452260 16797518587912 32273452260 32273452260) (L 208189 6202226456402956 208189 208189))) (N (N (L 51712645 219505 11429486808100 51712645) (L 63275697 13218583964696 63275697 63275697) (L 16522794080456 7261748993757238 16522794080456 16522794080456) (L 32409246417 14522670142502 32409246417 32409246417)) (N (L 20717063 13770109259806 16386415975528 20717063) (L 42445340733 17338547064862 42445340733 42445340733) (L 38427 8882980243169344 38427 38427) (L 33355379 67223224 33355379 33355379)) (N (L 8140307 16518894641206 17618537318442 8140307) (L 20745735 17338547105822 20745735 20745735) (L 27576869 16520356356174 27576869 27576869) (L 206101 17614233421832 206101 206101)) (N (L 14105727497 14596229081166 16248963387452 14105727497) (L 28105348749 33855961128 28105348749 28105348749) (L 62772907 15972885909516 62772907 62772907) (L 211273 12668042764300 211273 211273))) (N (N (L 43848327 221561 15965240741926 43848327) (L 63792787 25801293848 63792787 63792787) (L 16796599297172 8880642438765622 16796599297172 16796599297172) (L 32407659185 14523476500522 32407659185 32407659185)) (N (L 21258767 24445217832 12668049055780 21258767) (L 50163359 7260508821941278 50163359 50163359) (L 48719 8880644854684744 48719 48719) (L 34023009005 34415157328 34023009005 34023009005)) (N (L 25677872783 14044996081728 16241447172144 25677872783) (L 5912387943877872708 14043220831272 5912387943877872708 5912387943877872708) (L 60132005 17347405475936 60132005 60132005) (L 204069 7330599735944200 204069 204069)) (N (L 31856089771 30115950688 17620154753092 31856089771) (L 6020685853485732934 16518489366592 6020685853485732934 6020685853485732934) (L 34020383461 15352397864974 34020383461 34020383461) (L 221519 17623361310732 221519 221519)))) (N (N (N (L 5639 221537 14318384488462 5639) (L 62743207 15414394371096 62743207 62743207) (L 15192072783 15420856778830 15192072783 15192072783) (L 17074802255 28363538470 17074802255 17074802255)) (N (L 52499078 45172248 34405957680 52499078) (L 10915272581735446 27680349208 10915272581735446 10915272581735446) (L 126687 7895069038252096 126687 126687) (L 16808995413 34418283562 16808995413 16808995413)) (N (L 18969802318852 26222876736 8389845516341284 18969802318852) (L 17618138390688 13765133242398 17618138390688 17618138390688) (L 9022690990071968 14183624121420 9022690990071968 9022690990071968) (L 34556985536 17611012184072 34556985536 34556985536)) (N (L 13566757381 14183098522696 17623908145202 13566757381) (L 7614145052117128 16519547359272 7614145052117128 7614145052117128) (L 16270021221 28368244744 16270021221 16270021221) (L 199987 8388192490790920 199987 199987))) (N (N (L 68101 207213 12116141563924 68101) (L 16378902432910 33050648 16378902432910 16378902432910) (L 30253883081 33868019832 30253883081 30253883081) (L 15195755057 15348108648484 15195755057 15195755057)) (N (L 20191755 32255041560 34409627710 20191755) (L 8668436978558102 33091608 8668436978558102 8668436978558102) (L 31765017 8880643780942912 31765017 31765017) (L 64874167 16797529073712 64874167 64874167)) (N (L 41758355 33874073724 8177090283216934 41758355) (L 30791799493 7895889108576286 30791799493 30791799493) (L 118435 27413508172 118435 118435) (L 203021 14315161690120 203021 203021)) (N (L 60649127 14595960645708 16386959137900 60649127) (L 105037 28485658664 105037 105037) (L 32273451208 15344344246284 32273451208 32273451208) (L 215361 8383657542163468 215361 215361))) (N (N (L 43330181 199029 14315704852516 43330181) (L 21035421025298 14592978742296 21035421025298 21035421025298) (L 108227 13768354467894 108227 108227) (L 32409244337 28363487270 32409244337 32409244337)) (N (L 27824823947 15415081746462 16799269709932 27824823947) (L 97855 13767022252062 97855 97855) (L 128735 17343111034944 128735 128735) (L 129787 31193878588 129787 129787)) (N (L 82068 17341778556982 17623369175082 82068) (L 52792967 25814925352 52792967 52792967) (L 30722629 8459670947676244 30722629 30722629) (L 217369 8174200038640648 217369 217369)) (N (L 20492642436106 17345008171086 16799258171452 20492642436106) (L 31864494789 14180684962870 31864494789 31864494789) (L 15195231821 34418268172 15195231821 15195231821) (L 218441 14318383964172 218441 218441))) (N (N (L 52240007 212349 34403336230 52240007) (L 47008405 14183076237336 47008405 47008405) (L 45591 14592988194870 45591 45591) (L 9023792654426288 28364535850 9023792654426288 9023792654426288)) (N (L 21258761 26894700584 14318390255652 21258761) (L 8740698673 12528182651934 8740698673 8740698673) (L 114383 14595404113992 114383 114383) (L 34022746348 16386432490600 34022746348 34022746348)) (N (L 7824008820894862 14594751899712 8176266991667248 7824008820894862) (L 5912387943877871624 16517131430952 5912387943877871624 5912387943877871624) (L 27577895 32245346416 27577895 27577895) (L 200999 14318382915592 200999 200999)) (N (L 23801973389 30115953760 17624986609732 23801973389) (L 6020685853350202382 14045661927496 6020685853350202382 6020685853350202382) (L 34020383405 34415123470 34020383405 34020383405) (L 218453 11291506264078 218453 218453)))) (N (N (N (L 69253 204131 16236883769358 69253) (L 50157223 21239446552 50157223 50157223) (L 15187876425 15421662085204 15187876425 15187876425) (L 63299307 29976772656 63299307 63299307)) (N (L 11278859 24470383640 25549684798 11278859) (L 25684176563 16521157978136 25684176563 25684176563) (L 126615 13769698218048 126615 126615) (L 13097123769010260 29976721456 13097123769010260 13097123769010260)) (N (L 76435 27694024270 17615046595622 76435) (L 38467 7473126884546590 38467 38467) (L 54887 8458845240207436 54887 54887) (L 199939 6694807132445704 199939 199939)) (N (L 10280713976038404 16519569137736 34409639998 10280713976038404) (L 8177645701662856 14183613110312 8177645701662856 8177645701662856) (L 16270021161 15349980363784 16270021161 16270021161) (L 208179 8389841758244872 208179 208179))) (N (N (L 9705989 205711 7330463907602452 9705989) (L 90673 27425544216 90673 90673) (L 32401365705 7190830493237302 32401365705 32401365705) (L 15195218481 14527769911332 15195218481 15195218481)) (N (L 53811851 33874049048 16381584137284 53811851) (L 50161323 13215362732062 50161323 50161323) (L 47691 14594330372160 47691 47691) (L 13237654830239832 16385212734514 13237654830239832 13237654830239832)) (N (L 48049799 13426115510326 8389845784776742 48049799) (L 8036632798268098 14589768542238 8036632798268098 8036632798268098) (L 124611 8881057976854606 124611 124611) (L 213265 16789062871048 213265 213265)) (N (L 5513169417 27411912739 14319173532732 5513169417) (L 14651005453 30096277544 14651005453 14651005453) (L 29152843 14522663326732 29152843 29152843) (L 222127 24738076684 222127 222127))) (N (N (L 3936775 209269 34402811940 3936775) (L 48064147 17341768297496 48064147 48064147) (L 15725791765 7473130105772086 15725791765 15725791765) (L 34557254377 14527770435622 34557254377 34557254377)) (N (L 54337159 26213937182 6203878945082404 54337159) (L 17062194719 15416289706014 17062194719 17062194719) (L 33612735690 8458294947518536 33612735690 33612735690) (L 16809515581 32804497468 16809515581 16809515581)) (N (L 81439 24470420534 17616122962992 81439) (L 14112034373 28499290152 14112034373 14112034373) (L 64344805 8882982927523924 64344805 64344805) (L 213279 7330049980126216 213279 213279)) (N (L 45438603 28496949332 7331843934292030 45438603) (L 16245767640260 24472776758 16245767640260 16245767640260) (L 12814822679300172 15346760698894 12814822679300172 12814822679300172) (L 215373 16236615333900 215373 215373))) (N (N (L 70153 210303 16240655521834 70153) (L 64320165 26875039768 64320165 64320165) (L 36375 15417621921846 36375 36375) (L 6669628066400871474 15350794586154 6669628066400871474 6669628066400871474)) (N (L 18702447680524 28505319464 34408056868 18702447680524) (L 25954185889 7190827272011806 25954185889 25954185889) (L 12391577405141072 15420037840968 12391577405141072 12391577405141072) (L 13449173917023294 16386969361516 13449173917023294 13449173917023294)) (N (L 30249665183 16518487007296 8388197859500080 30249665183) (L 28104298121 13769684058152 28104298121 28104298121) (L 62771943 15343537888264 62771943 62771943) (L 208167 16792284096520 208167 208167)) (N (L 12117892221068 33874049144 8390126299830352 12117892221068) (L 8389164252632262 16519563108424 8389164252632262 8389164252632262) (L 34019318445 14523470733332 34019318445 34019318445) (L 218455 13490529536014 218455 218455)))) (N (N (N (L 71303 201065 8317824551395342 71303) (L 62750379 26862440472 62750379 62750379) (L 29663821 28499311700 29663821 29663821) (L 62772943 67190867 62772943 62772943)) (N (L 37558923 25787400216 32797442164 37558923) (L 33201943223 16522768597016 33201943223 33201943223) (L 23374409 8458293873776704 23374409 23374409) (L 64342741 14527773057072 64342741 64342741)) (N (L 109205 30109909027 17615851905062 109205) (L 100933 8880501778585630 100933 100933) (L 118501 8459669873934412 118501 118501) (L 205711 7328538151626760 205711 205711)) (N (L 60115589 26894725192 34411212868 60115589) (L 20223499 17344721098792 20223499 20223499) (L 6489131342348980264 15971274248200 6489131342348980264 6489131342348980264) (L 198973 11014211902476 198973 198973))) (N (N (L 18106885 213361 7331838297147412 18106885) (L 29655601 32257400856 29655601 29655601) (L 15421268400328 8457467897872438 15421268400328 15421268400328) (L 12955629020815408 16247770109988 12955629020815408 12955629020815408)) (N (L 14041895736452 26217626654 16383194750032 14041895736452) (L 65633450 14589757509662 65633450 65633450) (L 42571 15418964099136 42571 42571) (L 25854794059864 31730790508 25854794059864 25854794059864)) (N (L 19253271211028 14594749278262 17615852953642 19253271211028) (L 8036632797480068 15414402269214 8036632797480068 8036632797480068) (L 117349 8881882610581582 117349 117349) (L 220433 12666431096840 220433 220433)) (N (L 14103629321 17344731347020 15970863194172 14103629321) (L 5984585725245949964 17349552955432 5984585725245949964 5984585725245949964) (L 62248651 29967284236 62248651 62248651) (L 206149 7329638200133644 206149 206149))) (N (N (L 18619911 214393 24739659814 18619911) (L 63792787 14182002491416 63792787 63792787) (L 32940337861 8880504999811126 32940337861 32940337861) (L 34557254321 16247770634278 34557254321 34557254321)) (N (L 12852749 45172264 8385310030842916 12852749) (L 50691767 23126932510 50691767 50691767) (L 24422989 7473269960645704 24422989 24422989) (L 13378667733366844 16246167885892 13378667733366844 13378667733366844)) (N (L 10069198377858070 13769707917376 16242538764336 10069198377858070) (L 14114132549 33868019752 14114132549 14114132549) (L 62245573 17345795389524 62245573 62245573) (L 220447 7330462296989704 220447 220447)) (N (L 87691 28505341012 17623911290942 87691) (L 16245767637132 14044588185664 16245767637132 16245767637132) (L 34020383467 28357195790 34020383467 34020383467) (L 210255 17618529454092 210255 210255))) (N (N (L 10760713 217471 23664293936 10760713) (L 32797451428 14595931543576 32797451428 32797451428) (L 114393 8882978900992054 114393 114393) (L 64874163 15972893773866 64874163 64874163)) (N (L 13380115 42790952 17617730436132 13380115) (L 25952608929 8457464676646942 25952608929 25952608929) (L 34553049809 8882981316911176 34553049809 34553049809) (L 34560402145 34421718636 34560402145 34560402145)) (N (L 20003 26222850112 8389847126954032 20003) (L 28104297097 15418957791272 28104297097 28104297097) (L 64872167 14521856968712 64872167 64872167) (L 204075 34395420680 204075 204075)) (N (L 16241060825228 21216902168 17624989755472 16241060825228) (L 8389164117101710 14183637752908 8389164117101710 8389164117101710) (L 8882986311850156 14527765717012 8882986311850156 8882986311850156) (L 217435 7329638468569102 217435 217435))))) (N (N (N (N (L 5637 217441 12668043288590 5637) (L 62743211 14039999593496 17624191786092 62743211) (L 21274189 17344733706316 21274189 21274189) (L 15195754063 16247765915668 15195754063 15195754063)) (N (L 26879528068 26213891096 16241460828208 26879528068) (L 8470160935 14596199980056 8470160935 8470160935) (L 126675 7191381591232576 126675 126675) (L 16271074901 16795916888106 16271074901 16271074901)) (N (L 76309 51182632 8388196248887332 76309) (L 17618139967664 7472852006637598 17618139967664 17618139967664) (L 15491735330976 7473270497516620 15491735330976 15491735330976) (L 34560139456 12663209859080 34560139456 34560139456)) (N (L 87715 25802868288 17624981366832 87715) (L 31327621769 14045636759592 31327621769 31327621769) (L 119401 14523467587592 119401 119401) (L 203057 17618528405512 203057 203057))) (N (N (L 99979 200045 17623898707982 99979) (L 62750351 32241635352 62750351 62750351) (L 28105874121 32257405040 28105874121 28105874121) (L 15195757137 14522669618212 15195757137 15195757137)) (N (L 53302923 28496930840 67190844 53302923) (L 33201942183 17349552955416 33201942183 33201942183) (L 25473561 7895481355115584 25473561 25473561) (L 31780455 16383601597488 31780455 31780455)) (N (L 8138259 45172344 16240104994854 8138259) (L 5840189336398889988 14177450105886 5840189336398889988 5840189336398889988) (L 120551 8882981853782092 120551 120551) (L 220075 24738074632 220075 220075)) (N (L 10351220159693830 26886339656 34414358608 10351220159693830) (L 61710027 27681922088 61710027 61710027) (L 16524007557320 34415120392 16524007557320 16524007557320) (L 209815 12663479344140 209815 209815))) (N (N (L 39131781 221553 12116681580580 39131781) (L 32397157037 13768341875736 32397157037 32397157037) (L 43603 7472855227863094 43603 43603) (L 32409246385 15347303863334 32409246385 32409246385)) (N (L 20725263 14044987168798 16798732839016 20725263) (L 42445340733 21239451678 42445340733 42445340733) (L 63003 16518477307968 63003 63003) (L 33355371 28371355708 33355371 33355371)) (N (L 8140299 24470417462 8177090820087850 8140299) (L 5876288089845695494 21239492638 5876288089845695494 5876288089845695494) (L 30726757 17344989556814 30726757 30726757) (L 211225 6203875186985992 211225 211225)) (N (L 87595 15420862808142 16386402865212 87595) (L 31863445189 13218612281398 31863445189 31863445189) (L 61707947 16385202773004 61707947 61707947) (L 213321 7330462833860620 213321 213321))) (N (N (L 52236935 199555 16240118650918 52236935) (L 48588453 17343110479896 48588453 48588453) (L 16796195850388 14180672904246 16796195850388 16796195850388) (L 34557239985 15348110221354 34557239985 34557239985)) (N (L 12851721 26220194856 7330466055086116 12851721) (L 97951 7471615056047134 97951 97951) (L 65119 14183088823368 65119 65119) (L 34560404205 34418303056 34560404205 34560404205)) (N (L 15277240429710 14182024780864 34405906480 15277240429710) (L 5911824443228325896 14180660309032 5911824443228325896 5911824443228325896) (L 118375 30097862752 118375 118375) (L 207141 24731744264 207141 207141)) (N (L 23264578189 17347415701600 17623375990852 23264578189) (L 6020121941324106766 25814954048 6020121941324106766 6020121941324106766) (L 32408718029 15972886433806 32408718029 32408718029) (L 211285 17623898183692 211285 211285)))) (N (N (N (L 9735 197987 16792285669390 9735) (L 50160271 16513910193176 50160271 50160271) (L 25469519 27694002254 25469519 25469519) (L 12886153900119142 29974151206 12886153900119142 12886153900119142)) (N (L 52499076 45123096 15966851354674 52499076) (L 10915271640894486 17344989535256 10915271640894486 10915271640894486) (L 114327 8458018995867712 114327 114327) (L 16271067733 28368265264 16271067733 16271067733)) (N (L 18977856170514 26888717896 17623367602212 18977856170514) (L 99907 8880226900676638 99907 99907) (L 52837 8880645391555660 52837 52837) (L 17694791418048 11014210853896 17694791418048 17694791418048)) (N (L 20071465632772 14595415386184 17624981891122 20071465632772) (L 8177095005538440 26875039784 8177095005538440 8177095005538440) (L 15194180169 24731762184 15194180169 15194180169) (L 202035 8599298724896776 202035 202035))) (N (N (L 5509637 209261 14315164835860 5509637) (L 16380783056014 24472742936 16380783056014 16380783056014) (L 32401366729 45153400 32401366729 32401366729) (L 15195742769 29978871844 15195742769 15195742769)) (N (L 20191749 32263430168 14319999819844 20191749) (L 8668436843023510 33855961112 8668436843023510 8668436843023510) (L 59093717 14182015081536 59093717 59093717) (L 64868023 34415140912 64868023 64868023)) (N (L 48049811 45153315 8317827772620838 48049811) (L 28641168005 8458839066191902 28641168005 28641168005) (L 124651 17344721647692 124651 124651) (L 206093 15964429144072 206093 206093)) (N (L 60640903 15420585984076 16799276001388 60640903) (L 14649955909 17345794844712 14649955909 14649955909) (L 120427 29972568076 120427 120427) (L 217409 17611281669132 217409 217409))) (N (N (L 51718789 202101 15964972306468 51718789) (L 21043474884130 15417615608856 21043474884130 21043474884130) (L 124627 8880230121902134 124627 124627) (L 34557255377 29974100006 34557255377 34557255377)) (N (L 54337163 15419376713758 34421686380 54337163) (L 8740695583 14041900161054 8740695583 8740695583) (L 108235 7262026287585352 108235 108235) (L 128755 31730751548 128755 128755)) (N (L 82060 17341768304182 17623906048042 82060) (L 60661447 26888671272 60661447 60661447) (L 30722597 15421648453716 30722597 30722597) (L 218393 8385306272746504 218393 218393)) (N (L 20492642436106 27700034638 34421659708 20492642436106) (L 28105345677 14593001826358 28105345677 28105345677) (L 16806894181 14519711049742 16806894181 16806894181) (L 221513 16242529327116 221513 221513))) (N (N (L 43855495 213919 12117486886954 43855495) (L 64317093 14595394670616 64317093 64317093) (L 42519 8881054755629110 42519 42519) (L 9023792653377712 14525355555882 9023792653377712 9023792653377712)) (N (L 18698143799304 27423184936 15967657709604 18698143799304) (L 42966744124 8878989950086174 42966744124 42966744124) (L 114335 8881057171548232 114335 114335) (L 34426185964 16798746208360 34426185964 34426185964)) (N (L 15281266961550 15418975371328 17618538891312 15281266961550) (L 28104298181 24459111464 28104298181 28104298181) (L 31252071 17349553485936 31252071 31252071) (L 202023 15967650369544 202023 202023)) (N (L 31856089765 32263434352 8319482677219408 31856089765) (L 32132931275 14183100881992 32132931275 32132931275) (L 32408705709 14522128550932 32408705709 32408705709) (L 221525 12116139991054 221525 221525)))) (N (N (N (L 71301 207203 7331425174977550 71301) (L 44912271 45109272 44912271 44912271) (L 21273161 16521173721172 21273161 21273161) (L 32409243343 55406752 32409243343 32409243343)) (N (L 11279883 24445217816 27965603920 11279883) (L 24878343847 28485658648 24878343847 24878343847) (L 8670640303869078 7262025213843520 8670640303869078 8670640303869078) (L 64349909 15349990849584 64349909 64349909)) (N (L 55913107 27700058190 12668049580070 55913107) (L 101059 7895339352758302 101059 101059) (L 58983 14595940984908 58983 58983) (L 201607 7328125834763272 201607 201607)) (N (L 20079518696452 26875039779 14320006111300 20079518696452) (L 104011 14595931543592 104011 104011) (L 15194165801 14526151952392 15194165801 15194165801) (L 210231 17623360262152 210231 210231))) (N (N (L 18094597 207215 17615847186452 18094597) (L 17064489 27693980696 17064489 17064489) (L 32405562061 7261199237939254 32405562061 32405562061) (L 15194169905 15352403632164 15194169905 15194169905)) (N (L 45423237 42794008 34411200580 45423237) (L 65889963 13765120643102 65889963 65889963) (L 63069 8881056097806400 63069 63069) (L 25854794590312 55406652 25854794590312 25854794590312)) (N (L 12528190825606 14043243649078 17623368126502 12528190825606) (L 7473132551373956 8459663699918878 7473132551373956 7473132551373956) (L 124579 14596210993230 124579 124579) (L 215313 34401751048 215313 215313)) (N (L 14103629349 27423207500 16243326221372 14103629349) (L 14649952781 17347405463592 14649952781 14649952781) (L 29152811 15347297047564 29152811 29152811) (L 198981 14315162738700 198981 198981))) (N (N (L 10228231 203659 11704633152550 10228231) (L 63794867 24460684312 63794867 63794867) (L 6128983214411523140 7895342573983798 6128983214411523140 6128983214411523140) (L 32408720081 15352404156454 32408720081 32408720081)) (N (L 54345359 17339227109406 12666706873380 54345359) (L 50691767 16515801341982 50691767 50691767) (L 25475669 14045648296008 25475669 25475669) (L 16807942717 15352410447934 16807942717 16807942717)) (N (L 8463857175 24460690998 13081442810928 8463857175) (L 9816541705 30109909032 9816541705 9816541705) (L 61196997 16521161662548 61196997 61196997) (L 215327 17615038731272 215327 215327)) (N (L 61692587 28505337940 8388199738548286 61692587) (L 14321218848908 17341780916278 14321218848908 14321218848908) (L 12815647716463692 14522663851022 12815647716463692 12815647716463692) (L 216397 34396469260 216397 216397))) (N (N (L 6558215 211867 34404384810 6558215) (L 64320149 17344184225816 64320149 64320149) (L 60951 8881879389356086 60951 60951) (L 64875251 14527771484202 64875251 64875251)) (N (L 18702447680520 30089957411 14315683870756 18702447680520) (L 34544647865 7261196016713758 34544647865 34544647865) (L 24202299619416 8881881805275208 24202299619416 24202299619416) (L 13449173914926142 16799283079276 13449173914926142 13449173914926142)) (N (L 59081377 16518473614912 8599304093605936 59081377) (L 31325523593 14044563013672 31325523593 31325523593) (L 64869095 14519709476872 64869095 64869095) (L 197931 34408042504 197931 197931)) (N (L 16241464267940 42794104 8601232533936208 16241464267940) (L 7825252091006094 26888695880 7825252091006094 7825252091006094) (L 8882986311862476 15348104454164 8882986311862476 8882986311862476) (L 221527 14315163262990 221527 221527)))) (N (N (N (L 75399 202089 8388193296097294 75399) (L 62740111 27400359960 62740111 62740111) (L 15192072777 16522784333920 15192072777 15192072777) (L 62770895 67217056 62770895 62770895)) (N (L 44898955 26222821400 67203232 44898955) (L 24878337687 30096277528 24878337687 24878337687) (L 31765077 14044574554176 31765077 31765077) (L 17350255036628 15971284734000 17350255036628 17350255036628)) (N (L 55913093 30109943392 14318390779942 55913093) (L 11428729413 14040012724254 11428729413 11428729413) (L 120549 15420574711884 120549 120549) (L 206083 11291504691208 206083 206083)) (N (L 15691169481860 17344184225827 15970884178000 15691169481860) (L 20747787 27413485608 20747787 20747787) (L 32407670473 15972884860936 32407670473 32407670473) (L 199997 5780013988191244 199997 199997))) (N (N (L 37032581 215409 17620142170132 37032581) (L 20905770115624 45150232 20905770115624 20905770115624) (L 16520780028104 13218598649910 16520780028104 16520780028104) (L 12955628752379952 16385209064484 12955628752379952 12955628752379952)) (N (L 73231 12528863702046 16795511613520 73231) (L 65627306 15414394376222 65627306 65627306) (L 63059 8881880731533376 63059 63059) (L 128635 32002371694 128635 128635)) (N (L 9857674860046344 15417615608867 34408059946 9857674860046344) (L 101959 16513912332318 101959 101959) (L 28627557 15420844720206 28627557 28627557) (L 198933 7329637663262728 198933 198933)) (N (L 6587435529 17344739735628 16245742149692 6587435529) (L 5984586550283113484 32245342248 5984586550283113484 5984586550283113484) (L 62248619 14525347691532 62248619 62248619) (L 209221 17614234470412 209221 209221))) (N (N (L 18632199 215971 22322116646 18632199) (L 48064147 14594320924696 48064147 48064147) (L 32939281045 14043233949750 32939281045 32939281045) (L 32408707761 16385209588774 32408707761 32408707761)) (N (L 21241357 51206184 17614509198372 21241357) (L 25954184863 6767927609027614 25954184863 25954184863) (L 32815701 7895482428857416 32815701 32815701) (L 13378667731269692 16247778498628 13378667731269692 13378667731269692)) (N (L 10069198377858062 13769684059712 16379977718832 10069198377858062) (L 10890807817 45153320 10890807817 10890807817) (L 62245541 16522770702432 62245541 62245541) (L 198949 8174887233413128 198949 198949)) (N (L 120491 16522768597027 17624179727422 120491) (L 106063 14182027140160 106063 106063) (L 32408721069 15349981936654 32408721069 32408721069) (L 213327 8317824282959884 213327 213327))) (N (N (L 19149321 219519 13080364874800 19149321) (L 32797451412 15420568410136 32797451412 32797451412) (L 111303 16517135130678 111303 111303) (L 65922739 16246161070122 65922739 65922739)) (N (L 39660179 51179560 7331840444631076 39660179) (L 34544644785 13215377424414 34544644785 34544644785) (L 30255981217 16519551049800 30255981217 30255981217) (L 34560402113 34422242926 34560402113 34560402113)) (N (L 22051 17343120734272 17623370747952 22051) (L 31329718981 16518473613352 31329718981 31329718981) (L 62770855 15346490689544 62770855 62770855) (L 207147 7331424369671176 207147 207147)) (N (L 16241464264844 23126883352 8390129521055848 16241464264844) (L 107089 14595954616396 107089 107089) (L 8882779749193900 15352399437844 8882779749193900 8882779749193900) (L 207763 17614234994702 207763 207763))))) (N (N (N (N (L 9733 218465 7330463102296078 9733) (L 50160295 14177439071256 17624997095532 50160295) (L 13040393801 27425569868 13040393801 13040393801) (L 17075330639 28363014180 17075330639 17075330639)) (N (L 26879528068 51138584 16378899782704 26879528068) (L 10911423350197270 15420836846616 10911423350197270 10911423350197270) (L 108183 7261750335934528 108183 108183) (L 16807945813 16797527500842 16807945813 16807945813)) (N (L 11415071251 26220255286 17620146364452 11415071251) (L 17618139967648 7895064474849310 17618139967648 17618139967648) (L 17622443339936 7895482965728332 17622443339936 17622443339936) (L 34560131264 6694669693491208 34560131264 34560131264)) (N (L 91811 26222853184 16241715607602 91811) (L 31329718921 14183076237352 31329718921 31329718921) (L 16270021223 15348101308424 16270021223 16270021223) (L 204081 8177086256685064 204081 204081))) (N (N (L 99987 203117 17624972453902 99987) (L 13080367549582 31477784 13080367549582 13080367549582) (L 30253883085 17349565544560 30253883085 30253883085) (L 15195757105 15347303339044 15195757105 15195757105)) (N (L 13904188610699 28505319448 14319194513470 13904188610699) (L 6697699689188502 32245342232 6697699689188502 6697699689188502) (L 31765065 8458431312731200 31765065 31765065) (L 31780407 16385212210224 31780407 31780407)) (N (L 8138247 51206264 7331428396203046 8138247) (L 5840189336935760900 8880639217540126 5840189336935760900 5840189336935760900) (L 124647 16520087920716 124647 124647) (L 222127 21510518792 222127 222127)) (N (L 10351222038742022 26894728264 16248983312488 10351222038742022) (L 54367883 15421642156072 54367883 54367883) (L 31333140680 34418266120 31333140680 31333140680) (L 211265 6694807669316620 211265 211265))) (N (N (L 43326085 214387 24739135524 43326085) (L 32262677164 14043220831256 32262677164 32262677164) (L 58963 7895067696074806 58963 58963) (L 34557255401 15348109172774 34557255401 34557255401)) (N (L 9505144613639174 14182426123294 34420637800 9505144613639174) (L 82901053 12530071661598 82901053 82901053) (L 6237280849675981850 17343110508608 6237280849675981850 6237280849675981850) (L 66451187 28374507580 66451187 66451187)) (N (L 42281613 26220228662 8317828309491754 42281613) (L 54366919 17338547632158 54366919 54366919) (L 28625477 27681943630 28625477 28625477) (L 213273 12666699533320 213273 213273)) (N (L 40008172554 27691642958 34420609084 40008172554) (L 27567950477 13768368099382 27567950477 27567950477) (L 8812479994762410 16797519636492 8812479994762410 8812479994762410) (L 214345 17615845089292 214345 214345))) (N (N (L 39657095 201607 16377557605414 39657095) (L 48588437 25802866712 48588437 48588437) (L 45639 7895892329801782 45639 45639) (L 9023792654438576 14523744937002 9023792654438576 9023792654438576)) (N (L 21240329 25812566056 8174890991509540 21240329) (L 50163359 7893827524258846 50163359 50163359) (L 48671 7895894745720904 48671 48671) (L 34426189044 16248990390376 34426189044 34426189044)) (N (L 15281267228310 14182435036224 17617733581872 15281267228310) (L 5912387942937561096 14592978742312 5912387942937561096 5912387942937561096) (L 29151847 17347406002272 29151847 29151847) (L 208165 13081432325128 208165 208165)) (N (L 31855040165 17347424090208 8601230923323460 31855040165) (L 6020685853485732878 17343123093568 6020685853485732878 6020685853485732878) (L 32408717997 16247764342798 32408717997 32408717997) (L 212309 17624166620172 212309 212309)))) (N (N (N (L 9739 200035 34408045582 9739) (L 62750385 21237873688 62750385 62750385) (L 29663823 17345002141774 29663823 29663823) (L 12885191691914318 28364587050 12885191691914318 12885191691914318)) (N (L 71179 51206168 34406481970 71179) (L 10915272581729302 27681922072 10915272581729302 10915272581729302) (L 126663 13769696645184 126663 126663) (L 13097123769017444 29978878000 13097123769017444 13097123769017444)) (N (L 18977855382532 26894751816 17623904475172 18977855382532) (L 35395 13765134815262 35395 35395) (L 54885 14183625694284 54885 54885) (L 197891 6202225919532040 197891 197891)) (N (L 20079519484450 14595423774792 31723673660 20079519484450) (L 8177644761352328 17344184225832 8177644761352328 8177644761352328) (L 16267921993 29978857480 16267921993 16267921993) (L 205107 17620139024392 205107 205107))) (N (N (L 9703941 197999 15964432289812 9703941) (L 16380783053966 25814925336 16380783053966 16380783053966) (L 32405562063 33868020860 32405562063 32405562063) (L 15195230801 29973575716 15195230801 15195230801)) (N (L 18427023725572 51179544 15969267273796 18427023725572) (L 50688695 23126888478 50688695 50688695) (L 56994505 7895893671979072 56994505 56994505) (L 33215335606 34418286640 33215335606 33215335606)) (N (L 41758343 45172350 17620146888742 41758343) (L 30788651653 14589766969374 30788651653 30788651653) (L 120515 7895895551027278 120515 120515) (L 206095 16239307053064 206095 206095)) (N (L 15829951136902 15420594372684 34421698668 15829951136902) (L 14651005509 28487231528 14651005509 14651005509) (L 29153899 15346491738124 29153899 29153899) (L 219457 11428944694284 219457 219457))) (N (N (L 51726981 205173 16239850215460 51726981) (L 21043474088978 16517131430936 21043474088978 21043474088978) (L 108179 13768356040758 108179 108179) (L 34557255345 15349988228134 34557255345 34557255345)) (N (L 41754247 16514593382430 34422210670 41754247) (L 17062723127 14179339115550 17062723127 17062723127) (L 128723 7473132521691208 128723 128723) (L 128747 31733897276 128747 128747)) (N (L 75916 17343528368182 17624979793962 75916) (L 54365831 27425544232 54365831 54365831) (L 26511909 15421650026580 26511909 26511909) (L 220441 17614501858312 220441 220441)) (N (L 20492642436106 15421668114516 34422185020 20492642436106) (L 31864494733 15417635553334 31864494733 31864494733) (L 16806894157 29972569102 16806894157 16806894157) (L 211277 34408044556 211277 211277))) (N (N (L 52252295 215421 14316510158890 52252295) (L 64317077 15420031537176 64317077 64317077) (L 48663 14592989767734 48663 48663) (L 9023792384942256 15349989276714 9023792384942256 9023792384942256)) (N (L 18702438766600 27431573544 16242535618596 18702438766600) (L 42966744112 12528184224798 42966744112 42966744112) (L 115297 14595405686856 115297 115297) (L 17076903487 16798749354088 17076903487 17076903487)) (N (L 50676383 15419385626688 8177091625394224 50676383) (L 31325523653 17341768297512 31325523653 31325523653) (L 29150759 33855961208 29150759 29150759) (L 204071 16242528278536 204071 204071)) (N (L 31856089741 17349571573872 8389851421921360 31856089741) (L 32132931215 14595417745480 32132931215 32132931215) (L 34019330733 14522665423892 34019330733 34019330733) (L 210263 24738077710 210263 210263)))) (N (N (N (L 83589 209251 17617724668942 83589) (L 62740135 24441802776 62740135 62740135) (L 15192072781 28499308628 15192072781 15192072781) (L 63299303 58552480 63299303 63299303)) (N (L 11286027 26220194840 31186829416 11286027) (L 25684176551 17345794844696 25684176551 25684176551) (L 111193 7473131447949376 111193 111193) (L 66448101 14526162438192 66448101 66448101)) (N (L 76421 28499330644 7330466323521574 76421) (L 102083 8458289310373918 102083 102083) (L 58987 8881057708419148 58987 58987) (L 203659 17611280620552 203659 203659)) (N (L 45435525 26886336584 16244151474244 45435525) (L 20748875 15420568410152 20748875 20748875) (L 16267907625 14527762571272 16267907625 16267907625) (L 214327 17623897135112 214327 214327))) (N (N (L 9710085 209263 14318386061332 9710085) (L 15183667753 28499290136 15183667753 15183667753) (L 32405562057 7472305472045110 32405562057 32405562057) (L 12955629021876304 15971281588260 12955629021876304 12955629021876304)) (N (L 53811845 51182616 15970877886544 53811845) (L 49898666 14039999598622 49898666 49898666) (L 47643 14594331945024 47643 47643) (L 25854794590296 28371415108 25854794590296 25854794590296)) (N (L 19244814706696 14044993460278 17623904999462 19244814706696) (L 8036082504795268 15414400696350 8036082504795268 8036082504795268) (L 100003 8459670142369870 100003 100003) (L 216337 5851894024521736 216337 216337)) (N (L 6587436553 27411912771 14319978842172 6587436553) (L 5984586550283113540 30097850408 5984586550283113540 5984586550283113540) (L 62773995 15348102357004 62773995 62773995) (L 202053 15964430192652 202053 202053))) (N (N (L 18616839 211321 12116950016038 18616839) (L 91795 13769684058136 91795 91795) (L 6128138514200037396 8458292531599414 6128138514200037396 6128138514200037396) (L 32408720049 15972892725286 32408720049 32408720049)) (N (L 14177456166022 17343522076702 7329778860313636 14177456166022) (L 99007 23126929438 99007 99007) (L 25475661 8880507415730248 25475661 25475661) (L 16805837373 16247776925758 16805837373 16805837373)) (N (L 8463855119 26220231734 14318393401392 8463855119) (L 14114132551 32257400872 14114132551 14114132551) (L 61196965 17345794863188 61196965 61196965) (L 217375 12668041715720 217375 217375)) (N (L 45438603 17345813477460 17620153180222 45438603) (L 16245767640204 24472779830 16245767640204 16245767640204) (L 12815647313021004 15347297571854 12815647313021004 12815647313021004) (L 218445 7331424906542092 218445 218445))) (N (N (L 6558213 213375 12255731147824 6558213) (L 64309909 26876612632 64309909 64309909) (L 6165082517612825622 15417623494710 6165082517612825622 6165082517612825622) (L 65923827 15352405205034 65923827 65923827)) (N (L 18702447679496 30107549736 16239836559396 18702447679496) (L 25954181793 7472302250819614 25954181793 25954181793) (L 24202299619408 15420039413832 24202299619408 24202299619408) (L 13449173378055230 16799286225004 13449173378055230 13449173378055230)) (N (L 30115185310 16518897262656 17620149510192 30115185310) (L 29180138181 14182002491432 29180138181 29180138181) (L 61198023 15344343197704 61198023 61198023) (L 199979 14311925774344 199979 199979)) (N (L 8315629705185420 51182712 17623916009552 8315629705185420) (L 8389164252632206 17344196835400 8389164252632206 8389164252632206) (L 8882986311862444 28358768660 8882986311862444 8882986311862444) (L 210267 16789064443918 210267 210267)))) (N (N (N (L 83591 207209 8599299530203150 83591) (L 50155151 27669319704 50155151 50155151) (L 25469513 30109921376 25469513 25469513) (L 16524813913294 67190879 16524813913294 16524813913294)) (N (L 53287563 26894700568 27959271484 53287563) (L 33200369319 17347405463576 33200369319 33200369319) (L 23374361 8880506341988416 23374361 23374361) (L 126583 15972895346736 126583 126583)) (N (L 77335 30115977312 15967658233894 77335) (L 13578312261 7473264323501086 13578312261 13578312261) (L 124645 8881882342146124 124645 124645) (L 207763 11428943645704 207763 207763)) (N (L 85543 17344194476104 16245762086992 85543) (L 54368971 15420836846632 54368971 54368971) (L 32407669449 16247762769928 32407669449 32407669449) (L 203069 5850382732893196 203069 203069))) (N (N (L 39129733 216433 17623900280852 39129733) (L 50684589 33868019736 50684589 50684589) (L 16522794081484 8879680366084150 16522794081484 16522794081484) (L 32409246441 34415134756 32409246441 32409246441)) (N (L 8134155 13424767036446 34414346320 8134155) (L 33604330666 16513910198302 33604330666 33604330666) (L 42523 15418965672000 42523 42523) (L 33356411 32804532340 33356411 33356411)) (N (L 19253271211016 15419383005238 14316489177130 19253271211016) (L 20746823 8882975679766558 20746823 20746823) (L 30724709 16520354783310 30724709 30724709) (L 202005 8174062599686152 202005 202005)) (N (L 14105727525 27423210572 16383181627452 14105727525) (L 5984586549879670796 33855434792 5984586549879670796 5984586549879670796) (L 65920747 15349981412364 65920747 65920747) (L 206151 7329775639088140 206151 206151))) (N (N (L 37556871 217465 13491339560998 37556871) (L 63794867 15418957791256 63794867 63794867) (L 16796599297220 8458429970553910 16796599297220 16796599297220) (L 34557252305 16795915839526 34557252305 34557252305)) (N (L 12852745 24441802787 7330053738222628 12852745) (L 50691743 7049402587835422 50691743 50691743) (L 32815693 8458432386473032 32815693 32815693) (L 34560407285 16797534316612 34560407285 34560407285)) (N (L 10069198377856014 13770118172736 34408063024 10069198377856014) (L 14112033289 13218583964712 14112033289 14112033289) (L 64342725 8882984538136672 64342725 64342725) (L 199973 17615844040712 199973 199973)) (N (L 23801976485 16522781974624 17624985036862 23801976485) (L 14919441991 14594344003648 14919441991 14919441991) (L 34019333805 14526153525262 34019333805 34019333805) (L 215375 8388193027661836 215375 215375))) (N (N (L 19157513 221567 13492681738288 19157513) (L 32795871380 27411912728 32795871380 32795871380) (L 126681 17341768331318 126681 126681) (L 8813030826419378 16247771682858 8813030826419378 8813030826419378)) (N (L 47000211 33865660456 17618535745572 47000211) (L 34544644769 8879677144858654 34544644769 34544644769) (L 34553049761 17344184250440 34553049761 34553049761) (L 34560393921 5005819820644360 34560393921 34560393921)) (N (L 26147 17343530989632 8390122004863024 26147) (L 29178038921 25801293864 29178038921 29178038921) (L 64868007 15346759126024 64868007 64868007) (L 208171 17617723096072 208171 208171)) (N (L 46487207 12528165338136 17623922301032 46487207) (L 10892384841 15420588343372 10892384841 10892384841) (L 8882986310277292 15971277393940 8882986310277292 8882986310277292) (L 211297 7329775907523598 211297 211297))))) (N (N (N (N (L 34309 220075 17615845613582 34309) (L 46485135 14589757504536 17624997619822 46485135) (L 21274185 14596223051854 21274185 21274185) (L 17074804303 29973626916 17074804303 17074804303)) (N (L 26879528068 45106712 16791216646192 26879528068) (L 10915272581735462 16520352668696 10915272581735462 10915272581735462) (L 114375 7472856570040384 114375 114375) (L 16808995429 34415137834 16808995429 16808995429)) (N (L 11415071237 25814976064 8319476771639332 11415071237) (L 17618139963552 8458014432464926 17618139963552 17618139963552) (L 17622443335840 8458432923343948 17622443335840 17622443335840) (L 17694791418048 7327988395808776 17694791418048 17694791418048)) (N (L 84517 14045667956808 8317829383233586 84517) (L 8177645701663940 14595394670632 8177645701663940 8177645701663940) (L 15194181193 24731756040 15194181193 15194181193) (L 197939 8317823746088968 197939 197939))) (N (N (L 6836920372497540 204141 11428946791444 6836920372497540) (L 16380783056038 33855393816 16380783056038 16380783056038) (L 32401366733 32257408112 32401366733 32401366733) (L 15195755089 14523474927652 15195755089 15195755089)) (N (L 72205 30115938328 16243339876414 72205) (L 8668436978558118 33855434776 8668436978558118 8668436978558118) (L 23368217 14182013508672 23368217 23368217) (L 33353271 16795918460976 33353271 33353271)) (N (L 14433815 33868039804 17617730960422 14433815) (L 28642218693 14177451678750 28642218693 28642218693) (L 118467 17344721121356 118467 118467) (L 198925 13490527963144 198925 198925)) (N (L 48057991 14595952257100 34420650088 48057991) (L 8247326714725514 16521157978152 8247326714725514 8247326714725514) (L 32273452232 15343538936844 32273452232 32273452232) (L 213313 7328126371634188 213313 213313))) (N (N (L 51714693 219507 13491071125540 51714693) (L 91699 14180660309016 91699 91699) (L 109267 8458017653690422 109267 109267) (L 32409244369 29978872870 32409244369 32409244369)) (N (L 41754251 14594742986782 16386952846444 41754251) (L 42445340733 13217266434078 42445340733 42445340733) (L 114379 25802895424 114379 114379) (L 66451179 29985120316 66451179 66451179)) (N (L 42018956 17341768297507 17620147937322 42018956) (L 60658375 24472742952 60658375 60658375) (L 28625445 17344990083150 28625445 28625445) (L 214297 7329775102217224 214297 214297)) (N (L 40024692258 27700031566 16386939738172 40024692258) (L 31863445133 14043246008374 31863445133 31863445133) (L 121453 34415122444 121453 121453) (L 216393 13493750237196 216393 216393))) (N (N (L 43851399 211325 16789874468902 43851399) (L 64320179 14045636759576 64320179 64320179) (L 61017 8458842287417398 61017 61017) (L 8495820645179568 28368262186 8495820645179568 8495820645179568)) (N (L 21258765 26222821416 17615851380772 21258765) (L 98881 8456777481874462 98881 98881) (L 115423 8458844703336520 115423 115423) (L 34426189036 16248993536104 34426189036 34426189036)) (N (L 15281267228302 14594341644352 7331842055243824 15281267228302) (L 5912387943877872648 15417615608872 5912387943877872648 5912387943877872648) (L 27577927 17349552959600 27577927 27577927) (L 197927 13493749188616 197927 197927)) (N (L 31855040141 30097850403 17623912863812 31855040141) (L 6020685853485730830 25814957120 6020685853485730830 6020685853485730830) (L 34020383437 16385203297294 34020383437 34020383437) (L 217429 17624971929612 217429 217429)))) (N (N (N (L 4650039322884967428 202083 14312731080718 4650039322884967428) (L 62743183 17338547059736 62743183 62743183) (L 13040392777 27694005326 13040392777 13040392777) (L 32409245391 28366159920 32409245391 32409245391)) (N (L 3938827 24441800216 48316476 3938827) (L 5588619561848556566 15421642156056 5588619561848556566 5588619561848556566) (L 102039 8880231464079424 102039 102039) (L 13097123365570644 28366108720 13097123365570644 13097123365570644)) (N (L 18977856170500 27431622732 17624978221092 18977856170500) (L 36419 7262020650440734 36419 36419) (L 58981 7895895282591820 58981 58981) (L 199555 12663478295560 199555 199555)) (N (L 10280713976038404 15420057501768 32797419580 10280713976038404) (L 8177645701663880 26876612648 8177645701663880 8177645701663880) (L 16270021193 29966235656 16270021193 16270021193) (L 207155 8319473013542920 207155 207155))) (N (N (L 5511685 201071 17614236567572 5511685) (L 16380781481102 26888671256 16380781481102 16380781481102) (L 30253882057 7050093003833398 30253882057 30253882057) (L 15195230769 15349987703844 15195230769 15195230769)) (N (L 45423243 33865660440 16244145182788 45423243) (L 50426550 12528165343262 50426550 50426550) (L 59093705 8458843629594688 59093705 59093705) (L 16271600233 15350796683314 16271600233 16271600233)) (N (L 48053911 51206270 8319477040074790 48053911) (L 30791801541 8881051534403614 30791801541 30791801541) (L 120483 14596209420366 120483 120483) (L 211217 16376746007560 211217 211217)) (N (L 6587436581 16520106008652 34422222958 6587436581) (L 10891856397 16522768597032 10891856397 10891856397) (L 28628523 15346760174604 28628523 28628523) (L 220481 12116139466764 220481 220481))) (N (N (L 69127 207221 16377289169956 69127) (L 93875 24459111448 93875 93875) (L 109141 7262023871666230 109141 109141) (L 32409232049 14526159816742 32409232049 32409232049)) (N (L 27824823943 16518888349726 34423783540 27824823943) (L 17062723103 14591655979038 17062723103 17062723103) (L 128715 7895344989902920 128715 128715) (L 129661 32002333756 129661 129661)) (N (L 42018956 24460684323 7330605104653360 42018956) (L 102985 27693980712 102985 102985) (L 62247653 16521160089684 62247653 62247653) (L 210207 12667236406280 210207 210207)) (N (L 88747 16521179750484 34423760956 88747) (L 31863442061 16517147189302 31863442061 31863442061) (L 12815647716463716 15346492262414 12815647716463716 12815647716463716) (L 212301 14312462645260 212301 212301))) (N (N (L 6977933276680327 219517 15965777612842 6977933276680327) (L 48581269 16519547359256 48581269 48581269) (L 60999 8459666921144374 60999 60999) (L 30729779 14526160865322 30729779 30729779)) (N (L 9575653212428296 27691621416 16792291436580 9575653212428296) (L 25954185905 7050089782607902 25954185905 25954185905) (L 12391577405141072 8459669337063496 12391577405141072 12391577405141072) (L 13449173917031518 34420670056 13449173917031518 13449173917031518)) (N (L 59064991 16518473613347 8317829114798128 59064991) (L 27030030985 24460684328 27030030985 27030030985) (L 27037223 15343269451784 27037223 27037223) (L 207143 16379967233032 207143 207143)) (N (L 31855037069 32263437424 17623379136592 31855037069) (L 27836386959 15420051472456 27836386959 27836386959) (L 31869737645 15347299144724 31869737645 31869737645) (L 214359 13078212672526 214359 214359)))) (N (N (N (L 99973 199017 8177087061991438 99973) (L 50157199 25786601496 50157199 50157199) (L 25469517 17345807448148 25469517 25469517) (L 63299279 29985161296 63299279 63299279)) (N (L 19682827 25786598936 31723700332 19682827) (L 25684176535 28487231512 25684176535 25684176535) (L 25473621 7895343916161088 25473621 25473621) (L 66448085 15350796159024 66448085 66448085)) (N (L 55913093 28505364564 8174891259944998 55913093) (L 104131 14040011151390 104131 104131) (L 6381115388755739682 14595942557772 6381115388755739682 6381115388755739682) (L 204035 12664283605000 204035 204035)) (N (L 60119717 26875039811 16793907292228 60119717) (L 28088907 27411912744 28088907 28088907) (L 6489413298765219880 15352396292104 6489413298765219880 6489413298765219880) (L 219447 17624970881032 219447 219447))) (N (N (L 18098693 211313 16237689075732 18098693) (L 29647401 30109909016 29647401 29647401) (L 8459670569720008 7894517940256822 8459670569720008 8459670569720008) (L 12955629021863984 15972892200996 12955629021863984 12955629021863984)) (N (L 53828237 21918928926 16245755795536 53828237) (L 65633458 14177439076382 65633458 65633458) (L 48715 8459668263321664 48715 48715) (L 25854794584152 31197065320 25854794584152 25854794584152)) (N (L 9857674860046344 14182432414774 7330466860392490 9857674860046344) (L 8036632260609156 8881876168130590 8036632260609156 8036632260609156) (L 8530729332999330 15420843147342 8530729332999330 8530729332999330) (L 218385 6203737748031496 218385 218385)) (N (L 14105727527 27431596108 16244131530812 14105727527) (L 5984022775292528652 32243769384 5984022775292528652 5984022775292528652) (L 65919723 28368246796 65919723 65919723) (L 204101 34401753100 204101 204101))) (N (N (L 10231303 213369 12254388970534 10231303) (L 124595 14044563013656 124595 124595) (L 6128983214411523092 14043232376886 6128983214411523092 6128983214411523092) (L 34557254353 16246160021542 34557254353 34557254353)) (N (L 3938825 26213940254 8174203796737060 3938825) (L 50691743 17340435068958 50691743 50691743) (L 32817757 14045649868872 32817757 32817757) (L 13378667733375068 16385215880254 13378667733375068 13378667733375068)) (N (L 10069194215795726 13769684058147 15967660855344 10069194215795726) (L 14112034313 45150248 14112034313 14112034313) (L 64346853 28487250004 64346853 64346853) (L 218399 6908249828777992 218399 218399)) (N (L 61692587 28496952404 17623374417982 61692587) (L 16245364197516 13769710276672 16245364197516 16245364197516) (L 12815647716460620 15348102881294 12815647716460620 12815647716460620) (L 221517 7331837223405580 221517 221517))) (N (N (L 19141125 215423 24742281264 19141125) (L 24742807700 14183613110296 24742807700 24742807700) (L 111315 16517133557814 111315 111315) (L 64349875 15971283161130 64349875 64349875)) (N (L 75283 32263430184 7331428127767588 75283) (L 34544647841 7894514719031326 34544647841 34544647841) (L 24202299617360 16519549476936 24202299617360 24202299617360) (L 6885977045520137278 34421712492 6885977045520137278 6885977045520137278)) (N (L 18979 25812594752 8319478382252080 18979) (L 31327621829 14594320924712 31327621829 31327621829) (L 61197991 28361953288 61197991 61197991) (L 203051 16236078462984 203051 203051)) (N (L 16241464267916 33874050172 17624184446032 16241464267916) (L 8389164252630158 26888698952 8389164252630158 8389164252630158) (L 8460567284127916 15350788818964 8460567284127916 8460567284127916) (L 212315 34401754126 212315 212315)))) (N (N (N (L 99975 209257 17620140597262 99975) (L 62750375 28476198936 62750375 62750375) (L 29663817 17347418060896 29663817 29663817) (L 123505 67223200 123505 123505)) (N (L 44899979 27431573528 31180509244 44899979) (L 25683650215 30097850392 25683650215 25683650215) (L 25473609 14044576127040 25473609 25473609) (L 31780467 16246162642992 31780467 31780467)) (N (L 8139287 32257427056 34408057894 8139287) (L 11428727301 7895476791712798 11428727301 11428727301) (L 117443 15420576284748 117443 117443) (L 209815 11703821554696 209815 209815)) (N (L 10347921624810502 17344184225859 16383201041488 10347921624810502) (L 61709003 27680349224 61709003 61709003) (L 16524007557320 16385201724424 16524007557320 16524007557320) (L 205117 5991120222297100 205117 205117))) (N (N (L 43324037 218023 17624974026772 43324037) (L 63267501 45153304 63267501 63267501) (L 16522794081480 13218600222774 16522794081480 16522794081480) (L 34557255405 34418280484 34557255405 34557255405)) (N (L 8134151 13426109218846 16248977021032 8134151) (L 82870333 21237878814 82870333 82870333) (L 63051 16518475735104 63051 63051) (L 32831091 67217080 32831091 32831091)) (N (L 19253271209992 16517144830006 16240641865770 19253271209992) (L 27041351 16513913905182 27041351 27041351) (L 27576901 8882982122217550 27576901 27576901) (L 205077 8385168833792008 205077 205077)) (N (L 14103628297 27431599180 34414305340 14103628297) (L 5984586550283110412 33091624 5984586550283110412 5984586550283110412) (L 62772939 15350786721804 62772939 62772939) (L 209223 7330050516997132 209223 209223))) (N (N (L 39654023 219513 14315973287974 39654023) (L 32662972051 16518473613336 32662972051 32662972051) (L 14872050501780 14180671331382 14872050501780 14872050501780) (L 34557252273 34418281510 34557252273 34557252273)) (N (L 21241353 24470383656 17615046071332 21241353) (L 97975 7190140077239326 97975 97975) (L 49759 14183087250504 49759 49759) (L 34560407277 16385220598864 34560407277 34560407277)) (N (L 21650812559 14044585826368 14317294483504 21650812559) (L 14114132489 13768341875752 14114132489 14114132489) (L 64342693 16522772275296 64342693 64342693) (L 202021 12668310152200 202021 202021)) (N (L 23801976461 16522790363232 8317831799152708 23801976461) (L 14919441935 15418977730624 14919441935 14919441935) (L 31871310509 14527764144142 31871310509 31871310509) (L 216399 17620140072972 216399 216399))) (N (N (L 9808654857 33874049059 14317315465264 9808654857) (L 32797444244 17344721098776 32797444244 32797444244) (L 111255 24460718134 111255 111255) (L 125557 16383600024618 125557 125557)) (N (L 47001235 33874049064 8177090014781476 47001235) (L 34544640673 13215378997278 34544640673 34544640673) (L 34553045665 26876637256 34553045665 34553045665) (L 34557248193 11013942417416 34557248193 34557248193)) (N (L 84643 25802866723 17623907620912 84643) (L 31325522569 17343110479912 31325522569 31325522569) (L 60657319 14522662278152 60657319 60657319) (L 198961 7331836686534664 198961 198961)) (N (L 50160299 13215362726936 17624190737512 50160299) (L 13040393805 16520099979340 13040393805 13040393805) (L 122479 15972888006676 122479 122479) (L 213345 7330050785432590 213345 213345))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (packedGroup 6 0x1366073ce858997ec61a2288645158deb20179e76158835e7a385260c2837a7c28aee0d680ce789803e0bb84ae13284ce78c9f1601a8a969819ea20c983b63ad8ebe29b90c64298a9e3b98f3a97e9f0d981c2ee049838a968ceee90ad0a63af8325158c5629819eb2158842a1089f127bd9eea9688c3e90a8c527c2a5a72a7a5a5982c12697d66077a8a6063ad90c63b9a60a0499e261109f12983cb6690565a398185d23aea5a211d660b017a5f679d456315890c63ada6070179e7698084ce7c546732ab805e79d805201c806a0189efe78c9e0e18988b619c66030bb8a960c6456313285627ba65db7c48ada2d9a5d997fdf0e7c4a42a974cb5a2e745630179e760bb9eb278c806a0c58ebe4298f3a7a3a5d21589ea1974cee63b3838e0e28a220048345158c56297465fb0179e760bba5827a885627bd9eea1748da61604e2b38a8ebd97dc2ee0e265f330f8be597bc95a24965eb29b8bb62d065e72a38b9d978c2ee2a08325036c0da0d650a3025a4a138fce3e42850374299035977c5aa15a654f0bd85d295365db0bd8ece3b98346975c0120e465d395b9ef5973c2f60e24e273b48e263ba8389972d0e642a65c72d99f11386ce1a0074e23388801d39ece7a970d0a63ce65bf07c84990d0c2f20d0834614180ae7bd842e78965bb2b28c522cb65b7429904996ccca27c6659f18986731e78671942c61a2a488a219264ff1e189a1017e59e7c59ed293f805e0249e329679f160269efe22880527b484c67b082fa07ca50996bce7696ad0c63c3656f174857d946c27a392ce4a3a6405f9679f167b4805e93fccde93f405f7b4805e93fc4c67b0405f9469e320be81f293f805d427c99e1ea5093347821a38e909d017e59e7c59eea95b9f0e3698a869469e324109092347889e2289efe1898ac219c8752017656f9469e327b4a59e7c582fe2ad83360f284c67a89ec20bd8cde07c849a95b8f164298eed405cb5a2b28b9e28b9042431901538ace2a3ce857d969caee2d0658f0348925426c62619c4e334138e32963405f9679f167ba9f0e3698a86017909a7ac658f3cf8581426e58e2eb4f6f3db906242650472e78476411a5a34328f01967c4e27b4659b28b8ed24329019965ce3e41565934318ecd963cc3e317a42a7c2a58b2b88b413b5ce2a3b565873be902b28b8e3e40a65832d7838d95fcbe695ecb6e95dcb7226865733719f1995be56a0e39e0e2d783de7c3656b0488389959ced2958d0ca3ba655f3699ee9387ce1e3c3655b07c8491387ce1e3cc857d955ce323c665530228335953c12215f838a952e5263cc65470bf8335950ccb27c6653f1209691393e526393653b3b48e263ba839194dc6260268ac219a4e83189809a2b0866d38ece3a3a065332aa82fe0cd808a0a6652f424a5274318ee5945ced2940d0ca3c4432b783828a794405f017a5027b4405f9459efe2b083d67c39eea0f49e0e0ee9ea20ca8b5e9469e329479ec21359f162a19f163699e3201781222d79b2a949a52b2ea815a4148e573fd8e55949c6261d4866a19ca52325688c1947c05e18981220bd81f20e58ee63878e4e39d815a08687522278671946c4de7b465170f49e0e0ee9ea204883d67c38b5e0bd8766019a4eb0e58ee6387a4e9944ce52943d0a63da650393e9efe94080520249e3213184e27b09f160be81f233788a2942c21a93f8e75941c122056650393e9efe0bf833613784c61388a722ad9e327b09f167ba9f0e07c88a20be8cde3698d1e424a4ff3878f0e12664fb0bf809a2b0833593dd04a93cd0a63af64ef2a3806a0c964eb39381592fec9562814bf32fc8a362fe64e70bd80ae0d164e3397a4df4398e9d936d6760619a79935e4d693699a220199b9936c8322069995935c83e209880e683640f903a401934c0a62b48345933c61a01c864a190a4ce1ac88a278c64cf7c586b27c064cb5dc976e344974d903e40a310a40d931ccee2a88d35930cd4235ba4bb17690b242d8f51391e4ba55996122c8960d390d0ba42f8e423918f8e3a586ce238827592fd07e3e364bb92e957e2c7957992ecb262ca96752d4ccba2d3cb5228c8b4d79ec36e0d79e7992dc9ce212873a1f964b3274a47592bc6f61b689256dedd2e74a89256dddb766de892592ae49e30e64a715d87233668d9629b47171c888f61c564a318988b62ae8671927cb7e2de89a1926cffe925d0d63f264934358ffd923c72a1db648b1d287f1236c8e62368de1921c9d21a2873a21187e5920cd9291fc39e15c647b273885291dc68a1fb64731a289ce21487e591bc9ce2178a0191acd923746467272895208f82ba918c27a917ce9e4398e85916cde2915ceae914d00e43d644f2d78b9d912caca2d98c192f6cbba2f68a6d911c95235a6443165a43190fcc4e311a38190ec9be24b89a6279643726a882e27a643309382b190bc9aa20b876d90adf127c38c4a7ac642726f884225189ed908c9aa26f882e907c946277641b04e89a1905c2f60e364130bb831d) (packedGroup 6 0x3ae90ca3c08eb64318ee60059e8e0039ef60bb8a2a0e39ea210a9f1231484761749ee90c9c05e79d82ee2898e1e29c8aa60c980727bf4e1f2899ed23899e323878e290cadea21099e2606c832938ae4ce7b0805e79d82ee3af849a00283262a58e293afe4ce7b08cde38ac4e67c54e1f0c49eb20039ef67ba85d23874e2728980167a38aee0179e760bba4ee7c3a5b22d04a270039ef60c49eb27ba85d238a43a70e98a6d285d0be19cd00e3a540170c49eb20179e760d7a4ce7b0800e7bd85060bb8f723ad90c63b38f0e0cf801612445632a78b410e2caa22d043432a9a4ae2d243139339ec20d09f16337805e79d8a960bb838a7a883127a3840e2899e26049839a3bb90a63af8f1692843130e29ea29339ec20d09f16337805e79d800e7bd82ee14184963c690623b68ef21589e261079f122d98ada0c4456304980ae15883990e2e4ce7b083427c58cde0179e760039ef60bb84020fe84067899e8e7c4850602b8ada125a5160d243430179e76389834229c8a8e2a09f0e7c28caa0e283c22dda5722fa438b38983420039ef69339ec20179e767a88a16789840e7a3838a1418eee4298a1e0bb8671285c00e285805e79d8e260d08a827c28a8e7c3817695d845d285ce260d08a160039ef69339ec20179e760bb8406104841e7a89e8e789850602b812694e8349389c00e7bda4ce7b0805e79d82ee2888a267a385063c49f12101841e7a89e2602b812638983493c4c05e79d82ee2899e8e288a4ce7b0800e7bd85062d99ea21009e2602b834a3b490ca3c48a2a1254a270fe84129719ea10d0c00e7bda4ce7b0805e79d82ee0d08a261419e8e7b483fa104840e7a89f127898aca0499f0a0e68eee95d90a67c38ebe7834a272b18a267c484127a38ad27c28aa23248b41289ca269339ec20179e760bb8ada7a383fa1039ea278981260e68eee42986733c584950d0c05e79d9ed20d0806a1399e310d0e4ce7b0805e79d800e7bd82ee0c98eb64318ece3b9838e9859ea27a38402141a62678943139758349003c3120039ea10c4c3420179e760ff84227ac835e7a3400f0d0805e79d82ee00390a63bba63a7ac835e7a3843e10ea429003e4ce7b0805e79d82ee3af901e0c49056102841a7a39f122d98ada7b4800e7c59e0e19c9f0d003c2ee337800e0c95e0f0179e760bba4e9415c3123c58ebe0d0805e79d82ee7ac835e7b49e8e10f843a7c49e266ca8efa3d190567839f0e97fa55e7c5a4eb139a4ee78c5e0f9339ec20179e760bb9e0e7c58cde928c3260028499783c05e79d82ee19cc6720c943133c5a4ce7b0805e79d82ee287831296f9e310c4c05e79d8a967c58a8e7c38a9a7bf83420c48a1a0bb809692887521e79e0e048a4e90d0c05e79d82ee0d09e8e108843e10e9ea27c49e266ca8eee4298ebe3dc43430d09ea20179e763dc8eea3ad9e264318446976400f0038a2d0d0e4ce7b084327c48ada0d0a5a23b365c3021804d969e5c23af65a34318eb63dc657732aa5a5933c3227b4642b7c49e266cacb660e44f730179e760bb8f713bac0ae0bb8eea0d18a16288831a0e583913bac2ee3b38ed243190ca3ad8eea0c68a1a0e44f730c6a6020c58a8e7c586727c34f3f0328925321d0623cf439304983910e2c05e79d82ee0e2456328883490c8c05e79da62e0c89f0e0179e761339f162a582ee0c98ebe4298f3a9889ee90e5e5263ad43230e583210e2e60e98a83890e5c5620179e760bb8b6e1598d927a884ca1339e327c5806a2a583263ad8ec64318ff63b98f729839f123219b2a0f69e0e0e583896cac05e79d9f162a58bea2fc8ab22a787527bfa4ce7c24323158805e79d9b2a6cb83221d4a4fe1e39efe7838a9a01c839690a65433fd8f7190ac05e79d82ee056a42a3944397048811e7a88402789432315883220f083da15c9ea2783a63a0179e7601882ee3bb90a63af84ce95d43230e58b76158805e79d82ee0fe84061009e8e7c49e262b680ae9508bee29c8ab22a79efe7c280720d983220d185df9648eb50e5c3960149ea21588572177a5a23ad90c63b9a63b0179e760bb841a971838d968e5a27c2a6372a78bee98cca462d065777c58a960c945df0179e760bb8caa3219f0a7c4a5a22d98eb64318ee60e3439795d811a7a885620179e760bb85de2fc8caa3219f0a7c48b660e58eee4298ebe968a62f01a84ca78c65a3017a5e279d4bb30bb8325177c5627a8a5769689e0e2ec856215c85de12265a36ca9b2e90665777a8a57605c9e0d95dc05e79d85620bb8062048a5762fc8caa3219f0a7c48a8296865770179e760189eea1589b2a6cb8d9e2eca62e95d8bed98bc05e79d82ee29c8326981cebe429a6052ecc1220179e7601882ee3218bc22ec9f1298ba5a32d9a5a20e5478f1e389a198bc05e79d9b2a6cb8a9a2a09efe7c2a4fe32a8bed98ac1267c4841e789478b1e289a1989c0ae0d266233698589987cb5e2ea661b2b98a6d985c4120fe9f129839ea1974cc4297450173109015984c692)) (q (packedGroup 6 0x3108dad5a3e49642b4f1326f894226b8f113cae2a65ac8f2a5ab968e352a53e55689ca093a7060b996a6509894226ba6de279900a400900e42d90be3a38d6a09e8cfe34480f69b86523223a5219c1d68e94f955a09394260a4a6df5a396ae2548d4a081a6de993c272285a44594fcf2a0b6a64e5a9a53e5ad664f3ca82da99366e7221863622966d74398f259a2d0ae35a653f3ca94268a996b235e85ce5ab968e35282929b7a44642a90e63c990e29b5a68a16496aa37fa53e18366df8a996b25ab8d12914c2325a862a75ad968e5ab8f2a9b794260b6955a09382e65a9894226f8d4a168a6e635ba70617e8df617b85fe5aaa2a69098c52402a45237a67075ab968e3528f2a9b794260b996a60b6955a250824e168a7039b9a4469bfccfe99666e726f90aa42c90be43990b64038e9e4008e960ae89ee06f82799b7cf2a99396a637ea6de84d664f5ad96ae25089be5a3a64e556824e1688292081942609ca6fe3a166df996a6a71398291993d6ae2508f2a5a391b246d89d60a582925098086081824209c8e863a390e642d8f2643890029b5a43a16496a20b282ce089825a04c804d93fe5a242a4fdb4398fda23a4f2b5ada4fe5ac968e5a4a6a699382de556859650982425ab8d4a35ea4ea43890ee43990b642a8e863caa6ce9b964ff5a396929a9a64e0b7955a16596ae509895215789ce9b789fa27f8df25aa848a5ad84728aaa4c2745881a20c8c5a20f8b065a7969a8ac9696364868a93f870d9b7d68e5a4a6a699382de55685965ab89ca5098d4a5ada65a33fa4469c190a9993d68e5ab8d4a5a989be2509426157824299396b226b89e6402900240390b642f8e8e911827233f8d1208196a222388c693e84fd993d68e5a99426993a6de556969216596a626f96b63848d929c0a7074398e9e438a432261a55d9c0d6ae25089be35290aa3fea4462798cfe26a8dd22f396999b7d68e5a4a6de5a394269c090e63c982425ab8d4a144848e9c196b59c2e5c617667075a39692509a70243990e2171a55e35d856d9c0c2425ab894235290aa3a18ffa911831209ca43a33f80f6081a6e35a8a63a2569695993d68e50996ae25089be5a48d4a9b8955a165a65a33fa44642a90b243990b63a79002993a4319b8d68e157a6e19bfd0e63a790e290ca6fb261a4e99bdc9ce21a895e28066a75a396ae5a4a6a6556824e509855e254a1369bea6f637c96b699296b19bed6a65a396929a9955a5ab94262548596272824e0a4a64608190e609c8e9e3a3a43242d896a40089e5992cd7a99266f75a496aa122847283b66a75a4855e9a996b53d7cf623d766f343c8fbf41f8fbd9bbc0f609e66eb34b8dc99b9d68e5ab8d4a509855e2548272911820633f84f59b8d692171a3229b7c59a5ad666327285a299866db378a5b227966d727196ae3528de235da68216b823a9b4c56e9b3c48e14466cb37e8a099b1c94a2c78d6d9b0c9ce0b7a4a19afc5a618049df24f883627766b71c8a6b59aec89626866b716f856e15c84ba93366b32e3a4699abc83a9aac0f600366a75a3859a171a1219a8c18e013669f23786cd9a6c5be854669735ea4e99a4c866280668f03d826d9a2c9d62718d4e3788dde1648c0a5a781a60b36683275a681998cd7a998a4319a1c93e20e89e19a0c5ae0b2667f8e9823e40482b23accf623ac667b144a67742d8f2999cc27299bd00299ad0b63a366672e6a409998e45693a665f089804d38ace2a0ac665b3648dc9995c512171848e15b66533d28f5a439900e3a7900a0aca64f25a89e583dc59a83da55d387ce1e4385097429909598fc9d698f664b95790e2439a6473a1a64394e827198fc5c60b2663b22388c198bc64e22e662b22388b9917d00e40241179178271044c1120088115989c14e0a666232ff8c71985c17607965ff03d86c597dc42a15a65db1278569924c49e15b4f1b2718f1916dc9d616da4913c6c9e63fe90e63a790e23c665d716f856d415c93a2219055954c29a95484ed971d00a4038f59783de0e3f265bf35ea43a93aa5b33fea5a343990e195dcd9295ccbce373655f2718d4e1668de194ec2060a464eb2718d4e1688de1933c3b629b64a3170a49309782c990ac35215563a725189e5892cde283dd0e24398f4a1755f17167848a16f847283d5f132738a097c3c68a1c75ec343590d17a8c6d27a3cfca79dd0d63e15e33221892e22ba49a90e5e0f43590e9415c8ae407c2723dccfca4358e893c6c2b22398de13c4cdb22798f0f92490d13b9c49e1544edb06181e53abd00e3ab4ecf35a8ebf402900e42f4e2b1758e273a78e1f4398f49289cd7a36c438f2738bf90c7c0720c7432b25688bd0c9c64e22f43132548279036ca8230f82ee7bd805a0c78eba43290322cc8ad22b2a24a8e9844206ea025017cafe2be8925005c3022bf80d9003c3127aca4ce7b0805e79d82ee0059e8e0c99f0a0de8f723ad90c63b98f0e003849a00681f297d832a78c400f0c49eb20179e760c99f0a0de8f72) (packedGroup 6 0x8188a20a6814e483832201d81021a480ba1c382d693ea6e10c8c71e1c5868a93e97b613e88160c845235ef895a5ee945a15780da5f1894690e900a400900e42d90be3a39786516895a5eea43a40090b63a3900a40390be3ff90d63e78ffa43989a6036894626f97ce3508d6e35a8e9e2c18cfe56380f209a8206228829a053920e148802200c81722f3a469148d45a03680f2148921301d8101483c7f621888569e097b1148c8fe23c920e484871693e808e13e832214884a220582d601381925ed679f5efa79e9e8945a03697ae5f1a7a75f38b2a25189be3508d6e42c90b6400883a27b67a3256a7b25ee57875f08b229e84e9f08f8e9e16485a292497859e7c0da51697c65efa79e5f289e726ba7aa5ee888e23080da25189be279900a400900e42d90be3a3a7a59eac94690e900a400900e42d90be3a3a7a99e7e7b29e767a39e88d6d9ecd7be269945a25189be279900242d8e8e036920e03c827a09a82420819786127a4519ebcaa234d8a4a2d04fcb3f2a53a22b48c333f823223067ab344a7a735aa7a3239a7319e7df165ee679b35ba79735097cd1b2cb2a1b25f1722382327c567932f08d2a375678f03886321c4677b1b98925753c8a275367632c1870d96dc9ce2178a05437c9ce30297b62148a053dae5b63da4fab4038fa93f4cfd24376693273a69179dc67a92386c679d8f9d7a3caaa2d146c37a386c18e9d7ae22ec9be8e9900a400900e42d90be3a3a7611b2c88e03f89529de88e6237827a3a48e9641f900e3e390be1b28d7218c8cfe22e678b41f88de3e386cd9d8c95203f8b2a9d8678726f89e59e0e48e5ed677f3528d6936cd0d236c677b22389522caa77635b88e242e90be41f900e3e38e961b2826a18c820622f677725480fe2caa77309e8a1635b676f21287a19dac9ca08f82b1387ce1e17665cb081a6393eccb2a35b4d8f9728fb1362cd8e3628a6d3e2d0b63e2676799b82699d8e74609e647730ba475282c9ce37c8a09438cd6e42a90a743989c64388de13c5d0a63c5675f3af8d6d3c6cf1a23488ce509675b3528d6d9d5cb8e37367532ca80fa18d86d19d3c14e1dd647727581a691d48ab22188a99d2c0fa7ae4e272728e259d1c8e635b67439c68e5d9cfcc7642c90b641d673b11a85d90cdc4f20cd84f5556c59e35089ca08f89525568e9d38dc01e3fd8e3599fc9ca99f673708f82719ccc0f209e643327285a290c672f16fa4919cac88608188ad0cdc0920cd672792f8e915abcd6e30296ae42e4fd34038fd13d8cb4e8624e733d88e719c8c26a7a5e66a3995e7f7c89e7e0d99e959c6d0e63ec671701e810109fcae230e426b09f88d209a4e9b3a689c21f28f623f0664f37ca6f598be6d63d2645b99a8f5187bc88e98b432722383255adcb2a25280fa19e880e1b356af31c907b41f90795aacb2235b569b0d89ea93c9cf2643996973d285d95a4c0e21c7555b4398f4a42a8e861768d6e0e0827946cc85692c4e2b2728e29434e71643440db5ad91b25a682e60365427271a4593cac95299340db5ab969235089c646c969a3ca82de5569426167895208f8e9e4398f4a42a8e861768d6e0c484722c180e203d81d25aa969616f886a1c580da93ea1ed892d68e35a569f271a24946dc20609b51b35a78f2a46c91b69b6c5a6156849e15a854a0eca4520d38222997c22a013653f08d84f63498d3229b423708da65d5acc91e24685515a9cdf612086055a8c73a268569f5ab96b6350a6da5a9969225089be3caa71a167955a275825e0b581a65a7881627b900a40390be35a8cfe92496b234496a2127888e08ca53d9c6d6ae35089423caa55292496b19b8c52213e66db16f8f29954c9be26b8d7a9b64e9f3a790e20ac8986378645395484f62af84ed5a6d69a3ca85b655689ca9b896ae16982920a596b608180869c696b29c8860a37f96aa914a2a726da2a59c8d69a1568f299c7ca1635a671b273a6ca37e8d9223b8dce906878e05c671743590ad9c4c49e9c3c56a153c3fa152c54a248854d8a9cd7a350888624d8d128a967079a78d61916e45a0ac66e35a68f2a169a6e2156a6be182848238066e35a68f2a928c5a6924cd92924614f2218d1222b5f1734b88c15a6e4a2556942608f96ae9b89f1625596a25a696b234489b694e90555a6e6e27c589565a8895e5a588ee928955a509823e5a496ae25489ca2738d920a4829608182723a190e63a7a70e5ab895209c8e8a4358fca221905622a8cfe18d8dd21e396997c5d692928955a9c1a6e22738a067c596b2928955a509823e5ab89522728f2a99190e63a782ba061969e16f884a216969a2fc96aa2e6a14d7c5e6e22738a0a928955a5a48f2a37c96b67c596a9928e6e2273a4a23ca66e39b896a5990c23e99066e39b8955a509823e5a496ae25089be0a4820609c8e863a390e642d8e9e40089e69c3c96a0aca70716796b59b8cf2a9b7c9d69284e270ac8e26176653f13ea4fa23162a722b8fca3f490d640390ae43a90de3588dde))) (q (q (packedGroup 6 0x99c89e1a29cbfe37768a30238669a27c8a63f4cfd236b689b27182423538f7a43d8ddda25e81a43c689308f818609ba80399aa801a23c19e0b167eb215a7e9a22c86a2578a05a21e47622b68831dd897e36b687f08c8299a1ec94e33f88c618ca7f79fd86c5a1dc99e1eb4e1b0548e19a1cc1760b5686f02e8105a12cd7a350a849a1ac23ea19c18642d686343b82423df685f22786369f4a3cda16cfbe3aa4bef3738dca2688aae2dc8bed9caccfe9ca68572e3814e1df685335e8ddda13c8e635a684b3028ddda11cbce95ca79226787aa1e8808e19b6843260876da0fcf7209a683b25f8ddd9d8c6329d868372618de1a0ce41a05c682f3a1a82b937a5a29bee6fa90c68272559f15a08c956280681f29b874630787e1a06cfbe1f2681735ea8133508ddda03e4ea93f97ad285e7de285a759a02c07a041680739290f9128c25612867e3058a7e1a00cea63ee90b59ffe7de28597ad9fec5a29f3a4e99fdc8e209e67f32518b1e1b486ce23888de09b88a235867ef3508de1972ccfe97267eb1a287e59f9c95a7c567e31d087a59f7c24209e67db350a5519f5c67a1f14fe73f990319f4c08219950c72c7a705098c26243167cf43d8eae0ae67cb30b87e99f1c9a6344a43a926e49a22967c393782ad9efe4963ffa7859eec63622a876a9edcfa63f346c326c86361b088a99ecc23234d67ab094804d9e9cd429e7cd7a378679b2e68c6d9e5c94627b675323f82c5128c4a208066cb2ae86699a2d68e22966871ce87e1994c93a34489b622b905692588e69a246a7352893a2218d1226d97ae42a90ae3f6a4961a988a5974c9821f165b72a0a411960c9a6344a56b278a49a22b655b0948201942c8c694d84fd93bce363fa64d31ab8fd9922caa619a64773dc826d39dce1a39d646f34497ad910c27a99a900227b6437937a1ef3fe89ed79ec72a1f05e3312785496cae71a1f057cf02586695f2cb8e1ea57c730287c15efcaa619850e71a2870d435c07a02088bd031c0c624950cb33f8b8e36b50c7095804d42dc9c25ef50b326fa435423c9be9944e432538e412fec9322fe508b2699e3141fc9be9a1431f2a6831d41aca7697443930bc8391418c36a79e505b0bea55940fc37293450270bda569408c2f6960500f0bba4ed0adc9ca0ad433f0bc833d27bc9be27b44970be8495126c2fa12644930be84910d1c2f20d1434b0bc83490e6c2f60e646431868641191c61a191464b18686490c6c2ee0c647c727087c522bc88622b48a722188a527ac9be27a4de32718de10abc9ca0ab42bb27282b9379c9c63794ddf2718ddd37bc9c637b47d327087d11f3c9c21f347c327087c11f2c9c21f243170bb83153ded00e3de4e6f4038e6d3e4d00e3e44fe74328fe5388d0ca3884f374328f353aed0ca3ae4fa741f8fa539ad07e39a4ce342d8ce13dfd0b63df4fe342d90b13f7d0d63f74f9f4358f9d3d1d0e63f84e2f3d18e2d406cf4641a4ff73d1903d3ddcf463dd46873fd8685396cff63964e7f4188e7d386d0c63864ff34319059338d08a3384fef4238ce128bd02228b4feb4098a2d3f9d01a28b498b3fc89893f8cfea2624fdf3fb898923acfe623a4f7f3f788e93decfe223a46873de868538bcf7e1a1401f38b801d277c9be27757c309382b327282b15eec946278c9be27857b7256a1ed37ac9c637a57af352a4455adc9ca910558f215a4750cac88e0ca545b273a6c9437c06e94250770bd9b293f2c9d29224663189866119bc62619b4cfb2258cf9080c89a080435b0c08359283c9ce2834a072738a05280c9ce28048c722388c522fc88e22f474f18b874d199c626199466b18986691f9c9d21f94a132738a111fac9d21fa47e327487e11fbc9d21fb47f327487f10b4c9d60b442c727582c50b2c9d60b242cf27582cd3e3c95e96d4e970b685b5279c95e91b432327983212fec8269d449e751680da5f1907603c89e60448bfa79980f227997ae0b7958e08fa7969dd4bfb03c89e65eb8b2a25489ce37c97ca5f38d4235b90ae42e90be435907e4038f8e3a596b69e797b62168bfa5ee888626d8d123f249e725489ce257a64e21a97ca28189e65f3a79e350a71d41dd7c603697c22c8945a12280f211b90760448b4e7ad507725489ce257a79a42c90be42d900e41d8e969e78a061fd8c7243797cd9e7c2de9e782799e8c25e17282d727582d59e7c23e563612f2e6a12d9e0c6361b166e320a8b9a8fa641f09ea3a703c80d95efc2ae26087c55ecc72a1da5787090920f25189be09ea66e907500b251852290e4e9f1ce87a9148e51a40443235ef945a03697c69e783225f289ae148a3a53a3e4fe35a49e734497ba230c88e2304523279895a9ea97b90c8d7c65ef945a03683229e997ad0c8d45a5ef85227c597ba90e900242d8e8e402900e42f855e03697c625197865169f165eea43a402900e42f8ffa439894626f97ce3508d6e35a8e9e2c1958e09789d633f900242d8e8e3ff90d63e79f165ee89a651680da03c826a) (packedGroup 6 0xa86c85a2836a1725a89665096a1316aa47da83c39e15d6a0b24daa0734489b6a2b6a030908f29a7fc86628369fb2579f11a7dcd4e99ee67a43b69f37cc9e160719fd5a7bc84227a6943a50a785a7ac65608b8329a79c7ee23d8a0146dd1b61c369e39498399a77cbfe33269db4298ff9a75c0f209a69d33448d69009c02604167bb24ca7b9a73c0f2079697704f804da57c1a61fc4ad70c882e62b5670332d8a0160dc85a30b8cd52e5cd7aa034ad72b583222e5a4a260d56a715685b25a95837a57a70260da97337d8d92a7467030b6a70251a93f6515a9b251f67030b6a972567979660c982608f8d4e1688df69c09829a5cc2daa73a976a5c95a637da43a996900233f8fe25eb69cf364a9ce37da9d399685aa15b84cea6969cf613979ea6ce43aa6be82a3fe694b0309211914c5aa15b51b702090992e5e95e0c88b9646d946a51b947a51d89a6344a43a3ffa49622b8206a5251b70c891b648e9236169849e156a9aea5251b70c882da46d959e56ba9762698d1290e8ffe925a9b146dc32208fa45248a982e26b91b69e1645308f8322914924e90e91b7400a66a46d6453269832290e8ffe400a49699aa452344a9b322b82060c8a94b169855a127856e13d84ee365a5bf2af8d35914c23e49191b7156849e036a45203c91b52e5c3220b68b9651a946e51e93f6515a5be51f4b970c882da2e5982260f95a25e6984260e8d7a344a80d2e5c3220b6a95ea52959e2e595ada52e95ea52982e60a979660c8d4aa6c694b2e5a94a0364b970c8a43a3fe90022e58fe2344a46ea6697a9a72e46ea71cebe90e69c303e81e5a6fd01239c81e5a6cc5a295469a7120a98f16a86059fcc9a62784ad70c882e62b566d39158de92b5c322a578ad6a63a6d251b97dea6980f6a6c98399b4c3222b5a98e928a95e9b4945e51a945620d89a60b689e24fd8ffa937a5a29be947d9b4c2da9fca6d290967f390e8ffa400a4de9688b963f88f8a99aa7f2564978a9be97eda63e98e0c8a95e51b982260f8ad65f78c3ea6fa9965e669bf03d983aa64cd129ff698fa57a98ea64946a51e89a690e8d123fe8ffe400a5a27b08fe2a60947da64cad6a64982e5f689aea6ec8ba03669930c88ad60b6a43a4008fe23e2a66a9fca99256467f3210a7f1a6dc0f6a6ccb1e285698fa639475a6bc56a152822208aa9ab0ec834e013698fa63832230fa997380a97b156a979a63c3229098b963fe4ee71568ee59b4cffa968a4de0b6a9953b9c8fe23e85a63b94b97a6397a12b5cad60c88b9651b98429b4a9a792897999b4c2da568823e35385a2364a9a29b48dca33f983a90cd7aea0390aa261a4de90c66d336485ee9b469a33cba6763aba99f43ba6f92e5cad6a5783222e5947e51aa43a0b693f63fea5a2937a6fa9289455a66cd4235a4b970c8a4a22e569932698842a644b970b6a4263fea4de9688b96a65d8325e5a6fa5674b9726988429098b96a5ca99308fa9912e5cffa2e5a98f968a4de615a6faa5d6957133856da50cebe5eb4ad70c8a95ea558ad66088842a63a94203669930368d3f03c920d2b5c322a57a9562b5983e90e8d3e5e9a98fa54a97b169a70f127a70e181695330f8e0134fd8522e5d0023f8a75a2c880d92b5e95ea54946e1a7a43a3ffa49621089b6a5e88a622b806e401907a4008fe2445910e51d80da11b8b2231c8d6231d8b5a2b58d3e2e68b963faa542190697b3449475a54c322a57a9520b695a208fa97a60e80daa62c0f2a5f90be19c8279a61c1620a6698335e8d4236b8d623108ddda54e43a4008fe20c8a95ea54a97634480daa5fcb2235c68bf061a8be1f2697b3449839a01e80609e69770b695a9a5cc2da562696f0ed8571a5ac1860766967061981da58c3768ae695fa57946a2519821a57c93a24b946da55e95651a982290982da400959e99aa41f08fa41da55e956156a95e03690bea52a45e344a43a5e6946e03ca7fda57c55a0368b2235ca75a34497a5a56c1c606ea8be1dd695760e947660a82da56aa95308fa94f8e99009a52d7a651e983e09080f2402578703c9785a51cbb23ddcf763b2694351a982e5e5982203c89ae5e1693f8b588a2819693b2ac8669a4dc1920b168b735ea8b64338dada4cc1869f5692f229a7b61df692b26ca48e9ed88a53eacfaa43d568f5a38d61a49cf7a42f6923093a6963538f7e43b691f1a681a292d691b0cfa235a45e4de0ad69133ac90c1a43e45e9e1690b3f88d69a41e8a20a66903246871da3fc68a1f868fb25f8775a3dc08e19967bf9ef88ada3cc66e2ac87a9a3bc2d6a3ac18e066804da39cb2a9d667cb05d884e1cea7c9a19c67aa1968e333fa4699c1c0fa2caa705a37cb2a03668db353a79d988c17606ea6221fc68d72b09099a34e62607668cf85aa0be0d9a091a32ccfe37468c7302a8c31f387ca238a8bf26082ada2ec46e03668b7968a71a35e8c0a37788de1f368b318c8cfe98a67f303da7f13a6c23e0618e9a09c5ea318d89b27a888a9a2be24a22b68ab)) (q (packedGroup 6 0x10684166f35b7b6eb9b79726dcda1069d016ebc1260e68b5eaf283da76a5b676ce8eb6949a5926d98b6641d839a0049c726dedb7a105840a6e85b7b6ed840e7265b6b6f98f0aaf19b6a7499cfa0f99cc66de8eb6964a5267449d4a10f84467228eea6eb5d132d990760e69bae004843a71c9c8973edbe67499b6a3c283ce7508a8e0c68eb6964842e10884326eb9c8a7529c0702b9c716f9c992164a47d6dec2ee243891224588f20c783169809b7a01a9d521e790a26f95b5b1218e016cec2ee0c783160c6805a01a8a822a58a8e6d69b3a0f69b7e6b79b5271d9b896cedb3a7019dea76d9c7722dab9d717e5269835b6711f847a27489ce6d983da73e8a8e2d6831a3b2a5967178baa2e78752311887a73a5c5f2738d9e3839d116e7c0ae0d15b5b77383da6e04f0baf189926d6839e3c29b9e71d9c5e714841a15c5c5f70384620f95c0f2b889d22da8c7a30e5b9f6e7847a95b9c5eb019c0d95bcbfe27489d6164a56d6e7c9926e7857195bc4561139c4b04c80ce06a5b9f712a56e1029b9e2b69c4195bc3e62739c7e3288e1171ccada0d14f0baf1839e7129b5aafe9c720f6abfe05b9c0e0a28f0a17e9c7d3c2c5ce7149c5a13f8aaeb019c5e181a56e3718f32321a5263c2a60e11d9c76b02cc3eaea6c0717b9c7daffebc6aff6c032f48e11affc9ce27582ea7036bfb71b8b8e71289920f985721069b9e2b29c756e7c40a10684167109c766e7a4e69599075afdc69e21c6bf302b8ad20d16bef27489ce5ce88065ca6beb1378299af9c4d215d6be304cabcdaf7c9ea27b8962af76bd7264abd5af7c8ca1f16bdb038a9699fcc92e9fc6bd71278575af1c992a84abc6778c9ce27582e976adde276a5bab06e9ba9af4cff63b86bcf02e81a9af2c90e244891623c9b6a6e1841a6dd5de3778843e72c6bc76d583c670a89921318575af0c0620c55d6f0e58399147dd6e746837a715450f09385a2a68851d142c50e2398509aefc37a0df9ea9aeec4f222d84edaedc0629046bb31bca535aebc1a69e86ba7ae99a3a20a88226796bab2da8be5ae9c82a20d99a9309cc261a587e1ae8c73a2138bc619787a1064c1920526b9f1bf8aa6020866da5ac806a5a692f24ca92d24fc93e27b501729d9015ae6c16e0a66b970208aa61bf8669ae4e18e8428c5e8606b23350ab21ae3e1d67b5836288e6b8b41e9005ae1c69e2cf61a30c19e870c2856979bcab22ae8dd579ade6e0de836e0e09e6979bde6e0df83667a15e6f8689e6dae0c3660c66b7f31e8561aded3c22c7931daddc79a21e6b732ada545adbeb661606b6b0c0835a00f8bd9ad9cf3a93c8bb195ac92e95a6b6339c9011ad7c84a2806a37a8d8d6d868c372868675f2508b229d7a785ad6c9567c46a77a8caa75ad5c2da0a56b53250a785ad3c7ca25889e1ad2c9aa2786b4726a882a2786b4306781920136b3f06e9fedacec17608e82c5abac0e2aba6b37251883a03d89eeacce66e9f76a17400a42140ed03a2cc4fe73f98b31a6bc24e3528942168aa169a8e9ae9e14e77015a76a0ae897a0a182820288f7e086861e39d65cb3f8a66a972432725697b60c98cfe081a6a19c9c2f20be85151b4c9522c780f609ea7261b46b2f2548271ac0c952a6d65cb254a5ca5eb68b326ea8b11f0c97e1f065cb9728271a2ccd7a2e689560e387f61caa84a43a8f9e7b0876aa2c8dada80c72a30287763ea8ddd9a8cd4aa80422faafab020b282ce08b825a9a86b2b0e783e5ac9cd7aac8cd6a93f8dddac7c74a0136b1b24782d5ac5c95a0c96b132dc874dac3c95a1c76b0b080804dac1c08602388bdac0c2caaaf88fe09682ce0a388be04c808e0136aff25c872a1cb8fda3fa80aa1a16afb251a785abde412abccb32abbcff63b26aeb23f891e1c669c7a7197adab9ca82904aae31778345ab7c1760ce8451ab6cdf695c6ad7353a5519efc9a69ef6ad33538511ab3c2da0a468ab269892ea2a6acb3dd8641ab1c5ae0b36ac3094a681aafc2520b24ecf3b3a785aaec7da21e68ab20ba8a9aadc72a1f26ab333f8f29aabcbd23736aab0e78569a88c242a8867ab096a7a9aa9c0f609a57c7208872a19e97c5aa8c93625294d5aa7c5aa1836a9b254a66a9f7624b344a249aa5ea122fc6a93257886a284624b89288a5a4bc9b218da92d045c24e04597c1a24c67aa246a8f352aa09394e4f23946a8b3528d426406a8723f9f11a9bc942a9b6a832f483e5a9fc23e045a769a9ec0964266a77353949da24c0f6a246a73259a78596ce5b22786a6f24d89525476a6b26c88ada99caea2b98925a95ea561f96a632089ea1a97c92e24e89325366a5b54989466a56a5711187e1a94cf9e1dd65a721187a5163c31a969858da76e9da278667399ca421a93c24209c6a4b635965e1689ab1a91cd42a826a4318d88a93a3cd7a3a38de1a8fcd4235298d9a8ecd6aa8dcebe2786a333508d4a5296a2f3508d4a63a6a2b344a8ada89c9523f8a66a35b88e609c6a2308f95d1a4ac636a4a6a1f049a5cd) (packedGroup 6 0x40f498f1739de226389920a484ca6f7856d6bec40a0fe8571263c98e1739afa127855d6bddaf66c25afb264856e1088575263dbee002898e01d808a6ce80d96bac2ea0a44b2fabb8b2d2f0d08e176498f00280da6fb85ce264898e2739b4a3848e0a3678bc23c29aea3288cba1628dd23d084ce34ba59615d9b7604d9afaae787a205c4bc313184de1388bc16ddcc3e3c29c526dd8ca27529d422d6a5e56d2c00a0369cbe756835e0da836e71f9b4a6fd9ddd2f0c00a2648dd213e8bc29515c5b0ba9c3d715cabe9515c4b022ab71710caaa70bc08a9515c0f10b85756ffccde1265bc70de80d938fce3e3b245df6f18bb10cfc5de0cf5bf72aa9be56fbdbca0a55be701fa5456f7c3fe15d5bcb1739de16f1ceb696a8499002c00a11e847e2bd800a11e9de270f5bc3264a47d6cdcf3294990216bddaf66cd837671b5af70de9af56edcaee6ea5baf1378291002c992a8480096eacca21585b871c18109125cf3a3c584956e0c6fe0445b773228af5147c186650400b264839e15d800a1349b81002db86264839e15d84ae0c2abd6002851e0f99b762a78aee0d6803e97a5b87264839e6e185756e8ca4e0d5804d6c2dc526c2837e74e5b9b03081016e2caee0d65b871329b8377882916dfc0c202e84516dec1866e65b777469c8e0d79c556dccaee6d9c0c20d65b5f2d783996d4c3c60a65b4f08fa7716bdc3826bd5b433b2a5962e75b3f2d9a9e16cedafa7229b0a0d89c516bedafa0d7836a6bd5afb6be83767105b1f2d68ba16c0c7be9125aeb7169d220d79c953c2cf0a6ba9c420de9ca96bac36e0d79c6d3c2dc5274e83667224f03264aaad244cef2321857d002c992a84800921bc69e21b45831779c05002dde20024447264aa0d002c00a0538295046c0a671c40530498399002cf0aaf18912118800a014805a0c58eb63aea5929498f02111811a0fd9b8670385826e0411baf18f0a244800a014805a0c58eb6964a5263ae8f0211183ce04d81196b8c6be2cc4af72738e11046c9d226489d606e811a06a8436109842e0279d9e72d9dae0cf85061749d6275d84761338c3e3749b6677d411b27389d66f39b9a0468476243c5ce0ba444711882ee0f983e22438af66b89c0e11181ba6f1903e6e8444707484466ba8c3e320847676985d27635aeb27589d204c81aa0278b6a2738c3a2b183466c89ca56b8dcb60298346288a4152bdc9d22759c4a2bd81ba6f34af72748b6a2bd8c3a32081ba0749bc1243dd027039cf240f9c861109ba9014c00a24484623c2abc60e783e60f880527409b3e2439bce3ba9cb601d9aea7748a820c69ae23ad5aeb030810a1c181c276f490f27489d6af8405327489d6703805273c9b36243abe26f1490f7038eea72a890e3bf9ae3949a609014ca820c68eb63aea5263c080526c09b1e6baa60a6b85aeb2739aea30f8c660039b231e6aab96bac47617484466c840532a0831a3ae8f0227489d62439b3aaf88a820c68eba3c080526ba84756cec9d2273879a32088796bacc6673a9bc23ba9ca5243cb6a27484422bd8c3a30f8c820148475160c58210a9b5d160cad20d180ae10d9b4d046cc3e2748b8210a8c3a10d8ac62b8811a3179bca6e79cb1046dcaa6e79bc5002c39e002405317389ce275805207082ea6e6405327389d60ba9c2d002cf0a2448582118abc60f9800a3ad8ec6964a5269508052046890e27489d66d481ba0749bc204c81aa02780ce71c9ca56b7cb660e6490f03889d224389ce23c87121c6879a3298879046db4201c8a9a046869e6da9add046db3a1909b723159aea1e681196dcdb3a27489ce6d4811a203883a69a8bd66825b5327489ce1e68871046c9d227581196cec9d227389d61d4887204689d22739b2f20b880620999b56bac9d227389d630f8c5621b811b73a9b2e2d990760e69bc2046abcd6b7db421a786421d4a60e6c09cf21c19cea20babed014c00a023879e2aca59e19a869e0149b6a6b7400b0c5800a0c65adf2ac808e1e7866a6b78b669678eb63b0a52639f839a0019b3a08c9ae9014c69e6da9ade2d9805a01483960c55adf73c9b526b75b6b2a08c522b2aaf20c640531a7805a0c58ec23b28e7e3fd80522a09b573148aca2cc40530149cf26d4c6ee0749ce9014c89e01481d208c9bfe1bb9bf56d0e60e7385b3b023879e967866a22780526b7db021bf9cf1014c39a0068219002ca962a08a9a2878a1a29c8052001800a016806a6b7839a3bb8f166ce9bee76e84da1269d5d6cec79e19a9aea4289ddaae59b416badaea1bf9bfd6b7dce26f79d0a1e788b6a9e458324484623c2abc60fd858230f9b3a3c1a4f20c59ade0c65b3b27389d611d85ce0ba9b55160c5822738a966e29b3a6e45adf2a59b8a2a09b822a69b7e016806a6b79c766d445830c68ec23219b926dc89ce6d98d9e38485ce1605b672738e016cecdc63804913243891224588f26f99b6a6ce83be0ff9b756cecf0a6da9b3a3ada5266f99b667269b7a3ba9bae6ed841e76b5baf)))) (q (q (q (packedGroup 6 0x66068ab3918e7a344996e25089aa9e190023f88d6a35099853c4cd4263d4e7b39e93ba4ef82da1d5eace08a875539ece7aab38f12081894208c952299cc24299c4f133a582326334e7bab3822a39eab5608182da3c4915216b915607d4f13090a8a939ece960b6927e4a08757ad585ae07dc2ca0b3813207d463f35e894226a89be9e19dc63c48ffe18fa4961d5a14e0a0857e39e8211391ce4652f95f265ba422400a66a250a7360819ae9b11c95a9726c2b9f9ac1f6fb8715b06d0be917ac29926cab2a9e4fdf03081091d5dec292589ba24d8d1222987563f753b7207863692689e1391d3b65058e46b0695cd3b3cd423b36c1b599ac1e156895226e87529e190023f8a66a55e89527c880f2239826a35a820633f8d12b0e9655391d666505ac1e26e8242254a786a7290025958fe276fa5ca2568e454edec1ab07ac3654cac1e6378d4a08f89524ed89ca6af85a235ea696045a80e43b90f6344a66a3ab8e763fb460711e8605b10c0f6a1e6c3f18c88c55c4c0f65c46c1bb06ac36b076c3bb0ea639b0dcd9ea6547571d58dadb06ec1e20b89ba250a786400a66a3fea5a2b0da6965dd9786b066c37b0d9499b0ec95a9426c3708fac337c896d1b07ec1e59e9abab0ca99663c6c33a6b9ad5b0be5362316c2b20bab49b09c2fe13b6c1fb07941659989aa254a786400a66ab09a4a25736c270909f2255e6c1f928ac1a928823eb079abe908900299a9f225dd6c1f364823e350ac1e637a9a21688512123a451b07cd42908a9ae3fea5a2b07859236485720e7979db08c23234ba509b07dc6e3786c1b54c954aa6b9499b05e736b04e66eabe68cb2e3a8c9a98e8f6a988665a45c936a9a8fd23f18986a455f0f25788527c36c0f16790a6234a4c1b01c4660366bff1ca81860aba85a1f1673f9cf8d6daf2ebca8bf662f920aa0e164848e176a62e1446b7f937a5a2adf6be3165823e7a497ae42a90c29378f5eaf86a0f364aa0dafec23e16790a69e990ee43da66a3ab831206e82b938ac59e38a89865a76bef08f8f2e9b586723ab8f4a0c4abe30ae81ba176411709082720458e86261a5a293a6bd78c1a10e27fa2e5af2e10627fa2ddaddeb7685068fb259a8f9af1c5be92050a7350859e1768e263d289864296b831768e263d3896a260aa51adfc59eadee7ee261a769adde39627fa375adce2aa27fa2b9ac9e4de96882b6261a7edac7c5be78c6af32559d49aa8c95235b63431d9a2cd6d3c9526d3606b27fa33a7e48dc66fb828a8d0a326228a069a59e96656c50d34348dad61fcd4a350987daa1c166a98c22a0a76a5b0578295a80c62a2248925a78e3328d687667e6697f6e883599ffc6362caa3c59fedefa8eb837e87c67df1d281499f1c71e1c4a79b2a990996cac0ba01d81093f7c88626c8fdd5abcc0a5ab8c722329b2a41b56af35096ad28bcd16341849a9558a2d359cd662338d7177ac8222c79de99dccc2ea3f676f350a6eb3028dea9bcaab59a2c9b224d8b1e18da68a35c4fd324d8fd145ec1963f2517745d917a01351a746991aa013667f0ec839e05c660b17182cd0b4ea860b465c30a48222970829597bccfe37264b330ba4b197ac2920a5808696065e72578852281659f2e695a5966c9ba18da249960cd92920857295bc3b205c656b33fa3d590dc8f628163d7255a2a708ca639898cc0a2008c6d88bccde9668345884c9c69688fda25da7ed872c9b2a9041f709681f601361b32c88b1e50c5b6b0de9b6986bcd4a9d76123350ab257c8c9529cc5ea324caa617a4c9529ff5e7f254a97d285c9522855df3093a7f977ac9327a846c324c86c16e8c3026e85de32a8a589777c9a695a5ddb2a0ab81774ea6ea965dc724ba7c576fc9529d64fef254a7dd222c88a3fb4ce32228ce138bc61e38b46871878685722caba7225dbb35ea55d76dcae2adf41931d2819176bc952aa8431f170a4910bbc2ee0c75dab271a2a5769c95622f5d9f364a6e91f0cc0a1f08de5277c7ee1fa869aac7483727788364019d8f41e8c75758c88e97b5d5f13f84ee33b8d35754c626752c23222f5d4384885d283b5d3b16a8601749d0ea748dec236b5d1b200aa01744c62618ba76d742c95698a5ce37389e7e0dc837e86c4fd33448fd1740c2320a45cfb2749cc573ce3d68b68c4a8f65ceb4568b1e44e5ce37c8a2620d8a21172aeb7a4ef506379a9caa418a1ae0dd9e91736c8e60ac5cc718b889272fcd922685cb718b88922685cb33e9900572ade6a7ada1ca0d8a22d729d2c218d92d1726d37e4d286364ec4fd326d8fd222b5c9720ca799439c8564395c8f0e783e61358569722c8b619b4b7b2b88b7a29b5c87250a58171fe4360ae5c7706182b971bc966261a67d714c4ca15b5bf75c0956216896b96fbc08e2aca59d30ac4ca0a44c2330a8c2229b5bdf5be96ee34496fd6f3cc0a0619bcd6e4c9d22739dc677cab766e45bcb263800a0c8498f2639bca70a5b7732c84896d2c30a0c18575143cd4e1435b0b2e28a6d40fc2f2) (packedGroup 6 0x52585a6127ac6d40ece4605f822208a903a4f198e6a69cdf69dc84e6a6953c7156849e92885a615a854a4f293c6a6a503b05f822a0888232254820626e903ab18aa46632849e169856a15283064e6a9a9b1fcf2a33fa771b18e6526a6503b156aa2ea8a98c905fce4605f903ab189412b1f966e9dc8cfeb1e6c7f5048242352ac7a33f8d12594a52255da7765826c7b7a480f255d6c6340e8d4a05f8e46b18953eb1e953a37da7727678cfea9ba90aa676c6fb1b8569b1ec48216a8d7a77c8176061950a30b8456b1bc39e51b6c63b1b89520938d4ab1885a2a68a99e1468fe299a9dbe5eb827a33f83729dc9765b18dacab18a771b1bc24e3528752b1b85a29a58d7a43ba80e99aa67633f8d12144848e13eac76b0be522b0b6c777c89749b1bc24e5da895235280f29dd9e92a6499ea33fa5226a66c6b2ab8d35b18ccfe7a480f25da699f3a9a99db16cd4a3f8a6765eb851233f848e13d6c4b99a9f21b06c69a1fc503b05f875240eac5657269430e7845540ec17e40eac5a525517b0e7844d40ec17e40eac5a45e669f350a77545ed88a08f895220980f609e8e9292f96ce2caa69e9dd503b05f8e4645eac5a40e563b39a81d540ed8e608f8952a8ba77233f903945ec17e1d4917a33f8d12948ac56632517b08f89521d4ac565b39f2239290c2a8b8d6940ecd6a42f86727c896cd3eccc2e1fb481f45e87ee1abc1a201340ab2b380aa1a1903905fc17e391963a1ab8942a50940226a881e2788d4a50090023f88fb1a50e422400a66a3fbab3603c9565942cf9e1db46af1ab824e25089aa1d4882e2788ffa937a71a968ac6eb1aa69633f8d1253a952ea19a50a2318292546829a17e85f2a288c2e2ac8aa633246af90890023f897ae76f89aa250a6a233f824e250900299a827a35289be9dca9422218d123df86ae68069432c18752b12a50a23182920a685faa2885f22ac8cda3328c2e21c563b05f8e46b18963a25089aa20b89e24008fe2a50941e9dc8cfe9df69434008fe29df8cfe344a52250366cf99da6cd58ec24225089aaa50ac1a76f97ae2c18cfe948ac7637d8dd62e3829a0539bee9e18ffe4008f9e99a8feeacb80e21c587f6215877e1dd88a21ca9639b1dc24226a882e34f9581a50c94226aa94209089aa33f8d12948882e34f9571b1cc4aa15d6c63b18ac72b1bc94226aac6e33fa7729a89555b1cec6225089aab1b8cfe344a5229a8952db1bc94226aa786b1ac942b19d0023f8a77db18c94226aa4229a890023f897ae33fa52233f900299aac4a344824e9dcac4f7c89781b12c24e400a66aa29df225d64fb33ec93f192cc0f667552e303d9895386c85692c4973250a7864008fe2a8c8d6905fc17e25cac5a4fe4973391817e25cac5a26a95ba22e955d25cce1a0caa52234c895a754888e1d4ac5618ca4223ff8cfe250ac4e4b8417f3918e1a05fac5a25c50672ed8a6d25cc972350894226a882e2788ffe3e78ffa96887520a4829a0539066a2888c6350894226a882e27890023f88cfe35a52e72e39c8d419c75234ca50a23185fa17c86322ac8aa61db8cca25fa8a525cc9aa62694a622e96dd05fec5a386832a18ca52234c8cfe2569d52223894226aa7864008fe24b98d4235889aa250a7863ff8f9e1a7829a053817e20ba42e9238726652948d05fc14e350894226aa7863fea5a208f8ffe3e7a4de26f882e90ba48e260897e25c872e0ab8dde3f6817e2b286864198c194b9c9aa250a7863ff86324b8c29a0538f9e26a92a220ba42e92397aa1c998c600289a22158c261c84e1b4b98e1ab1695c5386ce1a4b98752b1595ba4b893f94b9ce1a4b989aa1d4ac56621949222e96c94b9c94226a8e1a1d4ac5620b89e24008fe2b188d424b98d6a33fa772b1292e262552e735092e5b18ce1a1d4ac5662694a64b8c0f64b84e1bb168e19b17c4821806c5b1d4ac57156ac531699b5215685a605c6c4f4008fe2a665b53127856a6d484ed05cc49e15a84ee0a681360228171b12d4a6528863f344863d183c4821834e1b3868d4223994a626a89429e1900299aa8ab7c896dd4a5c5aa7234e1b20b89aa250a786400a66a3869492571823e4a3df225b24e1b4b9888626a89429e1900299a8fe23ff8f9e3fe869e26f8d6a35b8cfe3458d069dc94a2575928e4a5823e9cd920e3df9f22228820e08280e62b38b32abf902e386876d9dccdf6996594b215a7714b9c9aa4b7c9429e18e7b4008fe2a744e473918e7a65b94be4b789aa64588ba5bd52e325089aa20789e24008f8a18d86c6238920d4b7ce4639e996e25094be4b898724b7820699c52df0908d4a1a7894226a89be4b792e69e18ffa3ff900220ba6723e78fe24839dbe5eb8a7a33fa522657888634188a23f68aceabf829a053a42d4b8ce4639e996e26a89429e18ffe92592e20818232657a14eb1252e33918e7a65b8942a2a995ea7a832a18c84a226a92ea4b8a7863ff882e3e783220a6814e057a48e013994a067a7a1a2ace4639ea8aab12c31e)) (q (packedGroup 6 0x1dc89621df417f2c7a3dd03fcd2eb0e400b00285ea70b9d8e39082e60a58086344817e0818752132855a03f85e799f856903fc5921799f12a7e892a5c380fd390c2e605fa12e0b9829605f8c3e3678752b2a9d3903fd52e5d698da6768b2276f882203f8e41864c0f22c88a155c3cd429e990ee3f8a6c635b8b225c35d8f70b85ea344800a05f8b9a547974a2c8823eb1d8e9220c846e763613384c8ab22688d9a2f95c531bba4895dac34e1554bf331d907a3a445eb002817e2e689ba1d49c2e17a976a71482e6864829630f82063678bf20f3a1de35d8fd236ba1da4368d423f8ac8635989522c8943d877c4ca15d61db5d6952e254823ea625c535da82e605f8b9a864875205f8c3e5da82e636785ce2fc82966fb83de8c7a32e877857e01c8a9aad9576b0b9817e2e68c3e0818d9e1d490a281ea7ae08a84da13a84e60a5976a169a34a2c78b228a6a1d95dac602b2e856917bc93685345eb70b800a05f8b9a08189ba5daa4ca35d85ea1789c5117ac9ba0818b9a9328d7630f8d9e1d485eaaa5a35517ac4da15b85ee17aa98d5dac00a05f976a8d464cb3f48dae547974a4368fe279f635330f8d9e380a19d5dadc2e002817e2e68c3e26e8d9e1d4a07a9eb84e630f8d9e380860a8fe85922c89d265da62b38aca352315a339876e32a876aa0a2e561332ac8b722f95c2f08c80092e5c0722a686469508ec690449732dd8be509dca462f9417f08189ba367823284c817e70b8972344a4ca15695226338d4a08f9aa69a585a243bacd63f8a67609d497384c823205f82061568b9505fc5ce0a8817e0b98dfe25c8486aa76b3f799ab3e844497317382a205f82e637fa88a08c811225c8d1251a9e66b33c0f603c970d25cc5ce0a8817e37f82e625ca19d84cc23217382a205f82e6b33acd270b8972081a132344a7126a9acda5486cd337f84861846ccf08185ce0a8817e08cacce70b82e651cacd2344a7126a9acdb40e98cdb34c20608cacce17382a205f82e62e5a713169a7129af613317382a205f82e684c497308c84e6136822a33f85ce0a8817e0b98206b3489720a58b96169a6be0ef85692e5cf12a8295226a98b96633497317382a205f82e61d4829695b856a1698f1251c89725e76cd73a18e8a968a4969e9a14e6a96cd3139accf17382a205f82e65a9cdfe5a94f2b08f8f29b2fc23eb2f6cc706187c5b2fcd423ca400b9dc8009b28c0ba0406c9f3508d7ab215d2735e9d25a69d52e18d94e9953c2fe13e63bb0f78bf18a6cd4a35096dd81fca362958d3570bc93625495213c4cd4a3c458cb2af83d270b400b002a9a636785ce0a8875218f8b9a0a4acbeb2885fa17885f2632a40a8e7a3068ee8bf281f83de0f29fce953a29981fe39e81fac9e8876ca3b2f85ce0a8863e2e6a9a63678752b28acc613fa35ab32c3d62fc6cc713fa35a3678ab62f9abaa2918562b2b6cc33678e01b2fc29217382a218f8b9a002aa6ea698d9e1d48cfe81eacbe17e85f29eba2fe8fe8b22314a1225da6cbf0028d9e1d4a9a681e85ce0a8863e2e6aca28d658cb344951e5d2855a2c880f228598c9b2ec3be95b6cb32aeac6b023909981eec92b1a400b9dc80093eac9ba543954a9238faa9e9400ba6985ce0a8875218f8b9ab28acb2002a07a8e5829217ca2feb2da21ab27c06a15f8f3a93cac9d002cd9eb268be62db8b722fc888e00289a1b2dc4e2b0b6cb3b2885ce0a8863e2e6a9a61d4ac3a34ca35a2238d9e2fc8be6002a579b2be2ba8d78c528d35d27749a7a5b2ac3da2fc6ca723c89a1b28cd9ea698e01b27c46e0c56c9b2ab8ab22316c9328e8a562f96c8f11e8601a69c5ce0a88c3e05fa7730b9829199cddae50fa59a50c56a7120861105fce4605f863e5a9a9a699c941e37d8d923738bd24fd6673a698942081a6720818232b23a77233fa4a2571882e7776c8f908900299aa9d656069a7a69820620b9c8608c940da69e9a635e820608cac8e7218fd21d69dc5b23e422400a66ab1f8269a69c20608ca9a5b1fc0f255c69a7b2396615a9c20650496a63528242a69ac7e59b69a73528206a82823259456a7572a9a65a9966db20c99e15b4e432ca8e41a69c20608c9652a91967118fc17e0818e4618fa9a6b20ac9208ca9ae555952e20ba77233f9dddb25c7fead26c93081ac8208ca9ae54bac8f20b9c85b20c24e908a66eacb69a718f817e391ac82b23a9a654e6c8f391817e18fac820938d4a081895240eac7e6b2427776f82760dc8519b20c20626eac8254fa69643aa49608caa6e853951db20c24e3528206a828232acba66aa679a9940ec5a204549730938f2918fc17e391903a26aac8218fac8e528a77233f8971b23ec82081882e7218232524463f05f903ab20863e15685a6088822a127a4a215a854a458915ea6a463f156863db21d0d235a463fb2185a608c822208a849e15a854a0c1863eb22d14aa6a6c87081882e721823254b6c832508206908900299aa735b1bc30647fa9a94f1c306478a9a940ed03a) (packedGroup 6 0x876c956ac1a1d9b3dc4724296cf333fabe138acd4238a6813302aab63f08fbe3ac90f20ab8986a0451b7214868a25791b67c36cef2ac8a9e1c3678f2548d6a42b90be9258672229a78e09e6ceb2548fe299a8d6e09e8b060389f0d1b4c83218d86d1b37c23eb376ce711c99f1b38c4725dc4bf37c88b222fc6cdf3528596b36d232b35cf521766cd303d818619ea8020c46cbb18d88a63f58e4a03d83118d4c952350859e8d46c770578261b15cb9a479481f1a2881db00ce4a3eb6bff30b8ccda2bc1762ffa4799f0e4e2078678b05d81e197bc27a6d3a78a3a454bb30ba479479c9ba08f895206191e6237ac8635a89869f090a9479c1861ca89baaff87c62619d223ed477300282a21dc94ba54e91e6a63951e26c82a2a63951e6ba8206a9b8d929cb9496352a8ae33fa5eeb00a469adecbd291a54bb1dc800a52e82a2a63a503a9ba50254740b302c82820a1801f0078e7e0846503344953e63acd421678e8d5dad76a01351e751b877300282a21dc91e6a839aea136a46ab00a659479e50247998e9ad9d2323d458ebaa7aa2e08f979a48ca99e61052333f8a66a99d9dbe5ebab2e0c485121468cde07c98e9479e72e1dce502479aa9e48c8771a35c48eafb85111dcd8e6352823e2549aca1dca4b28d5a9a204590aa3a18cde07c851a76f831263ac49a945903d48ce502479800a0a89232a63839e38282ea83982f609c98eaa359a99aa7c59e16598e9aa5c232a4151e7940aa964799ac9aa5e50212785be15a839e48cd2329af69b7127aaa9a35cd12af85d5f13f8aae75751e7556976647982719afc272610650300287529af8d929cb986e65e8d4a08f8952168a356a67a9a2045a4ca07c8fe299a851a6568d6e35a827a40f8d063b4a50212666bf08f800a1d49976a35986e352997a35ea3569afa80da63c2ea74066bf123a6bda55d86e1689979a41cd3298e68d700299762548752127997a350a6be35a90aa96883229e98592aaa66bf33f8d126568232b0b84f939dce363b7427308f89522728d421678d7a378a4b243b90f642a8e863ab8d6a0c482723448e75932cd4208f895292c90aa3a18d6a09c8cfe081a31e37464b3937a5a2ade632f95086458a6cfbe3f3570f098970d86cc05e0d65c4328f8a4e2d0427728c82755d5ca3e2938b3d5d0ca422948b41548c3d27104edb24da8ad32dc7f232587e517fcfc63f3a5a23e9a7ee03fc97e1db400b00280fe17f8cb63b6952237e82e6516895e30fa1b23d8571303e943d548c00a03f85fe3b68cb60b987525558d42548a5e654588320618c0a9dbaab61648fbe43c8292377829635d808699f8571548c00a03f85fe3b6952a32d8c3e0b987525398b1e18daa622d3a1593b6ceda17882e637ea1353b6ccb60b98edaa7e8c3e0448b4e9328b228624edb5d58cb60b985f63b6895e9798a061fd952235089525d055235e08b2203ca12a1c19e453b6cc3e1d4aa622d3952235097123b6971a2c8a1295d5c95232d82e65d5895e9798a061fda29a35097438d297421ca8c0a0a482063a6629b5e0846e2c880f28a6a1015d5cc3e1d481122d3aa625488d425c48eda5c6846e03c9e415c4d75692c96a72c89b4d548dab23b69a01537c09aa354edb2c786368564cb70b987525a98eda5c4945a37e895e7638cb6548a32e5374cb737e82e632d57130b9954637fa88a28394e651381123308b2a03e9f253b6d6a60b98eda5168dfa257811232da6be5c49e6532dca0e32d9d833648dcd3b6c23e5a984620b99d826a8977203c9f223a4a4be39a8bfa67c895e9798a0669f87f63b65d830b98dfea2281129afa4c95a9d6a6a4185e276069070b9954654a8dfea22aa1a28394e654587f61ca818619e87c63ee8f8a9ffcbfa513632f5118b4e9ff56a75a985e28cb663398ca6bf03c9e6598ce48a5c7632f5a9823e8cba6325dc9f2299a855aa6798f198cc2e637faa9d932d71a922c0f6799632f0b99ad65e08dfea2280f279bc1127995d8f79b86615a9c9520b99d825a9a6be0a4860218482061648dfe04598f15a9dd820b996a66b55d830b98dfa18445ff00285fe76085e254e5d8317f85ce0a8863e00285e25d98b2203c8a1615698e5178cd9276085fa178a9569965d830a484ca7634bef28da63117fe48a8cb85ce0a8863e30f875211e8d9216aa5ea17f9d8275f8bed922e32e74e80fe173a45316aa4339208ad58d5e9a216885118d4cd6a42aa4de968a8369da634b2c880f26d3633f1c18b4d8cbc00a8cb847a60f632f17382a218f8c3e380a98d03fc0fe33fa3d603f8cfe8cba46a00285ce0a8863e03f8cfe1d4953a2548232b15a522639a9b6679632f03f8cfe1d482328c7c8c6948ac9aa41629b1c19e41877c232b0e40ff03f82e674061db255a63a9b29da584bd7ae5b650d71bc90d619a40ff08c80fd763cd929145c2f312a33d5c3c6927584e430bf83060f840ff17382a218f800a1d4829203f953a254823ea62976503fc0fe17e9d9d1dcd53a6b2a43263945eb))) (q (q (packedGroup 6 0x15d8d9634d8aae5f0c32e0f952e312aa4c6430870d179c29a127a926a8aacb2613886a16f85e615b807636592e21c553076408d1263652e32ce8d35430c62a984477b08f895e1d49d528f5aaf208ca90633f8d2618c829aaf8814e3a699025ea92a263d89ba21a847e308a8aa3a28e4a3e79ec24308d662c18cce2e38dae25f87793a6e9ea4ab46d3147823e1d48e9a4b88472429ab06b37a72e1b452ff99a8592b3552e33a68d92147823e1d492e216790a68d4ab7e9328cfe3a18f9a9968dd20c4ab2e37c8b8e03d81d207185ea22899cd4b8c51e08f8e9a36492e23caa72e920aa0e63d8f12164a8d54b8d84e9cb8df25eaacf2996505720981e93cacdf2aab4e9b147823e1d48f2a11c90a6ac1acde1b4849e3a690551b4d89a1b498d93a6c83211c8b9a2fc8e9a34497593cac51e08f87523caab064bfaa8a4c1859eadf8e860c492b64b85307aa2823e6ac9a0264089b218d882603d8596b3792329198ea63e881b2a1097c14bfc23eafe92fe34498daa8f99da6a98596b3780f6afba466118851a60c8176061833a0e7845230b9a654bfebfa26e823e254abe2626acba63652b748ca99d3cac51e08f8752ac1849e3ca9056556ab7e3a1831203d9719415c5be15a839e6164f2b127823eafe8e9a34485be15a839e60c4e9b127a5fe26e895238b8e8a92598329b997ed38bc3127c880f65c74d732ac83e5300cf9e7b0a88128bc206989477f0788e723eb451f147877e1a7823e25489ca4ad8c023508a2e35c8c0665088869cb9866168a99ea688fe299a8f7e1468d6e7c88ace02d834638b8ee1301c832257823e25487521a28852b3a8f2a3e88cfe91a8b8eb3b91b62c19b4ea03a73d28bcd4230f895e3818a021fd885235c994228b9951300d2b6147877e4bf930665a888626c88329d8905633f8d16341a46a9968b8e9e399569cb987e1a082060a4829a27fa0691a0c1861ca883208f8952272ab2e3a68e863a28c02301a4de3f68f9e3fa82ae1a087760a082860558e3581ac95e2818b8e053855e81a678f65aa7624158cfe91a8b8e20c89b2257823e25487521a28852b3b91b62c1a72e61facea6d3a73e3a98fa2a56505765aa762364883226c895e08f895241582060a4829a053a78e655872aa0489fe9d5a72e1dd987ea428fa1a04c23e272a8129c7678f257868a214a78ea04e72e61f676320c8c3e2578e066648a0234488529d8680f03881c61c4863217a4f2b08f89523ca8d6a08190be0a6867209e80e29f1808e1c44d7320c8d719d8d992b15995535cc186a04451f1df895e08f895227292b6147888635ca64e6618d429d89872168a99e0458fe299a8f7e08197ae35b827a19d829233f8b06038871e27fa6599d8c23e924859292c8e867c896f535cc51e26c8886257823e25489ca35c987e9d8a80e660987a21aa99e3f8a66aa3e8f7d5a4c6765a4680f257823e2728d1235ea71ea03886a61c67632579986664886a344a71d35cc95e14789b21d4849e35ca76221a998299482060a68322a8ac1661796763350888608f8952272a71e33faa2a081ab2e3a18e8a3928fda92590c219d88aa9d88d6da8ac49e0a6a92713e808a179671f2218952a494d7325789b208f8952661999221a8d1299482060a6814e9c78e8a3a48e4a9258e6a43088a635c86322c190e61c5abda65569279e38d6a19da925147c23e657996a9938d426598d7ab43986aa679df2b3a851da3ec67635b827a5a4cb065a452b71df823e254a3d633f92b661f8d6a42f8fe219ca8faa679f225ae68fb08f895261f8d6a42f86729c7df225c052b708c829aa7a87524abc49e179c5be1794a2f26c8b9a344aa2a35aac8608190ae0a68f9e053a8f91dfc752ac1877e9c7883208f895228b8206b3e86c2648ab2e3a1a66ab0046c326c8b1ea9086c292588de42ba6c528bc83208f89520a6814eb3e86d24ad92ae6488d429cb985e168a99e8d5a9a2045a4b23f881f21468f9a5eb8d6e2b488a228b8b9217a6c9f39781e19c7c23e254acfa26c86d264799222e68d12b27659b92c8e85407e72e617477f1d4ab0608f8952966901e081829a053a71e1df99166488df2350a65a33f8d6a42a8fe2b00e4b2a678592924985d1dfc9b22548636b2f8cfe91a8b8e20980f61dfac0209e6cbf25488a63f58e4a9bb671f254a71e657501f9668752ac1823eb2f89b24079916b3f9055407c9b208f8952407aa41b2fd95eb2facff37ca6fd966c752ac1823e254a59a081acfeacb8e8a925ad0208fa652b41659b1d4ab0608f89520a6814e966991e664996618d8d4220980f626ca77609e9b4e3a28e922c68f9e39a877e1db81ea1cb9045966ed0a344a59a6488d7aa03ad13617ad0f127832297fc5beaaa659b34489ba254863696688a62378fce92f882697f6d0b08f990eb41d96a350a7765bb6cbfb2f9969ac1c232ac16d038729965b3fd91e648aa466436cfb643acfa65a671f643996a37c80f6350a65a09e8cfe9c76cfb2c780f63509b4dac1c29a) (packedGroup 6 0x44c912e1a18d422fc94b2061880620794b600794aa99394be4aba6e9007c9b224d8886201872a272867a18d86823ed8fba3e7a4963df876ea9082460928156054801d2fcc686147875240d94be20c881e52d943e52a8d925a48b062fc8cfe3748b8e4ab8d7241b8c7611b942d2fcc686147a5e624d8d421d48d6242a90ae3f88d72925a99e164aa6a5208206af18bf20a656931a2885225791b61c38abab3b8dd150fc51e20794b61a1903652f883235086c14abc592168a49252046c318d89b224d86c29a2a6c60818cfe42b829a91a8f9ea1550371d4a64e37c885a52aa82220994b618d9d8e8f04faf2c18cfe3584d73350a5a2ac9a8ae37a481fa0986851b4e72e52146871b4851e1a1881e551847220c95563818d71363c95e2148a0135cc59e4298d72093a3aa16f94a135cc59e176ac0e4298f4a2c788e29c6a5a253987c22149515207c68614795561b48686147859e2078d7254581863634fab0f983e22e3a74d35cc59e30b8d72539a47a05d8d8fac98f4a17684665134d7354a859e2168d7205dab263e0a7fd35ccc2e1fa899e51e839e11fa47e114857616f833a123850e528481f14786861b4859e45791621d489568f5aaf208c8cfe18cab0621aa9ea0a6814e99f881e54581863eb896a25982b6915a7ed2fee53635c86691dec2baa1687791dfc94a1a08d8e35a46871b4851e3ea8686344952e16791e643e8f5e176846650f46873ea86d21478bfa1a1877d38acb22359477f4ab89ba54b951a552872a061880611c8b9a51f8e2aa4582060a6814e1df87751a1cbfa40d86854b8e4ba35a4bfb3ea86d21478bfa4b892af4ab92a654152e354b951a51f89360618e2a4a894a6a8c824e35aa9120ae4e2b1648596a6d94a52fec6863ea86d214792e221a89ba2fe91e638a90ee43e8b8e3f88f5e61f4bfb257952e24d96921768f4e3d4a4963f888a62fe8d655a4c46651452e3164859e16594a6652849eb2052a724d92a53eae56a3ea52af061872a16791e643c90f63ef8eae1de88e20ae4b872e1874d3ead6924b88686a7a86d21478e06a0887f6abc823218c89ba0a6814e4ab859e38a8b9a3ea52af053954a4ab84722e68596093ab815a4d2e21a1895e1b4851e21aaaf208c86325a458eb201a48d4abc7524ab94a55a4c9ba0a6814e3eb951a35e91e643a90ee43d90fa3e78fe23ab8f5e63a4faf1ca8186201a48e3e68fa23eba71a3f88e721de8d665a481d94b8e56a1a18852a088e061b489baabc823218c92e235e91e643a90ee43d90fa3e78fe23ab8f5e0a6814e63ac59e3508d6a17688d250982ba26081c21db587f35985da2c18462aff52e31a1851e459895e754947e0e7881d439c7222684bfb18c8b0643946871b4851e1a19dae2fe94d653a92a734498e94a7d52e546a9a61a0a29a22951e7167a7a52fecbfa344952e167a7a643e8f5e35085da119a6712feddae26e98ea76b952ea6988a63f3a4be2fe945138ac59e7494d5f18caaf11b4c51e53189ba35794be20c8b9a38a94b634486d252c8186a2d94c91b4cd5e1b4903725788523a6ce062804e2b14794c635794be20c8e2a52c872a06194caa128c0aa254e2b35786d22148e06a084d5f14794c61b494ca35e83220e78d5e532994a30ba47a267817691f9df216f9481357d4b20619df25208c0716fa5d9207e9ea21a994a30b899eb1c881d1dec8061f146d314794c626e94aa25288261a194b618d8d122298fce925a4be42ba70650b46871d4ab051a0c8261caa931179c95698e451f147823e1d486d21798d921de86869f9883211cacde38a8cfe3748b8e9cb98da4a792a622189b23458d063a68206acb8e9241e8c763578c061a098c53a6cd921d482920a6814eae0859291f8bf138ac23e11cacde1d4877a254a98a9cb96dd373c48ea834bf336485720ed83b2993895e273a58201d808e2fc874e26889021c6871227fa6363734bf3257868a21487111decd9208f8952350859e8d4ab7e9328cfe42a8e86991a65a374aaa20c4ab2e27f8b0603882061c59bee0a646871b485e6993869e147a72e63d8686af845e71b4851e08f85e6b3d895e30f8e0628088521fd823e11cacde1de8e2a4c185be127856a0e7985a2e68d122fc975938ac95208fa98a21487f65e0895208fa98a2e691e65d1477b11cacde1d4a3d608c8cfe0a68e9a640ac5663145e71b4869e147823e1798d42167955a429abfa8d48e2aadf858a42a8e863ceaaa20c4903629e81ba2cc82ba2b2a6d1179c51e1b4869e1de85e61a1930612785be15a839e60c8d12616468708f89522728d4a1659232b37abee3a9851a14496b60ae80ae337897a0a0818606e849a0c48a163c78e862b486863f645e714786d21de823e254abe21798206acb8e8a925aa6a63698324a8c5bea6d45e714786d2257abe21de823e27389ca1d4829a17999025ea92a263d98da4aa89ba057816621a847e99fa71e34e92e261f84aa654c55e13d587f01390c29f180be1579d7a24952e3b2c92e2)) (q (packedGroup 3 0x1a1851e1b0877d207ccfe9ac477f3738d42167877e20c8472b0390a61768b122c28246093824a3d28f4e968ab263e7a7ee37a817a259897e3618d82310876a1dd861a019a4ee443abc6447477f3508bf11b0c51e1a186c29938d923ca945d1b0c81e0078686147877e1b08d423df8bf39cb949a0938bf28d546c3209952e55286c29cbaa313dfc4722c7ac0d1dfc81e1a1851e37c894a3df8d929968f2a33f9036350877e51950371a7952e26c929d3dfcdf2209869e1d4885a3649d8e3caa3c218d9469373d54a11c947eaf194a6a8c824e98b4bf33739471007c51e532851e) (packedGroup 0 0x1f2ac8661002c00a1dc801e)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,16265550367),(3,27952979976),(5,52260007),(7,16315023724741),(9,26880053894),(20,40024692239),(23,8142874722520726),(42,1034912703778240876553),(44,335897376420300735127044),(49,4439367835568378503),(54,88104),(63,5985114315864442892),(68,102537),(69,2290929103445701140),(70,20218434833929),(92,7190693350824084),(95,4619863102673166409),(100,14247790450827),(125,1792762621751402502788),(128,23930153107),(139,7507628377325727),(141,7507624615810182),(152,6838365632402564),(154,37587527688),(156,2292234981005082137),(157,17349582638796),(159,16524813914830),(171,19657937923086),(172,19662099985430),(173,19662099985422),(174,19662099983374),(177,21516594318),(178,25543392918),(179,25543392910),(180,9022686680399502),(181,25543126158),(187,39209685029),(196,19257700396040),(197,39202081284),(198,39217811493),(199,66416287),(200,50419776),(201,7508385757163033),(202,28641167508),(205,8600679573182626),(207,20142064946694),(208,4439755827360402070),(209,20217226874374),(210,20217230544390),(214,30917873286),(226,32946377446),(227,30254932128),(228,20492642438671),(229,153381),(230,40024692234),(233,4367592538999445154),(273,58549421),(292,41084806674),(293,42576931891),(294,41100535314),(296,48048275),(322,21311373730854),(323,8734768647199),(327,7929694120066585),(328,24269793012744),(338,13081444705446),(339,6697699689194155),(344,32274502374),(352,20149715357199),(355,4369742692634661),(365,25952075935),(375,4017897220613124),(376,66421433),(377,32808217236),(378,11688643994617868),(379,11971292709300756),(383,1611500521891919364652044),(385,17618139967661),(387,17624583208096),(399,2069517682628699127839),(400,11406618723912196),(401,11406619797654020),(402,11406619798702596),(408,15696548434117),(409,14595962014340),(410,15695473642116),(411,15696547383940),(412,219929),(416,22962928652831),(425,591413534724320508783625),(427,3735817411836580996),(434,7614477879235097),(436,17412890061848),(453,15970888681608),(456,17279518606498),(467,16108059989642),(469,13357525057695),(478,730036108058984983566),(482,8811376985606797),(483,8812409389685389),(496,3529349403372005657662),(497,11757088458443790),(498,11759150178276366),(499,11759150178274318),(500,11759150042745870),(504,16383207118022),(505,14321487285390),(506,16383207117966),(507,16383207115918),(508,16383071587470),(519,66382445),(525,2039434103625912880),(539,8459670569719881),(546,15067310898341426),(553,11970670340647492),(554,11969020535539732),(555,11970670340647444),(558,4263987179180569),(559,29046966420),(560,56732277),(561,32805062804),(566,26267917777943),(570,7786378383466204182),(579,30107057217),(580,78413885),(591,47270109257),(604,8882986310277291),(610,7642403933415576602),(611,114241),(631,2198916836179791387780),(632,24202299093072),(633,34418825929),(634,47270115408),(635,47270113360),(640,34418831568),(641,30255718560),(642,17418433179808),(643,34418827424),(644,17622441762976),(645,8329029759496),(649,13378805574973500),(651,10765),(693,28499329600),(701,34556985024),(715,5282448598629926952),(723,63034056),(724,34555142856),(734,4530145099213014178),(737,14183645927050),(741,5782117830693),(748,39217809924),(752,1750497355263655446),(758,4566173758381447842),(763,63035113),(766,3681987731756766340),(768,3848402028003361593868),(769,93866),(776,8531211577296034),(777,16592452820682),(778,48588448),(801,204605),(813,9058972856847502),(824,14821020293719602),(830,17212950832818),(847,3419217032655382),(855,59091525),(857,50497644648),(860,3813313187880370469919),(866,8918925657080994),(867,34418826953),(876,13273114617100348),(887,26267917806702),(888,26267917806654),(889,26267917802558),(890,26267916753982),(891,13449173917031486),(902,32400839310),(903,51422460976),(904,7081983121665035268),(905,2291251243922454),(906,25854794064425),(907,9865385023386134),(908,49022009405),(909,7298155903778819076),(910,207637),(911,191269),(912,23667754636),(913,8459658733853248),(914,221977),(915,153357),(916,150285),(917,207629),(918,207631),(922,217873),(923,219921),(924,221969),(925,5316572067735800836),(926,12428689553272917),(927,204565),(928,28506688165),(931,2292234988140146750),(933,50687647),(934,8882984696520896),(935,16245768166028),(939,219935),(940,221983),(942,201509),(943,193377),(947,4476745906698328),(949,203559),(950,4265433514420756),(953,56984247),(954,2960316451343),(960,17626206420653),(962,8178122433841193),(963,195425),(964,16517133823600),(965,203571),(966,2292127782252592666),(969,41758784560),(970,17419645338285),(973,201533),(975,4439367835580964487),(977,7444245549811274778),(983,222017),(984,17624450809960),(986,187205),(987,191301),(988,174873),(989,166693),(990,7732335187937758230),(994,215881),(995,30252831392),(996,219977),(999,213837),(1001,217933),(1002,1569452108274776410200650),(1003,13246191481711704),(1004,16589365546126),(1007,217935),(1010,16383070510219),(1012,4406446555965972),(1014,7444104811786046486),(1015,26887393924),(1016,215929),(1017,276164971490760289780518946),(1018,7281835314229838882),(1019,19257708261896),(1020,199535),(1021,208745),(1026,6677204315144),(1027,39220169237),(1029,2237804076113101858),(1030,208751),(1031,8915415822532662),(1032,78174763),(1033,78140941),(1034,7335878509758284834),(1038,4474469959348756),(1039,39487557129),(1041,1145719587597314974248),(1045,9575450418354184),(1046,41084806677),(1048,8174891275718697),(1049,2236405857491958192802),(1050,25030561684073),(1053,40026002959),(1054,217969),(1055,47270115401),(1058,15594727956),(1059,11300861057187350),(1060,1145809835097247196164),(1061,203637),(1062,15696548432516),(1063,17280318675596),(1064,32936921749),(1065,4476739048717846),(1068,92324429),(1069,3085761198471216114702),(1072,7085755747341444),(1073,1778637247418458909479432),(1074,13386929507988572),(1076,13273114617108572),(1077,4114897349886708361),(1079,22280833894933),(1080,2292129435020734526),(1081,4151348977979720866),(1117,1681505132091699915806),(1118,16380783057574),(1129,2327141174671534258206),(1132,16593392079502),(1133,4187377981426866377),(1145,13449174320448031),(1155,3419217028459528),(1156,37032582),(1164,7588327198748848662),(1187,2586369634685412717078),(1189,16867997868205),(1192,93869),(1193,4477021452534303),(1197,1173552146924108001814),(1207,4406377430956117),(1208,2183901958841334832),(1209,16861819394669),(1215,37765284400),(1217,4547100035160271414),(1261,2093089445217868361),(1265,1958657534763857913896),(1289,2292129221326943254),(1302,17416283325088),(1326,16591647249038),(1335,28507736741),(1352,31319214733),(1366,4476739046882841),(1379,32400839327),(1422,29212223739912),(1443,12006201807130712),(1445,55314775088),(1446,3320851127534374437),(1447,4476814886206524),(1448,17209720676045),(1449,2183901746365739528),(1450,13237654829445161),(1451,1173551973891833631792),(1452,13700725567154),(1453,19662508932634),(1475,595841836815570931294998148),(1476,14579822505993),(1488,63034019),(1493,32273436867),(1498,595709398091670165727548548),(1505,3419217036333593),(1515,25854794034713),(1516,5984586550283639364),(1517,32805067465),(1518,24202299088921),(1519,16040145817797),(1520,16248578595498),(1521,11760322838567497),(1522,14321218820205),(1523,15695473642133),(1549,9023791846235824),(1586,32929827469),(1594,11687544348772364),(1618,32400839881),(1620,16793369928852),(1719,40026002954),(1720,3322435247282680254473),(1722,30115183764),(1725,8178122433302569),(1726,65626791),(1728,6597218146120390159),(1730,605607921918219961953244322),(1735,12814822948522060),(1736,4331881023840525965),(1738,26881104521),(1739,15420864111181),(1741,83155499),(1742,7858231926919209),(1743,52239816202),(1744,10317557298156644),(1746,128163),(1748,13081444702868),(1749,6489096157701104168),(1750,9059731050422957),(1751,40025478666),(1753,30917873289),(1754,7641973678629),(1756,31320526473),(1757,17692765545132),(1758,15345955413535),(1759,16378902418055),(1760,61180553),(1761,16039725567108),(1762,31320526470),(1764,9023721888063500),(1766,43848324),(1767,20217226874383),(1768,15896651830404),(1770,34556203750),(1771,48581280),(1773,34556203687),(1776,58555565),(1777,23112999461),(1778,114368),(1779,4295282735473532447),(1783,8881056095961128),(1785,30646815369),(1787,31865277069),(1789,6767927609032232),(1791,41101321746),(1793,20218434833935),(1795,33604592783),(1803,4294757854230126641),(1808,63034051),(1810,31854774925),(1812,16039743163012),(1813,32928516740),(1814,17622309372062),(1815,102030891),(1819,8465531026969),(1820,20218434833926),(1821,19664389815830),(1823,1750498386051345422),(1825,4406374609231892),(1826,16863167064708),(1827,16867997081773),(1829,12956454058760752),(1830,7473132550814789),(1833,3826243522003241536),(1834,8459669358826080),(1836,181069),(1837,65649859),(1839,34015388874),(1841,66436291),(1846,19669758524954),(1848,4295601049061874729),(1850,13770097480216),(1852,2199422119911302156368),(1854,66428611),(1856,109216),(1858,32808217284),(1860,16248049867459),(1862,600867924395233461967372),(1864,14680489500661852),(1870,25952346272),(1872,6697698744894013),(1874,56732356),(1875,4402949244878872597),(1876,56732355),(1879,8882776784849044),(1880,8670639898856598),(1883,39353603594),(1888,67238636),(1895,67238613),(1897,30254925972),(1898,4477021459884564),(1901,62773993),(1902,26267918565943),(1903,25854790888985),(1905,8606200408644),(1908,30120391252),(1910,39219121701),(1911,7984500744212),(1912,32946380521),(1914,2183723905202792456),(1916,8743762542094),(1923,196437),(1932,25549696678),(1946,6203878968185385),(1947,34412249096),(1949,435270817099997948942344),(1950,11759150178277958),(1951,13237654560985625),(1953,49894563),(1955,16524007542949),(1956,8330640372232),(1957,144145),(1960,2039292057778137096),(1968,213885),(1987,15973171958408),(1988,34418831520),(1989,66433237),(1992,19257704591894),(2078,8883330312677580),(2079,33887213268),(2109,8743765178423),(2120,4477021460683864),(2123,3472533926374991220761),(2124,4548088990058256581),(2131,6129301867162806804),(2148,8330237727257),(2152,97443),(2155,4265087366884905),(2156,4006810749037784198),(2162,11968745252885012),(2166,7931148401453197),(2167,32805066936),(2171,55323177040),(2180,3811544745261477166102),(2187,283390155224720698039354374),(2194,2256065243977394756),(2200,6633774846561786416),(2217,64073941),(2220,4295744675463094892),(2247,16799417866388),(2251,14256553936849412),(2255,32273441417),(2256,1921998405724320063501),(2258,4265433098370585),(2260,4476745898278425),(2261,4476531548634646),(2281,45101577),(2286,8882986303965837),(2293,64078549),(2307,4620287392188786801),(2308,20079519484420),(2309,78173227),(2310,17209720642187),(2311,19264562019865),(2312,47270107673),(2313,47274312217),(2314,8671255282410646),(2315,11687887676934156),(2316,17414531662400),(2317,30253616800),(2318,92324437),(2319,8319469927309884),(2320,3418942150552584),(2321,25854794590233),(2322,12885191691639851),(2323,12815647716460587),(2324,17414532448832),(2326,164633),(2327,220001),(2328,19734307548168),(2329,4261573797616648),(2330,66447596),(2331,13237930102648345),(2332,15489718391438),(2333,12003921557465096),(2335,65633453),(2336,66419885),(2337,27836912270),(2338,17613696569881),(2339,5984022775561750540),(2341,213845),(2342,16315023723157),(2343,32139754706),(2344,66421431),(2345,8108099706115234),(2346,8460704184640718),(2347,4439755275991616150),(2348,14539889302847001),(2349,15489719176334),(2351,217929),(2352,2292093078380772400),(2353,17350252669107),(2355,8530454177732258),(2356,1951427610150745147714569),(2357,16520376848465),(2358,8458426751442959),(2359,211743),(2360,147217),(2361,10351220562611727),(2362,26267917774367),(2363,276136600307031751799606276),(2364,203557),(2365,187173),(2366,51730597),(2367,196473),(2368,2069858795113949707800),(2369,18427031591428),(2370,7515246648598497292),(2371,203589),(2372,166669),(2373,157479),(2374,29767351151624),(2375,2106482312537493481997),(2376,32805065364),(2377,199467),(2378,1145665438433118786564),(2379,191275),(2380,31317904020),(2381,27432946341),(2382,81941),(2383,1107158976465292600349830),(2384,207685),(2385,30646815364),(2386,162603),(2387,32795870868),(2388,4477021053038654),(2389,204595),(2390,23932512403),(2391,26267917779511),(2392,201515),(2393,153383),(2394,59091573),(2395,14041903602308),(2396,17626208789197),(2397,34426184397),(2398,31871319250),(2399,4548088990866711756),(2401,5390323470734230562),(2402,32275026660),(2403,4439367835568381575),(2404,199463),(2405,208749),(2406,9895552187121177),(2407,4329518228758108702),(2408,211839),(2409,7297279679891596),(2410,199475),(2411,157461),(2412,26332602871888),(2413,20080190573060),(2414,6489413230045192744),(2415,17350255028389),(2416,13353363772550),(2417,181057),(2418,7591676250366423574),(2419,78140938),(2420,11757088457373198),(2421,65629874),(2422,49901226),(2423,50685098),(2424,39219120644),(2425,30253355680),(2426,34010660000),(2427,572367163205899258178568),(2428,8882779749193841),(2429,32127935655),(2430,5840788570236004868),(2432,39222267941),(2433,76871741),(2434,42024590),(2435,78175787),(2437,18710911803400),(2438,4458087161577702562),(2439,12815647311435819),(2440,1739743749590442246675977),(2441,75789),(2442,32805857988),(2444,9020964660640793),(2446,32805857940),(2447,42024598),(2448,19262951407129),(2450,1478031758610031981078),(2451,34020377289),(2452,8606197232148),(2453,5593270573212397078),(2454,67238644),(2455,6836920777249926),(2456,8744165195290),(2457,4620287239821255245),(2458,215833),(2459,181017),(2461,215863),(2462,13483731744220182),(2463,27425315460),(2464,25946046102),(2465,16383207119558),(2466,4265295670975049),(2467,9857681303284756),(2468,17624591610061),(2469,26267918560799),(2470,34407792702),(2471,4476740120621590),(2472,4475093415652895),(2473,64320160),(2474,14311925781017),(2475,14311930237465),(2477,15836132241058),(2478,33618246858),(2479,1059398768216868060151321),(2480,59076255),(2481,25854794588745),(2482,16863704746628),(2483,14824937289707030),(2485,211767),(2486,13357530568866),(2487,48054431),(2488,4620003840698401357),(2489,6128983214411520585),(2490,1173497929046902995982),(2491,19253283795478),(2492,196431),(2493,34423030473),(2494,26289259703839),(2495,67238517),(2496,9023792517329073),(2498,47395929136),(2499,17618139967671),(2500,25952349856),(2501,39129734),(2502,211791),(2504,36648003592),(2505,21318889915926),(2506,11979542804607061),(2507,129719),(2508,19253275406870),(2509,19253272785428),(2510,22005416229929),(2512,171793),(2513,25854790905879),(2514,9019312155418665),(2516,29167271566),(2517,34426188909),(2518,25854790905911),(2519,4265433113081897),(2521,47385421832),(2522,19662099985433),(2523,1173551972242431441934),(2524,59081364),(2525,4265427729658390),(2526,2273154701721233337481),(2527,25854794051639),(2528,3026854291336740506632),(2529,47270115416),(2530,18710911803404),(2532,34426184421),(2533,47270109209),(2534,16040145816196),(2535,26267918593086),(2536,48053902),(2537,26267918594622),(2538,6836922120737924),(2539,17350254514900),(2540,17350255036565),(2541,174925),(2542,997784500822728020500),(2543,7984501533204),(2544,19733239831564),(2545,1996074744839839223940),(2546,32400841231),(2547,26327889226766),(2548,14595962014345),(2549,11757088458445326),(2550,4477021455691838),(2551,14247785994379),(2552,27971127435),(2553,66431689),(2554,16589230019214),(2555,26267917808190),(2556,47270111824),(2557,3030313161403139109384),(2558,4619861871499967529),(2560,5064866169173584910),(2561,26331377314824),(2562,26882675334),(2565,26267918594670),(2566,14960928038360078),(2567,1145039672863351646028962),(2568,34418830032),(2569,66437845),(2570,55465242143),(2571,37748502047),(2572,4511425016489908868),(2573,26267916729371),(2574,26267916753995),(2575,45774809096),(2576,5984022775290934796),(2577,4620604254468545224),(2578,13449174320472655),(2579,25854794051607),(2580,26267918593134),(2582,171807),(2583,1211106217398926340037193),(2584,3534680502528812543513),(2585,6026877340764880406),(2586,6026877340764093977),(2587,26881102468),(2588,25543126031),(2589,17280317884556),(2590,1551522592833783491473928),(2591,109196),(2593,1071571583007286896648),(2594,32405557920),(2595,14246448278663),(2596,1588087257246216724),(2598,1173569881637981285913),(2599,1155123350046240713284),(2600,15695473642125),(2601,5051499344454234646),(2604,1064499923670303217327693),(2606,45146673),(2607,6026879402484973078),(2608,6026879402484973070),(2609,3085762854474521263630),(2610,34022681197),(2611,4186670233081126953),(2612,18711582874632),(2614,26267918564407),(2615,23117222473),(2616,66443381),(2617,13237650792410665),(2618,6836922119429764),(2619,3501489495471629444),(2620,1959109093407692494980),(2621,14595962014349),(2623,16383207118025),(2624,8706511870202504),(2627,57604880472),(2630,2715424859067925417990),(2631,30253357703),(2632,1173623361883556310559),(2634,1071499419523797520908),(2635,2093475991198667276),(2637,14246448278667),(2638,16313948932740),(2639,4618594269879642672),(2640,16380783057550),(2641,43646994948),(2642,43850377),(2643,11832791413270),(2644,34560131185),(2645,4041993185411497503),(2647,16383071587487),(2648,9019867271547401),(2649,14179339140111),(2650,9575588389722120),(2651,65656510),(2652,66446017),(2653,3500820990655270020),(2654,67207863),(2655,6415051504815236),(2656,925417295729187999923353688),(2657,53815435),(2658,2183831383932416534),(2659,30120706206),(2660,2256063181444887048),(2661,17349579211447),(2662,25855600683096),(2663,56404766239),(2664,41775033887),(2666,3501243824419185796),(2667,8743639346719),(2668,8740414975519),(2670,6060040099238425),(2671,24268725296136),(2672,9575656576799246),(2673,4265293523480089),(2674,4406374609219097),(2675,9575653219512846),(2676,13237930111316053),(2677,37591724564),(2678,1173570163732780195902),(2679,9023792384925807),(2680,9023443406231629),(2681,9023584743825038),(2682,55939717),(2683,47274312284),(2684,6203463699599374),(2685,13484350219510806),(2686,34418823840),(2687,17624591604384),(2688,16934844335766),(2689,4406377428593172),(2690,8606205913620),(2691,66413741),(2692,65634989),(2693,56396913177),(2694,17624591605408),(2695,78140943),(2696,12528182637079),(2697,28947167326740),(2699,15417622195808),(2700,24459406872),(2701,2183901135422664784),(2702,2183901960056385616),(2705,8744182524436),(2706,4547100039456008255),(2707,19253279076884),(2708,7515810423589082124),(2709,14321487285439),(2710,45432971),(2711,30117245525),(2712,14595962014368),(2713,8213862748890262),(2714,11970669802986004),(2715,30120407641),(2716,47276933720),(2717,24460979736),(2718,15696548432533),(2719,3100489518952980),(2720,8918231200126116),(2721,45432965),(2723,8606197247508),(2724,17624591602336),(2725,60141781),(2726,28947154481672),(2727,7893819194637855),(2728,25854794584089),(2729,37600113172),(2730,49898669),(2732,8628502062705684),(2733,11759150178277902),(2734,8460703375923343),(2735,25543392915),(2736,25946046099),(2737,25946046094),(2738,10315903189158404),(2739,50675348),(2740,10915891057026070),(2741,4477018232093751),(2742,17419645328065),(2743,16378902367759),(2744,20148507397638),(2745,1895103403471932420),(2746,15969947823625),(2747,185125),(2748,59091652),(2749,1034912775658805414404),(2750,47270115353),(2751,68659760854324303188022932543812152329),(2752,8330242453017),(2753,30254930120),(2754,1792546448280614669444),(2755,8177439543233672),(2756,16314218419850),(2757,28642218644),(2758,26759216782),(2759,48328358),(2760,4476815302253656),(2761,14539889302846990),(2762,31721609892),(2763,19257700396052),(2764,24269800878600),(2765,13038284313),(2766,21516529167),(2767,17615850380424),(2768,3735817413582200452),(2769,24204447887437),(2770,24202298040397),(2771,3252647643033599254030),(2772,47276409436),(2773,50675340),(2774,34418829984),(2775,17622441762509),(2776,181009),(2777,5786887347800650262),(2778,4566173758378302119),(2779,4369742692633092),(2780,7929151768272944),(2781,16248023851068),(2782,34021171885),(2783,14539889303633433),(2785,16524007557193),(2786,189281),(2787,4185825808144715817),(2788,4295746323652600430),(2789,31326309001),(2790,53828244),(2791,31328406153),(2792,16592185695949),(2793,4547523769386721873),(2794,8882986581084364),(2795,54357663),(2796,14389802781321),(2797,20079519484429),(2798,14663737762980),(2799,6486037373407781),(2800,39202081293),(2801,66416301),(2802,8318997345902640),(2803,14177456166025),(2804,185127),(2805,8600472324710448),(2807,12407864320630286),(2809,33599081109),(2810,48581260),(2812,20217629527567),(2813,15421268400201),(2815,8495682663063216),(2817,45122097),(2818,8882917590800497),(2819,4476744287674399),(2820,37740656665),(2821,3419218103775764),(2822,16383071558791),(2823,4277589817570957960),(2824,17414669570232),(2825,24742807188),(2826,4565997489972648584),(2827,16796194261652),(2828,2586874037847436309014),(2829,16522789875325),(2830,16796194271380),(2831,32805038149),(2832,3030317564128483381785),(2833,7591569872616436246),(2834,28947150811670),(2835,5052906719750140438),(2836,14044725603988),(2838,3886359492452067062294),(2839,16587347816608),(2840,2069858830576563270164),(2841,24274246086711),(2842,15696548432525),(2843,2327592416238048966696),(2844,65623187),(2845,3501243961184164484),(2846,2068885876513349319705),(2847,7469955842322953),(2848,53312690),(2850,1002832657800196655196184),(2851,13288408701600),(2852,17349986081484),(2853,24202298039885),(2854,31869741716),(2855,28323174423564),(2856,37556868),(2857,33611424970),(2858,8882986303971981),(2859,9023585677041777),(2861,14664677542548),(2864,34556985469),(2865,11757088458443807),(2866,8882986303972005),(2867,14595394646537),(2868,2182562408059122198),(2869,56388516912),(2870,1118156006735734649366),(2872,8882971100865064),(2873,4548086434248032817),(2877,4476745495625238),(2884,13769684058166)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s38733,get4 s38733 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s38733 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (packedGroup 6 0x27b85864008fe25eba7fd23ccd9234b9f1623ca7e1161c232a1f889e1d48cfe231879e1e5a46a380a37e8fa85862a18f3a3d090969658d1e28a8ba9777c842a2585ce25089ee3fe90023f8a8825eba8b692c859290c98d69ff820677768b717398daa039ddda20c94227b900299aa89608f89da7c8a882a2bd3cea2a6883364a881a2ad00299a823eb136897276a4a2a6546af06586ada20ccfe1738dd22f88ad53fac3521164e3b38e8fe9a15c94250f8ffe92589ae173a80e853684f205a8bd3cdcf363b46813061a8c1a03c206ae68ad59ffeb9a5e967e3223a87e08c878a23144a308884a1431c0f643167c305b8bde0fd8ac21eb67af08cac419e3c23223167631ce8846a3f664326787aa218899e9908299439eba243966bb29b87229ae674f1fd881620e9a8e680873a193ab160a287a59cfc2aea2f896a9c68ffa5ee67273aaa4de3ef8ffaad3671f213a68587fd8aaa6b9a497c2d4fe68a823e4025a4717382a218f9a4566ad9aa5c699f262589aa86b568f7c2a1fe0d8a25122bd68e22b67070ce8bfe11466d31a589259b2ea662d066bf2c8a75990ac5be90a66b3972a99d9a9cab2426668b828835e8346673016a6472a3a411990c7ae722c096722549742a949642f6637a9fa73625aac11413c58a321904d98cc8be9b2a63998bc00a5ca661316fa94197fe90e3d650e335090e1960c94296065af09385960ae65833d28f5a525e5a29179495959ceba904446b11a8b22b0354cf00294cd945c36a046650351fa9ae51564e305da485932cb2211a8c7192ecaa62d0649319e87fa1b1647b115a4570338359846cab22aba629763cfc23ac82ad6a6c37e8285a6726b89420a8863e2e6882a2788c023ff57cb9e99e0e76b4f3f08fa4620ab40d30348f3d3f4dc863f487f65f2587f32f8e155d6c9aeb0556af02e804d4ebc936a744f23344a68935cc94aa39421b9598399015cd723c880564eb96daa67821a5134d735ab93ae3c8859e015846617690a6b038f4a0938b2aac9989635c818663056af0158f224eb93ce167846617690a63d28f5a234824e968a45e6399497a9ca7ed4f3d6daa6b97654ebcf2201593ae254ab7e3a1a6414ebc5be127aaaa51e5277382a699416e8f21e95037119ace13dfc796a3d4f233c889da015800a695829605b98593c8c0563c89ac93d8e4e20794f23015955608f9d026ac900a03c978109ce7c20ad40b307489ed015c5ce3d880564798e0a43da45e7e28f2202c91e643da45e7e290ee1678d4208f827248c92753c8d1e643da45e7e2849e84682fa09c9d029404d6f250943e4048f5e4008fe23fea6d69378d4a165824e5ab987e5ad851a35b85da0ae8d020a080ae2b4836e126a5160d1421741681f23c78e3a085821201b9dc5351c83a07a40570158f6235180b20a49d02081ac6102cd49602c9d025474d4717b894250f8ffe92589ae0159d0235193ae5244d4702c952d17bc94250f900299aa641086c23e3df40575d685ee254823e1408c3e127903650f90023f8a66a9cd827a0159a6684da11a07c905a3c78f2238e8ff60868d12771a19e3598d6a29f84e21ae8d46828837e2cc50373d893ce740800a6a69a3e9afa652081ab9917bc5023d8849e699a11a54f894226b943e3ffa4969159dc617b806e40d5a673d885ce382575b1738f623859d8e1738f623858502127a11a5d6889e344a19e699a65284d820e41684e296aa7ae8288eb6978a189699d53e55282920818842721575b699a4562549d026a6975a50f8b224008292081aa25915dd0254b5d8f157a135699dd026a9576b2198a0502ccd1226d893622189ca3528596093a77e892aa0a42a861a01ba4de9b58fda5ad82ba9c980b140dc1f2124a5ae0844a1f1268a1e2ec4f633d891e643ba66a40d823e94eab2d40dcf62173976a40d9d8e0a5816e51a50373d8976a2769d0240d576b47990ea92589b64ebe53a17b503700294f13d8d0363d8886628188fe23e88f63e3838e91e93ae91598da676859603da46605d818692d9a654ebe45612793b24eb82920a585be088822a058976991ec29605b947d3d8d0363e385ce3818f62044a6313d8d54a53a8b1e3d8641b2a68bb144ccd4a81a50371739036540a41a381913268ba45794ea65144cc38e1fd885a21a9131906eb5a84d9a2e344a6a686763ab906874d8a6c472176606b081aa09803c9421678d4208fab7e71b96933fe96925095f8b250943d76bc9b617b5d8f0e3ab5a2198e0544cd9ae44c9a19749c902268570f193ab169f8970d71dc84a2815b4f20e893d5c3e9ea5c382355abcd4a09385123cba45e3ab96ad61fe77e42a90be937a45e5abd6b65a4c96a9e1548305b829550fc9ae9e152af26b929f250aa3944cc23eb34512f234a84d40dc9da0024f7f352859648c4dcf11985d91dcc5961dc4d8711a8b225ab4d8318d8bf324d89b222940ff3f18fce9688fa603f8de11dfdf8a7ae81ae803477b061872a1de47730939c751b0c3c695b4687428a659) (packedGroup 6 0x274873a2139d269a14e3b250949538ddc6e08f8942350a4b25a44e2b8cc86ba8d34bf32fca8ca1da4dcb2bc8d59358c8a28b34d2f08c8d2e8c7a4692cecb3a35846c302286c1359cd9291a8cae3724d632cd8a6d347cd1238a4d0316585d9338cbe20fc4c6b96f84ed2d8c49e9754b1b20e884264549cb2c78c69235c30ab09488b0c2a54d1cdc73a1fa463f2f88dd1161c7961c6449321089ed0aac23eacb42a726988a5092e54613e424722898d5085c4725e742130a882e905cc2a227682ea03bc9da0a885ce1618c3e18f8d1ea6b8e7a03b948a05ca4a253f417327685ce0a8863ea6b948a350894226b943e9548ffe164a49615693c605c94f2081a14d03bcd661618d1e39e80ee169a1a215684a21278fae15b856a1528d762679206081828a08aac8a3f49162a6a40efa6b8d4225094a250f8d7a3fea5a237784822ff90b63508d7a250943e3fea5a237789ca26b88d695482a63d18b620aa824609290023f88ffe7b0a496917a9ae447912603b94928539dc6344821601b8dae358888a0848a762b28e3903bcd4235e894250f8ffa9688dde2d8901239c90023f89122447912644a90e608ca87e523ab160538816304873652181da9d180ee2c68e3693b8f1e340849233850b7250943e3fea71a93789ca4c190b65245307250943e4008fe23ff9ec23fe89ae2219dc63448fda36b8d622e38b061a88cce218948542dd12244a90e608c948eac58816a19948539ec58634790b6a5c89da17382a230f863e4c18d424f385a627685ce0a8863e250855a05c820639e80f25d69f0939ed72639e97314f3d3064f1c5a6156823205cdb5205c530708fa9ae25098b250f900299a9f225b050b735990b54a3cdf695d50b73478d42161894242d928e4c1943e35ea5523fe8592968a1a23778bfe4f38232ae693c54f3c84e439862a9a153c7ac5a9ae5e2894250f8ffa9c6a4de08f883aa1997914c1c23ea6b894227692924a690e663088164c189ed4a3c23e3508942a6b93c650f8e7a400a66a4a353c708fa9ae27698d690e9307400a66a7c893cd42dcfae3478d4242d894250f823e400a66a7c88e7a169855a128849e15a854a481822a4f150b73eb823e169855a127856a0c1854a12883b20d3920608aac6e01380f240293a93ebc5a615682324814e7b2508e7a50f4d1f27685ce0a8858630f863e3478fae37da5765404faf34789da17382a21618c3e18f95023478586250916a459955650f8ffa400a4de9c68fe24c1aa32529824e6319492439951a2058186a1990b653a867621897b6193895a3eb870d439c88e274873a2138c2643958c7250943e4008fe2344a77d4c1c942347955650f8ffe92589ae4c156a327496a14c1c5a615692060818232853952d481c49e0a69b5213b84f605a9c55347c586a5c8d1d359c58637d8bce375a572990816e1738d2e2b54d1f08f89da17382a21618c3e18f89424818d1e62d9a56acda9ca50f99ae67c9a2d347d206691894250f9aa208f900299a9f224048e723fea71a9378586347ab16359ab365c74d6708f989a20e80f6a19a8d29f298c5347c94250f8d66a728d1d359c94250f900299a8fe208f98da4c19dc618c8942699827a359989a0388b0621887156a8c9420819759691c942a2a9a45481c4a2156823e27685ce0a8858630f863e16c849e4a8ab1e15a83020d383b2481937e9978171481c9426a8943e400a66a7c89206013816a6acc22a0a65aa32509a465e0ac4a4005a4790e89ee9d39ab167cec46400458767c8586552a9ae5268d42250a4a2156954a2768e02551a552164a70d67cc9da17382a2161863e67ca1fe691a9ae27685ce0a8863e87f823e250a12e63c9aa250f612f08f9e7f23c98ce90e9aa3400a66ab0c5a4708f98f6acd99f60c99aa640280f25dd59f3276ac361619e7e928823e35089da691977203ca77640299f24259aa179fc5869289ad5699c83a03da44166ac186a315097ac597b6081aab1161c94227685864258d9e26b943e3808ffa3ff90029689ec23f8a97a2109a663449492a1f823290c99a9699ea32a608d622c89451524d492a6b952d425c586a25909616aa48294050975288f43a6b9555161c5ce25089daa25858642589ae50f8ffa3ff90029689ec23f88f42a1f823205399aaa6097ae69998b566ac9da3678e0233fa31e94888822109ddd3d0c94250f90023f88ffe7b08ffa96889ae3d0a9825eb9e7e5b75097a25823e250909666a8cfe34ba426a6290023f8a12d66ad09608c8586a2589da877a31e94885fa91a8882ae98b4e05f99a9425e896173a426914823e400a66a7c889daa2b4587a258942276858636789ae50f8e023fe8ffe400a5a27b08fe23e29096a1f8232ac5884290ca9825eb90c6626643333f88c61e78796777e37e369a3e9425c94250f90023f88ffe7b08ffa96889ae3d0a9825eba8566364f43250943e400a66a3fea5a208f8d127c88d1e9a596c9347d00299a823ea294587a2585ce777884223c823225089da)) (q (packedGroup 6 0x3464393964a5269398a220e468fba3ea1aa0dc968da3ec30e0df968da3cc59e08f8779a39cb2a350a331a35c17200268d32a78be5a32e8ea10baabd9d9e7669e168c33948159a2fce4e0e6457b0c2830615e68b705389b22e693ae3448c0242b593364c95f2002997d944df5e06b9e4192bdca64ae643f94481598eae3aa26863870c08306114637b2b9a4ae2d363738dea43e8dc8c428dd637b8dea386316a38d307cc1ea3f68af25480f620981ea3998fe299a912e09e68ab2f8a469a29c07ab286897a25a2022a2a1f5a25ca9a2a3a3bda21c2e2ab147cf30287cea126883302881a35e9c9641ba71a9689e7a2378ddd153c5f6153685b0b8a859954c94695441170818115872c22a8728295a19c82a27a460f16e860da17cdfea7f685b0a4ab56a15c22a872684f16e82da180461311e86119f6c9429f6683f352ab66340683b171a481a0dc84a1cd68130b79f11a03c17201567ff233a835847c25e31a5d4336482961e39d8128add42847401b973a416001801a177ca1a28a85dd9f8ec9a231a63a1e7895aa285b0b2248896265899a6c24f6f2a48f6d5c4ecce5c494d5014cb5e01467cb1bb86618cbca8e01aa32e4034f6f228a5fa3db8d21424ccde07c90919dbc8fe14d80d5287ceee93c8f16287674f2a9ac699d1c1226d767272bb80d7005835a03589259c3c5aaaaa632f3b188a28cb456332a856193de4f62ec66431bfa641160c582904402700c80259bec53216a855d9bcc1b67d766ef2a38bb23ada5262d783916c7cc466c766eb3398cf213e665f1c281113b8cee23be80130d180120e666432a98b49988c95e28065d7253a6ed79bc0f679b65d337faa1996fc7522278636a989e4d95ccdf2a865c570619c56b27654f08a81660a66503a0f9b518d5cd4e8d564ef200a6e9938c3620dda231921cc52317a405914c8029db644309d856190cc5aab236333250aa3587fd0b2822eb6207856935a4a089877e1de8bd8c4e8ba61df3158c528f747cf9bc87cd872c28a07d614f29d8ad21af8c5a2cc612f23488e21b35f0b0b69d0179dc9d672d5de325089ed771e71a96887c9763cd128d44b772dd8b6e15c5d27870a1d60dba1a55a4e0ee0dea129146cd4e14647cb1f387ca237a839521c2dea2247d34008d42090859a48c42bb2059c563fe969252142b70ae82b623888e626089861f4a6f237b5cdb0b99f1131ac2de0b244f731a84f571be4fe76e48db167a5a293788d9715e71a937a811703c466a7054973aaa7263ef88ca1f3548727a89ee258949534bc59e2058fd23fe948523cc8f234b42a724b82a56d4c9328725aa33229de125bc96eabf5a8706fa621691c69ea1746a709086a567cc936a6459ab271a921636c93aa2158c71fe9e7562eccd61e48cc9388c24e38857b7165859e636575b1e68299521c186205948627b896a25888ca0ada85ab3156c7703856d525c8d2525569325a89e9525c18676387c9470e82a47054932f587ad236c2b60ae8986236548720589ea3f48ff9509cbd621887a94f3c16e2f5839e11f83ed4f1cc361fc53070a6879622f4de7937a5a23798dea2619cd9481cb2620d51c33fe89e946ee66e09b512718b86261eb51237d381c6802511f6b6833663e490f03d97151f0cdea23787c1039c0e60a889da2434bc73a1a66a93790022f14faf26b89a66aa4f1f21097852f1eafa25aa7690cdc94608f85a2353a6a271b896a50940e70cd88f20a889da0ba8d92ab6a4a205c80e663f95526b49aae210a4262698ffa5e18bc5039c2a227682ea92888f205c80e6527a9b254940e7251823e36482a227682eaab6a4a223c81721788f1eabea6a23fe900263ba4de9c6a66a210912603d99aa0394f1f25a896626998d21688e233539425211c9465d643370cd82a227682eaa65833605c88463888f1e2109541388c946909943e6b3484705c911d0a0dd2a26840e708f89460a080e693888450a0d01239c900299a98ba0a096c5211d01239c900299a96be623828303c846e48140e7251823e3fea4de0ab91223eb82860a080ea03991c25af91ba5b18e22921a7622118ed2110a919481c26e44aca2e07a5127a03826d448c23e148511f3fea5a22f1911e554954e9a5949d447d00299a823e251a7312f1e5a293796d69be977d0cdc3362f14faf08f8d3d0cdc2a227682ea169849e15b8d9615a855a15284a286892a20d383b24818fae08a804e28f8d360cd50b70619df12f1c2a227682ea05c8bc53f4e71a937818639ec2ba0ad88e29744c2708f82b92f1c48216aa1a22f18c263c788163f44bc730b8bc639e4fd36a195123d1c94650f4f1f27b89ea25189ae5534c273fea4de9c6a5a23098bfe30b8fd2093a6faa139a89309c48216aa1a23d18f1e2f1c99e213a686309862a1c88bc61e88aa63334f4739e8f1f3c78f463fe4fd39c6a4de52798be08fa84d3d1cf46968a4de093a6fa6b6955226b8d3e5df4f4763e949e26b823e34f96d53c7c8166a195126a298be26b89469a84e7b) (packedGroup 6 0x62397e519fd2220c881825fb84729b7a60a5e28176069859a5f585da2068c0a7718f4907dc1a69824183488923e07d8f8e518895e0c8a5e65198472060947aa20947d060c47228187f6443911651889da51d947e0028d4230293f65b490ee43c8fe299d8fbe41eaab679e8c72898a4ca05d818223888ca19f8b122e482c60b3825e16494569df851a88b851107dd23e3e3895e4888322276a5e6281924211c81f6600980a623937a56541f707d9816002937a56641f70c887f611c945a497925a615800a25495b29b797aa0a4822a0a5820607d92fea93545b5fc8f4a11c945a17657f3302a71a9689e7a23796d337a945b164a5e9490e9fa30f8e0548fd222a228f8e5ff924248f95a5490d472147984548fd24248f96d13f9cd163418fe5488ea1a748895e5168f8e488a5e66009462601980a5ff97f22548d7a302ab2233f8d128f597f5748cdfe9bd5d1ba12872a3029d1aa2090f206ca819488dd22257945a521a5e628187f6488924e494a6c9488d22248f92429b252234889247491924a9b252233a592225ea8d4a7c29832a2dab55488e59e48892269b2659f3508d7a2e689ba746814ead55d23257945a3e3a71256b9596a2289ba97995aa569a59e56695b2a2ca84a35e959e43a8d127486713257945a3e3a712601a88a9798a0660097fe5fc87f66028186a1287ca43c8fbea316713257945a276a88a002a5e661598526119816a2ea88116cc55a9c4454f16c855a127856a1538601a86d216486aa1a9b29591a86d7e6276800a5f4a85e5f8aa1a5fa97ee0a4820676a9d025f66a1b27697e600297d2273945a37e88ee750668f253a68da3cc67aa3c6803061880e19e823ea00a5d5a80d5a656a8b1e56469d3569a64e56469b77aa9e8a0d79e71933e4ce11569b300f804a099aa01a6ae23a0dea225a69c63663160c3820837a83069970dda081a64c946a62c2429cc698361390e6607422f0b685ba08b697b215a8fda5cd45609393f5292ca4a2d2695b20b9785a50e66ea93693319e88e9a0fc79671461b3249853a86c64e72b4a4e5a0ccb32a0f902d939cb32af4a4e51e2c08e1e2a831a4accc6385692701daca197ec06e97e692302f8101a46c6f20415bff07c9bfda45c08e19aa5224266913020a939a0fe59240f680f1a7810597bc8a201b909184bc29aaa8a4462c18cfe996a46a94889feb075aeb08f89522c7883e03da5ed35bd80a35b84665cd58b73648f2935bcd6658d950208f8d6e6958d92af1a47e62d8592a0f558f352923152ec0f620f8b1e1768f523e2a66a3ede12e9754d6754089521738fb60b79a3e35989ee9099b4e2059a4a66b958e686537b171a5e93edd37e4de82920a58086088a8ea0b1a7aa05798093accd9ea034d6f5408d9e1738d6e58d95023ac82de68f8d667e24eb35408952740a6de68b98b6352a53aa814d67400a66a35982063ac4d6735998b63ed94b9359d00299a8fe227689529df9dbe3fbaa4eacd8cfe2c180e208199ae9489a2ea729a560a6a65a91a8e12359ac2952ec9da6ba4fb7400a66a3ac820664f901239c825e17282d605d973611980f298981d53acc26a03c973535bcd6e3ac98b535bda5635b9a3e3ed99aeac180f667c9a2d3edd50208f8eb262d8d4a16592323a98f5296b8d0205d818611c9a1a52e9a493acd2a26024eab381a8113a8c2429724de71678de51f2ceb243e8eaa3ef818630287c939ecfb63a88e79a43c59e3799695a3dc8ce09e68afa02810601d828da1ec0f620381d9a1ce7aa24949632508d4225f8962a76685b24d8e8f3448d423a3645b344a7bd63de45a09a58f336985e963bc84a1e958df11981e562ac2e25165873a1e820609a579f17182d5573c69e18d88267d9a8f6855549b2528d12a4a432b18da49109bd8f6a1695ce63b826e61c832a80394990cad8de09b949a0ca98aa14798ed0cac32a63c826e61c98ee8d4979e33fa8a9a16c32a63ca83a5e7661708ea871351c0f63515e7f05c9d01633c08617181f5623c23e42956d30b792830a485c6872527f3f893ad0cac32a5b4474f2df874d0cac26e61c979e1198d9e52680f249f98ce08c9d02a1f98ee157ab9a0538952b0e98aaa168cfe573a8ae0b7988e6378e160ca882e7b986f28d1527f09b987249f928226d893aa1695cea4398de79fa7664029012081823a3d78e72ae685da62a859220ba6160b5690f0b78292081a1ca4bf8269a42e66ab35685b09b987208f827a99a8f52176859e63d5e7f50f89465264e4739b8f5909be85a573826e0b998de05c98ed09be85a573949a08f826e63798ee0028f1262a8f8e623a7765b4426fa1695ce526823e2518e4663c943e400a66a09b8291391c9da1739e7e62a8e4663b5e7f526a85a573823e79f98eda41dc36750685b4a0927e16e82da0b2a85a9eaaa865e7685b16e82da0b38132ad5426f081826e03c96d19b2c5aea16652f05b87a57edcaaa9b240132b68b660044d1b346a2020f49fb5346c3da0f59f71288ccdea87a52e))) (q (q (packedGroup 6 0xb685b64a2978647d581b47d949703c98dd0aeca26011803e0a881aa45693c25258bfe06182a20ae82ea6de9cc6601ce0a7fb549708f818620594969cf42bb0ae93ea30293d616a8482115839e49257ff73193e147bcd124e651d31898d129e393992cad1d22c78b2a47b51d34c88b2247457f34528d1245857574ec8d124fb57134e78d124f6410f4e382e6189802e00fa166a7e9756862810e79997121ae97eb34493415f8c1867fa57d70818232721918d4dfd2aa4f4937e4ec8d4a1ff8d124ab57d3256a62951cc62600b862a00f895e21a94715e9d1965e3c00a4d656d33e7a48d455ca6228f8d365d591624569106455914a0619cea344a0415adcd127cb55afa009185524c6269e39271391ce46176547304087114edc95a754539734492d14e4ccfe7a4538f2559d514e0c62618b816e52452cb24b93b549bc14ea9452273939b5d462e4be9244a272899395450c9ce72d4a274898a265659391436cd9279d4a2756b938228990da3f893864e34a2756b938235e89b628991425ad8dad450d4724b2914256b938224e9226369938e3a3a352164859a462a11e49b4a2756b938226d8a265adcd124e3569718d9f05449c16e44955af189aaf2489538735093ad489d4724b2939656b93924509386251943e3fea5a276e926e4a8922556bd4724b2898f2639cc551ec59aab5547351e939251c9386565c9ce731547351c8cfe56b9382450959649ba9c64e354734e3947a4e4a65a37e938673185e251c9c2956bd47a23c9391565d47a928939151ed47a4e1938e51c9d0251e93864e3947294e938e4e0947a4e1958f250a45951ecd9e4e386262988a3e0b982924e582069ec8d42742aa0a4e0547303b82da46254673718be5264c99a2648925518d67e0619a81419cbca41952ff24ca4766d452b706c9dfd48fc242acba66ead4521750f88ce9e7502b0bc8ada40a50e32c790e1085c11608582de2738d9273182960a49b4a6334d03090945d25dc2de7c488fe98f45531668242975a2123a1421748f82e64bf8976045821634089da154947248594620029475485cdf2993a6922198956a1145530c885522f3984e37c92152f3cd4a165824e4ad45531548bce611a64e5f94bcf0938596517a5d63a18e8a9378f9e96b96b606c81c225a89827608b8e1dd98022f39845340c9da09b8df25e8800a95d978d085c32230f94663409456085988e5ea4d03340832148cd58e3d44d033528596093847234090a63d4923251f546711c97a216585da3d2a82a615545f03d894e516e90a09e52ff25d811656292fe4fd945a569ab0256a545b4fd80f637c95aa9bf9e914bfd2fe56a537b11c859a1f096954bfd3f648f897604582e6562a9d20c8847256c924f0908d4a166acd948fc11625d923e51d93f6a5c924e37e8df20c89472b3d947d493c9da51d800a51889cea41523f060869e25380f648f95aa56282423fb8a163528e4aa808df295c9c3a70ca932566523f060869e79b818237c923e490826e6ba97a1490c23ea0a854948fd8565ea947eac0984d485c9da002980a279947e5fb9aea95d984d25de72e04548e303d8b1e20fa6c642e90be92f86723ed455337c9845045c5525e981162388321045d852616947a045854e56b48eb08182a9045c5525e9825e045983e1728c69045c5525e9811623a832251e80da251a7a205dac0603cabae6068816a6f89ed23ac5525e988e3494924e9b64553154811704598511aac2423529dbe9348fed154c55261446a3a6480d9154d47a154983e090ab365fa86a260b83262569806908a5ca40046a351e855260f8242a53455315483220b7947a61489523528242060a5d6ac080f63a18e4a6128a1696886aa23888ea19e981a21686a1238c97695798591aac9c661646a30e3869e19d86aa1a89e52855a7d2020a86e92d455351e985235282420b881829dd80d90edcd5212e8551045d85a238832251e95ae494924e045983e0cd83b5045c8e20c8985a51e95ae494924e04589560ed823e9ac48e351e95ae15398590ede6da5e9411751e95ae045854e0c88ad606088e2612ab0220f83b65e948e30608dfea17a17a2099805153d55a036411751e95ae616811627f8ad627d988ea3584724854117060947a08f81160c8859e238454b3a1a5d5045d82e51e811616c97a5045c93a16881160a443b717383b648f983ea088ad63b98a110edd25249385aa173849e156854e15a854a2b583b60ec834e0d4a53d48fc17285e5223093a9a2146521b166a82a5a5467f206867d485d84a9a498051f0e5a29c68c0a20687c1445c17294e48e3966a5d51f2cdce036467f16782b730287ca06182b5060c1825fb867e5f8945e48883225f989522388866a7f976a0e38df223f97da5fa8e8e015859231a9591238d2220c8818251797e625489da5f4800a56488e25fa910e9b79789443c24299248e306089da5f9800a564867e5f892164868a0a23f82c6066818e970467f060945e488832211c867e56497ee) (packedGroup 6 0x16c8d5a273a9b2257892a0a48206289810e44f930e263c80ea24410f0a88a622938a3e4e38d360b985b235689cea6c862618b8a5aa1794822fa87a227c810e867480b16d824a0a882ba2898a620118a3e00f880a26392fa4b6938e34d92d2344800a06a92c2061a04a381886680e947220392b9263c5b609282a20ae898e0ba8055263c80a09282ba002803e09282a201181aa16d938e2738a262988a4e26392a2356a9b22578af63aa948227d8ddd3aad5ae4c34ddf189862e94b4af744f9382455498f16d824a0ae9252446925e763922d202c2ba16d89da09282a2289804600f817206a818660145b709282a20ae8a26011803e16d898e565880a4b69cc605c81aa6de480b37d928e1f3921ea359c3e73147cf364aa1116dc5b609282a2289804600f81aa6de9cc516dc7ce36485b645093bd16dca5a2938c3a1f385b63678a262028c0a4f489ce4fa480b4e98af673147cf09281720ae45b709282ba03b85b62968a4e30e880a1f382e64f4480b0b993bd1f3d17e28945b72968a4e30e824a0a882ba289804600f8dfa73180ee4f493be06a9bcd120c95e736424b12085b627582ba1f39cc64f2824a0b68e969a0927a23f8d4a754939a81a85b6ab3824b1f3848216d89d673193ca0ae914e25492da092927a352880a3aa939a37793ad3aac9d673193ca18988c633fa77e377dc6e4f4480b49e8d4a4f28206a828809092c2ba12087ce45385b62759cc64f2825e170a7a20928206994880b08c9399092c24a75488fa127856a1098555092c02e2988a3e34d849e4a882491f3c5b69b085b656582ba289880a23f82de3aaa8124509d522818d761fd8e06a21829205d82061f391624a693ee4f693aa2548c0a377888643ca89a3ef867aaad93423e393751f3ceda3c487ce45a9daa4524f134aa9daa49c47cf2548d4aa8293b230287ce967ab2219e93523e38e8d3b6cf125c4939e26d8ed9436cd128484eab3aa8a260ae85b620282de23f9596270976a1898a6228f803ea0494727548dfe4ae8d364b491364be9262729a8ae34486a67c04eab16d880a0b788fe3aaa8122818cc617385c61578a293aac5b656585ce20288fe3aa480b16d82de98f85b5120c5b612088093c0cd4a0908fd9120c2da1204d6798a84ea22f44839a088fe75485ae0b3a6de35990da00f802e04189da0ae8a262938a3e4428482103847a2d28f022ca887e205a5465a3510b00b803e0418a4e28f86020d68b4a3c09062131aaaa9514f0347891c6442a9ca47f4d673c08cfe18997d228988163a58d663c085ae0ae894218989ee4008fe299a913a49c9dbe3fb82da0b28b06aba513b0ae894227b900299a8e9634489422759cc64a6aa4e081aacd359cf020ae89d6359914a3449cc64584f034ed89d67318e960ae8a263c092724ea8d4a26b91a93c0c2da0ae894294ea7bd359ccfe18997d1202c5b635989d60ae8a267319d52256880a3509d52256894220589ee4008fe23c0916244e89aea3991093c0c6263c0a445202c9424fb916a4d2943e2029a6603d90022398f8a99a98724ab4d670ae8a264368d6646b91a24ea89a6350802e28f803e171881645ca3329e8849e4a8856a04091fe95184261009e69468c2ba468a7da16692724a8922d46bc2ba3598d424368a264b492fa2698d1246ac8164a751a30ae919f26b8d424b7517749f9001359c2ba436930a4ec975643693ee0ae8a2645d8d662059c86081ab9a49751770ae8942289ac964008fe29df925e4a892a945cc9429e190023f891724e1929945ccffa9689dba1f491613a3d7ea4c645e34dd926a44fa9ca4d445b717882ba3a38a26012802e00f8046465910616d91aa45c917620591a25f5919d468ca6228f8d367549d023b982e9467c62629888c6127829213d855a0ba517326b894220589e24008fe2189a46e5eb918e3c0ccfe9e345b73c08df616d4f037318f0245c517f30293a5178c5e22898e8e465919e2048a5a0ae894229391ae30e8c0a77d9cc646a89ae96ca849178ca263a3919e45f91ae3848e023029cc61789d7545fca5a2938c393a3c9ce468938e5ee917e0ae918e24d802e012804600f91ae3a3859a45d92a245c57bb27382ba4e382e6731918e0a491aa24d820646b8d42a81578705b8be90adc81a0ad53eb73193ed4e9ddf6731524b11fa6110cac0f60ca51a373191a9377cc0a3538ddd443c8a281b45b76f29cc50aec2ba28985b64438176061a886468510f16d85aa0ae91424fa82e62739cc64e385b24a28d4e45693a624e88864f88d76289804600f910e06a82ca23fa8122818dfe1fd93d6302a852a2690f219e8fbe4ccaab63e3936d443e88646885a27f745b70ae915a28992f24508d764fa89ce73193e24e393a624e85b646882de9b0910e4a245b70619df24a292a249242bb4568a264f088160ae91a216d81769e8928a98297864f889ae5ee8ffa96882da4bc9dba4fa57870ae90da46845b70ae91a22758a265ff915a4f0881626b97ba4048e7260692f2)) (q (packedGroup 6 0x7379cf67349cca3699261122c02a71184de0fac3d20a6402b0fa8cc273b802a6f6807aa299b9a6e99c820d98ad202baae2776430f32b8be500adc1a00a9ba601a8cc273b830e1229c820d98ad202baae20c5448b0fa9cce04485f2330890223b9b9a020870e242840a0b597560ba430f0fa802a6e9806a3309cee122830e73083e20de80760c58eb6964abf26e69c8100ac3ea122830e02e93ea706802a48483e100adcce0fa9cde12280ba3309cee2258892240890604085f2044921200a869e6d8841e103847e2c09c820d9913e1d99cf67438bda38153ef020a6a54fac3ea020aca14ecca820d98ad22cc4cc34ec8cc26f653b30fa888eae79cde2a68072044869e1c18bb27398ec695086421d793e9330c3ea3309ce63dfc7060444cc3122830e3309cc20f88f7e0709ba53dfe9260fa4cc312283ea223ab9e73780722a68bb23b2a5963b1a5420818cc2376e9260a64cc31fd9cde26589026e987e606d9b620f69cf61e8875a1909b1e1a79cfe32493b12d1c69e04443eb6bf8cc2739978e6bf83ea730840e72083620168b45330c3ea7309cce5ab8dda0fa9cc233095ae3849d0d376dafe122830e73b8dda1af8f7e73997d20fc4ddb73b9afe016837e0c58eca3fd8a820fa9cc256b9cce3769cfe2b28b3230f9d0e17d8e11376c3ea73095ae733890a3769c1a17c82ea10682d5376c3ea7309cee6bf805a0df8b470c58eb696497690fadafe4fb9afe0fa81ba6e943eb6bf84625a383ea73b8b46323869e56b87da21f4b476bf84625a383ea73b869e01683760c58eb69649cfe9459c8206e8aee6e98b463768c4a73d568f6bf968e0719b615a3dafe0dd805a0c581ba6e98eb696495ae5a39cee5f597e23768c8eaae4ddb73b87f66bf805a0dd83163ada59256b9cce2239cfe9459c8274380ce6e28cba5d3852a5d797765db89a67358dda8cc57e330faaba73fa5163129c827439bb673d568f0dd805a0c581ba6e98eca3fd8eb69648a826d59cfe110903e72043eb122830e3df97d20fa55af56b968e6bf57d71d4879644f9cdd5d5c9fe743568f730968e4fb4b472a78ca62d155af6bf975656b568f5a39d0d5f4c88e1a786ba737879200757570168c3e5d59cf62a397d273b837e0c58eca3fd9d0e3268cc673f9ce62b29ae15f4c8ee32f8cc228055af743968e6bf805a56b83167398eb6964976a5e3c1be6e9576b107840e73f811a720568f27f9c1956bdafe24088ee0df836273b9c822d38aee92e8711122d76a56b968e1229d0e56b8cb25e357bb2a987113dfc88e3df568f743976a5a38cfe56b899a6dd8dd15e3dcf65a381163699cd15dad5ae5ab9ccd5d5c8ee32ca7015abc5f2706568f7419cce26684ce15d55af73095ae6f19ced56bd5ae720835e03655af7349cce03683766bf9b7214a9cd6174855a0c8559701d80c26e14f7f1a786ba1af9cde3df9ce5524dcc26d881c66bf53ef0749ce54fadb620a29c194f4c076224889a04c96ad4ecc8769359ce54e9c8eeb29539b4b2993d4e0c83a21099a14dfc88e268534b24ca6e54c7d9126468172577531b20c884266752df4b79fb28f087628f352df4b7a3ea1d79fc54b7c75a1d99fbd4b2cd6e69452af2099efd4a6df924a69f954aad91e18d99654a6c75a7e3528f04c8299086cb6608681193dbcd529864d833448d81327cc9eaae406f01b8f6d49ec9229db52732539a6546bc9b646b513f01c913d49ac952a9352632a4a5ed263c94e263525326aa959487ca8e98751ef9f9ac21307c9aa4b247471d18c1d478ca9297e405736780552e1c3de71241470518b85474dd1203b4bf326c8bf125bc62225b50c725290c5471c242b1648af24d88ad46bc93689251ab1d49a45468c94698d517f093a35545cc9b29ee516b251a735455cd5690a514f08cacb5452c82e87f51432a0806aabd513f2a6aaca0bb513b0239bee1e7ab0ea4e510b410904a949a4f26d780062ec4f1387583728694edb0daa9b53aae93e8c14af72bd9e8a889838288e4af72bd836a0db9ed52bddeaa0dca2ad289caf62899d252bde9aa8694a270d783668ab480bae4880a3128c5285f480b8418c4284045ef866a17a311a195178d65259b8d1259a45b757e95ea34495f50aed1ee4f2424b8f7a3ea310a3ed03bc0ee202410f80c89fe81140ef16d824a0a882ba2898a620118a3e00f810e17881aa03b93ca45393d208f8d4206185eea00931e4258d36474a01617ea04917bd3ca2988a3e0a4a7b24749fe903bc94203b82920818af691685ee740914917bc0ee17b4af7250916206188162639fe67fb93422188e01178c24a0ae8af603b9d021784ddf03b85b1178c5b629882ba28f8d360928af603b82a2289804600f81aa5f8824a00f82a201181aa16d82ba2bd80ee2508a2618985b2178ac96400a66a37793aa45881869cd88a27f84ddf0ae85b6043824a2bd8a6228f8d3603b85b22898d12524a9ae4df4af7043824a5e382b9043c24a0ae89da002824a0a882ba2988a4e16d82e6) (packedGroup 6 0x3c96e1775ddd67d85dd31c89dd1785cea243b5df72c1aaa1779ce1237548e330288e14b8cd4a4b85ddb4a8ac05775c9fe7e45dd30e9857148cc24248c5dab03d80fa5145223168922175dcada30649df6f389dd17dc5f661f5b033139b0149ec90a49e5d5f0dca14d729c62a729583f016983d749c08ea0f47472158745748e12e0a446ab25486a9573c89e5735d1b868a1c9744c69e96f5d0f1a79e6d431c83e4314f032548f0152ec47252e549b1fe9499735c306a3252b7a7ca51206e92b56f9cd5674350c3430871d3facc223fa9cd5017c05e6f95d0f2468d52a075d0711f917973fc1b278a457b9ea857973ec4aa9565cf7a3e800d73bdcd29d0a87973ac9d2355a6d1734c72a7345ca728f8a627295ce7591867a5844a1718a862e2855cdf03c9e45736c82e4705cd7308a4cd62dc39e62d5cd31fea7d5640c5966405ccf11c8e1f1668e1d732c83e9aa457b171857aa3b5cc79b5a655730c88e846a57d31bcb9a31b5cb70c083061125a2768984f1729cc2218ba95e03b5c83118a9dd71bccfea4b5a2f4a8984168ae27227fa26d689e72a13b5a23212a685687c3f21eb87aa2178e81681c5c691f599b01c97d5224c892410592b18d961162de47a45e4e9f2128e9d2cbcb2e0c64c6f20a8c6d62ae936067804d628cd9e62d56a323b96a15fdc59a340572733389fe33256a72039941588e72207654f3814a06627fa0612c8cb227c888e6aa84f979468f951d5c75691a535386583da7db534f35088322e68d7a26e9d194a0c82600350e3267aa1116ec5bab1742e325082e137ec99e1e94d73071a0ed285c7f203b4a137c888e69d748e32049dc51d5c4d60f9460f1e583f5124c1a611544831668946175849283d40b3251a55e387824243b90f699aa45e02c82790b4c8e212093524d382d21d596210b4c2d2687848268b94f20cd860d238d92a1209ca658893524d39281154e462309448371b8481124c96697f44835fd98a268b82d2687849264a82da1209621124da2e35382d26879ca61669622a0e9a2a95494f1120c33653c42e3124a5c68a642d312096224d4934e0b4a6ca64a42d3689855268a9a2e120962271b98a276e90ee3f885ce0b48e06521999a35c97250b4c55268a88e268894f20b4992a0b89a262549a2e35e9c6e628a9fa16690e266642e312082de58842d312096220b882d228488fe9a042d3238848258882e216e82d2069a9fa21d48e312096220b78482588aa92666a81253c88fe03d82c679980baa2b448312094f1183c5b262844835c980f21209a2268b9a2635096a5120da2e23884826819ca664a8dfe3634483729992a37fa8021209999154c55258894f268b860e238d99a689823e350a7765c9460f1549622729992a37e8481154da2653c9a2e2548d422389a2237ca64e66680f6183992a72098a2285859a1548b06340867a1189836681460f2389a2237c82e218348e368b8d4253c88e2666895e62a992a720847249398a1729d4f26899a2e5569725720cd9e9b09622720847268898b762d8215720da2662394f171bd2a25fd4e1f387a55d71ac3667a24d6794d8d65712c3060c2a5dd711c2e6a175c3b7698796a085c331d8929970ac9469d94a4b8c1a21e0dd9f2d28eca3a2925c1b23d88fa2c05c0336485756f9cc221135bdb878a9627b95bcf18a862e1f880ed6f1c4aa15b534b26c934938ece3aa664c2330b80ee30845572f4ab2912fc4be1555ba79a2a1116dec82218d85e938fc9422784d2338f8d216ddc46207481ba4485b6303d95656ccc842822a4256bfc84231d5af336482960ef8571519ccae5195ae38ab83768755a673818a0d36cc9b635e8d423448db24eb5a473d28f5a968a45e485585b99a91c608192693daca8a6168f6a2ea59a33118c5684158df09785caa3b58cf9eaa88e97058cb2538f8a99aa7f5616ca8a0198641614d85207081d2785585379081be7f5584b83f9e520719f6560fca820dfa41160bc1220d8821912cc4b233e581b35e9df114bc52e2495807774aa6e24b893a54d57bb5ee8b4d5ffc3020c1844d5fae11a2f94f0f3c38dad5f8dcfa03b57db171a8ed5f5ca8e93d8ba15f4c4fe3719d5d5e3caa69f2576b1bca7d15d7dc0277988a276c4b531c18b515d5d7560de83766cc57576bc838271a56af3699dd55a3c36eafc55af320aba9524c9fe3854f172a58bb1287ceee3c59bfd177c5de28783994fae5269734cc36ffa5563bca5cd224e5266d745f301f810100ac5f200a43eb30fa3b900adbda73383ea00a9c4626684c61389cca7418b863749cd20fa802a7118b8673d8da6045888e4989cde05b94dd122eca26e684510fac02a711848a01f9b620fa9cc2b2881b26e9448b52483eb00a9c46266abe600a9c460fa802a711848a13a98ca0a6448b741848a17cc02a71184de733448b00a9c46122a53273b448b6f6802a711a4fa73788a21229afe223890223b8b061ae871a5f6448b733802a71184e274184de6f6848a6f9a4fa2ad84c6)))) (q (q (q (packedGroup 6 0x4364d3f5409551292c60e7a0835e7a6460f7aea4e287345fb1e4860d143c50e0b3c5ae0b6a1a2ab082ceaa1a55d143c55a16a839e15a84ca0a681660a485faae6848e11e8d3e3c7a5ee13384c636d833aa528a4a1789e761439e79547d53654e951ea16953d437d66e68e800a6b04f1f5d8957534fc5aa0e7856a34f82da30a4d3f1568d3d36dc39e99183e534fe1ae16a839e91f8d9615a84ca0a6815e059829217e8d9a11e90e2712a5ee13184aa0f98d3e36d977a05c958136dc9469918016a52a97e6e880ce00f98b64199db630ea7fa1f9aa4a1fda7f24008fe299aa5c205c9a5134fc5aa91f839e15a84caae6829a059829297b847a13183e69a98b8e86b894617e8d7617389ae34f943e3ff9ec236b8db615f8f3a93ca50e980a05e87e88a24379752a35957134fc9ae11e839e16a856a91f8d9613284c60f984aa86b89460a6815e0598d9a4389c4a9918016a5f9ba200f80ce62d90662ff8c3a50f87e63fe87f69688f1ea05aa2234f4f1f26ba6123c761af16a839e15a848e86b941e528917e55561af16a839e91f8d9615a84ca0a6815e0598d7611e9c4a97b84c612a98060f9943e3fea5a286b93f250aa4ea51461af26ba646a5f9ba200f98b64198bfe86baa76a1466470e7917a1129db6b28906198fec1245a4f433d0954d49fdf8a05c900249f95c5984c9ae984663705c93ae50350d33508d7a34490d24eb662f09385a2a7da6953c7d67e5088f1e576661b7d8837a0dd9e55984c0f297765ef11ea5ed736d5525279cda53e511f447954d97fd3ce53d65fb039948197bc39e9c384ce13284c698e88c60f983e22569ca597ade4a7988da679661af55494a686b9549977c94608f8522abe51bb251823e46eaaf9181c5921814cdb3369001972cb6a30e65c75e8a6a261543a70fd83ee0cb83a5970d67a57596829af958196fc5aa18165b311ba9c1432c4fe43283e596bd49e9a89551689c4d20f8463b0c282fe68942a718e8d160a9659f16482065f2659b16497c9963cc428b865770c28a420bf8a6634d84f1694d8faa649779494d77e63f92526945fe3081ac3d5f0cc7e5f08c215dac082a4640b316680b1435d0d65da40c70d880c5155c47e1554edb1188ed9442ca8e442527b2459279729c79e7f84a6b29a9ca53fadcb63fa55cf1d495cd3dac7663da4edb0ce8ed9957c1a603ba8e9366cd9aa5b65576329001951d5fe05c998d61cc81664957bf20e882e6414cdb20f80f63f88f8a99a9872431401f5ef801e336653f119a7493e5c94e3e5a49173fdcfe78465337c19e121d99f2994bc3667a6505703d9055946c94e03d88269e0651303d883e7c664cf26da4cd5c3c9ce5c364fb93e954d0e8c3a29f7570f217970d009c02600fa8ad009e8ae009802200e80ba8ab650730b8451540d4220029501932e4ca6635f63790a1020dfa08535cde4635c9f6193fcd120b445332068fd114bc53214b64fb53f800a5074fb72c780f620f8fb577dc6762379df61c764f72718d4ea189db9934e4fe91164cf26e82d177ec1c20739df97d0c1ca7d064cb57f800a64f5e6f79b93fd31ac2de31a88fe28164bb0b7a75228164a306d9e1d90de4361fb647b646882664d5fbb03c80fa538490f24394497dfddaa5c75f537dfa0360729f517dfc1be06b9fb97cfe47a7df81be7cf647b06b81ca7ff64771a78b496acc15e0a2ab0914edab2416453714d853991bc79a220606b201882e651425309482c5810c82e5b94f0720c9a3d2ebc4763c18efe93ca5268104ba71c1a069286cba62868bad757e672abb9d5d0e4c69e22040c70e48eb699c40bf02f80c5918e65e916e922a99643f03e991d90ae49e2bc8c394c6c83e4c657075c180f650d6413927a3a98eec95635963572aaa5898ccc9d6a1c62af9ea82c589ce7aa0b56263ad6828a876624b68888f6ad7621f06aa21e963623b45394dd88bc93a26c80f6a69621f03281a90b0c2c20ba5da37689d862289be9004e52600446e303080761b862131a7887519ac69e19a61ffabb9b55875c3061c861cb01da92140fced640f612f01ca12d86cc8425ce614f8228e52aed612f93ca419847cb66a2fa08b018a505489d2260564e4f0488e4e056606b01f8fdd7a3c7067a360676df9b85000c35e2a39b1e410904a964a4f271c8002991604b1bba5357a3cc8e7a353b31edabf50d1c37a2a08ad24ec902e40ca5923ae8346000a411810dade001a4111c0eb8aad1453b14e89251b8e92204286e21c0a1b180ec0c217c5b8701d9b854e0c82e4e060332b48b323fd8ee175bdd6e0bb60170e48eb60bb5feb0199fe97a3cae27a35feb90f86417f8cab2a2854cf53394012cbca822cb5fdf2b780b60d15fc701d82997ecc07eb285f97aa7a955533d4ce5385f8f52a80fa50b5f036d8940203e93f16d8c0f26d8576398b976179eda3e0029ac579dd8a600298e164ad62e64a965979bd4ae00294c179ad5e22e695f9393ce4e6b75b5b0daa1b5182db5a1824e231688e215b8c0f6) (packedGroup 6 0x48d923a0cc420b610946e036955a60e40b735e893a221922293d903a9989df202d8ade082820e0a18e766e7511f92c8e860aa433312784a20c7825e9e885c238291565f6856a9ad822a036842610083320a680761835113776859e08f945d3cdd476251a5c5146e43a1534483251aad6090848214685da09e858a3cda515438c21625487ca34492e1433c8162519dc687b496708c829a12889669e3888a189808e6374d3303d9b4e20ea555259cd322594ddf12180d9259c25e170849e976856e455abae03ba1d515ec3b215e47cb1f2854d23ad1e68d490ee33fa66a23a85e51f2c96606082de377832225981821f2821625593f6564a9ea34e90ca56285be433a87e95ba5d9433c64eabc4ddf25982e606049671f2869e3778965432de1676e49674fd82de259422f446911208b4ddf25586ca0364d3b0b795b11f2c7ca0c882e6060869e259c38e08caaf20a7879687647cb1f289562769d52002925a4b2947e08f89665ea8d3a5fba8026baa98134ed09634e970d259c7ca0a889da51f800a4b2925a2559d5216592323a8a29a3a9984e30990e6a5947cb08591e616790fa16bcf5e1f2454f60c896616b959e51a854e60a45af60a85ae60882de0a4922e48a8296a1585920818182085983235ea7ee43ba66aaa99469259c5ae608922e48a8322259a6ca567496760c85ae608982a0b9800a0b4a85e609946a54080d916bcdde56789665e5a7a205d946a25185ae0c8abae603881627b901239c8f59259cdde567946a25185ae0c8824260c8d4e16680b22598d769e19cc63fe4f6399aa98a03645af377959e48b82db0b685ae74682913d6c0dab01a9cd38dcf4a3d6a71a917abdd377d82a377983238d9469377d832a6b97961678dde0c847cf11887ce35a4ce305b8ce13d0df260d8a265313cc4e311a20e89783627c74e23877a3028ff8c668fb4e03380a2da8bb8c468bc4e033808c5a313a2f9380e58e8b74d6b73c8c56318a3f51f3cc52319a3e11dfc77e06c81c27e4477f80481ce7d1473f1cf87a9184e0ee0e09e45182c4061008a15181cdd60f682950abc7ce0ab46032598e21178c9525aa45ab4e085a916ecf6230945ab4c699de2099a31152c1660a2a631143c166b1d43a305783a10abd2a20ab448744b9f210abc50e0ab82e690c447b68982990f7c77e0b3dcfe06e81c67d542af0b383de0ab847a638966a6b19ac208c850eae69a36b0e89ba33f8d7aa0a90ce16a447b0f782ae44789ae08c850eae68486b0e894633f943e3ff9ec215296865748d7aab58dae164847a4b9454b251943e3ff9ec233f89ae15298fe35e85ab36b8b8e11e9295152c94626ba6a24944487506a5fa73643df0b383de0ab8486572800a16e98a5121c3de0ab850e121854a59c919259b919616a859211e9e9aa84839eaaa8e02365a87e95384aa5f0815e0139d06115835691545ab9e990ee08c91c5152c48609083dea8b82ae16a97626b29096a0a854a67945ab0f78611121c3de504800a97f9f610f7c9420ab83de12185aa57695d6350943e40082323f8894235a8cfe94888c656e9f0218c883a63245ab05c9d39121c50e4fe94a652881729f6859218243df0ab83de12185aaacd961625683263a8aa1658c45ab250943e400a66a3a88fee2569b61121c50e05ca1363808486180859294e91a10f7cd4a25082ae3d089ae178942235e860612182325088d7a26b850ea1fab9ab0e943e16a9c8e0e78ffe0f79ec24324607508850e38094162108606a7645e379f82ad16ec16ea1f42af60182ae16e9a9622182ce6389ac26b18d7a59a9df266a817606186767a690e269b8cb638045bb0b382ae16e95ca00298a67a693ce38045bb0ab850e17885ba6b2966e168a04d16ec2ae17885ba184c5aa7a6aaaa380848e4f3a62e6d645e3504953e168951d16ec5e2b1e42af14382ae11ea84d0abc5ba3eb850e95d98069e18ffa3ffa4de3e78612a889c4a49f928a57480e662b882e11eaa1216a9e9a0e7aaaa3658e0212aa54e5f0917a11581761ab80ce0ab81aa260928e1348fa949fcfae184a786400a66aa62977e0cd957d184e5ae50645bb49f82da14385ba1438e02184527f601a1fa74e817281695da5758d4249f605b090a05a817965d816d43e400a66a8165d3b143a1ae380848674e61fb143a1fa4fe817290c61fba8c98063d089ae9e190023f885aa98d850e18261af14386113d0cf42507605f40280f2560605ba72ac7e3fb511f44796813c3cb9a3c3ab45813d85aa6744c31c8804e15b84c27744fcbac68fca89c5f633809e993dccf729a35e9b143a5bd79ec83e96c460b1828601712c50e90c5b5b79e96714a7c9aa4a75a5326a89a60b448cb08f88063f4877a3a188ca09e58b7a0ba989148c94603c8522909576359b800a68e575308c829d54dcaee1835503350a349284e42699b8a11436df629869e360e0a095143c7ce1434a4b813836e816460f292860e9389b5930ae9ae09b450f16a839e15a850e0b98c2936dc936)) (q (packedGroup 6 0x34d8a5a4ef8be6385a665161d7e22c78e8d15ed7e25c493d5156c0ee083c85a083454f0b78295146d7a64f041db03b862e18a8cb605d89da00b803e04186260ba918203d883a085a6ae0769e4e4618cae1d99e59142d2a202c448303b862618b816e96943f3af08e5282243ef35e8e1d0ccc2ae02c432b0198e4d0c9c3ee02c432303b862618b98ed0bcc16e02c42e769489e90b6d3ca20b9375085c0ee213820f30b9bcd036c3f202cc0da02c947d060c942b199f89036c18227680da08582da153820ea6342db083818290e900299a894602ca41e56c428706e81d271f422fa50a439045c2f20be8509036c21602c97aa02c98560c8824202c9256060894627689be352822e153888690ea9ca4028ffa3ff900204580e23c08f9e3f8a66a6f297ae76faa4e1aa8cfe2288d063458b062b382065fb829a05382864e682da23b82e603687150b9c79a2189de50b6c6761619df50a1c96e90b422f02c8182acd97ee25683263a8aa1635b421708580b249782da56c421708f80b206082160a49856081ab2e99a82324008519085c0b2060817261540db364878a0a640b302c818227680da0ba8215075dcb290b40db07580da153823206082e608b81d606094760cd8ee65e8422f036854e07582320609f1604589ae08b855a0a182e705c82910a1c1d63cd818108bc1d606080da1539f1604589ae08c821605c94760398946b14a5c5085c0da740854d075c18202c80da15395aa25081d6045943e400a66a3f882324fd82169488cfe377421702c93f656a81d6045818226ba9ba56441d7075832202c80da15395aa0609d9e9f993f637d95925698cda6d341d7173818202c80da15389daa6340b3036854e06080b2075832251d89422599456166aad623c8115075c0b2036822e15340b3060894602c80da1539f0a0c8818208388f25e8947a04540b3036854e7c2832208c8182251896602c88f2045943e4008fe2a668cfe9e3a52218c8d325e240b325180b21f4aa71036c0da085a6de075832206082e60a1823a48287bd0a1c0da085a6de0a142e70368291085c216060a43a4008fe20b981164e195a90b9c21606081d60c893f608ea72e562421706089a624b81d60c8a6a20859456803a5c5085e72e0758322060859e03689da49d40db08580da0a1d4560758322166818224b89a69e185ae404423b24b89a69e190123d7900299a8ffa968a6d61668d4e1208de9036c216060892e269a7864048e723d7900299a81d60c8818227682ea0368182b01a99203c85da09e859208e82d605d81a63d688165e4421706089da07582ea083c18227685c2aeba1a203b8331075c89e1738ad6075420b24b89a63c341d716c820a060892e269a6a2075820e400a66a0828182036a9924fd41d707581165f882d9075c20e08581d651d4217082820e400a66a1a88181083e43a060420b060a43a515900299a8292081a9d603641d73509175060c20a08581d60c882e606082861f28d1226d857a081820e350a8de22b420f08282861f2821615e820676b8fce92f820e07583220b98182219984e711a5d251f980a0ca981d219c20a0a187ca085857a0819dae92590ae3f3a4be34481d60c882e606090c651f457b08281d69dc83210a1d47608281d60c8857a56a82166158d7a08382e60a185b25e8457b08281d64918321083c20a07583220b98182252894e51d41d70759476075820e15e886649091125e8486721981d6083857a08282165f9886a51d8e76605868a1678d7a30b87ee05d8d3939dc57a075820a51d820e167821635e818634eddf230997a29378f4a77685d9219c57a08381d6173820a0858d9e381984621997e6363867e605486715e81d651d823e611820e16788652b7cc3668849f310689dd219c472517457b08281d615e82de56a45a7484a7160a6457b08281d6060869e56a802616985791efc5c674645a708281d61699f1208581821738d9e51d8e0674080f6219854e7449801169c18227ca48a51d457b1718c69083d856075c5ce08282161f2857a075925e49685a60a8823e147a6526028206a61829a053816a08397aa1289dda01380daa479f2203ca96658e8e91083c2161f28d1208345a708287ca08595b234ea6c20a491325ea41d715e820a08587ca7638db24e1aa46a168db642e8206164859a1748e6a2ff82920a682de053958a12780dab2080f207581ea05d87f61ef87ea566457b08282161f2947e4a9911a1f2821615e93f60a4a59e746457b0b793f5083c59667c97ae43890aa06ea4de309420b51b9842082979a08395a2a0a8e8660ea3a63fb420b08395a2082832208f849e169855a15a96b2b20984278c842a60e84261fc800a35098125fea80206197de7f690962b5420f08398390a1e4ea3d890ed083c20e5e6857a04582861539f0a0c882422b797de9758e869689dba6104adf25690ca610457b171923a0b68d92083979a48d9bc615c857a08a829a05a86c2036855e03c939213f42878e999f1083ce96) (packedGroup 6 0x8f8d7a24ea82a4888e1e02d8e863364d1f17187890e9c3a602c4d079cb826d32dc33232d4ce308da63932ddabe54c8cb6599996e142826e2f39ab5336c36a09e4cb702ca54e54c996e4ee8cb608182320889a92278893a09baa4e3a1a5a276ea83a6ae4cb732d80b295393ba0a6815e1718a6932dc0b295393ba957822273e4c6f0888c1f9578a6d2fde83a02c4beb3c98bdb166aad12f4cad2a0c4b7b33880b12d2c33257c40139648011143c8a28e4402f00b850d130c02e13043a700b83a51abc02e1ab4b3f00b8fc92cec02ead04b2b00b9ab12b5c02e8cc4a6f00ba2ad29ac02e89c4a6300b9dd1296c02e6f94a4f00b8fe928fc02e62a4a1700b98cd278c02e63749cb00ba8ed259c02e5f648bb00b8f6d22bc02e419486700ba7a9213c02e735483700b9d191f2c02e2ce47bf00ba6b91e6c02e439478b00ba855098c02e098472300b8b791c0c02e362423700b82351aac02e1c846a300ba4a518bc02e2f6462b00b8a6d013c02e01346278d3a1e20df9ee5185d6520029a950e7c39e02c460b74a9d4e6f845b300ba7aa0b245af7189c66268458716a8586201881668c45ab20688322109a09161da6a20b9a0d15ee55a957455b2f480b1146c9421678e39120ea8202c43e797e80b10c8c3060c2859215a430f4e98a050b6ca5e2908a067c4879a0c342bb39080b10abc3e602c42173649b49083ea5a02c41dba2a80b105be47e02c40ef0b78291012cf5299a8f4a968a4de9daa7fe9cd404700b8306a5d403f251823e1658bc609e402f5f8804a01180ee00b9376754938e458895a4f282da908934249c90022398fe23e2a66a9eba44500bc16e29a8046754895a4e380ee0cc804a14689ae00b92ba44d88ba473402f0cc80464e3804a03b851a7e2901239c82ea00b803e754895a041816e015910646081da922416f011938e28f80ee0cc804a0118a4e385816e754895a08385aa2cf88824d0817e4f6420f011862600b8a4e28f803e24a895a04185aa2cf88828f7a3c27c69bce72a86ba2ff930e4c88472120416f0cc8e1628f80ee2968be601192fa4b692c24baa6e24ed888103bc33201180ee4e3816e0ba81a601183324e3816e0ba9d5223f979d05bc0460bc9751012d7e24f88046754938e456892a25693c24cc82320cc92f250f901239c829a740814e0ba8d4629a84724f5404703b8046012802e00f8d8e0418a3e293816e2cf97e2083857a0ab82ba03d82167c985864f842bb01280ee0118d8e5f88e8e4cc421708382ae05b857a20f80f608542af5f897f2456421708380ee011804a00b803e363810605b97e22968a3e7c69ef22128da62f99f29083c0ee011804a00b803e363810628f8a4e05b8b3e29897e234d86269009f2e8f486ba2ca9331012c16e01285ce5f88e05012d7e201283324be404b0cc804a4e592f105bc55a011404b01180ee083804a05b83324b0416f01197e22968a3e47497860c8404b1d4804a085833205b421728f804603b9c4246d416f4bc92d24ae8f224ba404b01180ee2169bce2ff804a05b8dfe4bc92d24c292baa059e0e360416f01280ee011885a1d48a6228f97e234d8626296a3d28fc875a9028bf60aba4ad012d472011d7e203b862e0cc82ba05b80464be92f24b492c23448c1e4ae994a5f8833201192fa4bc92d2344816e4b08a6228f8d362968be6385a6664ba404705b82ba03b80460128a6a30b9bce1fd82e64048e7216b85b23ac821516cc0ee30b8a1605d9bce1fd862e652933270391f516bc2ba05b80460128a6a16c80ee30b9bce1fd82e63ff9ec23e7862e652862a16b8dae25f8d7a726876916cd36e3ac918516bc04a5f8833203b8c2e18b994a02c847e3828b8e2938a3e2d28cc9012c04605b82ba18a97e20cc8a6228f8d361898a5a2f98e1601293d64e7857a4d789428f4a40a1d689e24008fe24e193dd012c3325f88e1628f8a6234d804a16b84728c145af01283325f88e1628f816e2968be601185ae2e684728bf45af93f936d012c60a11883325f88e1628f816e2968be601182ba18a8842a7b900240490063f88e7241e804a2e69c966bfa2962ff8b66285a41610381763bba26a40f81e5012d36e0b48d1e47640470ae97e201193da4f8862a47f8a1245840475f8816e4dd90fe4ea93e20ae80ee189861600b862e012804600f8a6a6528c2e46993426f3a8d63078636341a1668588cae32ea15e405a159120c70231b4217344918d05bc2162968a3e5f885b22fa8b8e1d4802e18b816e120905a1a886aa16b93d51aaca6228f97e234d8a4e2cf83323858b2a90046a31fd8a3e2938b3e0cc97e238582ba18a862615e85ae25085863a3a38a8f19fc201989e220d900641e89ca2ff8e4e285a29210ba3ae17493964be462b5f889a626b93a916bc2ba5f883324bc8fae4cc847248191f50aec5ae0ae85b344980b10aed7e20cc85b24f082ba2988a3e34d8e1616b8a5a2fa84822d39caa90045b308585af1468a6a4d693c25f882ba4f283322988a3e))) (q (q (packedGroup 6 0xcc80ee153808652182c64c580fd0b1c0ee0818d1276b893692590ae9df8253a91a6c262641df00982ca25d8df20cc80ee1538086521933a03fc22295782c5009c0fe0b2897637c83320b794863908026077954e69382526aa41df03b822237c854e053820639082c605d81de0b485fe54a42c737c80ee15380860b7815e0b141df053820605d81de4dc915e17fc8261f141df05d808605382061e28b3a16481de26c88266d486361f185fe55541df53f9a1620387c503fc33203f80ee153808608182de39081de24c86ce3449dae3f5a49639290ae282822235d8a3e29b4d77a66912e975916528fc176021814e081878a2ce85925f292ca209949a1f195191b3c1de0b289760cc94860b780261b380ee088854e021814e0b78e42216a4ba2ce95ce4d946cf28280ee0888df2153808608182de39082c605d86ce4d9a55d0b1c2c629b825e157a575282c15e15341df153815e28280ee153808605382de5218e420b293a22198a6e088817628f81dd282c54e05380ee08182de3908a0a74082d220987c605da609282c0ee15382de3909d0202182d2451952e1e2886629b8d4216481769e790f20888fbe28f9cd254147c703d96211b3db523f1a71a7349512094c0f674441df54999d20b49cee69740ff153814e0b7948603f991a09481de6624253390993637ca572ad694c2653a22e65841df0b780fe0779d0265841df0b78e4203f993626e948664692ee91e80ee153808605382062279b5218d86663f38fa6923815e6538a6e216819e530a8ae03d9efd03fc0ee08180fe077aa46390993e03b854e02180fe0b782520579302655886629b822228f4253077854e05394865269921077c2de0779d0265a41df03b854e02194860b78e420b282d24b3990e1e285929e990f23ef81de650885a92e81320679161077c1de734817609442cb0b79d01077c15e30740ff0b780fe4688d420779d0265941df153814e52182de3908df2282a572ad688fe24a91fe52d82d2650990e0b182ca03d867a1ca817616487c61568df63ee8fc23ef8d763e28e7243c86ce0778dee2c19c81468c2de6648df2ad6996903fd48603f9922664854e05382de390a572532995688b993d03fd48603f98a264740ff350920a153814e03b82065218e4237c91a264e92f626c9b5218d878a16480fd482c2de7c488fe0b2859215382c604c8a0e1fd80ee053820639092124af9209484cd4226c9b5218d80fd482c19a458520732c80d942dd51242d949d47fd6a66434a672998d3613e51f7037804d476c2f22f587b1474d6e27e351cf301855d471dcae72e8da67245133266899644c96ae76451a77bc9f2e3699f29468d93a209991d1dfc77e7e0a00606da2a9465c82618d98f24d250e743991967cc81ce7f55197070a6f1464d85283f9fe606e9e51463d91e64e92aa5bfa43e4ab51871d69999460c956152838d45fe0fe841875a83e517b166a859449c0fa4a05113380800e44491267864f773dd91e1441de1e0709ea9380ce024415177a029fc6041516308a8222013515b128855d243df025c1800a24344bf5c795665c5988e50c404704f8306011826212f515778e9e420d79e35454cbe21ec513704c80ce01351337739dca268428374b8281449db7677e47fb1fea3c11d3c7d61d351231ae86b27b4511b0b4882e2019a59444c1c206d9e01380c1be380510744881d27d050ff6b890fe0dfa1c143fc3826b8449330b8491439e0fe7d981b27f9405f2f2805e22b50e320b883232d50c7210883a583461718582d1425c2020135067364857140fc05a0c54e036dd912206b9f8535aca8a98747cf38087ce3178d6940ecb0218a501713784c69564feb0ea814938dce365524faf45f848e3774e370cc94be142826e38d9416a0a8f4a1678fad38dd15238d8cb6347c0ee347854d3f2d6a271d4e370cc94be38d825e09b859a2fd95469f6954138dc5c60b58176069950e2058e36142833252f826e1668faf37394453eac2229574e9f0bc8be23a74f6f3849d9d3d8c4da37743a31f4a43902cc3a202c460718180b13d6daf202c402f00b80b1152c54a02c4f3750980b111ec47a02c44c313080b117ec5fa02c4f2b5f080b12cacb2a02c4a6329880b13c9eb7a02c4f0f49280b13b9da1e02c4ea368180b13a5d35202c47571d580b1155c55602c4e8f95380b122bc8ae02c4d1b34680b139dcfaa02c4e5352080b1393d17a02c4e434f380b138ee7c202c4dffaaa80b137dcf2a02c4bfb2fe80b1377ea0e02c444711180b136bdbc202c4d8bada80b1351eb9a02c4d3b92080b118bc62e02c4bbf2ef80b12eecbba02c43d70f580b10f1c3c602c43d30f480b10f6c3da02c43cf0f380b1059c16602c43cb0f280b10eec3ba02c43c30f080b10efc3be02c43af0eb80b1057c15e02c4bb72ed80b111fc47e02c4bd72f580b10fdc3f602c4bdf2f780b12f2cbca02c432f0cb80b10f8c3e202c43ab0ea80b118fc63e02c4be32f880b1336c726267a7561dd40b7) (packedGroup 6 0x1b0802a02282fe26683322e1832e1eb8dd25d788a23698b5e36093d26e580523bea59635a8b9e1d68c5e6fc87066fe4d83226890223b871a1c49ae621881ba6e5856e6f58b8b0daace25bf46c31e886c11ebc29a02287a21a782fe265888e22683322e183c60cb8d824f48d769fa8b8a1c187ae0308db3057804d1ebc02a24089061eb8b026c247af30f8c9677b87ae6f44b8b2668996225888e24088ee1c387ca2e28c8a280911a7704d830cc888e24088ee1c687122188d7735d846611b995d35dd6ee11c974d359c14a01348633238b366c247af2d780523bea5962e791c644c836e93947a31e8885e21889960cc82f21eb8be235184de1e9ce1675f47a326587a22e187a52fec5266d94b2b1af91228c94a631a681a21f94a4f242890222691f528fc78a03b47ff1ff97b1234cffa2344a0b251a9423d149c7167a82a3d28dcd261c146ac482ad25dc0ba45d49376d4a7b66de48d350f9216234a7cd243c9aaa1948eb63d85d9233c23e16785da3898f4a3d48986968a66aa3d8de11fec2f246047c7a098f6d152c2f2152476f26d90d11b3cc826c846c701ca41915bc30244d40b306580b112ec5be86886aa15b8d9a12e8629187c30a33b862917fc36e80c45530598b2912fe1a2298433b16f8a4d0bec63624c8d820accfce4628fce3e98fc69c6863626c98ea06b9cd102dc93a0aca62e18782fa02d42c718d87f9077c2c60778e42276833a50d800a512433b07783229bd897639089da0ce80fa533433b11983229bd811211f9eb90b1c1de0c8a6f604489764fc940211fa53d077c3229bd8112007897639082c67c081de560956a559a79276786625a59571077c3229bd811207742c716782c60ce8186309a4de3d28dce0b1833a0c8a6f625d8e422768186167890e9199716a3c972d0b1c3229bd811225d8e42276885a280892a17f859e08f82c62439f1a12f81c215444bf62384be209972d0b1c59e0c880f20b19efa10586cd17fc3222168a0223da6f6044801e25d8c2e1f8899e11f8df60b195810cec3229bd811225d8e42276847e0b1956e5cf800a5c842b3998897a93d41df11f82c5007c32217f87c60c8a6f60ce81de390a4ce00788e623388de35386c60ac9fba03d94491b1c50a63442b31678d9e24d863620986c63e08f869378f9e92582b26d48982081a6261db401f1f1859e0c8a6f60ce81de9e790f243d8fbe0c8a6f6390847e23a94fa54986822098636007951123aceae1678322271894e08f8c269da817625e86ce3de867a142924262f47c70c8a6f60ce81de25d8e4258b941a209847e1f1965a64a88ea739801f216801e8f048eb221894e93d850a57447c70c885ff390a6f6ac1433b36783229bd897639089da0ce800a142ab0635d82d10cec32225da6f611f8e420e7833a7c0839e17f850aac18e8e19987c6174a7a6a1690eeaa68d651f1cd7a387a2d656e95be18d8d6517fc5feac1940d0cecd7a8b1833a7bc81c683d9fa68988db2359433b3508d7a45d80ba030844a164969d0c8c39e27688ea0ce800a37c8026390832293e8c06575859a48c8dce560432327688ea0ce800a00989ba2fe8322440940e30187c6abca87e4fea9ea3a28632053859aa36940a43a85cf20196d10c8cbfa0ce89da23a800a17380260c8a7a643b8a0a35991ce6164a0b0ce832295a8a090c8c33a2fe88ea276800a00985920c8859a359823215c8d96366856a39082920a689fe27e8166057854a28f84aa3a287caaf390c1359cc065714bfb23a89ba0ce8d42276800a0098d12a9182060a489fe17f8db228291ae43485d22e3875a11fab720ab84e28b945ff301917a4fe433b3018df217f833a63e921a11997790cec5fe1678e8e11f8d7a23a8bfa0778f2a98b922277c848e0ce8176061857638684524e28d653cad49e4a18e8a62f88ca03c96d53a2ce1a65286ae267ac712fece4217f8e8e11f8d7a23a869e209ab062fe8f2a52798d208f80f6a3c86364bfa5d662f98ca0818e8a2168fa20a6a4968da814e4654f2b490922277c90b60ce817694145ff37c802617f9681392c8ae11f83a537bd2060f84d673658f2928fe1a237f839e11f84ae3ca8455282cd42934a7a523ac02639088ea0b48df228f962e58ca85a1668a0928fce4223a82d237c89da28f8d6635dc59ea16a4fa2f398b1359c59e276a85a93e9dda6234a3f39088ea0b48df224dd36269394fa4da80b614298ad23acdf2390895624d82caa7a88ea693936658baa968f58d263088d7aa1f850a99f98ae11f9df2ab7922123ac2ca37c8e4227688ea58ca4fa95aa35123ac2ca2558e4223a94064328a0b14295bd23ace4216788ea47990fa3d78dce50d49370e787c72558e423598232876847e0f846cf2168c2ea7945ff0098d7a14295d2387846655f42c711980f27ae41df0098e42276961253381deac199d1077d32e4c980b603fc50a624404b5c5859e119804a176402715380ee00982de52180fe4ca80860888a0a30740ff07780260b28976)) (q (packedGroup 4 0x182888e53784de351463f182863e22384d21b0cd46537463f26688ee223860a537899a18f83321b089961e987aa3cd86f22178e166d181c66e347a7223860a0bc94dd1b0c7a626686c274f88ef0f285751e9c88e18294de26689962e38dd274583320f483ba3cd8ee61e947a30cca929182c7a218284de13a88ee35a8b8a0cc9d667459d6a75e8da6360802a0f19b6e1d9993a1199731360db361624d6b18284ea137899a3678dd20f28b8600a9d666db812216293ea3cc4b8b18284d2266857618284de0f29d7123bc60a13486c326683ba15d460b18284d626685761b08299218c33250b460b1eb860a0a686c221884c675e486326685751ebc3d20a6460b0a686c200a87a21a7888e1eb860a74a82d20cc9be2478a5424148a92747899a2e18dd274f8da62d7875a2e79d3230f9d5652482911ebc29a1b0802a02282fe266890223b87ae76183322e1832e3749db22a18da62e2a44e410a5260149bba4f488621c44b8b11c846e5bf4863226890223b93d215b871a6c99c9e2188b891ebc29a1a787ae6fa9da24788f6694982fe24088ee35a871276293d20709bb135ac6c200a82fe223890223b83322e1832e7658d7601488626ec93d21c647af2a4829a) (packedGroup 0 0x18fc63e)))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,2003438907601210917),(4,26746785910823),(6,40010274341),(7,16591626238529),(9,63292063),(10,55399466),(11,24604389005),(15,3417358248718856),(17,1163946863377118675143812),(18,1846966463062844650004),(19,11152187264132),(20,40025478671),(21,11011925246495),(23,300165313004459821952026625174),(27,4371124198607381),(44,106123),(45,2292232507109424665),(47,8670640303837831),(49,3838056739380745),(52,8670640303840903),(53,4439649723683007655),(54,31720032396),(57,27556889119),(59,59063956),(63,26875039798),(67,4259325614880759822),(69,41623776803),(81,27702433451),(87,72331),(89,72325),(91,128190),(92,21640823327),(96,8606205395511),(117,12426759490799628),(118,66447565),(119,32405519937),(125,54345887),(130,2256100293731461709),(131,82059),(132,30115185183),(133,129699),(134,3908425618297865),(139,3418942829507092),(141,14659030946950),(142,4475092470099481),(145,2328115217864070556693),(146,4620076147974136400),(148,1064380001748777131076628),(152,12597447169156),(155,32260022326),(156,1443336614530522124),(160,8810000709355568),(161,1750497147355933705),(169,11971015148350029),(170,19257701970452),(171,31721608356),(172,6146011968256119364),(173,8742560889887),(174,46220940),(176,15418982744719),(177,4619017848268560969),(178,59091615),(179,17611281731633),(180,28507678796),(182,4547982611490619533),(184,8330248749630),(185,24217763496528),(188,105101),(190,4406372997044809),(195,17210122802336),(200,17693311041089),(201,31721608332),(202,7638080574989),(203,117413),(204,193),(205,8740407098905),(206,8531210089095310),(209,3947874895547941),(228,16522794080329),(231,171),(232,2292092596941778457),(233,8530866758304908),(234,87691),(235,120491),(237,16724382543510),(238,46487205),(239,46487181),(240,62218923),(241,44911245),(242,62215845),(243,62215821),(244,46484109),(245,62218917),(246,62218893),(247,17615845660808),(248,23666968716),(249,53789215),(250,8882775706114673),(251,8744167829040),(252,5228462098957),(253,31721605260),(273,114354),(282,4476745495630367),(286,24071197836),(287,123569),(288,17418420311204),(289,13248581629661721),(290,16378902418052),(292,8493684152685727),(296,93843),(300,17212950832787),(302,60410039),(303,32541100222),(304,4151346772497206404),(317,8883120382239892),(322,183),(323,4403824181256681493),(326,4476745906684447),(328,7778330751510),(331,4006810751191577271),(332,28396331236383),(333,4006810751190003367),(334,7473408101683340),(338,14872047862413),(339,59063948),(340,6273972435491462),(341,66445988),(342,66446061),(344,31870799025),(347,11495785962116),(350,6273972166532740),(352,2003119425784651268),(353,16522793293905),(361,70278),(362,15420865176145),(363,8810413828382756),(364,6696184768697476),(365,4547100726648930334),(366,1443336614530259976),(371,14678215976323084),(375,1797362884809732),(376,13237654829421081),(379,9023586220195953),(380,43324038),(381,9059732266513073),(382,14389937004708),(383,1034930895610433525287),(384,8739870227994),(385,17626207183520),(386,28372732069),(387,9019316205850665),(388,6486040602792489),(389,7895895298850900),(391,16867739158707),(393,9023166912466985),(394,16661580728482),(395,17418570550434),(398,11975352795574357),(399,32804541093),(410,15695472822345),(415,8742560891423),(417,17626196707989),(424,15836128040098),(425,1155104560008438493705),(426,33749059746),(427,14246713302660),(432,28505885332),(433,76581413),(435,8425381564849805),(440,4006599574488423049),(448,17419776673954),(456,8847939646900386),(461,16383207119502),(463,16249392306828),(465,32408182473),(467,16452060026506),(469,17417750012074),(475,8744182536277),(476,19664390614559),(478,2784866206236182),(479,14318393433228),(482,13078485609101),(486,16590036638370),(488,17694787216049),(491,46484116),(495,8248979208377506),(496,28398219206206),(497,34020108992),(498,8531210907521698),(499,8390129546780785),(500,12428826978315801),(510,15490525270157),(511,5984586895491635780),(514,8390129538383985),(525,25543392917),(529,8602961850900),(531,11772547112580),(536,16797720),(537,11153935504516),(546,64046740),(548,49018066442),(555,16662522088610),(558,8706651596091042),(562,2784865124364808),(563,4472888471859720),(564,7426409204131839502),(565,48318100),(566,28398206598670),(568,14539888238304782),(570,2291251242346504),(572,129749),(579,47274312269),(589,2039432795266492428),(600,4476743352096318),(601,11153935246468),(603,261916201989457224854777549564937),(605,52502153),(609,7262026715973770),(611,5438644695572),(612,17281662946454),(625,8736112136735),(626,6696184632124548),(631,4294759441364491396),(632,12597449270404),(636,1922197096557454105732),(642,8602968142356),(644,4265087366877721),(645,7294319094207620),(646,25030561946188),(647,40161797653),(648,2238015593440368143),(649,8175442374248489),(650,13081442861121),(654,63820488),(655,15487426182797),(658,4185192074959933972),(659,3806889842917838980),(662,4458051561527799458),(664,27971654791),(665,4547665053688612500),(666,6696184630023300),(667,5710884772582532),(693,2272848033490703029380),(695,15904452483782),(701,8175442374234153),(710,8458018991940160),(712,13248581628875289),(714,3753903689566556681),(715,4229835351674917),(718,7294318956584580),(719,4294723088764705924),(721,70217),(722,16513910210590),(724,34555142793),(728,128183),(733,62248638),(734,34010911908),(737,62212749),(745,16039733447305),(747,1035020789204130746405),(749,63298283),(750,66444011),(751,62248653),(753,19323208351257),(754,63298277),(755,4476739050552857),(756,2021313873753165321),(757,63298253),(758,10915891459679254),(759,62245581),(760,66443981),(762,2290119862892650518),(764,823639721031248673575834692),(765,129695),(766,15830356938377),(775,5710884773631108),(776,16662522611874),(777,19662099984910),(778,4329867941639143967),(787,1116621308439537219576361),(794,30253612191),(795,5710884774417540),(807,8424486197093007),(813,32271032416),(816,8047035165194),(822,3066780117862774249996),(824,8599858827564166),(832,2572934264414233),(833,34020057142),(838,7330527258363916),(839,59065503),(840,10317558373992532),(843,8740413407775),(844,13038290969),(846,129726),(847,14040012734488),(849,105108),(856,1921998406274747752469),(857,1866189309111694331012),(859,14035716446273),(860,12668048054408),(861,16521178949681),(864,16671603243),(865,1173551972242430657065),(866,8918308121832615),(870,120510),(875,114366),(876,11152188050564),(877,8744182537301),(882,33215340214),(883,42966744105),(886,38870665),(887,129714),(889,28398218412575),(891,17693296642188),(894,17276559788172),(895,97458),(896,14317310777353),(903,8743765175856),(904,9023585683333233),(906,9023168528290313),(909,62971928),(910,30789702832),(911,24205521631312),(912,123597),(913,36658510896),(914,16662520218764),(915,31993716902),(916,105120),(925,3065336042999072725578),(926,14642206966562318),(931,133),(933,17615984580620),(935,34016173773),(936,128159),(938,4620284497895664176),(940,8606200398367),(950,6485212725006887),(952,14292153034100775),(960,7444210364093853209),(961,7895335062257745),(963,32408956558),(964,4185825808119777289),(965,39222266372),(967,15420584673320),(968,4406376756714057),(969,66447601),(975,3098358543817736),(976,4619860218466030117),(977,47277457945),(982,34006983328),(984,66448021),(986,4370366807968269),(988,23443146026004),(989,20150529067541),(991,61186697),(997,1425851704555088904),(1002,11153934982788),(1003,33990405663),(1005,11559731768627737),(1010,17210122541728),(1012,28391902051359),(1017,150074163279939460296830636066),(1018,27149277323),(1029,24873614995),(1034,7335878853892539431),(1037,17349552931377),(1038,1163938506494813476048034),(1039,39202081289),(1043,95746109),(1045,9575450418360844),(1046,3826384948061870212),(1049,66419882),(1060,2237908869945502212),(1061,3212273130788162692),(1073,8458014428537374),(1075,4475987437564430),(1077,8036908348312201),(1078,8174891006234665),(1079,8881882351073376),(1080,32271016525),(1081,14317315497100),(1087,8175442373661193),(1089,6486038186861064),(1090,49018066469),(1091,4256613390003505724),(1092,14317310777480),(1093,16265788949),(1095,4476738641605140),(1097,14311924994601),(1098,18702447684104),(1099,50497644567),(1102,4277589541349825160),(1103,5232362016805),(1104,2021314011192117781),(1106,6676136598540),(1107,28641948325),(1108,17413998741644),(1109,3176386034940269064),(1110,50426515),(1112,21782402182),(1114,19254480744980),(1116,1948551218563944980),(1119,4258729890313968176),(1121,3948154345261605),(1123,610301676923512799805634624),(1124,14317315497096),(1127,8744182530645),(1129,9023998518163976),(1130,4619998959326501449),(1131,8606205913668),(1134,3419210451789832),(1136,4475093413555743),(1139,50426538),(1140,26893910025),(1142,32401103556),(1144,22280832846357),(1147,34013026488),(1158,8736112140319),(1159,12815647305127461),(1161,3840325012689924),(1164,22075208658457),(1167,4263987174453780),(1171,4476739050561561),(1176,8536936703509),(1178,19257708261908),(1179,7516972608991042122),(1180,13038268950),(1182,30918659735),(1190,4258729891382467084),(1191,4265433515728973),(1197,12116140038280),(1202,27413485633),(1207,9023445019990093),(1217,14872050244244),(1223,4042275356331774016),(1235,4477021459881549),(1246,8742560891447),(1247,33612737226),(1249,25855601734229),(1254,27430812748),(1257,65647306),(1259,25855332248661),(1260,15421267811913),(1265,15902035250318),(1275,16315023723145),(1295,47277458008),(1302,1587558320076762120),(1304,8458426753015823),(1305,4638336906081444556),(1317,9575655501214222),(1326,4265084138585113),(1331,7191377033072664),(1340,7928598233112596),(1344,4476745489333785),(1357,4619899874988593193),(1379,8606200408596),(1381,16039733435017),(1387,8882917590803148),(1395,7329355939484172),(1443,20217631886863),(1444,8175442373722153),(1453,4620280367874877960),(1457,65627279),(1481,4349860170336395425),(1492,55918732),(1493,8177296181584425),(1494,31864494740),(1496,4547523763749581408),(1498,28103217798),(1507,16040147130565),(1517,7471605118959135),(1518,4331669366778203272),(1519,7191381596742208),(1524,9058698645293204),(1525,3948154343934468),(1530,4548088991670446796),(1533,4473440515678233),(1535,31993716899),(1537,58828889),(1542,8744165195278),(1547,3908425483557385),(1551,39219120649),(1554,7330465533988944),(1564,3718156912039336000),(1567,9059732266516657),(1571,4476739048717849),(1576,66446049),(1581,4474469961973273),(1582,4620181838528613040),(1585,850138279326084241416),(1586,14818128023269896),(1590,2092913033848825864),(1600,4546040655423766047),(1612,4330646469557141568),(1640,8315627945385553),(1660,4406372990726664),(1674,4059443818062176298),(1675,30112808032),(1681,22076030501438),(1684,28507685469),(1689,8882984694415520),(1697,3397937010918832479753),(1702,9018490751308297),(1704,34558303977),(1728,12885122160547343),(1735,12814753958240844),(1740,3982506284293132),(1748,23376050819604),(1750,15420584688736),(1758,5984763572326273548),(1761,16039726617222),(1769,9019316205862953),(1782,9019867303841833),(1791,41101321749),(1792,66413738),(1798,16386434642598),(1802,6678143838216),(1804,2180469704387831571021),(1806,9022689779198093),(1813,3875789103709708),(1818,3320499291463895560),(1819,4417333398921843212),(1826,32935873173),(1833,31862131341),(1837,25547589262),(1840,4548088990059834060),(1842,14311934431769),(1843,8743777763895),(1847,12665894228505),(1850,8142461599575702),(1853,4186670233074835497),(1854,41756819),(1859,34401718809),(1860,5638856811778568),(1864,1777947371006223049878553),(1865,31327619725),(1872,9024615133846176),(1879,1967269368259430921),(1883,3734290867177994),(1885,12885191691901991),(1891,2292234983697563161),(1898,33067529),(1899,23381431069204),(1909,9057870241898508),(1911,9023445001366096),(1912,47276409424),(1946,2327971456855651418142),(1947,7190827277254680),(1949,7895342573972511),(1950,18706883432974),(1955,16455282543241),(1999,7330050801161225),(2004,8388193303976969),(2015,26876596233),(2021,7894517940256287),(2028,43327113),(2029,4331668885742373526),(2033,38867589),(2039,39478644775),(2040,32804997653),(2042,3523669570886154),(2051,4476743348141593),(2053,2430681990580751),(2062,43862665),(2064,7190819086041128),(2066,16039743163045),(2073,4295639189991004809),(2074,7895481351182912),(2082,18427031603725),(2096,4185192351448453670),(2118,31869743317),(2119,3910693763160586),(2123,104106533),(2131,3523665670982157),(2156,7895470747982888),(2162,39656073),(2175,5282131457565811240),(2180,16520780027977),(2183,2272956331818531495562),(2190,27432153765),(2194,17624188952269),(2214,42979328574),(2251,4124071639140885),(2261,32275026597),(2268,8390129546748476),(2270,4331669505022986902),(2273,31990040206),(2282,4511848054402947213),(2286,15490524221605),(2308,4512023976263391373),(2314,8707064716698830),(2317,8389370411040910),(2320,17349582639820),(2324,2292093695651249166),(2325,30917873295),(2326,4205497727431807620),(2328,8213862747280004),(2331,8460565936967821),(2333,31333140553),(2334,7191381602771520),(2337,9023586195264049),(2340,5911824375046506504),(2344,6483700904892936),(2350,30253596302),(2354,7190827285135424),(2355,28507699805),(2363,2291988142534982670),(2368,2995972831717384),(2372,9021511189172761),(2373,20218437193225),(2374,11546325554596889),(2379,4617535984146598408),(2380,4620003018083965448),(2385,6766484516291136),(2388,4477021053025305),(2391,11153934196356),(2393,27020186634756),(2400,22076029452862),(2406,6728959251491348),(2418,16524814699726),(2421,37600113174),(2423,6678145413640),(2426,8601226096736776),(2437,25543061007),(2440,34418827465),(2447,6678145413652),(2448,31333124745),(2455,61190793),(2467,19251257945108),(2473,16315023723140),(2490,33215563924),(2491,3838056739380740),(2494,64847545),(2497,12117482200615),(2503,16593392081606),(2505,4439755276799274151),(2513,40025478669),(2515,16040145816205),(2520,31998188233),(2531,64072388),(2550,8744182530622),(2552,16799417837709),(2560,10622352921),(2563,18423023689),(2564,34418831519),(2573,16385488820878),(2582,8744182524478),(2592,4477020377225776),(2597,8317831813843536),(2601,39132809),(2608,20145010643972),(2612,8882986311865036),(2613,21640813087),(2627,8742154559519),(2628,16313948932745),(2629,8600682262505613),(2632,39654020),(2633,37558921),(2654,16593392080073),(2660,19254487044633),(2661,2996171391300291593),(2669,3320853204712837640)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (q (packedGroup 6 0x1434a7b0c5a2c217ca02206c82f27e845f3042a38e10d810a8e384a2122a396325aaba0c582f20c944a340e848b042a38e0c5a2c28dd81c280881d27bb80ba17c831b10d82ad0c5c332042a38e0c683167e8810a8e381b606ba3767bb848a0ee9e8e89fa3828c68112138869e1bc8a7a8db80661288f66949aa1d122c10a386a38d0c6c41e80843170c59eee042a38e101a27e0c6a2460f4a1ea0d8841e3baa0210c5c10a8e383168e5831a89183d287a810a8e3840689f841e80881121228eea0d9a3822b88bee3848e0630ea472272c99e374448b042a38e6a8a3820d98ee90c6c10a104a38d0c5cc9a8e5410b0c5a376042831a7e8848a0729fb27bb448b0c69fa20c5a37606da0210c6c3168dd810a0f4a2c20c681c2808431b042808a0c6aca27bb431b04283d28b091fe0c5c3167bb831a8b081c67e8810a2ff848a27283c611349cb0c59eee0c6a2c206ea02210ba27e122a2469458ed225de56298345070cc9159122c3167bb831a8b081ba808a14204281c67e8808a15b83321fda31aadd90160ba4317141a2460c580ba0c6a2c2122a27e2d98326042807e2ffa86e6e1869e1bca38243aa36e29f85fd141e03a04243170c6848a89f810a01fa2c20c5a022049a7068918fde2e9869e1bca3828db8a7e6d59b3e40b448b0c6a2c204283c67e89fb206ca0210c6e1420cca39627f8cc638443170c5a0220c6810a0f49fa206da3760c6848a0c5a02204283ba89f90763bba50e0f49fa20448f7e1a786f28e0a36e8c6806629f84a34438645122c10a0c6831680883d27bb81ae7e8431b0c5a0228b091d2042831a0228bfe0f184890c6c316808a2c206c9fa10c5c10a0c59eee0c684a28b0917a0c944a304283167bb831a8c6810a7bb840e89180a64659fa2100841689fa3662d981220e68eee3b5834a14191890c6c31a0f4a2c10c6c08a0e0836a8e0a2460339b8a128856d0c5dfb2042e1ea272810a0c5831a7bb80ba25d8f2a0fd49777659d9a6e1a3820d991f50c6c3760d892090c5c9ca04283160c69eee02ea2c287a976a8db8a9a0bb8eca3fd89761a787066d5a3810c6d1c60c6a245471c9ca0c584260ab431b0c583f68b0810a87a831a94551972b6920540ec7f6add431787a83167bb810a272840e100a246036811a0c6d1c63b4431727280ba04283168e09b863ca431787a8a82272831a3ad840e100a246004a27d042c9ca87a8bfe8dd83167bb80ba40e91e2a29919681ba3828dc806a2a08aca96d8eca3fd8b321a786b204280828db51e327283167bba9260fd503b87a91e28b082ae0d79039478e1ea465a3820d99205465e1eaa29a06e01a9d9676691968db8a9a10080da01d9b2a918869e8e58cbe0e2a392a5191e1482e2c2481c40e891431747fa2c2272a1ea103a2460c5840289f43170d8805a0048eb60c551ff074a375474c1ba7bb51c73ae91d1272e02227291c67bb81ba8b051d360f82ee8e09d268db51c7272a2c280891c6070a375471c9ca8b0a02287a91c689180ae0d79c723b48eba0bba36e1bc8111471d1c201d89ca8b0a1ea5658fde8e0869e1bc8a820de9b568db903201ca565272d1c2808a1ea7659d9a4749eee0efa27e41d8eee3b589ca8dd91c647de2461b8a319471dc060d98f7e8e049cb4749eee47083be89fa02241d8efa4069b028e08eee93c807687aa3962728fde1bf91c5272cbfe7659d9a117a31a872a65e272a6fa9de51d3038a022470a1ea7bb81be8dd83be89f90763bba4f260fa38274991c71b1a36d470c39e03651a31a79c89465c6fe272a395462c4c68c251832a8861d23ee53653788fa758510f13884de443a39145ec36a40ec426891490724190390c3c28a0c350ff1c08dd13b6c3763b6a1a525ad0fe25a4f13ae38f1271a9e713c4c37e3c451777b69ece1d99e05459c69e5f35147451a3fe8fe8c4a8bd47831e0874d451e4868bf8c42317a30144ddd820f0906523ec8faa40513308382360a451236409689446c4360f747232a88721440d4c657e987a65d833666450f750b95625c096f20cd96b943cc13288750eb8b0a382314a38d434d4de3e38e81432d29a1d79c328ca503b240889640e50c381a992d0a3c166025828d25aded6aef9e71093c94209385964238dcd180d1c225a860142dcb3a29b50530198a8a1d9a529272ccbe2d3486721989c93f5c9ce7164fcf13a80d93efdd8237783da13682993e9c2fe0c182ad3e8c6aeb06804d0cec47e0ce4dd737c8dd53e1d1d20778f837df9daa03c94e9278c4a22784f7b1ab89dd1e3e57a1e3a3a93dbdfee06d9f6d3cdc3026e887bd299c30a2994f2b10080d93b9c59a16595853abc82e07a8e6a40190b10dce21686d83727a04e8b81096f1389e54665e4a7b29f8a7a29da3c9386c4060364e17870969a889458301685812e0cb822da82ad10cc4320ab45df04985dd37dca3e1534d6b08c8d452e2c2961e2829123bc40229347ab10087a710585711b0e54a162463f0f4abe9182c63e182888e13a86c1) (packedGroup 6 0x6244873039988e49395b9219c3320ba43e7039a72e37795ba12388c1058c2960f6a111039c2520cc83e664795de64881620e880e62c6860240743e70cc95de05883a20398b1a3678e0e0f988820baa179039c33257781620e8886621c80e60a482060cc991e05883a2646958e740990d21cc332648816257783a25ef8602b4448670cc95de05883a24c78db1058c332219990605895de52a851e64648670cc887239088662508e0689249430cc8e4221c8866212894292d88f63a649430cc992221c991e35e8162577817677c985e10d8c0521cce9e219c332648833205895de0cd8e4264582b6168ad11058c33200999164ac854e28f859203b80860b7991a08899220589906219820e29b486705d8b3a9148335058c3324ac8161124c5c628f44870cc83a209482ea0638e123f584863aca00e5398e367608296210a46e85e44870cc818e3849c360e890c6121a17a5859d422204253171a1a21718ea237f899e12a8e8e2e98865063c18e066cbf60aa418f2fa818e09482aa171847e0e78491063c33238282aa6808db6625a7a2aeb94e605d8d420e8933a4cf93362508c3e0cd90ce2058bfe3038c12778847e066818e40090123f88e72aa8a99a5258b063f98cd633299d621c82365d64db70e89a02166a58237397192fac2a20aac3320aa879a0e88db60ba848658582960bc8be936dc3320aa879a0e881723aca9ae1678db6382a69a6254db705c8db30f98beb0a58292021a67e70084da3c942ab1e683a258681720a482060aa83e64b242ab42c900299a82aa53a479b0e899fe2fa961234b83361e68ffa2368de6a0a81762ff8f0e624479b4caa43a42c99d21e699a52fad9fe0e88bea1669892538a7a2aeb81760cd88169e5901239c94965c54beb67f83a22fd99fa69185da11997150e8c3320e8960a678800a66782ea39443a30cc82a267899120e8988a2fa99e6aeb82512fac3a20c798890e8c33267a99121668bea0cc99ea67899123678e0a0e84beb2fd99e5230c59a0908be91f4c16636c43b30ec91610b2c59e447425309482ca582848658645d70cca98d121e7da166850a56e42cb0cc82523678e0a0b299ea0e8859a14298890e8d4da254a7a6a1690ee43e99ca08c8fe23d7829aa6685d633f8da69f885c68ec42cb0b2a7da53a8f464048f5e373971d0b2c3320cd825212182ca3678e0a0e8934653a8f46404881639c859208c8d6a3a3829a21c814e057a37e29a85d29e243a316483a233f82328a9a78e0a688fe023a1a273e8965121cd120e88d1253a8f464008fe299a912e38b43a325089ae3b342cb67694d63508f4695487d216498860e7a5d9094c2ca0948336581961a0778db6302960d094c33603b8206094aa8e67681de4de99cd094c2529b09885094c0ee08182510b2c3a20b294010c8c32238143a30cc89522558d9e0cd83a2381a812586960e30288c284843a30b281de586433766f83320cd94d20e8960208f990a002999639099ba11c90a667143a30cc833666d94d26429312009854e03b8a3e66e8206164a29a3d4a66a49aa6c262043370cd99b223c84850cdc33264294d266f833662083a2671433712183360c79601278ce8e278448766f8942670943e4008fe299a8f2a66c8d1253484865c24f2b0cc99be67089da3ca8cfea1f823235aa7e266588726cb8e0a7774f2b250943e4008fe2a6699c50cdd9c6534833614298813b7c1821464ebf090a5d5396c07601f83f513eccf633a84f9307c15e3074e1b2f582f20fd4d372a0a5ba40b90329498eba6b7800696d4c4f0cc96ea558898e50b4c1f0ea83e12e9c15e0638fe928ac332430882e61c451b2e996da28a826e1568c4e0cc96de5b58c1e5b38ba65b696baa38851928ac332157833230796ce5b596ba0b88ba65b68a2a34d955d28ac59205c8f5a28a4d372e98bf65b64c1f2e996da3078c4f2fd955d307cc1e5b089da00296d5307d6d60cc8c1e55796ba390826e11c942a62396dd307c332390826e50a96ba46f82de1538a3e3e385925b594ba5af4adf1a58add2fbc0b20b7854e069816629b4ba70cc8ba65b3942a5ae8bee09b847215796d636796de381988e84d82de5574bef0cc8ba65b396ba07796dd2e9c3325b589425b7942a1578f463af9386a6696ca33f823235aac392e5c2f2a454a7b0cc859e29e9a2e7e54a7b16785920a88a7a3ac850a34e912129ec59e165850a63f45f38c9a33a1d99299143c10a8e28c428e644a3ad7884a1ce8956416416b56080f25074163058816a30744977388c4e73d448b442921d0dec49615f43171c08e09084cd369ec88bd062c332381410b0c5a2c217ca02206c9fa20bc85f280883168b081b27e8837a0f1a27e049848a06e9eee042a38e7a3a38285084a28e58c960cc887a1eda03a89180ae5a38ede3968212062437b042a38e0c5a2c217ca02206c9fa212282ae04d878287aa14206e9eee128a39632583327659d9a29e88821a787061bc828a268a3828dba06e0de8e0e2e58dba)) (q (packedGroup 6 0x98186c50c3c2ae2618dbe26842eb27382ea9798dde0a4829613684ca91a42eb08382920a582ea0c38dde136a46aac4874e90d8d92085839e05b8dde30d841a1d584ae18b474f08382920a580861d38f6291a83ce0f69c0207e845212b9ba2362430f0a582920ba98a2364821627389a20c3890222588763d887f291a8c3618b42eb628808636482165b181fa136a46a0f68b861ab88760ba830d3d8cf620a444cb3648bba0f3a3aa70084ca70951b31ae80493f3c39e3f34e8f996a46a1568a3d285ce8e0838a15465c2f22f883f512fc4be1a5816e26793c525cc3f625c83e135fc3d61ec420b35f8d0a082518f9c2a7951a2c68a012504f2578049238e622012481320488e23fea7952e7ca86369904e2e750cb10d841e0f84b2b2caa33517ccbd62f881890ccd0ca17c401f0e7801d010c08e0fd401f010801e11f82ad0c5c3320c551030cc9101462c3326fd50f70cc90f535dc33235d4e8b0cc8e89389c332389517b0cc9931456c33247347c70cc87c5447c332654510f0cca4c9442c33279b50eb0cc9e690b0c3320b045b70cc85b5433c33269950c70cc9399430c33261f50a70cc9bdd147c332147505b0cc92c540ec3325bc501f0cc92ed405c3324b54ff70cc993d3fac3325b94fe70cc99253f7c3325784fd70cc99353f2c3326184f8f0cc992d3e1c3324af4f830cc994d3dec3326504f670cc99553d6c33252c4f2b0cc96e93c3c3325794ecf0cc98653a7c3326514e9b0cc99693a0c33261a4e470cc995938bc3326584e130cc92cd383c3326604e0b0cc9975381c3326594dcf0cc998936dc33264e4db30cc96f5335c3325584cb30cc96ed304c3325be4c0f0cc96fd2fac3325c04bcf0cc94ad2cec3325314b1b0cc94c9299c3323824a5b0cc8e0d28fc3323844a3b0cc9301269c332664485b0cc95f520dc33257b47fb0cc95b51f7c33257a47cb0cc95f91e6c33257f47470cc93fd182c332663455f0cc9875152c33265f44f70cc997112cc33265744a30cc99850c8c33265e42030cc986d010c47e010885a007abfd065cd2618a40430bf8c2e0e780421d187caa5e899e0804043007847e0e7832630b885a0bf808a3de8cd237c87fa0cc804200d82fe28e915a45884aa13d401f065885a0078ca231ea9e6283839e32a83e20a2855a068a82228088fe0c887d212a8551065c85a0078ca231ea9e606581a20bf8b86041d1620a6401f007847e60d401f32c801e1b48e420419f0e94d8df22e3a3ba0cc804a2168e42128800e209939a0b481de463876e91e420312b8575007c10637c8cb22e1820204c801e12c89fa0a481a245844b321681067c3802631f84b21f8899632c8df22e1801e0808bca72989ce281828a152855e9ba8926032826607f84e613b455f00b8a5a249454b0cc8b862f288ae08484fe157802e73a44e70cc855d12cc10632c8df22e1801e080869622b87de24088f621689ce2688a060a284f9007c3320c0906247e91ca0079201080c85a0419f0e31f87ee1faa4361a686962679b4a246891e23d8b862f28bb622b854a0a287d25f484b2139861e0804107216879a01d860a31f81061e6860a31fa92646c460b182879b2168e422f2879aa0891b6044479b2f2885a3908cb231f82ba1e6807e04191b246da97a02e874a08d8299041c106a1b869a1fb479b32c86d30e783e1182c3da60d45b3223860a3a045230cc9bc9128c3323e1449397a8cae79443e71c580490c8ca420bf8a650b2cf8e01242ab0cc8321076c73aa3f8049063cb7a13581d905fc83e05f40e70c983e22ad8be5012c0e60b2804a67d82aa0638e42276804a586800a66b42ab01299fd039c0e606382ca01282aa67d418f0b2804a03999f6009818e67f43a316c81660a743370a6814e05781666cc817629a42eb30789850b2c04a0b282ea0cd820635199ae00299fd0cdc0e601294ea0ba850a626859611c8f8223a42eb01280e60b283a24d1961a15382de394814e28f815e05999ae1648a6e20c847205d8e4607842cb01294ea012850a6268242148971d066c3320ba829503fcb8e036404b03f84a2740804a5358492500819a0e8aa5e269a6a21b4419b50080e61e68e3603f8d9212889da5338fca19f8335012c25203f819a128829208180e60f982ca67b804a0f9c0fe06680e658384720f9419b03998a2066404b03984721288292081988e012449312884870a485c620d40ff121833212880fe1e68e06ad68292081849267baa4667344870cc80fe12480e6128879a381ab5a35e850a09484867339891121c4a20a4820612480e6015aa4658140ff12880e60e884865389d02674823a03f479b1e680e5124c0e6124879b07784861e6449312480e612199f9124c0e653999fab39988e58584a20a5933a12449430948865230c0f223348830778e35128c252039886612881de67b8e365838bce21cc50a09b44a30cc82522198e8e27680e630f887250094ce19f82f20cd84a23a78e0521cc0e609484721428872584921a) (packedGroup 6 0x26f888690e900a08b8ffa40080f29b58fda3f8a77e9d68d162b38b3240ba59296a9fde6ff851508bc92e08b49e70bc8669269c47e00f49873d48f5699a8e6a257d12a09a48c311988c1256c68a1fb403f094803d23ac24203c846651648cf012a79a1bc487f34785c686847431d08ba521cc68a1f9485726e8c011ffcb2a0f942b324c82b117fcc5e17f47c70df9d5d1c8d122269471f0fe89850aac2aa299471326a87fd1c3c08e3e8470b33a87211c1cd6e3fd46ff1568dd51a7c69e21f46631a7866119bc69e19b46671a786651bec69e2d3404b1c780491bdc70e01246f31c48049195c65601246ef21580491bac6ee01246e71bc8049193c64e01246df1bd80491b6c6de01246d71b680491a5c6d601246932cd8049194c652012465b19680491a3c6e601245cf1c28049152c6fe01244b31c1804912ac6ea01244a31be804911ec95a01243a71a4804909bc68e0124047354804508ecfa60e9418f3d18946acc403f00f8e3611e893a128826e08e967a063804a03d854a21c418f00f818e12a84b108ec4b2063803e12a823914ec4da3d0427b27f829508ec04a12c847a227818e08e884a1ce82f214e423b38d847a128826e09e9d8e24e823e9369a7a203823909ec03e38d827a03c977109ec03e38d847a24e84a209b859e08f827a69f81861f1427b12c818e00f847a128826e38d893a173823e9d88bfe3798e8609e45cf1678e3608f893a01285ce69f88ce05da8362ff8de63a18695233ce3608f893a1f1cc263a9a66a1a5e7325dc45cf1678186203903616e426f12c84a238d967e351850a081826e5dd859603c846623a44b338d84b2128847a00f957a5dd9772763976d152ddba090a80512cc4a238d80f211984b258a88ce69244b3128846600f84b259e967e35e8e1e21c44b3128818e38d847a24e823e9cc8e9239a846603c803e06284b2012895e3638a021fd88ce518949512ce50228b9055128c4a206389da45e44a336c8e362d2823e12884b2012a69e15244b300f818e12ac18a279447b11e84b206389da00f85ce45e447b38d847a12a9aa65d38d7623044ab063803e12a85cf08ca87e0629c3912ac5ce00f818e12a8e36abca3d6a1fab06062863233f814ea088d8e8d487f669ea4da6909ace39e872a26ea509173c03e0638956276818a6b4a8220028d6e08c930512ac95638d89da167818a6b4800a35b89e6ad7804aa009a8111ed65600f967a063967e59d8e36350818aa08895608caaf28f5aa96a1f930618ca8a233f814e58a8d8e91189ba59085ce42b418f32d818e38d894650f8ffa968869611e967e76e887111ec69611e818e32d8eb21759a9d11ec18e32d8e36251943e3ffa49612a818e32d8e36251847a3ac8a7a6b4aad621c447b063847a32d469732d8b4a128854a1428c2912acb4a152911676b447b59f919e59d418f00f8a5a32d8e0e6b3967a6b5a9ae05c8a7a9a6826d00fc03e11e818e38d823e1529f2236c447b00f818e3a1a6d615284a23508e3608f8d929cb8dde05b826e123859214442eb1a593c500fc18e38d82ea142826e165839e00f9ad2002923235b85da0bc8be2118832500fc59608f89462f0828600f42eb063850a3eb826d08eca365db418f341818e2ff967e59d8d422d28e36090859a37a90ee9b38ddd063c50a59f8b4a38d87c6595826e08e8cb6166824259d8d424669232377839e176848e06384aa1188bda0ba847a3cba6d60a287d219c90aa6df8ebe748804946fe12e3bb4f430e785750dcc3723d0837e94b51b7267814615c486b21a8049217c85e01251b346c9e0a06d9e2146cc1be0729f4934ae0267ea81ae7bd471700b82991afcc62311a2b5044c11202086be9f9909a34aa4691afd3ee9f9a9111aede4261281ca7d746b71c5804a1ad86be1ae9eb11afc6b21af9ead1adc716012a2da7ad86b68b4503f537a23a47b4fa31e590993dcc8322069a1253b90c6587988e3f94d371c591b1214c8520124bbb0eb828122ac94e3dc88a92e0de2a27f9e25297c01e6a24a5728f8e21291cf1e55a81725cb4a379cc9e9652544c386884c116be0fe85ca16a8368d3682443777178eb50a0c3e22918a5e0ab837628d86a22db8b722e08b560a493a613681fa1f485228a99b7e2689bee00aa4163bba4f26bb8282702437746d82ae0f88bba2958a5e291814e2e388ae0dd89ce2748a5a1619b910ddc3e20598c1e2918a5e29582ae22b8b722db93a646d8bba2e08b562689cc2240889a00a9bee1f48fa29059b7e3bba4f216b887a27f9c7a1b19b260a0d03e1b183760a045af4e9a7c6012a4d600385ae03e903d46dc2f20f850d32ba8ae21fb4edb85ba172312a0fd385ceda3854e2b38a9ee51aee2ce1aea2d91e0e0f2792838284f413b04e87811c6c71a0124f63363804917fca7617f4d8b7929e3e7959e627968b5e3178b9d177c0721774ad3299a135261c4264ad48ff257811121dcad20d9aae51d5cad6219474f23f82629c9462f322a355132c38e43444af))) (q (q (packedGroup 6 0x1998aba227a1763698d22980421f0e783b6824a0da0369f662acabb63b08e7e0878752853421f0eda092018866a1988096020889e8159e5203d821d0edc35e0f482950dae16a7948d36855435f04da0fd0caca8e3699b423c541c33648a6504dc02a0a582f2070814e0ca835e11c803e04d972a077973504dc02a0a5814e07082f20ca835e11c803e04d882684e85d20e7855685ea14a0ab85c63288c7e16b800a0aa95850d7d03a3fa838e5738cb10cac02a070832a2d1a6ae218432b27681c220ea17a04d847200f855629941c304d836e00a82960bc813601f814e2e383ce070803e11c903a3fa8e8a24389aa824a0da3ff8f9e39d85ea1cb873275b41c300a82960f382f204d84820709d026fb41c3070a09285ea1563288c7e0bb8a9a85aa1fe85c41c301f81c23a2832a5ca88065ce81f63c7432b205882e5cc972207d956a5cd859e23688d107ccc62209883a203803e0bc972a0079721074ce423fa41370a59bae84981d20709e46a499fd901fd04e28140772d785fd00ac02a0d79bae00a81f283b836a82c402b04d80760ab832a071803e00a807e18ba33e3b699a28428c62863407f04d80760ab832a071803e00aa3568cf85ed01dc1c600f846e01f832a01d802a2a781c67089c1e3dfa0fe0ed85ce9168b410edc1c620f803d01fc32a2d1813600a83e201f84b2b2890e50cac1c600f846e79041c704d81f230f81c60ca9e3e0ed9e4a10f8b867919e5a138857e798432b04d81f200a832a3288c8a0c9a926114432b07181f26e9802a1268b8631e8bd6ae581368399f6e85ea19a859875e0ca449b30f8136851a0e6865a136138857e86741c704d802a3238ca632e83268199e6504dc1f200a81360ed83c64ad81c679083ca796843e10d9e5e312803e32e9e6510fddfe79081ce79441c704d81f20ed83c610fa0aa0719f5910fc36a83b813600a81f20ed83c64ad86ba10da10a1fd9f5e83c83ca8418b5a8448cba1be86ea83e8f6a3678da629684e2af543b7455835f0d783620daa0850d7c1f2a65a0a904dc02a9978c2e00a843e2d48136821a0fe0d786fa152a0fa01c8a9a1b18ec6950864245f875e0f39f5d0d7c02a8218b5230f8ca2322a1068428b5a0d78752ae5917d0d7c02a5f580726e0a0f904dc02a10f8c2e0ed8b520d7a092126803e3288c8a0fd8e5a826a09e2d68a0604dab968238a8a1d69b1e4108ff275d87b61198a2904dc1360709fd202ea80e1a3a71e21381a9126cc56318a09e76da09910fcc2e07c9ba50edcc2e07c9ba607c802a0ed8b5282f43b700a81f282a83b63289db600f8c5683243b700a8c2e07ca0b28209c16704a0aa0c183f6396a0c604d8c6200f8c8a8328b5a1398262a99a642461a0b90e0c0bea0341f300a838200a81f210f92b60f183b630081f213482910edc02a07c8aee83c83b610f9fd64ad91922e183c6841a0d60499b5e3bc8c86162a0f200a8da6844a10e32e838910fc02a2bb842610ea5da91543b700a83831429b7107cc1f283b839e00a8aee0ab8a9e0ed8bfa149a4560e043b700a82ae2a78aee15a852a10e9b660e0d1923298b4107cc02a2bb839e0ab8a9e0c081f20e091920a0862a6dc84a6300438300a839e0ab8a9e2bb830210ea45615a828214985420ed862907cc02a0e782ae329846e00f402b00a81f20dbc39e0ab41f332d802a0dba0c243681f22f6436f0db835e82541f30f3829500ac4c607c802a0f28c2a15a402b07c84c600a880a10fa5f500ac1f21318cb618483820a583c615a843e1118c2600a86e10e0c1f232d86121e083821c783250e0c3c61388d8a0e0a17e861857e83741f31848cb613181f21388d0e33a84de292849a0dba0c6317857e30ba0a515fcb5e2e7449b85fa1160a583c68378a1e40841f31388d0e33a8b861378a4a0f281f20db9f6a837a1160488cc107ce0ae33781f2126a5aa3cc846615f44c71318611343e0ce0dba18533ae0b60dba13d32dc6128408cea82a836682184c61848cea840a0aa0d9a086138a10e30ba0ea83ca0d632d8b867d784de0488cc28144ceb1848cea1394d07957a60933ac612149852a37f4613184a0ed30ac43a30a4cb7841902236986c130bc3c60a546135a4a12a184807e0db9b9a82c4c2b2e1a03a4ad4c27300856a10f843a309a03a2f6e94a0f846e31b88b861f3c7ce2f64c274ad878243684e22e1880a3628382860a18685f8b662e74c0315a85be10e9b724569e4606e9fd92f6ccce00f4bd343e8f5e9ce4bc725184669e5918e4009012164a66a39ca73298594952f0c07a7f149972d1868ab2881021f9899602f4ba77759f992d3cbd642748e321a88e12d2c6f604480490a1c946276823e29e908e2f185da0a183112cdc85e2384b3311ea2a52cac73a21c49b726da89d2c8c08219946a7344888635297ae7a491ae42a80e21a986323c086761bc4acf3f8a66a2c84a3730b803d24bc68a3ec45172f5803d060c50235281829d68cfe343911e1238bd2145422f352824249c8946) (packedGroup 6 0x2ed8bca059828a78b84fe13b861e2b191421ac866a7b341b37aa814a7b481ce2e19e05052ded67aa832a052871e00f83ca3149e9e2e19ede7b99e0635c836a06c812227f9ece7878a7e1f685fe21e87527fa414b7b5814a1a79eaa1199eda317803e7b19ee63259ede1cc8e3241a473336787311d0c4d67af47332999ee51c2ce4200f469f1b89ee5052deaa7b59eda317803e0ca814a1c28c967b9414b7aa9eda317803e29d9ec60bf9ee63259ede2d6869e0e78326059873241184763698efe7b8a52613a84d615e81491a7deda7aa9ec61749eca1a79e060c981b210b9e1d1a7cc5e00f9ee63259ede29d83c60bc9e9e25d90324179b564eca4490caded67aa9ec679c896a1a79eda0ab83f631782f200f9ee63259ede2d6870a0ca85d27919eca0a29e2e40384226da8eb67a2abf63fc87b675d432b00f9ee63259ede2d68aca0bc87f67b18fea40e89aa2189c2a483806a239832a4a78b2d1ccc866791470b7aa9ed67b68c5e00f9726791469f7aa9b1a6c4870a1c7803e3149ede7b9813a79189a227f869d1c2deaa1c2803e1c7ccae7b9470b78181b27878c524329edd163c6c67b3448b3289ee50ecde727a78ae216391827b8848a0ec9e1ea878eee93c86c63c59ece0189d26781458f09f841a15a43b3107827f791827e0ec858e04e9b1a6c489a20a288d61c284fd163deaa0ec8c8e00f827e2e19eda7b98aaa0bf858e2b8846e11c9aa23fa8b9a43f8c0d1b8c9fe791458f0bc827d0ecc27e7aa9ed20ec803e3189eda2e19e7216387521e7846e20f913e7b3458f7aa9ed20ec803e3189eda2a7858e7b9427f7aa9e0609f832610d86e109fdeaa781827e1b8c1b278746bf3719ee509fcc7a1af8b6a1f6827d163ebaa371858d1afdeaa78181ce7b4448b7b4848a163deaa0739e061638b861af458f7aa81ce7819ee27b19e722a586e22a78c7a0f3803e11b847220f883244f858e7b38d9e087aba91b8deaa1afdeda31883b200f448b7b4848a159d522781841e928448b324803e20c9ee21599eda7b18da679c84061229e9d159cc9200f84067a783da0f59e0679c80623c58ec620c8e5682243b33229ee508accba7b941bb21a803d064e01a06e9ee5052de1e7a790767b7410708a81060c1825a0ec41470bc8be5041c10608a825a868878a0649161041c6be159814608a825a1b8a1a246d814a04146e30af8295159c1467a18789051c22a24286be05189d6268856614a46bf08a825a868874245846bb2068842542469f36f8a5908ac22a0b5a1a23ea468f00f90e22109355198e35a8d38c428d74643413895619b46138ac86be70ba2a917fcc961f6869d17bdd3274f8c4675145cf37c88e116bc3be0f48b79158d04e1a288cd150c01e00f452b1718dfd138ca02944904d131ca06001883e41344a700981de593800a297449b46c8d2910fc26e01243b72b5a21d0dacc822ad879240faba9067d146332803d04dc43e01f81660bc802a00183b604d972a205972206780360da86ae464436b01f972a2059722210849a00f4137001802a0bc807e0ed843e04d819f14187d104dc07e00a800620b88065ce90e20bc83b604d81660b2819e0da849b02e892d067c0363228f1e06789dd10fc13683b43b747a882e475436b0e980368409c2200191920f99e4215b80ca44ea0aa23ea1061f1a0850b2c2ca04da1110d7c82620e8f8d0b2c9a61188a0e001884220c8e524d58f8e10f85ee2ff82ca05781661078a6e589a90e68f42cb1078f6d001e17a0e783b6836835e00a836a0018eb694982caa338412a52a1720a79076a299fe50b2c2ca1be807e28f443f0f68295001c3b682480061b1a1550dac35e00a82ca0eda092001a15601c9e520da836282f8aee158838a85ba17610f8f15120ce6e078435f0b2839e0d7859241990ce296435f0d7a0fe8528482106a171120c3b68248006855839e0bb8eb68368012102a0bd0d7c35e0b2818a0eda092001a1562a6807284e8d9eadb435f0b2847200f42cb0eda092001a1562a6839e8368c3e11f802a83f82ae12082ee3ad8ff20b2a16a85e8c7e85c8b662b28bae0aa8c150b2c3b60e7847e0b282ad087c2ae1e783e1001c0060bc821e3bd8e5600187520eda0920e7a0da8229f65087c0060e7a0da087879e4099f65087c35e85b400700183b6824ab96794805a087a16e2a38bb210fceb6949835f0e7902283642cb32a835d087c006ae59e520e783b6824a0da0d783da7d981ae7f9840e82f982e107a171001c35e0eda09285a8a820e7a0da84e847e00180da7d98ab204880620878bb23ad8ec29498c860e6858a2d58d9e2f9421f0ed839e85a847e00f821e2de82ca296a179001e16a11f803e087839e0eda17a0018b7a0b28a59001c47e0f6a16e85a843e023909a0e3a17a0e783b6824a0da84eacc21628f3a3cca4f29498006978443f0e783b6824a0da84e8aba85d8da61628f3a3cca4f29498f16001c0066d7421f0eda0922a0a13a2c98b1e087808e0f6a16e0bc866a)) (q (packedGroup 6 0x34c43e187409b62e8e2200f408b1bb803d004c0125378ac2026866a11e85b208c808a04aa04aaec88520a487f608ca2a6349914e14889fea1f81920bf8b860f4819e05680d204b419303b829a0f4815e06a812f064ab7104ac08a00494de2b0809a19a847a8a984d6453823240f82fe132812a04b804a24783a6154829904bca028a98d260bfaca20628c2211f8cce2e1877d04ac08a2b0809a00494de19a847a280a2a6349914e08c903e16c86d604b812a0f4a87d04bcca2910412b280862e03b85220bf812a24987169c9861200f801e1a4862a08e83ae43c845104ac4d614882fe2488ae67ed8e4a0bf83c61a8408b00494de2b0809a19a847a8a98d2640f852216c82fe04a808aa1f8b860f487d2057825a0e98ad604b815a299819e3349fb5056e49e2bc862904bc0125378ac2026866a11e812a16c82fe8a9808aa1f87d20e9815e2b5825a0f48b8608c8d26135903e749abb204b82d60378a661518dca067412f0bf857904ac01217594dd022c4ea135a55901debe635140130048d461348f41004c08a00482f22d340130048d9201d818a2cd40770bc8075022c0121e5885e01dcd460a584d214a8865004c09a2b08d6a19b40037b180020049ee200683d60ee83d27b69e9e7818da6162a54a9d14067000801a0f49e060f59eda0ee9e9e2d780127b89ec636981224149ece2a180662ea875253784d2b0b4067000801a0f59eda0ee9e9e0f49e060488891014c00200683d67b683ba7a780127b89ec630f857d006c00211f9ec60049ee279c8a96000803e0069eda36980527b78b5a3108c467b59ed20199e9e0ef9e060188bb23b2a5962ea875245d978e71486ea02585e60e4406700f801a7b680527b78c467b48c427b580127b89ec63699e720e180da74984ae7b340530069eda0049ee27b18da600084061079e9e78786c2014401b0049ee279c8a9600083c20f69e9e78180622ec8eb6949801aa879e1d006c0020f09e9e79c80127b88a960f69e060188bb23ada5260488002107839a2d99edd004c01a0049e9e00083be0a6401b0049e9e00083be78183ba79c80620068ec63958076428875201940770068ec639580127a780020ee9e720ef9e06018808a45d8067056811e1009e1d006c0127a780020ee9e720ef9e06018808a7b68a8e2ec40130229eda00483862d7806679c80da2a380762ae801a3bb8efa93ca5964039e2e22d90a21c387527b48ba26c78c5a7b79ed681f83b1006c01a0229eda04b8ec2014812904bc08a7b6806679c900e1369e2d04acc860e1808a01980da0539eda7b180021189b0e6c59b5e04a812e1628da236a963a262401b0199e720069ebd01dc06679c9ece073808a7b69ece01d875a7b4806600081b200480027b98aa233ba4c6430895608440770199ece01d9e72073debe1b18eb6949801901dc06679c9ece01c808a7b68a8e2d780125f586c630f8ec6950864a227a4c601d41b301d8cc67b940777b59e72000803e3109ede104841e7a28f128059e1d019c08a00083d201d9ece45d806501dc0760229eda00083d27818abe2d7809a4289e2e947874101dc4d61d480667b3809a0229eda00083d27818abe2d78075019c08a7b680020f49e060488066489408b00083d6000808a0f09e9d052d1be0e6408b0009e720f69e06048808a7b58caa0528bbe2da8b6e2dc9ede6b7839600f81226c69ade3bd8e5682288327b4937e5e3858d052c00232a9e720f69e0604883862ab80120ec8be67b78752847408b79c80020f69e060188aae0048a822ec800279c83da78181220e18eb63b1a526395a08a1d49ee637b8be62d58399004c6be36780027b680120f483ba2af9e067a781222d790527b3809a135807713a9ebe9479e2d004deda0049ed679c80767a780da2de9ee60228c423169ede7b4813a6c69b1272f408b0049ed629d8d9e000803e9138cc6412832a93c90a24039e2d01ddeda7b99e7200083be781806201d8c3e3318c9a7b49ede1d88b5a5f540770049ed6000803e31084067b7401300480027b98cbe28f40137b986e2628803e0009b1a6c49ed220f904e2808dc636e9eda3119ede15984060ec8b7e26840037aa807609f9ede0009ed20049eda312822a00f40130009ed27b986e201d80027b48ca628f9ee5000c07609f9ede7aa8c5600f848a44180120ab8002109a9b5000c0120ab9106109808a0049e727aa9eda01d827e7b78c5600f81ce7819e8a00082f22018e8a0078f29022c0120ab9eaa7b19106174842e7b2401301d827e7b79eda2d69eaa315803e1fd8cd20739e0644183c67a7808a7a28ada05280123b890423bf901a11d8c1630688062868d9e0aa414b01d9eaa7b1827e7b78466244a60d022caaa02281322bb80ce10e84c101ddeaa0529ed20739106781807625a8af62e184421f340770529eaa7b481ce78191067b581b27b687ce07c831a0f19e9e01d84427a2432b7b49ed67b386b20f941b37aa9ed60529ed2319803e79181ce78181b279c8bd6) (packedGroup 6 0x10b9111017c02e004819601781f200484222f641f3004802e065805e1088146016821e19a847a0f88bba30781d6a4581f208acaee10f41f3223830218a81f21878ce60d3844603541f30c082361f4835a095853e425419702380820f88426444405f017819600483e2109802e6e68499065c02e016819e06581d70a28135065c2f200b805aa45909a067847a0c080122ee81962bb9b9a10f413b17c8099017c13a16483020048c1e04183a235189d600b805a2ee839e419816e0ab814611581fe2f9899a36582be22c805d04ec13a0d4837d04ec30200b805a164812b1aa816d016cab22a987cd00bc05a00b89fe04e812a21a885e0a490a291a8189037c41a10c402f04a805a1ba86961b984aa00480de00b8372273832a189402f04e80120db813a00491c204e812a016886a1ba802e0ef81b300f915a198402f118812a12a805aa04813a21487f60048bfe1068406036814e00b916e71591dd00bc12a1a584aa01689ce7c4885e21480de004813a036a41221aa42a264828aa04802e146a4aa28ca91615a84ce0a3a321037c12a016889a242813a21a803e1ba86961b9801206c83f63e991460ab87d210d842a03741b3266888e04a86e607581b2023815e1c383be29087a629341d72669af906cc13a04a86e6004829a03680960c183aa23b413b075805a04e812a21781b1075c05a04e81d604e812a016885e08a886a27381f284c41d727f975104ec12a016885e08a885221a89ce12a80126fb83ce0f6815e075813aad6422b2ac888e6fb822907fe9160a641d76fb828a1e3a63a3709cc104ec88e0c39cc1033dff67a081ae7dd40b33a59e6606b9fed016c39e01640a3349a2a5016c0b2004827e033812a12a805a19480a210682ae7c58385033c47e03340a3223887a86889d21f58c3230d862a15a8cf6268405b004827e02c813a028812a1ba86e6051847e104841a075836a893805a8eca02a7be80c687c41d7004827e05183da06ce49a0a641470ab9bee0f8413baae8c9e033cc820ab40b3028801209f825a1fd863202c846211f813a05d82aa05180ce2ac80da05381e23988e6a3e790060b9972a55d974a09c89b2a1040cf051801209f80cd051c01209f80b211f887a04e81a20aa8416868886644c413b004827e02c847e21e812a1a587f22679b4a04a801209f80b211f86ea12a813a033a2a6428829a0a483da00f88669e88a3e139866104ec13a04a8696004827e02c847e21e87f21c9803e09686ea1b987f618c8a722ac8aba19480da272814e0518a5a143a40e36991a6886a04689a858290141475d9973207582e504ec12a1a5801209f80b211f887a1fc803e02886ea102813a2ac8aba2728a5a8eba3b6310a3b104ec12a004827e02c847e21e840a03386560eb85d5033ea7a1c3829902cc0b28e1845200483e20ab9bee04a84aa8a9801230782ae2ac8b8e0f88bba028827e096812a1b987f618c9466acf80ce27589d206c40cf6fb812a12a9f164289bee223808e2ac812a1a584aa00481461bba3aa13e88ae2be875502cc0120f882ae6fb888e2ac80a209f825a04a86ea1a584aa02c80ce0c291ea148abba7c5a2a614b91fa33f8ede47c40cf04a86ea00484aa09f80a20ab8ab20f89bee02c80ce068887a32b801209f812a12a82ae0f88ab26fb86ea02880b210e80ce068887a30f82c2834a18a828834684440cf0b0913102cc3e204c82ae2ee844e5ff80ce08da63a519a2ca8eba3b66daa1f1028c592004827e07f80a20ab83e22ac8c821b39bee0e1813a21e9cb60ba89d21c0937d028c1fe02c8592004812a1ba86e611f841e104836a016e1be7a9a292800a22201680a221d43af11f82aa2cf40b302c81ff164a1a236b8dfe004827e04a84aa41985722668d960eb82ae0f88456113a132023856e07f805d0ebc59215c899e26690668688dae37f801209f825a04a869611f887a84c87f203681a606887d212d837f146828f3b9918902cc592868801209f812a419857236583860ab847e107887a12f80b21968a6a164801209f90660e182ae11f8a5a04a86e6219841e15c899e3668dae37f80120a48296083828e07e814e0dfa0d2799a0a27fb80c63a543872ac95ad0dfc4123cd8ab20ab436b4198a590aac402069827e21e425b04a86ea1b9801209690620dc8cc628f425b096812a1a5840a0fe8412103847e0aa425b04a86ea1b98012096801204a84aa1b986961ba9af625a832b14d84e50aac2aa21e87f20c6c99e05b42ab004827f0bc8792036425b5d59d36713837e6c1423b8629a9a799422b223aa7a0a641f31a1829906ccf1e29189aa27a8ffe3e787121da973e258974504ac01204a81b207c822a0678bca0db422b00483f60a68ab245941f311f8129073c10621941b304a801211f85f904ac12a00483920bc8792470415b6e39b4606b9bd104ac15a2ac819e1e4812a19a415b0568aba468829a067c08e279419302382f2199415b004815a0bc91c1056e3d6199812f023812b0258299)))) (q (q (q (packedGroup 6 0x210895a58f973a11f803e210881a3a79a7623086b9006c12e0068036040403b882a25a80f8eea8a34037006812e00e8036a488965006c04200c801a0e7845e171802e013c866001401b0068042007847e00f802e004883e20c881a210895a68282f2036829a06683fe041401b013804200c801e11f803e00b80120f683c2014883e20c881a210895a5ce9a0a2de801a01681ca7cd83627ce405b78a85f6787401b06d81be00685f6784405300c801e0f0845e0f6804e00b80120039f527cf804602080fa0d886de1b59c66718a1d214b8059013c04200c801e11f802e004804e0f683c2014800e73d9f527cf8046020c21a04981227d3405300f883e20c881a210895a5ce9a0a0dc8b7a296404f0108032007847e00f802e00484960138052206a1b1014c01e00b847e00f804228f8249013c12e00b804d010c12e00b8042013c7ee1fa895a1cd88f61a6874a199866a2908aba338404300ba4ba00c80420e7845d011dffa06b9f79010c04200c801e11f803e118802e00485920ff80460148f2a335804e218405300783fe010803200b8012014404700783fe010803200b80120118053014a2067fca1aa86e8ada02b90763bb8ed60d28502016c4e6874405301089ce00c812e007847e00b80522a986fa1b58642152800e0d88059014c01200b801e00c80420ff89ce11f803e73d80522c9836641386da016dca288d852e139405300c802e010a3da894a02e8cda2862b680ae41d8eee3b5834a14084e5011c01e0ff8592010803211f803e118802e004804601493f214c818639781e27fe9ff280d9ffe60b81e5014c01e0ff8592010803211f803e118802e004804e0148f4a1f09585014c592176404f14c818639781e27fe9ff280d9ffe60b85b9011d56e50e973e6239745010c032007847e00f846200b883e20c881a256839e117859292e85be010804655b97464868519011c5da3d28f5299a8046502951aa0a948d011c0f209a8206351989e587921a68640433c38f2a3f98f5a3d98ece19398b624e8f7900cc01e103802e11f803e00c883e256884220683fa04b80120108aee2bf9b9a0114043007840a0fe856a103802e11f803e00c883e2568842206830204b80126e680420118aa604a4047012904e28f915a1899739010c83e0c080120e9801612e84b62ac804e05780d900cc032a5280320bc801e00b80320038042102830204b8046426847a08a8129011c01e00c83fa0f6847e2a98aba91a818a06c404300783fa102840e11f803e118802e03e80f60bc816e419899e1fa9daa50d943aa20944d00cc01200783fa036840a103812e11f829a00c8d3a010403300480da2ac83021e18bbe36b856a07e8d6600c8f35010cab2426888e36ba131007c02e004801e010804602081964184047010801e0048bba01180520d4805a1398969016c04200780460048bba01483560404053294802e01680123c290622899c1a24180522c0838209b405335584e5011c04200780120148a261398012010801e014906200b805a2ee808e22580d20f880a211680ba01140a300480420078a264188f0a00b87ce016813a426866a02840d300480420078a264188f0a00b87ce016879e6fb83ce19a844e028c47a1b6852d023c62a0aea9268e1405300b80421f3805a0048bba0c0862a014891a354a4566d9913a4444053004802e0078042014852200f805a2ee830218a88961f3808e19080d6388818a17c8702371811233e852625a408f295803d014c02e01087ce2f5805a426866a11e80122ee83020288629010c01e00b805a0048bba010808e04dab96426866a22380d2014830218a81f2087891649e874e6f683aa6ed82ad087c88e148834107cc8ba33c8ce613984f1014cb421b586de0048bba6ce860e6ea8fa60ab862a0c583aa01489262998ce6374405309884e63858051034c08e00b805a04d866aae580d104dc01204d8e1a1be4137004802e01681363868b4104dc54a034c012010801e2bb869228f860d023c042007802e004808e02081960fd860e3288a3d010c01200b801e04d89ce01681f22bb8aea2b980420878e422b783aa00f86fa2cd85f20fd846e17b80d2096404307c801e00b805a00482360958692328804219a4257004801e07c8236062a826095425b0e78451095c0120e7814508deb9654d41f3004802e007805a2d0a64239081f2a08909a065860d07cc02e016a4761b7801204d8b423908bba18a8ca20fda74e2818d26075c28a179413729483063e981466eaa821034c08e19083b5026c11225c405f2558865007c05e39385c6007802e016809a07c808e0bc9099026c01200b805a020ab9e19b909a1f384a24658bd6026818a280409b2968099007c05e00b805a0048bba30780d204d82f2067ab96044847a1f397ea0f384526df81aa00785d504dc0121b440d307c82f200b805a06781d6a45847a0048bba08d8136219a8220e782ae3718be632880d213b41f300b80120fd81f20f8423716f84e507cc3ce) (packedGroup 6 0x201818604e800e03c977d05fc1ba00989da03f825606d88060028186182901e606855e04e800e03c817d06dc03e03f825606190c6075981a3f58fca07781b63fa8d42254823e06189c27c88f3e3a1897a9688fda1eea81506dc03e43181d606d41df00f80fe06e90c609581860758f8604e800e06dc0f23fa413b00f854216f91b606e89ce0779bbe2688d9606d8a3216f89a60e7813a1128e5a6e641df009854202e81aa0ea8c0503fc03e00980fe3f781f258b40ff06e802609f885a25481de28080fe0aa87c9077c256009904e25581dd0aac27e0ac82aa009885a7a4850a1fe42b3367802695a85b50aac27e00980f2335427f00981d609f80f2561427f075802609f821a5a2904e06e968609589c20ac96621a982a90acc1d6009968695a9e920aac50a576427f06e80260759686095880600180f609f80fe27e968a0be96621b2958509fc03ea089f1a5988b220b1425700f802615089da09f8f0e095961d09fc54209f8f820759a8909fc03e15089da0028fe607cc1d61c141bb06e827e0758026150964e09f81d606e89da0aa800a07c41bb00f827e07580260ac96360ac827e0758026508850a06e80f609f82b207580265a195da0909e923e58cfe18c863674296610acc1ba09f81d627682aa002a80255442ab00f827e07590c509fc03e06e8026150827e3f78fe6a008bcd09fc02615089da09f8f0e0028f8109fc02606e827e1a08746253885a07789561b28cd509fc03e06e80262768fc239c82aa09f91090aacfba3e281ba19e80261d1894e03da51a9248d5e1f7427f03d898e28ba969087c5be37f41df00f8fde1f789b218d82b22298cfe07785b5074c02a303417f0748c121478cd5035c06220d40d314295c9018c03e3e3800a13d40170059b661c6403f00f870a03480c900fc0d61c2803e0188b3620f8b4609f800e03e817e512405b107801900fc21e01882f200f80da016828e1ec421f14585f2035821e2cd403f0bcabea00f400303c800109fc062732404b273a95100fc27e01280620bc803d09fc9a6012c2aa2b8827e20f806201289d21ce8b2a30c868aa95841e8688e3a1ef404b0aa8ae2018804a03342ab09f883e39480620bc80d20068dfa3a888660328b3509fc0d201880ca8d141970658019034cbe2018827e16b915203480da0a3c406006427f2f880620bc805909dd04e1bd40630bc806109cc6260dc871a1028016149856909bc3a61c6408f30fa5c900fc08e00f40a330f80a1026cc3e026426730f8391098cc3e21b425b30fa211095c4a600f423730f8879074c1d200f422b30f868d087cc3e1be41c7071803d086c5ce00f41f3297803d039cc3e03941e7124803d077c6fe00f41db30f8d75075c1de00f4027009803d073cf2600f41cb156803d06fd8a200f41b70ce803d06ccc3e73041af155803d068cc3e433419b30f8389065cc3e962418b30f97b9050cc3e95f413b22b803d04dcc3ea34412f30fa44104acc3e09d412730facc9048cc3eb24411f30fa079044cc3eb2a40ff37c803d033cc3e30e40cb30f818901dcc3e28f4063035885e2d180d6390803e153884a21787f601d80ca01880ce03f80f64fc811221840ff1d49e8278483f20e79ea5033c17600f80fa2c9846e79e8e724219eba31d840203f40630a580ca01d80d6390803e153884a217802e1fd8752033812203e9e127c18b8201886c6047a8c1048c2ce351850a081851a3138ee634093f2044d43a19f9451032c27a0354077351807600b83d6a1d83baaf94077035885e39086fa01d83260a580d627f8e4200f911a451407708883ca03281122668075032c0d60a589fe15380ca3018265032c0ca0f7411303589ce0a58bde13789fe27d885e390802e38aaa66ae140d73518e5221985c604140d30048d7d02bd04e1bc405b01687b1028cae62d0408f4768bd6016c0120fd404b0bc8bbe1cf401f86886aa15c401b007812e006840200c804a01680120bc80da17c8b35016c012016866e2ac82f2036405b197819ea1f404b00c801e006840204b802e004804a19a86662ac8aba0e381d6036404b00c89ce007801a100841604b847e00b8012413805a31a8a02b2880a201288ce22380ae06a813202380d902bcaa6032a37a2d0408f223814202340a324083a606a813205080da268a57a36f97ea9a9408f2688dbe730405b006802e1a280324138a02068812e040804a158801a007812e11f97421ab850647b818900cc02e007847e00f805a20f801a1058032161868a0c687e100cc08e00b801e11f803e016883e2068842006840200c812e0048b7a076973a296aca20dc408f023801e1ea8019023c01e11f803e016883e1b5801a105802e26787e21618e520738d45016c01e11f8042296801a10584024194043007801a100841600b8012882a3ee15aa28e9838eee93ca346133a3f23c5806a018a17a81d828a7ef4037882a25a0d9a3dd006c02e010801a00d804d014c3da0a640370068042007847e00f802e20f881a)) (q (packedGroup 6 0xf847256f80a362390c5022c03e022802a04e98a6028894627b886656f900299a819504ec02600f823604ea72e68e81aeaeb963106bc02629e82e1065e53a45a413b00f8189022c03e02290c5028c03e009847249998a662b82e216481060cd408b009802a001847202280a200f802a001813a062e72e693413b009847262382de03fc03e9cb9631028c03e62b82de62395bd022c03e00a8006219808a2fd98b1022c02600f847200a80768ba8006219808a0c79a39022c02600fa7a2170817644d8812aeb9a1500ac02600f802a210883202280a23c19a3a00f802620c88423e3972a03f98a676e859a2f440ff00f802620c884216a80aaaeb962502ac2a221940a3009808a20f87f641380ca280408b009802a20f808a0b780aa1a2808a00a803e00987f620f904e2d282de02a89ce02880ae0628195028cbc2009883e1fd8996b2880a221c8aa22a789c902ac03e009881a20c8fe611c8f71022c0b600ac02600f884220f88321fd807e16a822a3e38f06285962653d88c25ca402702a813a0098252219802a33f808a03f81b61f740ff04e80fe06b89ae0098252219808a06e829208191ba03c8cb106ec13a00a8cfe009825221981b506bc026094886604e802a33f808a02a81ae38181b794e9089063c47a22f4183089828a42d417f081a59a041413b009808a09480d500ac03e05f8182097802a022802604e8e463e381ce382832206384f62998d121db8d42a1691ae16487660b5a9267f3418f03f802a022802640e80f204e8e460738e0a13d8a665ad418300a808a00980d505fc02a022802640e80fe08080f204e8e460738e0a67c84f504ec0fe04e80f62cc413b08c803e02281ce009802a3828f8e26e88c698e863224a847a0a6814e631813a3a7402b073808a03f817e00a80f60609c2a7f88d31060c1ce00a8182022817e00f80fe03d8026022835e4838d320908fca18d8e81060c03e03f802a03d8026022835e0608b46afdabae219818e0799d0d00ac1b606e89a60098252219802a14641bb07380fe251808a05fa786400a66a009a99209490f506dcb32269802606d886600a808a0738a66429a19d06dc5ca041888a278418f073808a269802621981d1060c0fe03d80d32d1800d02dcbf6219408b06b808a02ac0262509d01022c03e02d9a5202a808a03f9a4e5de882e03c8bc6977968102dc0aa02280266b040ab02280fe00980aa0349a966b180b60949669034c08a02a80d203f8f463fea5a276e977d034c0fe00980f2269894207140ab00fa4ce02280fe009850a14680f263898ae97781de574408b06e80d214280aa02281b60608eb209495c646795d9060c0fe3d190023f88ffa9b58952090ab36060818d06dc50a00981c206f825206d95c9070c03e00982526d641bf00f808a009859aa168252185408b00f850a03f81c202282d208b98b1022c03e03f89520709a529e190023f88ffe3e78ffa9c6a4de14281ba009882e0948866072829e053808a92381be63595d6228a86a237a44506fc0fe14281ca4008fe23fea4de5eb88a21dc965d02ac0fe1398001022c82e06f80262198006022850a59280aa09398c106fc03e03f8952694a7864008fe214281be44b927102ac03e03f8952694a786400a66a3f88ffe9258ffa26f850a69898c222182a6acd9dbe3c080aa3fb41c300f821906ec0fe08181c207581f203c81ba03fa65200988660159571075c03e08180fe00981d65d89a5270aa63e05a41d706e81c308180fe254802607081ca041859207598e623a9765075c03e03f81ca694923e07541cb00f80fe0099762694923e98f95d5070c03e08180fe009a6520948866185805628295c5034c0e20348206070825207241c300f80e20348206070821b009825243741f308181ba07241df03f818e20b8bc614640d309480d1075c03e03f851a62c882e2f140d300f80e203f8026219829e05380d24379a5297796323ab846656040d300f80fe00988660a7814e03880560348f464008fe299a831223993ae0b48eae1199571034c03e03f80262198056038861667c80d1072c03e03f8026070a65218541c300f80fe6949c2906fc0fe03da66a6328ebe091826906ec5ca04140ff09480fd06bc0263a381ae1358ddd06dc03e0099e7505fc03e26b89aa36d40ff009886603f89a600a886103fc02621980fe00989a600a944104ec02628d803103fc03e0098866269802a03f882e50d40ff0098866269802a00180fe022943a4fc8d2e51440ff0098866269802a03f893e3fea5a24fc945251291e69cb944d03fc02621980fe1398ad103fc02621981ca760802607081ce14e8291009c03e276802603f910a2208d3d03fc03e09589da03f813a05f800aa00870608681d636d417f04e817e07581be373417f04e80fe0959adaa00821904ec1ba27680fe08f825606d872a002880626e817e075a802269813a63f85961de88ca3f486760388f9a0e780ae0048e7504ec1ba27680fe06d800a05f81d64f98256) (packedGroup 6 0x3c382f2364a72e34e8f421fe8592123824299e8de9062c85a3e081ba0ad416301288f2015808a02a89b203d8636058885a08f817f94e88a9058c04a94e834102ac04a38b851e1f7408b012805623c80ee081808a02880f602a83423848bed02ad01e2fb40a3214807d022c04a01580ee041859208181de05388f20228e2e3e089b224e872a0da8f9a3f18776207aa69022c04a01580ee041859205988f20838d420228e123de8a6e05d8345022c95201580ee0418592022804a26c905a0da8fc69b784e618e408b03b82220598d05015c04a0838056035901613d82962e281661648a6e05d8a160d28e9d015c04a23c980601d89aa079ab4a3ff8f9e0a5814e3369c3e70d9cbd012c08a01280562fd81c1022c04a0b381ae08282a5012c04a015c18e0228056142825209782b226b83123fea5a276e82d1015c08a02a8055022c0560b780a209f818e0be808a1428245028c16201582de028817e14282b105fc18e0be83ee0e140a306382fa028416306380560b7825606283860d781b5015e53a142817e0158a0a07d88460ac4057063816207d825e01582bd07dc16200a800607d8235058c252089818e05f829208182fa0fa82aa3678386032aa467c48162851827e413a19608f80f636998d9089c9560e3821b00b9d4905fc21a0b08d9e095822605f82aa08ac0caad6417f03b817e0e1421b086824e9b78227063818a0158255086c9ae06383123fea5a276e8385063c18e08982a69b0822a06382260a980ee081821a37d85920b381aea3690ee99a826a03c82c5089c2ce06b820b08b83fa0b1418f08989ae08b81ae0ff82c504bc32e0f5833604b834d05cc2523678a6605c886684d41733678326367825229982e603581e606381722168e2e9fc8ffa968850a157a6961824173079821e26e81721f7820a1428e81082ce3e3fea5a29a58e9905cc9ba0798e3e4008fe23ff82e60828d1272193ae8e788560818d4a053837a0a7a31605c849e1fe418f087823206383568fa432729982e609488660be8162865402700982960e789fe039832600a9d3295e430b98a9d0a09984790c1cd6281842af2ac8336006418f099802e063411f2ab811e2238141087c4e6133821d04fcaae0b541330be830230482c6a358cd5046e1ce214904e04c813ea0481aa109843602ea2328c09eba183811a3b48eba60fa2f61ba82ee8b5413305d87f60ab83e22e3814e04c80fe0aec482420413341388520f8827600b81327559d5a2c1871a246a812887427704c80baa0481a9092c68a09d41bf0be802a83aa29e27fa2a102fc9ce02f85a5045d04e214868a10c40eb3528f523f8832a3d2a6d6045a66a3d3a4963e7802a090895249a898676f97ae144926203a83060c28cde424896e2fc41bb1648d39012c04a06e81be2fd838600a860216682e209f41bf0ae82e216681bd06ec24a01282be0b083a206e424b092804a0be838621f818a493827d092c04a0be808b4868385012c08a012824d065c236001404b9cb808a06540270128025023c08e009409b092802500fc02600f809907fc03e07f444700fa74d110cace009426700f82660094263009803e098425b009803e0964237009803e08d443f138802510ec4c6009443300f8b4910bc03e233420b0828025039c03e0398025076c1da009442b24d8025108c03e437440317880250ffca1200943fb54080250fcc03e34f43eb00fa4cd0f9cfb600943b700f910d0ecc03e44243af00f90ea00943ab361802506cc02600f81b10e9d34e00943a386480250b8c2e200943936de8025068c1a2009419b06680250e2c03e4fb438700f90c5050c02600f81410e0c67e009437f3c880250dcd37a009436f00fa4990adc2b6009436b1f0802504dc03e04d80250d9e882009435f11a802504bc02600f812d04ac02600f81290d6c03e4354127009803e049412300f8122009435700fa31d047c03e04780250d4c02600f83e9044c03e04480250d3ecae009434b91480250d1e4ee009434377a80250cedc960094337009803eb02432b9b180250c7d7c600943177a880250c4e9ee009430f6a180250c2cb1200943072c280250c0c46e00942fb11c80250bccc0a00942eb2e480250b9cb9a00942d700fa5f200942d300f96350b3c03e3fd42c700f8fe90b0c03e53d42bf00f9a350aec03e69342b300f95bd0aac03e0b442a700f8fdd09fc03e58b425f00f9625095c03e53e424f00f9489091c03e62b422f00f8fd508ac03e3f2422700f8f8d086c03e3e14203200802507cc82200941e720a8025077c83200941d72108025033c0ce00941d32c38025073c83e00941cb2c78025071cb1600941c300f8db506fc03e69541bb00f972906dc03e50d41af00f8bcd065c03e53f418b00f940504ecc7200940cb032802501dc07600940ff31d8025022c03e022818a62b408b009808a11c802a03f82de03b854e081810605385928a68f523d5a66a39aab2eace81e103fc13a009847203f80a300f80a104ec026))) (q (q (packedGroup 6 0x93ca5261b18065007c04a01581de105801e8daa1e68d885960099eea103a2420d880a60cf82ed007c01601280560778006105858a3ce8f3293ca52601986c68e8859ea35801d019c04a077a1f60199f7234683be408a1b9019c04a07781521d9a5ce88083c286e4027a298dd9007c01634e9ad9005c04a077804a00581320b9839e00780660a682963f380da0098012134856a106840a105810ea878efa023804a04c82e618680aa27fa40a901a312021a26902ac61a8f9a3e28c3a256021ca922d98cde40a4067005801e118839e05383d202a80be03080260198085030c04a005801e118814e02a80be0f4839e0b9a09a83880671b1839601940bf01282e604ca3be8f389fe85740ab01282e618c801a17a8bfe3e790720ce408f8ef89fe8f3408701281320b9a21a27fa201019c04a005801e118a60ea8782ba0ce402701281320b9a29627fa289007c04a01581320b982faaf240170158d9e00981120d48bba0b58a7204f8136007801604c82fa8b3a1c68b686b68b9816601c8bb203081a23b1a80e0a2a5420c18645009c04a0078016367812a04c802611880662ff8336023833a2a7824a41c818a06340670058d9e03280d5009c39e36780e62da805604c8d9e0be8026035401f36782ad005c05602180aa0be80ce00b8d9e0e780160a68352044816205f837605c401701581320e780aa27f82fa033802e367812a273828a14280162a784b200781427558416056401704c904e367812a00584e604c8d9e048812a2738d5a047a2768d7812e75f8ba688f84f287880be60b806502ac1324138852033802e367820e0e782960a4835204482da0a0813602a805636781320a581120d482920e7820e0be82520609b7e07b81fa06a81be83ea0d682185de7f5418304c8d9e04483ce0b69b7e1f44087096805601280ce04c802e06581ae24c86360be82e60e7818a41c80fe07181d206d820602191720a5897e188872e27f89b68a08d0a0bda58606041b701282e60a681b60539c6d06dc13200b8d9e0a6829204489fe3aa418b01282e63e7a496062839106bc04a04c89da06b800a54981ae01580f6253823e0be850a5ed945906bc05609482fa598850a35e8e1e5714197abc8131063c1322738d9e065895606c40cf00b8d9e04a81322ff83362da8aae74280ce0638197065804a01582fa0ce906e0949aae3799659065c04a01582fa0ce90823e4867241ba5a204c89da09483e6a0583f1033c13221480cd063c04a0158bfe0b986360be833a41c8f9e92585ea062ca2e6d44183012a60e97381527f240c302780c221da22905fc1328c089fe8b8417304c817227fa2ce1b1a1c505ce2d61b1a1cd058da2a04c415b04c829627f8159057c86686540d701281de035a3ed04cc17201240d7015804a07782fa8ba82e68fa83da7ef81520f5a20a0f0a28e2ff8b660e68eee93c86c6010a3c1013c04a077804d028c04a7e787668da4087053804a081828a10a80a1018c04a8d0a2dd015c056182806201280560c889aa2c683fe2fa4063012806201589da0ed860a28e8b1a03b854e0b7820602180a207280f60c58e9a083818102ac26e4584063018805602a80ee15382de021815e28e8c6d02ac06227680560ed40630128236077806201d84e68d1406301880563898a3a278406301280aa01881e606540ab9b7879a015c04a02a805603581722ce40d7276887e0ec40ab0158bf602a89da0ec40ab012a72e34e85922fd8d92035802a01d8e8e26a90b202a9d8214e8ffe2e3926e0a640ab01290b23fea5a226a898225f8f1a3788d4e1fe408b01281de03440570228942015408b012816202280560b789ce032813205f89f60639dee02a88520628dce2168f820bc81860d9a406811839e118a49e09d80e502ac04a02280ca04c80560b7818e05f89f605891aa08680a9063c04a0eb82e6a358dcd05fc08a032816223f8a0104cc04a02280ca058805607782de05f80aa0e28132280a3c218d904d04cc1320588b462144133012805602282de0628dce3e081320d9418b012808a01582de14787ca0e98f0d05fc122255a822846835a0848309058c04a02280560b7817e03d80ca10f818a27d802e18d816105fc18e05f81ae2148f820ad8592168839e15a849e15741af02280ca10f418f05f80560b78859062c9fe00b9f0505fc04a02280560b7851e03287ca10f83a627d802e3c388520df816375280a9022c0560b7808a2168d42335804a07784020c080f242e90be39a8672257408b01280560b788f202a893aa358c1262da72e1574057121804a015808a032816205c850a4404163012851ead69f121f287de0df904d022c056058808a41380ca7c4408b022805608d8a660b24163012808a07c81620988005058c08a015825a068408b216805602280a20128172373408b022804a07c8266001408b012823e015808a0a482069a38e9239a8296053905608a81d9022c04a08f89b218d817d015c296012808a0158162028818a350851e) (packedGroup 6 0x27f80fd008c00203d801210e802e008aaf200740230008b46030401f006801227680460028085006c09e00480029b082de03b810616481a20968bee02880ce01e4013000826600480f602240130148002099800601880a6000907e3fea71a02e8081000c03221f801a000802202a802a007802603e803d000c05a006800201a805600f40030168002038809e00a80d606185ba0e78592976810d000c03a016803e0108032027802a00080f2087800e00b89fe004814e07a8e6699a844209a9f0601b9f2d004c04200c802a03c800e27f802e00d801241389ce03f9b460f082722a78141010c03a016803e010829500fc032276803e0028065016c032276804b017800a016404300d83da053803201f802e004809e00a80f27379e5a78d9e4e07a821e3999e6299aa32e09a403b21f803100dc0ca00480324138a0200b9f12027802a8b5a1ce04683de0a294f200dabd6087a2b900dc0723dd8f15004c0360328012027a2b900dc39e456401318f803604983d2004811100dc0320f48126004827a04540332998042025808e0068236024804a00d865200ca17a8d180da0a2821e07f403708d803600c80da1118412026403708d803600cc40600c4037036844602680361078039010c096006804a2ac833601040970068236012808e024a20a8f0a37e1b18ec23218095024c3d20498012037408f006804a0278236299a2e9012c1d6024808d005c01603a8049015c8c201541170cc8049044e9e2012410f0058721042c9c60154103486805503fe53201240fb0ea8055039c2e201540df4b78049035c38201540cf3408055031c372015406f005806d030dd1201240bf1478049002c00a01240bb0c7804902ce4c201540af18d804902ac72a01240a726a8049028c016457409f0be8055025c01616240930808049023c01669c40870059aa9020c016555407b005929101ac0166a340670059779018c016545405f005941d016c01655340530059539013c5da0154047005965d00fc01656040270059681008c016592401f0059689006c25201580062148a660be8022012801601580262e38006214801e299801a0f588667db829e862a0a2055803e79980b205a841629ea15100fc07a0409b9a0278876834402700188520078a66057804a009802e1d9886685940272199f6d007c006214801e0948a6601582fa008c866844401f01280560058006214814e09483d20be801e3ab8421007c0160158006214886600680e205a8a66108823a51382865de401b094801a0a580062148865006c0160018852108804a015868a0018b060be814e214914a3ab89aa0c4900641e830e26787f603f801a0ef83d21e88866828a0e60319afa834401b006800612c88522998866acf401b015804a005814e00182fa21481764528421001c022001801e01380ca3d84007008801e0138116001895a0098871001c01e008804e0458056012801e077802201382fa2c1800605381760788e72421813a2ff868aa49801a02b402306980560128022007895a00181de0be803e8baa03e81d83d20f683be882a3ea8a3806a9bb8412896403f92e8075008c04a00181de00f4007015804a077800600882fa8ba801e011895a0a6841a04140470698005008c0061538075001c29a007804e413868a0018022011804e0078f62413868a02e806601484320324053007887200980c9001c04a007868a0778006219805201e809602b4053012801e0778006219904e1a28102011c23210b403f0a28005007c252005805600f82fa007941e142968a5fd95d500fc01e2fd804a0778b46003912603d93f1009d0d276d819a272401f015804a0be81de001801e009803e0a2801201180627e14047007803e0ee80461348dfd011c0920bf8416011899e15d81fa27c403f009801e1eb803d011c41a1fa403f015804a00581de0bea2be8b780120189f860f18d8289b40270078b860a6804a01582fa077801e0f59d322ad89d2050802636480920f282fe15d81fa1ab4027015804a00581de0f582fa0f2a26e004a2ce001a00aa35a2ea371a2e62a48a22134a29d007c01e00f802608c836d009c03e014802500fc04a077800600f80da0a28026007801a01680de0c688721f9819e06488f62aea63900fc0260a3801d009c04a005805600781de00182fa0a8a2be8718026015804a07782fa2ac80460f3803e7ac8e0210d8019011c0560128ab207782fa27481460f8805e0a28b9606c8dc68ba401f005805601281de0be801e8afa2ce12ba1c5009c3f68b7828a818a606403401f01281de00780260f083da021800e7cf808e106840a2569f5201180fa020408f012805600581de00382a2126906615a859e2dd81361c897821ff852673d408700983c20f680661068572267829a298a715019cb46256402701281de009a36a879a01e042817a0ba80a20ef814a89e402701281dea258006009a1f6005804a077a3be1628f3a93c8bb2403815681c828a7eb4027005858a3ce8f32)) (q (packedGroup 3 0x570401f591836a5a1401b000800e00280be3648012164809e00a804e3d289863f480f60019a8a2d8810262f401334e8001003c002027807602d800d002c002002825236494222d8800a094801250280c64fe401300282525088002364816e164800a094941a02780e65048006072894a02c400b00282a2219800a0278076003e1120008fbe18140072148005002c0029cb89da00282a252783f20429449000c012276801a012800207380f6003802e034400f008800203d801207380262d1800e27f9f0602b801d009c02200080f600489562739da606c828a00081ce2d1800e) (packedGroup 1 0x48592027802a0138f4a26180f6001801e003800a000802a0278012164804e26180f60018f4a0068d92005802216f95d9008c5920da85be))))) (packedGroup 0 0x2085800e347800e002801a))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

set_option maxRecDepth 524288 in
private def s10948 : Store4 := (N (N (N (N (L 4650039322884967428 15194165801 27432884296 4650039322884967428) (L 41757838 67500769 17620139024392 41757838) (L 102985 205711 102985 102985) (L 126681 16521157978136 126681 126681)) (N (L 19149321 63299303 33876932686 19149321) (L 122545 205077 14319999819844 122545) (L 27567950477 34328 27567950477 27567950477) (L 59093705 32253730846 59093705 59093705)) (N (L 18702447680524 32409246417 16522768597046 18702447680524) (L 21318889917462 198973 34420650088 21318889917462) (L 25469517 32263430198 25469517 25469517) (L 48719 58769448 48719 48719)) (N (L 9857674860046344 25854794590296 8882982927523924 9857674860046344) (L 35395 215375 35395 35395) (L 109267 58769432 109267 109267) (L 60410050 52465718 60410050 60410050))) (N (N (L 51712645 32273451208 52490312 51712645) (L 59081377 67486401 22322117670 59081377) (L 5912387943877872648 211321 5912387943877872648 5912387943877872648) (L 126615 17349552955416 126615 126615)) (N (L 52499078 122599 33878505556 52499078) (L 17064489 217369 24742230064 17064489) (L 6020685853485732878 32263430168 6020685853485732878 6020685853485732878) (L 47643 8457464676646942 47643 47643)) (N (L 18969802318852 16271074901 8458843629594688 18969802318852) (L 42697780254 211265 34423795828 42697780254) (L 29672017 41434136 29672017 29672017) (L 12391577405141072 32241642536 12391577405141072 12391577405141072)) (N (L 42018956 16807942717 67190879 42018956) (L 11428729413 210263 11428729413 11428729413) (L 6128983214411523092 27400367128 6128983214411523092 6128983214411523092) (L 61196965 58769462 61196965 61196965))) (N (N (L 51726981 16806894157 30118297676 51726981) (L 10351220159693830 17694791418048 48316476 10351220159693830) (L 20748875 217465 20748875 20748875) (L 23374361 21237878814 23374361 23374361)) (N (L 53549700 15195230801 62976112 53549700) (L 63013041 215327 34408063024 63013041) (L 16383207115918 32263430184 16383207115918 16383207115918) (L 107722 8459663699918878 107722 107722)) (N (L 55913093 66448085 8458432386473032 55913093) (L 42966743088 222127 17624997095532 42966743088) (L 32401366729 32241635352 32401366729 32401366729) (L 34553049761 17344184225832 34553049761 34553049761)) (N (L 42018956 67238636 28374507580 42018956) (L 28641168005 211297 28641168005 28641168005) (L 16796195850388 16518473613336 16796195850388 16796195850388) (L 64342725 26893914176 64342725 64342725))) (N (N (L 18632199 17349582637260 28508203086 18632199) (L 14103629321 220075 31180509246 14103629321) (L 105037 212349 105037 105037) (L 23368217 27421874206 23368217 23368217)) (N (L 54345359 12955629021863984 16519547359286 54345359) (L 48581269 202023 67203134 48581269) (L 21274185 55674452 21274185 21274185) (L 24422989 52465704 24422989 24422989)) (N (L 14433815 31780467 8458432923343948 14433815) (L 25952346272 214345 25952346272 25952346272) (L 32405562057 52465688 32405562057 32405562057) (L 34418831520 17347405463592 34418831520 34418831520)) (N (L 10069198377858062 131318 34401751048 10069198377858062) (L 101959 218465 101959 101959) (L 60951 17344184225816 60951 60951) (L 31252071 30115151936 31252071 31252071)))) (N (N (N (L 69253 16267907625 28506630216 69253) (L 50676383 67500737 17623360262152 50676383) (L 14112034373 215409 14112034373 14112034373) (L 111255 17345794844696 111255 111255)) (N (L 19157513 63299279 30120394836 19157513) (L 62743183 211225 34420637800 62743183) (L 31863445133 99864 31863445133 31863445133) (L 30121765064 41480222 30121765064 30121765064)) (N (L 18702447680520 32408707761 17347405463606 18702447680520) (L 98489 199997 16386959137900 98489) (L 29663821 16518473613347 29663821 29663821) (L 48671 62971944 48671 48671)) (N (L 19253271211016 25854794584152 8882984538136672 19253271211016) (L 101059 216399 101059 101059) (L 108227 62971928 108227 108227) (L 30724709 53516342 30724709 30724709))) (N (N (L 39131781 29153899 33875359816 39131781) (L 30115185310 34560402145 24742281264 30115185310) (L 5912387943877871624 213369 5912387943877871624 5912387943877871624) (L 25473621 41439262 25473621 25473621)) (N (L 52499076 122575 32271032416 52499076) (L 29647401 218393 14318393401392 29647401) (L 16383207118022 51199006 16383207118022 16383207118022) (L 42571 8458014432464926 42571 42571)) (N (L 76421 16808995413 8459668263321664 76421) (L 98881 215361 17623375990852 98881) (L 28105874121 16513910193176 28105874121 28105874121) (L 24202299619416 16518473613352 24202299619416 24202299619416)) (N (L 82068 13378667733375068 24742241840 82068) (L 5840188786643076100 214359 5840188786643076100 5840188786643076100) (L 16796599297220 28476206104 16796599297220 16796599297220) (L 64346853 62971958 64346853 64346853))) (N (N (L 10228231 34020383461 32265789516 10228231) (L 60378758 203659 48316478 60378758) (L 28088907 219513 28088907 28088907) (L 31769177 41446430 31769177 31769177)) (N (L 73231 15195230769 33885845616 73231) (L 94869 217375 8317829114798128 94869) (L 107089 99894 107089 107089) (L 25475669 16513912332318 25475669 25475669)) (N (L 77335 64342741 8458844703336520 77335) (L 34544644785 206149 34544644785 34544644785) (L 32405562063 33855393816 32405562063 32405562063) (L 34553045665 15421642156072 34553045665 34553045665)) (N (L 81439 66447596 28374507582 81439) (L 8036632798268098 213345 8036632798268098 8036632798268098) (L 45639 14183076237336 45639 45639) (L 60132005 27430787136 60132005 60132005))) (N (N (L 37556871 32274499788 30118821966 37556871) (L 14105727525 222127 31717382206 14105727525) (L 5984022775292528652 213919 5984022775292528652 5984022775292528652) (L 31765017 27690310686 31765017 31765017)) (N (L 12852749 12955629020815408 14595931543606 12852749) (L 64320149 210231 15970884178000 64320149) (L 25469519 58820192 25469519 25469519) (L 32815701 53516328 32815701 32815701)) (N (L 41758343 31780407 8458845240207436 41758343) (L 34410426528 216393 34410426528 34410426528) (L 16520780028104 53516312 16520780028104 16520780028104) (L 34418827424 32243769384 34418827424 34418827424)) (N (L 10069198377856014 131310 8174887233413128 10069198377856014) (L 20746823 220075 20746823 20746823) (L 6165082517612825622 14595931543576 6165082517612825622 6165082517612825622) (L 27037223 32262643776 27037223 27037223)))) (N (N (N (L 50924676 32273452260 30117249096 50924676) (L 59064991 67494625 17624970881032 59064991) (L 14114132551 216433 14114132551 14114132551) (L 126675 16522768597016 126675 126675)) (N (L 9808654857 123631 32267886676 9808654857) (L 122511 213273 34423783540 122511) (L 16245767640204 51145752 16245767640204 16245767640204) (L 47691 33864349726 47691 47691)) (N (L 18702447679496 32407659185 17349552955446 18702447679496) (L 82901053 203069 16799276001388 82901053) (L 25469513 16518473614912 25469513 25469513) (L 115297 61480 115297 115297)) (N (L 8140307 25854794059864 67190867 8140307) (L 104131 221519 104131 104131) (L 15725791765 61464 15725791765 15725791765) (L 62247653 54041654 62247653 62247653))) (N (N (L 43326085 121453 27702369356 43326085) (L 20003 34560393921 23664294960 20003) (L 31327621769 214393 31327621769 31327621769) (L 23374409 13765120643102 23374409 23374409)) (N (L 72205 123505 58781792 72205) (L 29655601 220441 15967660855344 29655601) (L 14321487285390 20515 14321487285390 14321487285390) (L 63051 13765133242398 63051 63051)) (N (L 55913093 34021427925 7262026287585352 55913093) (L 8740698673 219457 17624986609732 8740698673) (L 30253883085 20504 30253883085 30253883085) (L 24202299619408 14595394670632 24202299619408 24202299619408)) (N (L 82060 34426185964 28368265264 82060) (L 28642218693 221527 28642218693 28642218693) (L 14872050501780 30089964568 14872050501780 14872050501780) (L 62245573 61494 62245573 62245573))) (N (N (L 18616839 34020383437 53538892 18616839) (L 6587436581 204035 67203232 6587436581) (L 54368971 199555 54368971 54368971) (L 25473561 25811255326 25473561 25473561)) (N (L 20725263 15195218481 66123896 20725263) (L 125625 218399 17623370747952 125625) (L 21274189 51216448 21274189 21274189) (L 25475661 27688 25475661 25475661)) (N (L 8139287 33887209684 8881881805275208 8139287) (L 34544644769 206151 34544644769 34544644769) (L 30253882057 27672 30253882057 30253882057) (L 34418831568 16521157978152 34418831568 34418831568)) (N (L 10069194215795726 34426185964 21510519816 10069194215795726) (L 7473132551373956 215393 7473132551373956 7473132551373956) (L 60999 14595394670616 60999 60999) (L 27577927 27699223616 27577927 27577927))) (N (N (L 43848327 33885903564 32266313806 43848327) (L 14103628297 216337 32791128126 14103628297) (L 5984586550283113484 211867 5984586550283113484 5984586550283113484) (L 59093717 28495620126 59093717 59093717)) (N (L 12852745 12955628752379952 15421642156086 12852745) (L 32797444244 214327 16245762086992 32797444244) (L 29663823 63014512 29663823 29663823) (L 32815693 54041640 32815693 32815693)) (N (L 9857674860046344 126695 8882982122217550 9857674860046344) (L 34410422432 212301 34410422432 34410422432) (L 16522794081484 54041624 16522794081484 16522794081484) (L 6381115388755739682 17349552955432 6381115388755739682 6381115388755739682)) (N (L 42024598 126190 17615844040712 42024598) (L 5876288089845695494 221537 5876288089845695494 5876288089845695494) (L 111315 14596199980056 111315 111315) (L 16270021193 50393152 16270021193 16270021193)))) (N (N (N (L 18098693 32273452232 32264740936 18098693) (L 30249665183 67494593 22053682212 30249665183) (L 14112033289 218023 14112033289 14112033289) (L 108183 17347405463576 108183 108183)) (N (L 26879528068 62770895 55636052 26879528068) (L 90673 214297 17624978221092 90673) (L 6020121941324106766 26894700568 6020121941324106766 6020121941324106766) (L 63069 16513910205470 63069 63069)) (N (L 76309 125557 8458018995867712 76309) (L 8740695583 201023 34421698668 8740695583) (L 29663817 16522790363232 29663817 29663817) (L 12391577405141072 66123816 12391577405141072 12391577405141072)) (N (L 8140299 129661 67217056 8140299) (L 100933 212309 100933 100933) (L 6128983214411523140 66123800 6128983214411523140 6128983214411523140) (L 64344805 55617590 64344805 64344805))) (N (N (L 51714693 16806894181 28507678796 51714693) (L 59853444 34557248193 16241460828208 59853444) (L 104011 215971 104011 104011) (L 31765077 16513910198302 31765077 31765077)) (N (L 53811845 15195755057 33881651296 53811845) (L 63275697 210207 16242538764336 63275697) (L 16383207117966 99880 16383207117966 16383207117966) (L 38427 8458839066191902 38427 38427)) (N (L 109205 66448101 8458294947518536 109205) (L 42966744112 220481 17624996046952 42966744112) (L 30253883081 26862440472 30253883081 30253883081) (L 24202299617360 16519547359272 24202299617360 24202299617360)) (N (L 75916 67238644 14527773057072 75916) (L 30791799493 207763 30791799493 30791799493) (L 16796599297172 32241642520 16796599297172 16796599297172) (L 62245541 66123830 62245541 62245541))) (N (N (L 18619911 34019330765 33876408396 18619911) (L 14105727527 218023 41974844 14105727527) (L 27702433474 201607 27702433474 27702433474) (L 31765065 26885001246 31765065 31765065)) (N (L 41754247 15194169905 16518473613366 41754247) (L 125589 197927 17623907620912 125589) (L 13040393801 52528712 13040393801 13040393801) (L 32817757 50364456 32817757 32817757)) (N (L 14430743 126583 8882981316911176 14430743) (L 34544640673 211273 34544640673 34544640673) (L 32405562061 50364440 32405562061 32405562061) (L 30255718560 16522768597032 30255718560 30255718560)) (N (L 10069198377858070 67235054 14315161690120 10069198377858070) (L 8036082504795268 217441 8036082504795268 8036082504795268) (L 36375 16519547359256 36375 36375) (L 27577895 28504533056 27577895 27577895))) (N (N (L 10760713 122479 54063182 10760713) (L 14105727497 220433 67190846 14105727497) (L 28105348749 17944 28105348749 28105348749) (L 56994505 30106239006 56994505 56994505)) (N (L 21258767 32409246441 16521157978166 21258767) (L 21318891761174 219447 16248983312488 21318891761174) (L 21273161 99960 21273161 21273161) (L 49759 55617576 49759 49759)) (N (L 19253271211028 13237654830239832 8459670947676244 19253271211028) (L 17618138390688 210255 17618138390688 17618138390688) (L 43603 55617560 43603 43603) (L 118501 50364470 118501 118501)) (N (L 42024590 67500785 15967650369544 42024590) (L 54366919 207203 54366919 54366919) (L 111303 15421642156056 111303 111303) (L 16270021161 33873262656 16270021161 16270021161)))))
set_option maxRecDepth 524288 in
private def p10948 : Prog := (q (q (packedGroup 6 0xb7c50a157421b1fe86ae00c87f60ff82de058803e055855a23e896a0d0821a0ea42df1fe80321fd83fe1ab816200f81560b780060ef88f50b7c3360d082de186862618785f6181855612082aa0eb87e6099847a1088499120c10a12080c50b7c4ca0b7849b14087fd120c0aa1ca447f00f80310b5c4220b540eb03a835e093439702b838f0ca837e03189fa0e343470ca89b214d85f909bc18609b42df12587ee0b082dd09bc0321ab87fa1fc83960c0849a1f8834609b87fe0db877909bc0321f887fa101854e256866a13b844611087ea136826e11f848225d454f1ab80321f8804a1fe840613f83be00188fd126c33e1ef87ed0e5c0321ab87fa1fc849a1ff836e26087ee0b082de00c832a0df839617c85ea17d861e189854e1a649830ca89b217c85ea17d861e189854e260449b12687bf1fc83661ab832a0df839617a861e153803200f80c602b87bd0b7c48e02782dd260c4961a6c4c20bc878d126c69a1fb444312684411a6c2c20278699256c7fa00c87e210183be26042ab0aa83ad1dec37e25685f217a85f61878626153877916dc60e0ba85b6084477b0cd804a101877925cc37e0e5496312d84c1254c3360128406251c0c61d584c503bc38602a80ed188c08e07645bf18885bd16cc61e16c477b1de80c5236c4fe27743a311183a1235c4b61314783101804607482150b5c22208e41df0b580560778435160c386160477b0bc84c518ec1d226545af099838615782a60ab877a1f887ea1f985ae01a81f6088863a1e0477b15782a61f8877a1fa489b02a80bd1e3c03e031478b07f89e91e1c40e15445a30ef894514fc5a214f455b00c800615688f91e0c5be09345cb18e85bd156c03e01186b1094c55a0e0825216885c91dfc51615740570b080551d9c2c21d9477b101832e01181f609c82111ddc4fe112c44a13d460b18386091dbc0ae060813203146331db8631197c336197456f15b84c1028c0a2002477308a8361148c44a148476f18d86151dac50613c47170af84960b4469b12882dd18ac0aa27b458303b889a067456f272861500cc56e1e380321e2876a12d862a1c5838602c876e04487821a683260db85820e585f217a85f6187862615384c2031848e12580421dc45330b085311dbc76a18a871602c869a03585831da878a0cd84b60238582197c0be1d589b918ac032041862a1e0865b03e85120c183b118ac032041856e1e3878a1da84b60df83260db839617c85f618980d616089ba1a6457718e8575174c616130458315b878e1e28496027877d15bc03219783f714184de13883d6051c11e13c412318e85d20bd411f12e83c100cc76a1db814600c810a061871606389720e9850a1e181620568956236827a0a183621de822a1dd40331da878a12d87820df83261a6818602b80321e3836e0e585f217a85f6187862615389ba02f848e125808e1df82c20b8811e05e40331e08962133876a1a680ae061878a0c9837e1db84b619689ae18e857617484fe1e18162056818223589520bd83f600c812215b862a160818927cc4b605f49af02b878a0c984b6184854617889ba1d680be26c848e010808e1dcc77e076833e1dc49630618961157c2b20d083a9051c18624a81461428a11051c7821da876e05187161e2869a0cd818e0e180b203589f2023863a02f855e15389ae187835217a8395284c76e1e181620568915167c5a216745c718385c5283c04203149e712884dd258c76e13d89e6112816225841471db80fa03f831206184fa05189e62454a0b14683b1281c5020ec4a030ab83a915ec61e15e49ff02f89fb17a89f7187854d27cc54627bc9d202f49eb1118255076c2c20b7405707682d5014c5f617c4007014800601549e7056844a1e149e311483c1277c44a13b444311083c1173c3220af85cd276c5f217d8599275c42a13849d302380d5256c32a0e548b30af83160b489ce26c45cf0b480be173863615248a301a808515ac5f615a489f17c85f6189489b157863a16447b70cf82d91d9c1da0b6475b0cd80c51d5c6261c8c5f615543cb0f284091c7c3020e845a717785a5091c2460d8471b0908361162c58a062462318e861115cc1ca0d84537031852714d85590f9c52615c402307180220f981ed14cc33e0b7411f00883e6047452f0ce83ad0fbc63a157426b0fb852e227826a228452f0a1827a22643ef0a3827e09c88b1009c0260fb812111bc7ba1ed84961ea446b0f384a9104c19e186861e16543a30e884ed100c4021c6875a0ff8755030c622189852e14c85b615582120bb80c1103c60e16d440310087220fe871d100c40210187650efc4120ef840d096c29a08a8259118c46211b846a25f4463256846225749cf17989cb18d85cd271c1fe08a829609642630a781fe09849c30aa83a926fc3860cd80aa03d80c6157863a151442f10b83c126ec33613049b706389ad26cc37e0c583660e549af02c80ed08dc36a0a0823526ac37e0a4832a0e749a70da837e0a0838f0ca838d) (q (packedGroup 6 0x73808e02784ee2268701073c2820de832625c85ea27d854e17985420b684b6130849611385f219481ce1c0444f1ea866207342db0b686dd008c33e00842db02a865d073c2c208c80de0d8805a087822e08d81ce0b882da129830211384f9197c61e1e445df0fc871223189a617885ea15d854e27d888a0c984b6183876e1ee41df139833e07741eb22689fa16e40e317780e207a456b14084350d6c35a25b43a702a857e15d872215a85921d680f601e819d0d6c91e0e989650d3c34e0d645c70cd85c518cc50213c44d718c84d5038c096038465b0748406265452313c852213e46430ec830213c463f03580da005806118dc3420a783ad18bc37a07482cd0bfc2fe0eb46230ce809e07644670ff83fa1a744631188465187c3361e342130cd82110bac3360ba460f0cd88d5173c336173456f0cd856d180c33a0b645ff043865917dc60a11e41c7071809e0b645db249819a24545d302780d50b1c1ca0b1836113bc32613b411b05980d5009c11a009413704580d5049c13600c403b00e8125171c0aa25144eb0658115119c97a255846625d44730c9839e11c85ed0f8c3da0f884e9159c53e17e45630ce83b10e0c32a0a280420e789fa17341fb13881fa137422715389f60e040570cf80561d9848e023822514ac11a060447318284710d5c56617185620e18355085c3360fe80420318786085435701a81f614a8356093447711584f502fc33602f43bb0cd841d0e0c33613685d202f422712d8475007c01600782d907ec4260e0402b0d5822208981220ee802a07e45bb0ca897116ac36616a45b304180d50e4c3660c582820e4400b02d800915bc31e0cb86e90c1c3b20c180f90b3c49615b82cd169c4b611f457327f89a5143c0ae02f450712585d9120c2a60ed447f0c784960dd85d911dc0ae19742af0ab83b5110c3420ec41e30a48399026c1e20268481105c49613040bb086811208680ba0fcc3f214184e20f5876a0c2857204740bb08680ba10583f61b1441704184161cf873a1d2860207585fd105c4160fd8855105c47e21283f71438449075c44222789b102ec21a04485f607580ba1b0880a1f48042105885902ec21a07580ba17d84760fc848e0fd884e20187ce01082110fdc3f626c40bb02e85f61b0884621781d620287d2010885a12fc49608443970c4810102ec1d617d839602e86b21af86ce0fe89b212585ea15384be0b4c4b61aa40bb07580ba21488060db877a00c40bb08681d604189b217a854e16c89f602e82d21cb40bb0a480b9107c042105c3fa0ba43971b2821a21a884e0dd83950fdc5ea15383f2123841d075c1d60fd82190b4c3660a480aa0b443f710586760fd4417105847719183f5105c41611d84b319c83f511dc9b217a854e107c41e13686660fd441f19f83f5105c48e0fcc50613743970a48395075c1d6211829216e80310b4c03200f838d075c5f6075885e26c87de21a85ea15388d60ff8031075c5f618386c208089b217989ca0a4837618782ce0b4800e17b860a17a854e190863e1b2803205583fe11d84be11e84160fc84b2108841e0ee85a6075461f12586c9183c21a17d861e041873e02a860e2168032186c03e18686261c880c5187c9b217a854e08685f611f86021258032186c3fe132460f12588590e5c39600c460304187450e5c03e0e3839602a85ff041872517dc5f61af832a21145f70c883161b0447f02a834711f834517cc03e0e545bb1af88521f3884600f836e0e5444f11383c1095c06a16e41ef07b80dd07fc1fe095435b0d68239109c42604745df00781e916ac5aa0b44243040806f01b800902ec04202e40d30b083620b680d20078242018425302a806a09480bd176c56e0b4439327f839107bc01e07b40eb27d80e90acc2b20d083ad013c09e037403700d804d170c5c6159443713884de0f584350bac5ce1d588d503ac56217080e9084c5ce1d584d902ec32a0fe821608482ee0ba80ba0b284bd175c41a11c45d31238621173c0ae03145bb07d824d16bc01207a45ab27285e625c44c70f881ed030c0c2131458708a82550bcc32212583760b485ce27282f2174455b0d7824d13bc366125839227382d1008c2e20088179110c49613643a303189f617a839d0e0c44213b40eb0e080e9077c2c207740c30cc80c10c6c31a0e842a30d988b104cc2a21e2402704c802503cc38603c439f0df839d075c1c2075424f0e0824d0b4c2be0b442cf0af82cd0e6c37e0e640f70e180f5155c62e161453b183853914ac61e14a454f1878619150c63616e41fb17781f914dc60215043bb17f83b90bdc5da0bd452b17582f507ec5aa07e400314a80010e4c37e0e440570cf8055136c4b626e449b0e189b5120c2c21ed41e707181e50b8c2c20b842db0b082d908bc1ca08b41eb07181e907bc1c607b42ab0d082a909bc342270421b086826d0e8c27e1e0421b1ab80321fe821a00f82de001850a23c850a00f82de1f8810a1ca80aa16b89520ea890212b82720e887e9) (packedGroup 6 0xb801d026c09a07485d202a80d602382f202f887622d89f60638596076c15a06741d31b484b617486f603581cf023847d06fc9e213e41bb0c981b106dc29a0bf858506cc36e25c41af01a832e12d818e02c835603d41ab14282ad05dc27a0a386e5026c38a001404702c89f1007c22e0d840070018046012801e02681761df864e00a409b007809a05dc23215a409b012801e140802e05d84b6137848e02641a312783c105dc64a00a409b02686b9007c04a00786cd04ec3420a783a9026c32e05d85be130401f007809a0128139053c412130413b1af86c61aa831e0a184b604e401f0b7801d026c01e0268232053419b05681a1053c09e053401f086804a00786b215b81aa05a819906ac4961af419b06687021b784b618b419b056827e10883fa11e8606153832e132401f08c801d05dc27e0888255012c23201282de15a804a0b7821a0cd823205d8286056815610e81361f784220d681421f384fa12b813905dc21a01282de05587d504dc09e17c404b08c804a0b1802a15a404b08680aa08c801e012815a03387c204d87cd012c232007821a05a833608c817613e84ae012819a222404b02a8049066c87218b887d05dc45605082b609a822e0d888de239819a238416b1428449055c0aa12d804b0638049053c062037413b0dc8422125850613082ca02386160378542016834d007c09e037833a007813904dc2860748215033c0aa12d818e03880cb165819d024c0c617185b6154402f14284460a984821c783a9000c02e03280ce000853602440471b0804602a800603987d212d818e05f857e1c8813602f40e315e817d012c3a605f40230278021011c006086402b13f81cd008c4a60764007012802200a800605380461468112282834211684661684047012802200a814e001845a04482321c1851211086f203883be011414f053816a044851a24a414f044851211081a9011c3fa18e4007044823205d814e0018a0a146834205580461c081b21bb4047146811206d4007044871214782b20ed86f21a9800612284060118905053c176044814e282851a0d0800606d81ae0b688f106dc3b612184e1053c0aa05d814e04481b623087ba00f861e154840e14e831a22b834218d83ae22e826622841b7044851e0ac81ab00181ae06a41b31a883be19641af00f88f106ac7a201088f105dc51204481b905cc00623c41570f881e500ac04a055802a05a870d00ac156065802a012816a1ec83fe00f82ea221416b04681aa05a84dd055c172055819600a845a08c863e06b843505cc1b2008816706580b9055c04a2174023008848e18880221238156139804a065802a008848e1c383360278532221841e22a4157008848e08c809e0b885320df81ed008c02204485d104ec33a07684c61804023027819600a804a08c80d6008870e0cd80aa18687b1008c02206a89e5008c4a2008404b01280c30448512190404b030813a12581be01284221bf87a60ff80aa0a085520a1815617d415f0c7871504ec1be0128166108845a133823205b843a26240c302781bd012c08e133819600a811202781b60ae80c2125846e1c0887e12d85120ed8442099804a22940c3057809e065802a05d81b6044823205c8512110894e0ef80e2267899a001890a04e820e1e7404b101804a03041b7065802a044851e0ac809e00181b612586be23c804200f879906dc19600a851e0448176252415f0278176065802a057851226484962124177065802a044817606d415f065802a044851e057423701a824d06fc1be08d41b714481b50aec31e0cd870108dc38e0da84ce065823200a842203582360ae81aa0f1843a26842bb08d819600a84220da82320ae817a26384ce0f784310aec236035819600a84220e3836a08c81ae0e4898a257849605587a508dc16a0e384ce08d819600a8422263838e13382320da8236035819600a842206b846a11883da11582b90f6c95e25f845e26143c712586fe1e983fe00f82ea21e439313384390e3c23217c437f0f583da0b8436b065845a00a81bf04480d5057c15e06f42cb13584c10a0c61e1e942370f584a9073c4e210984f100ac3f6073839222586e200a836a223877a1e5402b073839222583261b8886e00a808e13b402b02b84b608083260da837e1a1868a25c85e217985ea0a084ee150854e0e3860e13683c6123853222482be12482ca04883ea00a80de01682350e4c3921a38573041840316c837b02583790e4c39216c84020238326027870213bc0ae15c4403027887d0e4c5b2025840202381060e486520de439302b8391100c1061a0837b00280f9073c1ce1b8875222589a617a89f60c9889a04dc08e04d41cf073874e1d88696177837a02b833625c81d617a875e153860e089833e10041cf073870a17784ee023809e0bc88bd13bc88208c84ee17cc0de0b0836208b806200784560c084f913bc33622f84be00f87ad113c362115822d0b6c0421e7402300881d9073c5de0de832625c85ea27d8282))) (q (q (packedGroup 6 0xd821a04485fe144804a213873a0ed86be001881e0a680ea20c403700988461af80761ce816a212884e05680ce1f340271f3803608686be02b832a02180121dd884e21284b606d85e217a85fa15d854e27d859e18380c6066802616240871af832a06c85ea27d825e00c403700d873a19c857100ec08600c4037213803a00d81ae086403712c801206e85ea27d86be00d87cd00ec12a027803904ac21a08c80121dd80ca21241270b08771009c3e600941230cf824d047c27a073400b0028101043c0f210b81a2139410b12d814d038c0ae03840ff002824103dc4fe07e40530638051032c32606d89da076403b00c80f20fd803a24c840a0f480fd00ec0f203d891a0fd80ca244813e00e88e903fc90e03d891a03c83f60fc812624c840a0f283ce24d893a00484d224b40f724f81a624940cb04a812e24380ca24c40f311484ba13e40830a4808226a40ef0a48479009c02606040cb0f48409026c2c20d84053056809a0678352166805207840b3115807208840930658186085408700f8085022c48e084407f0c9815100bc02e01dc10a03e4047042830500bc0ee04480f2004809203d838a00b86c601186b600186c9011c516275402f086818e0e2804600180761df851600b88da0c08a0220680ea20040770e2808a140826e203804203a89be06f8839011c04601d88621df881101dc0b206380ca083854615283ee1508156126807601f83520d784e2106823a20a842a21840f70e287d614587da00189d61f14093086838a03d800603f86aa1f180921f0850209b40ff086818e02c815a07080e3038859503dc45a05687da02c818e1b280ca204850209b8569032c0420cc80ca03140f3047801103bc01203b8692140838a1b2800608d86b503bc04a080850205c408b218800620940471458861004c7de004804621a4013004886900dc26a00c40131b3801221780ae0e0881600d8852015833e20b89a608985e900dc6ce004885e02b8345004c10a1b3886a0cd84b602b804a08383ba010852621982ea00d808a0bd81f621082a6004408b14288c900dc50a234401314b820207c820a08188ee25085ae00480360964047011874a02280fe03c408b1b3874a02a885e02785d221489b217a89f61878031011c6ce1d2819602280ee011408b08680aa0cd885e0598047011808903cc6ce01280ef024816a219408b20580aa02283ee03d806601a88421158262217832a03b889a02789d1022c81616485e2022885e26a89a603c886604c882d022c816012808a03fc112086408b067815a0b78865012c04a03e872e043821a204812202240fb03e831205280fd012c04a0d0810e28182aa07f838a058886a00181ee1d241630d082aa07f821a056845a10e83ae0998422058835907fc21a20a808a1cc81ef03e830e0c4844e13e404b04382b20aa882601281ee1d0404b1b1804a21841ef19e8245043c10e0d0851207b410f1ac866e07f810e1cb41ff14480aa08a88160e28812001880207f880e158880609cc49607ac1ea00c422b0e288120018802282851a0be822903ac06a09c81f602a80ea083426b0ca825f02b878d04cc132210425727e850d024c0aa0cd83fa0a3804202440e312d80e108cc4ce08c424f02b8225054c49616a40870548085092c0820e641bf019845606f400f010800d091c10a0de80d5032c9f603242372338229047c656047410f043840107fc51e0ab411f07f850213883d6047863106fc29a06f4233027808908ac0da09184e1088c39613e42171768921083c33228341730108171020c566020414b05284f907fc50213741ab271806605681a907bc1120ec41eb0cd8619074c31e12f41ab020805a06a40f301a8276074839e0d4834a0b980f21708235079c45613e41d309d839a07385e1013c04e039838a13a40ef15189f60fb85ea03b404f01380b903bc5ba0d480ed046c32a04641cf17283ee01a80f603c82ee15641cb02a80f5006c01a01841c3063819d06fc22a09741b70a4839d05dc15a1f5409f039838a0278115059c28a01083a1027c09e04d8165027c166013c2c2013836212981ca05d404f0b0804e027871a0b841ab08a829606a824a10f85d506ac22a0a581fd04cc22a04c417704781bd057c42e139415702c818e03d4123281830218c411b0db81e902fc31e105409b06380b2160408b022811a249408b000804706387dd003c28a0224003026800e01186da00085d21bf404702a812206380d602380be1518576011412317481d221e400f003832606c85e6272836e174812205586d5048c0021af400f0c981b217a89f618a400312583760c782be0e184b606380b225882ce11f8612070800e0fb8576048849a03d852a0004157274815d026c09a06a809a174817605581d202a815a035808e02f89f6165819e06bc18e1f34157074815621f417707381b60aa817606b80d602382d211f41af1b586ea06b86f9073c7021b780d612d81cd06dc45606d41d327482f1026c09a14288ce) (packedGroup 5 0xb1800e086808e0a8848e13784e613f841a1b286c60a4815a11c809610f806e088400f006800b00280061b2400b0028006000809e003821a0fc802e004400f1aa800208c80121dd80521b1400b1a48007000838a00c8006045800e08680f2002830212b801600480d618f816e0b1815d005c0ae000832a06c85e217a857627d817e143818e023874603481d6009400b000838a00c8006045821a13e8142024400700380020ca80b20b18006007814a13e8102002830e02d802a0058026023825626c401f02c82c60c2810e007400700c821a000832a00481b217a85fa27d8005005c0de017844d001c53e001400f000803600487761f589aa00c821a00387da03285fa167819a03981921638556062400f000803600487761f589aa17b860a17e853e0a4803208681760e2872604580da035805a0058082003806a1f087ca06a806100dc032086800200d872608c87d900dc0020ca81b217e853e17a89f600c8006086402313380020e2852203c830212b83c202f8022009403306580020ca803600c810602e87260fc80121d181b20e085ea048872d00cc03a0fc8032004403b00d80fa1d14037065800200d80ba013813500dc9d20fc8012046800100cc00200bc0d6023807e1748025001c032000826a00f80c60298102019807200e82761f240030158002011800608680421428076021802e00d84961d087d606381d2136804a184807a0fb81c9021c00200b804600d849601d80861c980ae07a4087000804602a802e09c8035011c002001821a010850a01d86ca1d1886205680aa1f6818e067859215d811e05f883e12b81e5010c0020118056000802e021874600d84960dd872616984da023861618980de150872201685ce010872e0d0855e09b813a0ea87421cc873609982d5021c002015802e0b1847613c81460c0830a00784f600883aa0d8843e0098266087823e0c880de02382f2094883d015c00201d8692001821a00086aa063802e1b2803612584b60c7814e05a815a1b1400703080031b08002001873e006c10603e4007216819600180ba02140072168006208812620d80ea20280561f440030868002006873d021c5d20fc80d6009801202382f1006c85a19d85721f480fe02580de017801a00c818600f808a05e402b02680a208b805e037400300087d206386c219d802a2168856076818e03840030398196004885a0458001012c02e0cd8036125810900dc0260ce81c603c80220f040270098846)) (q (packedGroup 2 0x3821a00180020b1800a00980f61b286c60c9815a06d85ee1828016139841a03b81de119401700284a2009400b002800226c85ea153831600186ca25886a9002c002002800e00580de0168366086800612384de13984fe10686ca1b18292056824a11c806610f8221005c002001800a) (packedGroup 0 0x61b28006191800a004800e00081ba17a854e008400b))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10948 : (runProg 5 (evenMask 217) (s10948,get4 s10948 0) p10948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h8 h16 h22 h28 h29 h64 h76 h78 h84 h87 h90 h93 h110 h124
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zc 11 (by decide)
  have Xab:=zc 4 (by decide)
  have Xac:=zs 35 (by decide)
  have Xae:=zu 37 1 [36,33,5] (by decide)
  have Xag:=zu 39 0 [37,47,7] (by decide)
  have Xak:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Xal:=zl 35 0 [34,39,43,51,3] (by decide)
  have Xan:=zl 38 0 [39,36,46,54,6] (by decide)
  have Xap:=zu 39 0 [47,55,7] (by decide)
  have Xaq:=zl 47 0 [46,45,43,39,15] (by decide)
  have Xar:=zu 33 0 [35,37,41] (by decide)
  have Xas:=zl 41 0 [40,43,45,57,9] (by decide)
  have Xaw:=zl 38 1 [39,34,46,54,6] (by decide)
  have Xax:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Xay:=zu 39 1 [38,35,55] (by decide)
  have Xaz:=zu 47 1 [43,63,15] (by decide)
  have XaA:=zu 33 1 [35,41,1] (by decide)
  have XaB:=zl 41 1 [40,45,33,57,9] (by decide)
  have XaD:=zc 10 (by decide)
  have XaE:=zs 37 (by decide)
  have XaG:=zu 39 0 [38,35,7] (by decide)
  have XaI:=zl 31 1 [30,29,27,23,15] (by decide)
  have XaJ:=zu 39 1 [35,47,55] (by decide)
  have XaK:=zl 47 1 [46,45,43,63,15] (by decide)
  have XaL:=zs 34 (by decide)
  have XaO:=zu 35 0 [34,33,51] (by decide)
  have XaQ:=zu 37 1 [36,53,5] (by decide)
  have XaR:=zu 39 0 [37,55,7] (by decide)
  have XaW:=zl 35 0 [33,39,43,51,3] (by decide)
  have XaY:=zl 38 1 [39,36,34,46,54] (by decide)
  have Xba:=zu 39 1 [38,37,35] (by decide)
  have Xbb:=zl 47 0 [46,45,43,63,15] (by decide)
  have Xbc:=zl 33 0 [32,35,37,49,1] (by decide)
  have Xbd:=zl 41 1 [40,43,45,33,57] (by decide)
  have Xbh:=zs 39 (by decide)
  have Xbj:=zu 31 1 [27,23,63] (by decide)
  have Xbk:=zu 39 1 [38,47,55] (by decide)
  have Xbl:=zu 47 1 [39,63,15] (by decide)
  have Xbm:=zl 33 1 [32,35,37,41,49] (by decide)
  have Xbp:=zl 37 0 [36,39,33,45,5] (by decide)
  have Xbr:=zu 39 0 [38,47,7] (by decide)
  have Xbt:=zl 31 1 [30,29,27,15,63] (by decide)
  have Xbu:=zl 39 1 [38,37,35,55,7] (by decide)
  have Xbv:=zl 47 1 [46,45,39,63,15] (by decide)
  have Xbx:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Xbz:=zu 35 0 [34,39,51] (by decide)
  have XbB:=zl 37 1 [36,39,45,53,5] (by decide)
  have XbD:=zu 39 0 [35,47,7] (by decide)
  have XbE:=zs 47 (by decide)
  have XbG:=zu 41 0 [33,57,9] (by decide)
  have XbI:=zu 35 1 [39,51,3] (by decide)
  have XbK:=zl 38 1 [39,36,34,46,6] (by decide)
  have XbM:=zu 39 1 [38,37,47] (by decide)
  have XbN:=zl 47 0 [46,45,39,63,15] (by decide)
  have XbO:=zu 33 1 [35,37,41] (by decide)
  have XbP:=zl 41 1 [40,43,45,33,9] (by decide)
  have XbT:=zu 39 0 [38,37,7] (by decide)
  have XbV:=zu 31 1 [27,15,63] (by decide)
  have XbW:=zu 39 1 [37,35,47] (by decide)
  have XbX:=zl 47 1 [46,45,43,39,63] (by decide)
  have XbY:=zl 33 1 [32,35,37,41,1] (by decide)
  have Xcb:=zl 37 0 [36,39,45,53,5] (by decide)
  have Xcd:=zu 39 0 [38,55,7] (by decide)
  have Xcf:=zl 31 1 [30,29,23,15,63] (by decide)
  have Xcg:=zl 39 1 [38,37,47,55,7] (by decide)
  have Xch:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Xci:=zl 34 0 [35,32,38,50,2] (by decide)
  have Xck:=zu 51 0 [55,59,35] (by decide)
  have Xcl:=zu 35 0 [33,51,3] (by decide)
  have Xcm:=zc 9 (by decide)
  have Xco:=zl 38 0 [39,36,34,46,6] (by decide)
  have Xcq:=zu 39 0 [35,55,7] (by decide)
  have Xcr:=zl 47 0 [46,45,43,39,63] (by decide)
  have Xcs:=zs 33 (by decide)
  have Xct:=zl 41 0 [40,43,45,33,57] (by decide)
  have Xcv:=zs 36 (by decide)
  have Xcx:=zl 38 1 [39,36,46,54,6] (by decide)
  have Xcz:=zu 39 1 [38,35,47] (by decide)
  have XcA:=zl 47 0 [46,43,39,63,15] (by decide)
  have XcB:=zu 33 1 [35,41,49] (by decide)
  have XcC:=zl 41 1 [40,43,45,57,9] (by decide)
  have XcE:=zl 36 1 [37,38,32,52,4] (by decide)
  have XcG:=zu 39 0 [38,35,47] (by decide)
  have XcI:=zu 31 1 [23,15,63] (by decide)
  have XcJ:=zu 39 1 [37,47,55] (by decide)
  have XcK:=zl 47 1 [46,45,43,39,15] (by decide)
  have XcL:=zl 33 1 [32,35,37,49,1] (by decide)
  have XcO:=zu 37 1 [36,39,5] (by decide)
  have XcQ:=zu 39 0 [37,35,7] (by decide)
  have XcS:=zl 31 1 [29,27,23,15,63] (by decide)
  have XcX:=zu 51 0 [55,59,19] (by decide)
  have XcY:=zc 5 (by decide)
  have XcZ:=zc 3 (by decide)
  have Xda:=zl 26 0 [27,24,18,10,58] (by decide)
  have Xdb:=zu 23 0 [19,31,7] (by decide)
  have Xdc:=zl 23 1 [21,19,31,7,55] (by decide)
  have Xdd:=zu 25 1 [27,17,9] (by decide)
  have Xde:=zu 22 1 [23,6,54] (by decide)
  have Xdf:=zl 27 1 [26,31,19,11,59] (by decide)
  have Xdg:=zu 23 0 [19,7,55] (by decide)
  have Xdh:=zs 31 (by decide)
  have Xdi:=zc 2 (by decide)
  have Xdj:=zu 25 1 [24,27,9] (by decide)
  have Xdk:=zu 25 1 [27,9,57] (by decide)
  have Xdl:=zu 22 1 [20,6,54] (by decide)
  have Xdm:=zl 29 0 [28,25,21,13,61] (by decide)
  have Xdn:=zu 23 0 [31,7,55] (by decide)
  have Xdo:=zu 31 0 [30,29,23] (by decide)
  have Xdp:=zc 0 (by decide)
  have Xdq:=zu 25 1 [24,27,57] (by decide)
  have Xdr:=zl 25 1 [27,29,17,9,57] (by decide)
  have Xds:=zs 23 (by decide)
  have Xdt:=zu 30 0 [31,26,14] (by decide)
  have Xdu:=zu 23 1 [22,31,55] (by decide)
  have Xdv:=zl 31 0 [30,27,23,15,63] (by decide)
  have Xdw:=zc 1 (by decide)
  have Xdx:=zu 25 1 [24,9,57] (by decide)
  have Xdy:=zl 26 0 [27,24,30,10,58] (by decide)
  have Xdz:=zl 28 1 [29,30,24,12,60] (by decide)
  have XdA:=zl 28 1 [29,30,20,12,60] (by decide)
  have XdB:=zs 24 (by decide)
  have XdC:=zu 24 1 [25,26,28] (by decide)
  have XdD:=zu 24 1 [25,28,8] (by decide)
  have XdE:=zu 24 1 [25,28,56] (by decide)
  have XdF:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have XdG:=zu 51 0 [55,35,19] (by decide)
  have XdH:=zl 14 1 [12,10,6,30,46] (by decide)
  have XdI:=zu 3 0 [7,11,35] (by decide)
  have XdJ:=zu 22 1 [23,20,54] (by decide)
  have XdK:=zb 9 3 (by decide)
  have XdL:=zl 7 0 [6,5,15,23,39] (by decide)
  have XdM:=zu 55 1 [54,53,39] (by decide)
  have XdN:=zb 29 0 (by decide)
  have XdO:=zl 11 0 [10,9,3,27,43] (by decide)
  have XdP:=zl 59 0 [58,57,63,43,27] (by decide)
  have XdQ:=zb 38 2 (by decide)
  have XdS:=zl 51 1 [49,55,59,35,19] (by decide)
  have XdT:=zu 15 1 [13,31,47] (by decide)
  have XdU:=zl 3 1 [2,7,11,19,35] (by decide)
  have XdV:=zb 11 3 (by decide)
  have XdW:=zl 9 0 [8,11,13,1,25] (by decide)
  have XdX:=zu 57 0 [56,59,41] (by decide)
  have XdY:=zb 31 0 (by decide)
  have XdZ:=zl 13 1 [12,15,9,5,45] (by decide)
  have Xea:=zu 61 0 [57,53,29] (by decide)
  have Xeb:=zb 42 0 (by decide)
  have Xed:=zu 53 0 [55,61,37] (by decide)
  have Xee:=zl 18 0 [19,16,22,2,50] (by decide)
  have Xef:=zl 63 1 [61,59,55,47,31] (by decide)
  have Xeg:=zl 5 1 [4,7,1,21,37] (by decide)
  have Xeh:=zu 55 0 [53,51,39] (by decide)
  have Xei:=zb 14 2 (by decide)
  have Xej:=zu 9 1 [1,25,41] (by decide)
  have Xek:=zu 57 1 [61,41,25] (by decide)
  have Xel:=zl 13 1 [15,9,5,29,45] (by decide)
  have Xem:=zl 61 1 [60,63,53,45,29] (by decide)
  have Xen:=zb 47 0 (by decide)
  have Xep:=zl 53 1 [52,55,49,61,37] (by decide)
  have Xeq:=zu 19 0 [18,3,51] (by decide)
  have Xer:=zu 6 1 [14,22,38] (by decide)
  have Xes:=zl 55 0 [54,53,63,39,23] (by decide)
  have Xet:=zb 18 2 (by decide)
  have Xew:=zb 35 2 (by decide)
  have Xex:=zl 14 0 [15,12,6,30,46] (by decide)
  have Xez:=zu 51 0 [59,35,19] (by decide)
  have XeA:=zu 15 1 [14,13,31] (by decide)
  have XeB:=zu 3 0 [7,19,35] (by decide)
  have XeC:=zb 11 0 (by decide)
  have XeD:=zl 7 0 [6,3,15,23,39] (by decide)
  have XeE:=zu 55 1 [53,39,23] (by decide)
  have XeF:=zb 29 1 (by decide)
  have XeG:=zl 11 0 [10,15,3,27,43] (by decide)
  have XeH:=zl 59 0 [58,63,51,43,27] (by decide)
  have XeI:=zb 38 3 (by decide)
  have XeL:=zl 15 1 [14,11,7,31,47] (by decide)
  have XeM:=zu 63 1 [61,55,47] (by decide)
  have XeN:=zl 3 1 [1,7,11,19,35] (by decide)
  have XeO:=zb 11 4 (by decide)
  have XeP:=zu 9 1 [13,1,25] (by decide)
  have XeQ:=zu 57 0 [59,61,41] (by decide)
  have XeR:=zb 31 2 (by decide)
  have XeS:=zl 13 1 [12,15,9,29,45] (by decide)
  have XeT:=zl 61 0 [60,63,57,53,45] (by decide)
  have XeU:=zb 42 2 (by decide)
  have XeW:=zu 53 1 [55,49,61] (by decide)
  have XeX:=zl 18 1 [19,16,26,2,50] (by decide)
  have XeY:=zs 6 (by decide)
  have XeZ:=zu 55 0 [53,51,23] (by decide)
  have Xfa:=zb 14 3 (by decide)
  have Xfb:=zs 10 (by decide)
  have Xfc:=zu 57 1 [49,41,25] (by decide)
  have Xfd:=zb 33 4 (by decide)
  have Xfe:=zs 14 (by decide)
  have Xff:=zl 61 1 [60,57,53,45,29] (by decide)
  have Xfg:=zb 47 1 (by decide)
  have Xfi:=zl 53 1 [52,55,49,37,21] (by decide)
  have Xfj:=zu 19 0 [17,23,51] (by decide)
  have Xfk:=zu 7 0 [6,5,23] (by decide)
  have Xfl:=zl 55 0 [54,51,63,39,23] (by decide)
  have Xfm:=zb 26 0 (by decide)
  have Xfp:=zb 35 3 (by decide)
  have Xfq:=zl 14 0 [15,10,6,30,46] (by decide)
  have Xfr:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xfs:=zl 51 1 [50,49,55,59,19] (by decide)
  have Xft:=zu 15 1 [14,13,47] (by decide)
  have Xfu:=zu 3 0 [11,19,35] (by decide)
  have Xfv:=zb 11 1 (by decide)
  have Xfw:=zl 7 0 [5,3,15,23,39] (by decide)
  have Xfx:=zu 55 1 [51,39,23] (by decide)
  have Xfy:=zb 29 2 (by decide)
  have XfA:=zl 59 0 [57,63,51,43,27] (by decide)
  have XfB:=zb 38 5 (by decide)
  have XfD:=zs 53 (by decide)
  have XfF:=zu 63 1 [61,47,31] (by decide)
  have XfG:=zs 5 (by decide)
  have XfH:=zs 55 (by decide)
  have XfI:=zb 11 5 (by decide)
  have XfJ:=zu 9 1 [13,1,41] (by decide)
  have XfK:=zb 31 4 (by decide)
  have XfL:=zl 13 1 [12,15,5,29,45] (by decide)
  have XfM:=zb 42 5 (by decide)
  have XfO:=zu 53 1 [55,61,37] (by decide)
  have XfP:=zu 19 0 [18,17,23] (by decide)
  have XfQ:=zb 0 3 (by decide)
  have XfR:=zu 6 0 [7,14,38] (by decide)
  have XfS:=zu 55 0 [53,39,23] (by decide)
  have XfT:=zb 14 4 (by decide)
  have XfV:=zl 57 1 [56,59,61,49,41] (by decide)
  have XfW:=zb 34 4 (by decide)
  have XfX:=zl 14 0 [15,12,10,6,46] (by decide)
  have XfY:=zl 61 1 [63,57,53,45,29] (by decide)
  have Xga:=zl 53 1 [52,55,61,37,21] (by decide)
  have Xgb:=zu 19 0 [17,3,51] (by decide)
  have Xgc:=zb 7 3 (by decide)
  have Xgd:=zu 7 0 [6,3,23] (by decide)
  have Xge:=zl 55 0 [53,51,63,39,23] (by decide)
  have Xgf:=zb 26 2 (by decide)
  have Xgg:=zl 11 0 [10,9,15,3,43] (by decide)
  have Xgh:=zb 37 1 (by decide)
  have Xgi:=zl 14 1 [15,12,10,30,46] (by decide)
  have Xgk:=zl 51 1 [50,55,59,35,19] (by decide)
  have Xgl:=zu 15 1 [14,31,47] (by decide)
  have Xgm:=zl 3 1 [2,1,7,11,35] (by decide)
  have Xgn:=zb 11 2 (by decide)
  have Xgo:=zs 9 (by decide)
  have Xgp:=zs 57 (by decide)
  have Xgr:=zs 61 (by decide)
  have Xgs:=zb 41 1 (by decide)
  have Xgu:=zu 53 0 [55,49,61] (by decide)
  have Xgv:=zl 17 1 [16,19,21,1,49] (by decide)
  have Xgw:=zu 63 1 [55,47,31] (by decide)
  have Xgx:=zu 5 1 [1,13,37] (by decide)
  have Xgy:=zu 55 0 [54,51,23] (by decide)
  have Xgz:=zb 14 0 (by decide)
  have XgA:=zu 9 1 [13,25,41] (by decide)
  have XgB:=zu 57 1 [61,49,25] (by decide)
  have XgC:=zb 31 5 (by decide)
  have XgD:=zl 13 1 [12,9,5,29,45] (by decide)
  have XgE:=zl 61 1 [60,63,57,45,29] (by decide)
  have XgG:=zu 19 0 [18,23,51] (by decide)
  have XgH:=zu 6 1 [2,14,22] (by decide)
  have XgI:=zu 55 0 [51,39,23] (by decide)
  have XgJ:=zb 18 0 (by decide)
  have XgL:=zs 58 (by decide)
  have XgM:=zb 35 0 (by decide)
  have XgN:=zl 14 0 [15,12,10,30,46] (by decide)
  have XgO:=zu 3 0 [7,11,19] (by decide)
  have XgP:=zs 54 (by decide)
  have XgQ:=zu 19 0 [23,3,51] (by decide)
  have XgR:=zb 7 5 (by decide)
  have XgS:=zu 7 0 [6,23,39] (by decide)
  have XgT:=zu 55 1 [54,53,51] (by decide)
  have XgU:=zb 26 4 (by decide)
  have XgV:=zl 11 0 [10,9,15,27,43] (by decide)
  have XgW:=zl 59 0 [58,57,63,51,43] (by decide)
  have XgX:=zb 38 0 (by decide)
  have XgY:=zl 14 1 [15,12,6,30,46] (by decide)
  have XgZ:=zu 20 1 [21,22,28] (by decide)
  have Xha:=zu 20 1 [22,28,4] (by decide)
  have Xhb:=zu 20 1 [22,28,52] (by decide)
  have Xhc:=zl 43 1 [41,47,35,59,11] (by decide)
  have Xhd:=zu 39 0 [38,37,55] (by decide)
  have Xhe:=zu 54 0 [55,52,38] (by decide)
  have Xhf:=zs 26 (by decide)
  have Xhh:=zu 57 0 [56,59,61] (by decide)
  have Xhi:=zl 63 1 [62,61,59,55,47] (by decide)
  have Xhj:=zu 35 1 [39,43,3] (by decide)
  have Xhk:=zl 50 1 [51,54,58,34,18] (by decide)
  have Xhl:=zb 23 1 (by decide)
  have Xhm:=zu 22 1 [18,6,54] (by decide)
  have Xhn:=zu 55 0 [54,53,51] (by decide)
  have Xho:=zu 26 1 [24,18,10] (by decide)
  have Xhs:=zb 29 5 (by decide)
  have Xht:=zl 39 1 [37,35,47,55,7] (by decide)
  have Xhu:=zl 29 0 [28,31,25,21,61] (by decide)
  have Xhy:=zb 9 4 (by decide)
  have XhA:=zu 24 1 [28,8,56] (by decide)
  have XhB:=zu 30 1 [28,26,14] (by decide)
  have XhC:=zu 61 1 [60,57,53] (by decide)
  have XhD:=zl 35 0 [34,33,39,43,51] (by decide)
  have XhE:=zb 17 3 (by decide)
  have XhF:=zl 38 0 [39,36,34,46,54] (by decide)
  have XhG:=zu 22 1 [23,18,54] (by decide)
  have XhH:=zu 39 0 [38,47,55] (by decide)
  have XhI:=zu 54 0 [50,62,38] (by decide)
  have XhK:=zl 47 1 [46,43,39,63,15] (by decide)
  have XhL:=zl 63 1 [62,59,55,47,31] (by decide)
  have XhM:=zl 35 1 [34,33,39,43,3] (by decide)
  have XhN:=zu 51 0 [49,55,59] (by decide)
  have XhO:=zb 24 1 (by decide)
  have XhP:=zl 22 1 [23,20,18,6,54] (by decide)
  have XhQ:=zl 26 1 [27,24,30,10,58] (by decide)
  have XhT:=zb 5 2 (by decide)
  have XhU:=zl 24 0 [25,26,28,16,8] (by decide)
  have XhV:=zu 55 1 [54,51,23] (by decide)
  have XhW:=zs 30 (by decide)
  have XhY:=zu 60 1 [61,44,28] (by decide)
  have Xib:=zu 37 1 [39,33,53] (by decide)
  have Xic:=zu 53 0 [52,55,37] (by decide)
  have Xid:=zb 35 4 (by decide)
  have Xie:=zu 25 1 [24,17,9] (by decide)
  have Xig:=zl 55 1 [54,53,63,39,23] (by decide)
  have Xii:=zb 18 1 (by decide)
  have Xij:=zl 38 0 [36,34,46,54,6] (by decide)
  have Xik:=zu 53 1 [55,61,21] (by decide)
  have Xil:=zb 41 4 (by decide)
  have Xim:=zu 22 1 [20,18,30] (by decide)
  have Xin:=zu 39 0 [37,35,55] (by decide)
  have Xio:=zu 54 1 [55,52,22] (by decide)
  have Xip:=zu 26 1 [27,24,30] (by decide)
  have Xiq:=zl 57 0 [59,61,49,41,25] (by decide)
  have Xit:=zb 0 1 (by decide)
  have Xiu:=zl 35 1 [33,39,43,51,3] (by decide)
  have Xiv:=zb 24 5 (by decide)
  have Xiw:=zu 39 1 [37,35,55] (by decide)
  have Xix:=zu 28 1 [30,24,20] (by decide)
  have Xiz:=zb 7 1 (by decide)
  have XiA:=zu 37 0 [39,53,5] (by decide)
  have XiC:=zu 24 1 [25,26,8] (by decide)
  have XiD:=zu 55 1 [53,51,63] (by decide)
  have XiE:=zu 30 0 [26,14,62] (by decide)
  have XiF:=zu 61 0 [60,53,29] (by decide)
  have XiG:=zb 14 1 (by decide)
  have XiH:=zl 37 1 [36,39,33,45,53] (by decide)
  have XiI:=zl 53 0 [52,55,49,37,21] (by decide)
  have XiJ:=zb 37 2 (by decide)
  have XiK:=zu 25 1 [27,17,57] (by decide)
  have XiL:=zl 56 0 [57,58,60,40,24] (by decide)
  have XiM:=zu 31 1 [30,27,15] (by decide)
  have XiN:=zl 62 0 [63,60,58,46,30] (by decide)
  have XiO:=zu 35 1 [34,39,3] (by decide)
  have XiQ:=zb 18 5 (by decide)
  have XiR:=zu 53 1 [61,37,21] (by decide)
  have XiS:=zb 42 4 (by decide)
  have XiT:=zu 22 1 [20,30,54] (by decide)
  have XiU:=zu 54 1 [52,38,22] (by decide)
  have XiV:=zu 26 1 [27,30,58] (by decide)
  have XiX:=zl 51 0 [50,49,55,35,19] (by decide)
  have XiY:=zl 39 1 [38,37,35,47,7] (by decide)
  have XiZ:=zl 33 1 [32,37,41,49,1] (by decide)
  have Xja:=zs 49 (by decide)
  have Xjb:=zl 37 0 [36,39,33,53,5] (by decide)
  have Xjd:=zu 24 1 [25,8,56] (by decide)
  have Xje:=zu 41 1 [43,33,57] (by decide)
  have Xjf:=zu 55 1 [53,63,23] (by decide)
  have Xjg:=zu 30 1 [31,26,22] (by decide)
  have Xjh:=zl 61 0 [60,63,57,45,29] (by decide)
  have Xji:=zu 35 0 [33,39,51] (by decide)
  have Xjj:=zb 14 5 (by decide)
  have Xjk:=zl 37 1 [39,33,45,53,5] (by decide)
  have Xjl:=zu 53 1 [52,55,61] (by decide)
  have Xjm:=zl 25 1 [24,27,29,17,57] (by decide)
  have Xjp:=zu 31 1 [27,23,15] (by decide)
  have Xjq:=zu 47 1 [43,39,63] (by decide)
  have Xjr:=zu 35 1 [33,39,3] (by decide)
  have Xjt:=zb 20 3 (by decide)
  have Xju:=zl 38 1 [36,34,46,54,6] (by decide)
  have Xjv:=zb 44 3 (by decide)
  have Xjw:=zu 54 0 [55,50,38] (by decide)
  have Xjx:=zu 26 0 [24,30,18] (by decide)
  have Xjy:=zl 31 1 [30,29,27,23,63] (by decide)
  have Xjz:=zl 63 1 [62,61,59,55,31] (by decide)
  have XjA:=zs 51 (by decide)
  have XjB:=zb 23 2 (by decide)
  have XjC:=zu 22 1 [30,6,54] (by decide)
  have XjD:=zu 55 0 [54,53,39] (by decide)
  have XjE:=zu 26 1 [30,18,58] (by decide)
  have XjG:=zl 33 0 [32,35,41,49,1] (by decide)
  have XjJ:=zl 51 1 [50,49,55,35,19] (by decide)
  have XjK:=zu 23 1 [21,31,55] (by decide)
  have XjL:=zu 55 1 [54,53,23] (by decide)
  have XjM:=zl 29 0 [28,31,25,13,61] (by decide)
  have XjQ:=zu 37 1 [36,33,53] (by decide)
  have XjS:=zb 35 1 (by decide)
  have XjT:=zu 25 1 [24,27,17] (by decide)
  have XjU:=zu 55 1 [63,39,23] (by decide)
  have XjV:=zu 30 1 [28,22,14] (by decide)
  have XjX:=zu 61 1 [63,57,53] (by decide)
  have XjY:=zl 35 0 [34,33,39,43,3] (by decide)
  have XjZ:=zs 50 (by decide)
  have Xka:=zb 17 4 (by decide)
  have Xkb:=zu 53 1 [55,49,37] (by decide)
  have Xkc:=zb 41 0 (by decide)
  have Xkd:=zu 22 1 [23,30,6] (by decide)
  have Xke:=zl 54 0 [55,52,50,62,22] (by decide)
  have Xkg:=zu 57 0 [59,49,41] (by decide)
  have Xkh:=zs 32 (by decide)
  have Xkj:=zl 35 1 [34,33,39,51,3] (by decide)
  have Xkk:=zu 51 0 [49,55,35] (by decide)
  have Xkl:=zb 24 2 (by decide)
  have Xkm:=zl 22 1 [23,20,30,6,54] (by decide)
  have Xkn:=zu 55 0 [54,39,23] (by decide)
  have Xko:=zl 26 1 [24,30,18,10,58] (by decide)
  have Xkr:=zb 5 4 (by decide)
  have Xks:=zu 37 0 [36,33,53] (by decide)
  have Xkt:=zs 52 (by decide)
  have Xku:=zb 31 3 (by decide)
  have Xkv:=zl 24 0 [25,26,28,16,56] (by decide)
  have Xkx:=zu 55 1 [54,63,39] (by decide)
  have Xkz:=zu 60 1 [56,44,28] (by decide)
  have XkC:=zu 37 1 [39,33,5] (by decide)
  have XkD:=zb 35 5 (by decide)
  have XkE:=zu 25 1 [24,17,57] (by decide)
  have XkG:=zl 55 1 [54,51,63,39,23] (by decide)
  have XkH:=zl 31 0 [30,29,27,15,63] (by decide)
  have XkJ:=zu 35 1 [34,33,39] (by decide)
  have XkK:=zu 38 1 [39,36,54] (by decide)
  have XkL:=zu 53 1 [55,37,21] (by decide)
  have XkM:=zb 41 5 (by decide)
  have XkN:=zu 22 1 [20,18,6] (by decide)
  have XkO:=zu 54 1 [55,50,38] (by decide)
  have XkP:=zu 26 1 [27,24,18] (by decide)
  have XkQ:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have XkR:=zu 57 1 [56,41,25] (by decide)
  have XkT:=zu 28 1 [24,20,60] (by decide)
  have XkU:=zl 59 0 [58,57,63,51,27] (by decide)
  have XkW:=zb 7 2 (by decide)
  have XkX:=zu 37 0 [33,53,5] (by decide)
  have XkZ:=zb 33 0 (by decide)
  have Xla:=zu 24 1 [25,26,56] (by decide)
  have Xlb:=zu 55 1 [53,51,39] (by decide)
  have Xlc:=zu 30 1 [31,28,26] (by decide)
  have Xld:=zu 35 0 [34,33,3] (by decide)
  have Xlf:=zl 37 1 [36,39,33,45,5] (by decide)
  have Xlg:=zl 53 0 [52,55,61,37,21] (by decide)
  have Xlh:=zb 37 3 (by decide)
  have Xlj:=zu 31 1 [30,27,63] (by decide)
  have Xlk:=zl 62 0 [63,60,54,46,30] (by decide)
  have Xll:=zu 35 1 [34,51,3] (by decide)
  have Xln:=zb 20 0 (by decide)
  have Xlo:=zu 39 0 [35,47,55] (by decide)
  have Xlp:=zu 54 1 [50,38,22] (by decide)
  have Xlq:=zu 26 1 [27,18,10] (by decide)
  have Xls:=zb 0 4 (by decide)
  have Xlu:=zu 51 1 [50,55,35] (by decide)
  have Xlv:=zl 23 0 [22,21,19,31,55] (by decide)
  have Xlw:=zl 28 1 [29,24,20,12,60] (by decide)
  have Xly:=zs 60 (by decide)
  have XlA:=zb 9 0 (by decide)
  have XlC:=zb 33 5 (by decide)
  have XlD:=zu 24 1 [26,28,8] (by decide)
  have XlE:=zu 41 1 [33,57,9] (by decide)
  have XlF:=zu 30 1 [31,26,14] (by decide)
  have XlG:=zl 61 0 [60,63,53,45,29] (by decide)
  have XlH:=zu 35 0 [33,39,3] (by decide)
  have XlI:=zb 17 0 (by decide)
  have XlJ:=zs 38 (by decide)
  have XlK:=zu 53 1 [52,55,21] (by decide)
  have XlL:=zb 38 1 (by decide)
  have XlM:=zl 25 1 [24,27,29,9,57] (by decide)
  have XlO:=zu 47 1 [43,39,15] (by decide)
  have XlP:=zu 63 1 [61,55,31] (by decide)
  have XlQ:=zu 35 1 [33,43,51] (by decide)
  have XlS:=zb 20 4 (by decide)
  have XlT:=zl 53 1 [52,49,61,37,21] (by decide)
  have XlU:=zu 54 0 [55,62,38] (by decide)
  have XlV:=zl 26 0 [27,24,30,18,10] (by decide)
  have XlW:=zu 57 0 [56,61,41] (by decide)
  have XlX:=zl 63 1 [62,61,59,47,31] (by decide)
  have XlY:=zu 35 1 [43,51,3] (by decide)
  have XlZ:=zu 51 0 [50,55,59] (by decide)
  have Xma:=zb 23 3 (by decide)
  have Xmb:=zl 22 1 [23,20,18,30,6] (by decide)
  have Xmc:=zu 55 0 [54,53,23] (by decide)
  have Xmd:=zl 26 1 [27,24,30,18,10] (by decide)
  have Xme:=zl 33 0 [32,37,41,49,1] (by decide)
  have Xmh:=zl 51 1 [50,49,59,35,19] (by decide)
  have Xmj:=zu 55 1 [54,51,63] (by decide)
  have Xmk:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Xmn:=zl 52 1 [53,54,60,36,20] (by decide)
  have Xmo:=zl 55 1 [54,53,51,63,23] (by decide)
  have Xmp:=zu 30 1 [26,22,14] (by decide)
  have Xmq:=zl 35 0 [34,33,43,51,3] (by decide)
  have Xms:=zb 17 5 (by decide)
  have Xmt:=zu 53 1 [55,49,21] (by decide)
  have Xmu:=zu 22 1 [23,30,54] (by decide)
  have Xmv:=zl 54 0 [55,52,50,38,22] (by decide)
  have Xmw:=zl 26 0 [27,30,18,10,58] (by decide)
  have Xmy:=zl 57 0 [56,59,61,49,25] (by decide)
  have XmA:=zb 0 0 (by decide)
  have XmB:=zl 35 1 [34,33,43,51,3] (by decide)
  have XmC:=zu 51 0 [49,59,35] (by decide)
  have XmD:=zb 24 3 (by decide)
  have XmE:=zl 22 1 [23,18,30,6,54] (by decide)
  have XmF:=zu 27 1 [26,25,31] (by decide)
  have XmG:=zl 58 1 [59,56,62,50,26] (by decide)
  have XmH:=zu 33 1 [35,49,1] (by decide)
  have XmJ:=zb 6 4 (by decide)
  have XmK:=zu 37 0 [39,33,53] (by decide)
  have XmL:=zl 24 0 [25,28,16,8,56] (by decide)
  have XmN:=zu 55 1 [54,63,23] (by decide)
  have XmO:=zu 30 0 [31,26,62] (by decide)
  have XmQ:=zu 60 1 [52,44,28] (by decide)
  have XmT:=zu 37 1 [39,53,5] (by decide)
  have XmU:=zb 37 0 (by decide)
  have XmW:=zl 55 1 [53,51,63,39,23] (by decide)
  have XmX:=zu 62 0 [58,54,30] (by decide)
  have XmY:=zu 35 1 [34,33,51] (by decide)
  have Xna:=zb 18 3 (by decide)
  have Xnb:=zu 38 1 [39,54,6] (by decide)
  have Xnc:=zu 53 1 [49,61,21] (by decide)
  have Xnd:=zu 22 1 [20,18,54] (by decide)
  have Xne:=zu 39 0 [37,47,55] (by decide)
  have Xnf:=zu 54 1 [55,50,22] (by decide)
  have Xng:=zu 26 1 [27,30,18] (by decide)
  have Xnh:=zs 43 (by decide)
  have Xnk:=zu 23 0 [19,31,55] (by decide)
  have Xnl:=zl 55 0 [54,53,51,63,39] (by decide)
  have Xnm:=zl 28 1 [29,30,24,20,12] (by decide)
  have Xno:=zl 37 0 [36,39,33,45,53] (by decide)
  have Xnq:=zb 33 2 (by decide)
  have Xnr:=zl 41 0 [40,43,45,33,9] (by decide)
  have Xns:=zu 55 1 [53,51,23] (by decide)
  have Xnt:=zu 30 1 [31,28,22] (by decide)
  have Xnu:=zu 61 0 [53,45,29] (by decide)
  have Xnv:=zl 53 0 [52,49,61,37,21] (by decide)
  have Xnw:=zb 37 4 (by decide)
  have Xnx:=zu 25 1 [17,9,57] (by decide)
  have Xnz:=zu 31 1 [30,23,15] (by decide)
  have XnA:=zl 62 0 [63,58,54,46,30] (by decide)
  have XnB:=zu 35 1 [33,39,43] (by decide)
  have XnD:=zb 20 1 (by decide)
  have XnE:=zl 53 1 [52,55,49,61,21] (by decide)
  have XnF:=zb 44 0 (by decide)
  have XnG:=zu 22 1 [18,30,6] (by decide)
  have XnH:=zl 54 1 [55,52,50,62,38] (by decide)
  have XnI:=zu 26 1 [27,18,58] (by decide)
  have XnJ:=zu 33 0 [37,41,49] (by decide)
  have XnL:=zu 51 1 [49,55,35] (by decide)
  have XnM:=zu 23 1 [22,21,31] (by decide)
  have XnN:=zl 28 1 [30,24,20,12,60] (by decide)
  have XnQ:=zb 9 2 (by decide)
  have XnR:=zl 37 0 [36,33,45,53,5] (by decide)
  have XnT:=zu 24 1 [26,28,56] (by decide)
  have XnU:=zu 55 1 [51,63,39] (by decide)
  have XnV:=zu 30 1 [31,22,14] (by decide)
  have XnW:=zu 61 1 [60,63,57] (by decide)
  have XnX:=zb 17 1 (by decide)
  have XnY:=zu 38 0 [39,34,54] (by decide)
  have XnZ:=zu 53 1 [52,61,21] (by decide)
  have Xoa:=zl 25 1 [24,29,17,9,57] (by decide)
  have Xob:=zl 56 1 [57,58,60,40,24] (by decide)
  have Xoc:=zu 35 1 [33,43,3] (by decide)
  have Xoe:=zb 20 5 (by decide)
  have Xof:=zu 39 0 [38,37,35] (by decide)
  have Xog:=zl 53 1 [55,49,61,37,21] (by decide)
  have Xoh:=zu 54 0 [52,62,38] (by decide)
  have Xoi:=zl 26 0 [27,24,30,18,58] (by decide)
  have Xok:=zu 57 0 [59,61,49] (by decide)
  have Xol:=zl 63 1 [62,61,55,47,31] (by decide)
  have Xom:=zl 35 1 [34,33,39,43,51] (by decide)
  have Xon:=zu 51 0 [50,55,35] (by decide)
  have Xoo:=zb 24 0 (by decide)
  have Xop:=zl 22 1 [23,20,18,30,54] (by decide)
  have Xoq:=zu 39 1 [38,37,55] (by decide)
  have Xor:=zu 55 0 [54,51,39] (by decide)
  have Xos:=zl 26 1 [27,24,30,18,58] (by decide)
  have Xov:=zb 5 0 (by decide)
  have Xow:=zb 31 1 (by decide)
  have Xox:=zu 55 1 [54,51,39] (by decide)
  have Xoy:=zl 29 0 [31,25,21,13,61] (by decide)
  have XoE:=zl 55 1 [54,53,51,39,23] (by decide)
  have XoG:=zl 38 0 [39,34,46,54,6] (by decide)
  have XoH:=zb 41 3 (by decide)
  have XoI:=zu 39 0 [37,35,47] (by decide)
  have XoJ:=zu 54 1 [55,52,38] (by decide)
  have XoK:=zl 26 0 [24,30,18,10,58] (by decide)
  have XoM:=zl 57 0 [56,61,49,41,25] (by decide)
  have XoP:=zl 35 1 [34,39,43,51,3] (by decide)
  have XoQ:=zb 24 4 (by decide)
  have XoR:=zl 22 1 [20,18,30,6,54] (by decide)
  have XoS:=zu 59 0 [58,57,51] (by decide)
  have XoT:=zu 33 1 [37,41,49] (by decide)
  have XoV:=zb 7 0 (by decide)
  have XoW:=zu 37 0 [39,33,5] (by decide)
  have XoY:=zs 41 (by decide)
  have XoZ:=zu 55 1 [54,39,23] (by decide)
  have Xpa:=zu 30 0 [31,14,62] (by decide)
  have Xpc:=zu 37 1 [33,53,5] (by decide)
  have Xpd:=zl 53 0 [52,55,49,61,21] (by decide)
  have Xpf:=zu 31 1 [30,27,23] (by decide)
  have Xpg:=zl 62 0 [63,60,58,54,46] (by decide)
  have Xph:=zu 35 1 [34,33,3] (by decide)
  have Xpi:=zb 18 4 (by decide)
  have Xpj:=zu 38 1 [36,34,6] (by decide)
  have Xpk:=zu 53 1 [49,37,21] (by decide)
  have Xpl:=zu 22 1 [20,30,6] (by decide)
  have Xpm:=zu 54 1 [55,38,22] (by decide)
  have Xpn:=zu 26 1 [27,30,10] (by decide)
  have Xpo:=zl 51 0 [50,49,55,59,19] (by decide)
  have Xpp:=zl 39 1 [38,37,35,47,55] (by decide)
  have Xpr:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xps:=zb 7 4 (by decide)
  have Xpu:=zb 33 3 (by decide)
  have Xpv:=zu 55 1 [53,63,39] (by decide)
  have Xpw:=zu 30 1 [31,28,14] (by decide)
  have Xpx:=zu 35 0 [34,51,3] (by decide)
  have Xpy:=zl 37 1 [36,33,45,53,5] (by decide)
  have Xpz:=zl 53 0 [55,49,61,37,21] (by decide)
  have XpA:=zb 37 5 (by decide)
  have XpB:=zl 25 1 [24,27,29,17,9] (by decide)
  have XpD:=zu 31 1 [30,15,63] (by decide)
  have XpE:=zl 62 0 [60,58,54,46,30] (by decide)
  have XpF:=zu 35 1 [33,39,51] (by decide)
  have XpH:=zb 20 2 (by decide)
  have XpI:=zb 44 1 (by decide)
  have XpJ:=zu 22 1 [18,30,54] (by decide)
  have XpK:=zu 26 1 [24,30,18] (by decide)
  have XpM:=zu 33 0 [37,41,1] (by decide)
  have XpP:=zl 51 1 [50,49,55,59,35] (by decide)
  have XpQ:=zb 29 3 (by decide)
  have XpR:=zu 23 1 [22,21,55] (by decide)
  have XpS:=zl 39 1 [38,35,47,55,7] (by decide)
  have XpT:=zu 55 1 [54,53,63] (by decide)
  have XpU:=zl 29 0 [28,31,25,21,13] (by decide)
  have XpY:=zl 37 0 [39,33,45,53,5] (by decide)
  have Xqa:=zb 34 5 (by decide)
  have Xqb:=zu 24 1 [26,8,56] (by decide)
  have Xqc:=zu 55 1 [51,63,23] (by decide)
  have Xqd:=zu 30 1 [28,26,22] (by decide)
  have Xqe:=zu 61 1 [60,63,53] (by decide)
  have Xqf:=zu 35 0 [39,51,3] (by decide)
  have Xqh:=zb 17 2 (by decide)
  have Xqi:=zu 38 0 [39,54,6] (by decide)
  have Xqj:=zu 53 1 [52,37,21] (by decide)
  have Xqk:=zu 35 1 [33,51,3] (by decide)
  have Xqm:=zb 23 0 (by decide)
  have Xqn:=zu 39 0 [38,37,47] (by decide)
  have Xqo:=zp true [21,35,37] [] 0 0 (by decide)
  have Xqp:=zp false [3,39,63] [] 0 0 (by decide)
  have Xqq:=zp true [11,41,55] [] 0 0 (by decide)
  have Xqr:=zp true [21,38,61] [] 0 0 (by decide)
  have Xqs:=zp false [15,33,39] [] 0 0 (by decide)
  have Xqt:=zp true [11,21] [32] 0 0 (by decide)
  have Xqu:=zp true [14,21,55] [] 0 0 (by decide)
  have Xqv:=zp true [26,47,55] [] 0 0 (by decide)
  have Xqw:=zp false [27,51,63] [] 0 0 (by decide)
  have Xqx:=zp true [26,55] [32] 0 1 (by decide)
  have Xqy:=zp true [19,21,47] [] 0 0 (by decide)
  have Xqz:=zp true [41,55,61] [] 0 0 (by decide)
  have XqA:=zp true [11,21,47] [] 0 0 (by decide)
  have XqB:=zp true [21,26,35] [] 0 0 (by decide)
  have XqC:=zp true [21,35,59] [] 0 0 (by decide)
  have XqD:=zb 59 0 (by decide)
  have XqE:=zp true [11,55,61] [] 0 0 (by decide)
  have XqF:=zp true [21,41,61] [] 0 0 (by decide)
  have XqG:=zp true [11,55] [32] 0 1 (by decide)
  have XqH:=zp true [14,31,55] [] 0 0 (by decide)
  have XqI:=zp true [31,41,55] [] 0 0 (by decide)
  have XqJ:=zl 30 0 [28,26,22,14,62] (by decide)
  have XqK:=zp true [11,14,21] [] 0 0 (by decide)
  have XqL:=zp true [19,26,55] [] 0 0 (by decide)
  have XqM:=zp false [15,63] [46] 0 0 (by decide)
  have XqN:=zp true [11,26,37] [] 0 0 (by decide)
  have XqO:=zp true [21,26,47] [] 0 0 (by decide)
  have XqP:=zp true [21,37,47] [] 0 0 (by decide)
  have XqQ:=zp false [15,27,29] [] 0 0 (by decide)
  have XqR:=zb 59 3 (by decide)
  have XqS:=zp true [14,19,59] [] 0 0 (by decide)
  have XqT:=zp true [21,55,59] [] 0 0 (by decide)
  have XqU:=zp false [23,27,63] [] 0 0 (by decide)
  have XqV:=zp true [19,55] [32] 0 1 (by decide)
  have XqW:=zp true [14,47,55] [] 0 0 (by decide)
  have XqX:=zp true [35,38,55] [] 0 0 (by decide)
  have XqY:=zl 31 0 [29,27,23,15,63] (by decide)
  have XqZ:=zp false [53,57,63] [] 0 0 (by decide)
  have Xra:=zp true [11,19,55] [] 0 0 (by decide)
  have Xrb:=zp true [19,35,61] [] 0 0 (by decide)
  have Xrc:=zp false [29,39] [40] 1 0 (by decide)
  have Xrd:=zp true [11,31,55] [] 0 0 (by decide)
  have Xre:=zp true [21,31,35] [] 0 0 (by decide)
  have Xrf:=zp true [21,38,41] [] 0 0 (by decide)
  have Xrg:=zb 61 1 (by decide)
  have Xrh:=zp true [14,21,37] [] 0 0 (by decide)
  have Xri:=zp true [26,35,55] [] 0 0 (by decide)
  have Xrj:=zp false [27,30,63] [] 0 0 (by decide)
  have Xrk:=zp true [21,41] [32] 0 1 (by decide)
  have Xrl:=zp true [19,21,35] [] 0 0 (by decide)
  have Xrm:=zp true [37,38,55] [] 0 0 (by decide)
  have Xrn:=zp true [11,21,35] [] 0 0 (by decide)
  have Xro:=zp true [19,47,61] [] 0 0 (by decide)
  have Xrp:=zp false [3,15,63] [] 0 0 (by decide)
  have Xrq:=zb 47 4 (by decide)
  have Xrr:=zp true [11,35,61] [] 0 0 (by decide)
  have Xrs:=zp true [21,31,47] [] 0 0 (by decide)
  have Xrt:=zp true [21,35,41] [] 0 0 (by decide)
  have Xru:=zp false [3,51,63] [] 0 0 (by decide)
  have Xrv:=zb 55 2 (by decide)
  have Xrw:=zp true [11,41,61] [] 0 0 (by decide)
  have Xrx:=zp true [21,41,47] [] 0 0 (by decide)
  have Xry:=zp false [15,51,63] [] 0 0 (by decide)
  have Xrz:=zp true [11,21] [32] 0 1 (by decide)
  have XrA:=zp true [14,21,59] [] 0 0 (by decide)
  have XrB:=zp true [26,47,61] [] 0 0 (by decide)
  have XrC:=zp false [27,53,54] [] 0 0 (by decide)
  have XrD:=zp true [31,55] [16] 0 0 (by decide)
  have XrE:=zp true [19,21,55] [] 0 0 (by decide)
  have XrF:=zp true [47,55,61] [] 0 0 (by decide)
  have XrG:=zp true [11,21,55] [] 0 0 (by decide)
  have XrH:=zp true [21,26,37] [] 0 0 (by decide)
  have XrI:=zp true [21,35,61] [] 0 0 (by decide)
  have XrJ:=zp false [15,23,27] [] 0 0 (by decide)
  have XrK:=zb 59 1 (by decide)
  have XrL:=zp true [14,19,21] [] 0 0 (by decide)
  have XrM:=zp true [21,47,55] [] 0 0 (by decide)
  have XrN:=zp false [23,27,39] [] 0 0 (by decide)
  have XrO:=zp true [14,21] [32] 0 1 (by decide)
  have XrP:=zp true [14,35,55] [] 0 0 (by decide)
  have XrQ:=zp true [31,47,55] [] 0 0 (by decide)
  have XrR:=zp false [33,51,63] [] 0 0 (by decide)
  have XrS:=zp true [11,14,55] [] 0 0 (by decide)
  have XrT:=zp true [19,31,55] [] 0 0 (by decide)
  have XrU:=zp true [11,26,41] [] 0 0 (by decide)
  have XrV:=zp true [21,26,55] [] 0 0 (by decide)
  have XrW:=zp true [21,37,55] [] 0 0 (by decide)
  have XrX:=zp false [15,27,30] [] 0 0 (by decide)
  have XrY:=zb 59 4 (by decide)
  have XrZ:=zp true [14,21,26] [] 0 0 (by decide)
  have Xsa:=zp true [21,55,61] [] 0 0 (by decide)
  have Xsb:=zp false [23,39,53] [] 0 0 (by decide)
  have Xsc:=zp true [21,26] [32] 0 1 (by decide)
  have Xsd:=zp true [14,55,59] [] 0 0 (by decide)
  have Xse:=zp true [35,41,55] [] 0 0 (by decide)
  have Xsf:=zp true [11,19,61] [] 0 0 (by decide)
  have Xsg:=zp true [19,41,47] [] 0 0 (by decide)
  have Xsh:=zp true [11,35,38] [] 0 0 (by decide)
  have Xsi:=zp true [21,31,37] [] 0 0 (by decide)
  have Xsj:=zp true [21,38,47] [] 0 0 (by decide)
  have Xsk:=zp false [15,30,53] [] 0 0 (by decide)
  have Xsl:=zc 7 (by decide)
  have Xsm:=zp true [14,21,38] [] 0 0 (by decide)
  have Xsn:=zp true [26,37,41] [] 0 0 (by decide)
  have Xso:=zp false [27,39,51] [] 0 0 (by decide)
  have Xsp:=zp true [21,47] [32] 0 1 (by decide)
  have Xsq:=zp true [19,21,37] [] 0 0 (by decide)
  have Xsr:=zp true [37,41,55] [] 0 0 (by decide)
  have Xss:=zp true [11,21,37] [] 0 0 (by decide)
  have Xst:=zp true [19,55,59] [] 0 0 (by decide)
  have Xsu:=zp false [3,23,51] [] 0 0 (by decide)
  have Xsv:=zp true [11,37,41] [] 0 0 (by decide)
  have Xsw:=zp true [21,31,55] [] 0 0 (by decide)
  have Xsx:=zp true [21,35,47] [] 0 0 (by decide)
  have Xsy:=zp false [3,57,63] [] 0 0 (by decide)
  have Xsz:=zb 55 3 (by decide)
  have XsA:=zp true [11,47,55] [] 0 0 (by decide)
  have XsB:=zp true [21,41,55] [] 0 0 (by decide)
  have XsC:=zp false [15,57,63] [] 0 0 (by decide)
  have XsD:=zp true [11,26] [32] 0 1 (by decide)
  have XsE:=zp true [14,21,61] [] 0 0 (by decide)
  have XsF:=zp true [26,55,61] [] 0 0 (by decide)
  have XsG:=zp false [27,53,57] [] 0 0 (by decide)
  have XsH:=zp true [31,55] [32] 0 0 (by decide)
  have XsI:=zp true [19,21,59] [] 0 0 (by decide)
  have XsJ:=zp false [15,63] [40] 0 0 (by decide)
  have XsK:=zp true [11,21,59] [] 0 0 (by decide)
  have XsL:=zp true [21,26,38] [] 0 0 (by decide)
  have XsM:=zp true [21,37,38] [] 0 0 (by decide)
  have XsN:=zp false [15,23,30] [] 0 0 (by decide)
  have XsO:=zb 59 2 (by decide)
  have XsP:=zp true [14,19,35] [] 0 0 (by decide)
  have XsQ:=zp true [21,47,59] [] 0 0 (by decide)
  have XsR:=zp false [23,27,51] [] 0 0 (by decide)
  have XsS:=zp true [14,35,59] [] 0 0 (by decide)
  have XsT:=zp true [35,37,38] [] 0 0 (by decide)
  have XsU:=zp false [33,57,63] [] 0 0 (by decide)
  have XsV:=zp true [11,19,21] [] 0 0 (by decide)
  have XsW:=zp true [19,35,41] [] 0 0 (by decide)
  have XsX:=zp false [23,27] [40] 1 0 (by decide)
  have XsY:=zp true [11,26,47] [] 0 0 (by decide)
  have XsZ:=zp true [21,26,59] [] 0 0 (by decide)
  have Xta:=zp true [21,37,59] [] 0 0 (by decide)
  have Xtb:=zp false [15,27,63] [] 0 0 (by decide)
  have Xtc:=zp true [14,21,31] [] 0 0 (by decide)
  have Xtd:=zp true [21,59,61] [] 0 0 (by decide)
  have Xte:=zp false [23,51,63] [] 0 0 (by decide)
  have Xtf:=zp true [21,31] [32] 0 1 (by decide)
  have Xtg:=zp true [19,21,26] [] 0 0 (by decide)
  have Xth:=zp true [35,47,61] [] 0 0 (by decide)
  have Xti:=zp true [11,21,26] [] 0 0 (by decide)
  have Xtj:=zp true [19,41,55] [] 0 0 (by decide)
  have Xtk:=zb 47 2 (by decide)
  have Xtl:=zp true [11,35,41] [] 0 0 (by decide)
  have Xtm:=zp true [21,31,38] [] 0 0 (by decide)
  have Xtn:=zc 6 (by decide)
  have Xto:=zp true [14,21,41] [] 0 0 (by decide)
  have Xtp:=zp true [26,41,47] [] 0 0 (by decide)
  have Xtq:=zp false [27,39,53] [] 0 0 (by decide)
  have Xtr:=zp true [21,55] [32] 0 1 (by decide)
  have Xts:=zp true [19,21,38] [] 0 0 (by decide)
  have Xtt:=zp true [38,55,61] [] 0 0 (by decide)
  have Xtu:=zp true [11,21,38] [] 0 0 (by decide)
  have Xtv:=zp true [19,55,61] [] 0 0 (by decide)
  have Xtw:=zp false [3,23,63] [] 0 0 (by decide)
  have Xtx:=zb 47 5 (by decide)
  have Xty:=zp true [11,38,41] [] 0 0 (by decide)
  have Xtz:=zp true [21,31,59] [] 0 0 (by decide)
  have XtA:=zp true [21,35,55] [] 0 0 (by decide)
  have XtB:=zp true [11,47,61] [] 0 0 (by decide)
  have XtC:=zp true [21,41,59] [] 0 0 (by decide)
  have XtD:=zp false [17,57,63] [] 0 0 (by decide)
  have XtE:=zp true [11,35] [32] 0 1 (by decide)
  have XtF:=zp true [14,26,55] [] 0 0 (by decide)
  have XtG:=zp true [31,35,55] [] 0 0 (by decide)
  have XtH:=zp false [27,53,63] [] 0 0 (by decide)
  have XtI:=zp true [47,55] [32] 0 1 (by decide)
  have XtJ:=zp true [19,21,61] [] 0 0 (by decide)
  have XtK:=zp false [15,63] [40] 1 0 (by decide)
  have XtL:=zp true [11,21,61] [] 0 0 (by decide)
  have XtM:=zp true [21,26,41] [] 0 0 (by decide)
  have XtN:=zp true [21,37,41] [] 0 0 (by decide)
  have XtO:=zp false [15,23,53] [] 0 0 (by decide)
  have XtP:=zc 8 (by decide)
  have XtQ:=zp true [14,19,55] [] 0 0 (by decide)
  have XtR:=zp true [21,47,61] [] 0 0 (by decide)
  have XtS:=zp false [23,27,53] [] 0 0 (by decide)
  have XtT:=zp true [19,21] [32] 0 1 (by decide)
  have XtU:=zp true [14,41,55] [] 0 0 (by decide)
  have XtV:=zp true [35,37,55] [] 0 0 (by decide)
  have XtW:=zp false [51,57,63] [] 0 0 (by decide)
  have XtX:=zp true [11,19,35] [] 0 0 (by decide)
  have XtY:=zp true [19,35,55] [] 0 0 (by decide)
  have XtZ:=zp false [23,39] [40] 1 0 (by decide)
  have Xua:=zp true [11,26,55] [] 0 0 (by decide)
  have Xub:=zp true [21,26,61] [] 0 0 (by decide)
  have Xuc:=zp true [21,37,61] [] 0 0 (by decide)
  have Xud:=zp true [14,21,35] [] 0 0 (by decide)
  have Xue:=zp true [26,31,55] [] 0 0 (by decide)
  have Xuf:=zp false [23,53,63] [] 0 0 (by decide)
  have Xug:=zp true [21,35] [32] 0 1 (by decide)
  have Xuh:=zp true [19,21,31] [] 0 0 (by decide)
  have Xui:=zp true [35,55,61] [] 0 0 (by decide)
  have Xuj:=zp true [11,21,31] [] 0 0 (by decide)
  have Xuk:=zp true [19,47,55] [] 0 0 (by decide)
  have Xul:=zp false [3,15,39] [] 0 0 (by decide)
  have Xum:=zb 47 3 (by decide)
  have Xun:=zp true [11,35,55] [] 0 0 (by decide)
  have Xuo:=zp true [21,31,41] [] 0 0 (by decide)
  have Xup:=zp true [21,38,59] [] 0 0 (by decide)
  have Xuq:=zp false [15,30,63] [] 0 0 (by decide)
  have Xur:=zp true [11,21] [16] 0 0 (by decide)
  have Xus:=zp true [14,21,47] [] 0 0 (by decide)
  have Xut:=zp true [26,41,55] [] 0 0 (by decide)
  have Xuu:=zp false [27,51,53] [] 0 0 (by decide)
  have Xuv:=zp true [21,59] [32] 0 1 (by decide)
  have Xuw:=zp true [19,21,41] [] 0 0 (by decide)
  have Xux:=zp true [41,47,55] [] 0 0 (by decide)
  have Xuy:=zp true [11,21,41] [] 0 0 (by decide)
  have Xuz:=zp true [21,26,31] [] 0 0 (by decide)
  have XuA:=zp false [3,27,51] [] 0 0 (by decide)
  have XuB:=zb 48 4 (by decide)
  have XuC:=zp true [11,41,47] [] 0 0 (by decide)
  have XuD:=zp true [21,31,61] [] 0 0 (by decide)
  have XuF:=zu 22 1 [23,20,6] (by decide)
  have XuG:=zl 3 1 [2,1,7,11,19] (by decide)
  have XuH:=zl 8 1 [9,10,12,24,40] (by decide)
  have XuL:=zl 18 0 [19,16,22,26,50] (by decide)
  have XuM:=zu 6 0 [7,2,38] (by decide)
  have XuN:=zu 14 1 [15,6,30] (by decide)
  have XuO:=zu 21 1 [20,23,53] (by decide)
  have XuQ:=zu 17 0 [19,1,49] (by decide)
  have XuR:=zs 1 (by decide)
  have XuS:=zu 5 0 [4,7,37] (by decide)
  have XuU:=zu 18 1 [22,26,50] (by decide)
  have XuW:=zu 6 1 [4,14,38] (by decide)
  have XuX:=zl 20 0 [21,22,16,4,52] (by decide)
  have XuZ:=zu 7 0 [3,23,39] (by decide)
  have Xva:=zl 14 1 [15,10,6,30,46] (by decide)
  have Xvb:=zu 21 1 [23,17,5] (by decide)
  have Xvd:=zu 9 1 [8,13,25] (by decide)
  have Xve:=zl 17 0 [16,19,25,1,49] (by decide)
  have Xvg:=zu 5 1 [4,13,37] (by decide)
  have Xvi:=zu 19 0 [18,17,3] (by decide)
  have Xvk:=zu 6 1 [2,22,38] (by decide)
  have Xvl:=zu 20 1 [21,22,4] (by decide)
  have Xvm:=zs 3 (by decide)
  have Xvn:=zl 21 1 [20,23,17,29,5] (by decide)
  have Xvq:=zu 17 1 [25,1,49] (by decide)
  have Xvt:=zl 21 1 [20,17,29,5,53] (by decide)
  have Xvz:=zs 20 (by decide)
  have XvB:=zu 7 0 [5,3,23] (by decide)
  have XvC:=zl 14 1 [15,12,10,6,46] (by decide)
  have XvD:=zu 21 1 [20,17,5] (by decide)
  have XvF:=zl 9 0 [8,11,13,25,41] (by decide)
  have XvG:=zl 17 0 [16,19,21,25,1] (by decide)
  have XvI:=zu 5 0 [7,1,37] (by decide)
  have XvK:=zu 18 1 [22,2,50] (by decide)
  have XvM:=zu 6 1 [4,22,38] (by decide)
  have XvN:=zl 20 0 [21,16,28,4,52] (by decide)
  have XvP:=zl 7 0 [6,5,3,15,23] (by decide)
  have XvQ:=zu 21 1 [23,17,53] (by decide)
  have XvT:=zu 9 1 [8,13,41] (by decide)
  have XvU:=zl 17 0 [16,21,25,1,49] (by decide)
  have XvW:=zu 5 1 [1,13,21] (by decide)
  have XvX:=zl 10 1 [11,8,14,2,26] (by decide)
  have XvY:=zu 19 0 [18,17,51] (by decide)
  have XvZ:=zu 14 0 [12,10,30] (by decide)
  have Xwa:=zu 20 1 [21,22,52] (by decide)
  have Xwb:=zu 3 0 [2,7,11] (by decide)
  have Xwc:=zl 21 1 [20,23,17,29,53] (by decide)
  have Xwg:=zu 19 0 [17,23,3] (by decide)
  have Xwh:=zu 7 0 [6,5,39] (by decide)
  have Xwk:=zl 21 1 [23,17,29,5,53] (by decide)
  have Xwm:=zu 22 1 [23,18,30] (by decide)
  have Xwn:=zl 3 1 [2,1,7,19,35] (by decide)
  have Xwo:=zu 9 0 [8,11,41] (by decide)
  have Xwr:=zl 4 1 [5,6,12,20,36] (by decide)
  have Xwt:=zl 18 0 [16,22,26,2,50] (by decide)
  have Xwu:=zl 6 0 [4,2,14,22,38] (by decide)
  have Xwv:=zu 13 1 [15,9,5] (by decide)
  have Xww:=zl 20 0 [21,22,16,28,4] (by decide)
  have Xwy:=zu 7 0 [5,3,39] (by decide)
  have Xwz:=zu 21 1 [20,17,53] (by decide)
  have XwB:=zs 4 (by decide)
  have XwC:=zl 9 0 [8,13,1,25,41] (by decide)
  have XwD:=zl 17 0 [16,19,21,25,49] (by decide)
  have XwF:=zl 5 0 [4,1,13,21,37] (by decide)
  have XwG:=zl 20 0 [22,16,28,4,52] (by decide)
  have XwI:=zl 7 0 [6,5,3,15,39] (by decide)
  have XwJ:=zu 21 1 [23,5,53] (by decide)
  have XwM:=zu 17 1 [21,25,1] (by decide)
  have XwO:=zl 11 0 [10,9,15,3,27] (by decide)
  have XwP:=zu 19 0 [18,23,3] (by decide)
  have XwQ:=zl 6 1 [7,4,2,14,38] (by decide)
  have XwR:=zu 14 0 [10,6,30] (by decide)
  have XwS:=zu 20 1 [21,28,4] (by decide)
  have XwT:=zu 3 0 [1,7,11] (by decide)
  have XwU:=zl 21 1 [20,23,17,5,53] (by decide)
  have XwX:=zs 18 (by decide)
  have XwZ:=zu 6 0 [7,4,14] (by decide)
  have Xxa:=zu 21 1 [20,23,17] (by decide)
  have Xxd:=zu 22 1 [23,20,18] (by decide)
  have Xxf:=zu 22 1 [23,18,6] (by decide)
  have Xxg:=zl 3 1 [2,1,11,19,35] (by decide)
  have Xxh:=zu 9 0 [11,1,41] (by decide)
  have Xxi:=zs 17 (by decide)
  have Xxj:=zu 18 1 [22,26,2] (by decide)
  have Xxk:=zu 6 1 [4,14,22] (by decide)
  have Xxl:=zl 20 0 [21,22,16,28,52] (by decide)
  have Xxn:=zu 7 0 [5,23,39] (by decide)
  have Xxo:=zu 21 1 [20,5,53] (by decide)
  have Xxq:=zl 9 0 [11,13,1,25,41] (by decide)
  have Xxr:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xxt:=zu 5 1 [4,13,21] (by decide)
  have Xxv:=zs 2 (by decide)
  have Xxw:=zu 6 1 [2,14,38] (by decide)
  have Xxx:=zl 2 1 [3,6,10,18,34] (by decide)
  have Xxy:=zl 7 0 [6,5,3,23,39] (by decide)
  have Xxz:=zu 21 1 [17,5,53] (by decide)
  have XxC:=zu 17 1 [21,25,49] (by decide)
  have XxD:=zu 5 1 [13,21,37] (by decide)
  have XxF:=zu 7 0 [6,5,3] (by decide)
  have XxG:=zu 20 1 [21,28,52] (by decide)
  have XxH:=zu 3 0 [1,7,35] (by decide)
  have XxI:=zs 8 (by decide)
  have XxK:=zl 21 1 [20,23,29,5,53] (by decide)
  have XxN:=zl 18 0 [19,16,22,26,2] (by decide)
  have XxP:=zu 6 0 [7,2,14] (by decide)
  have XxQ:=zl 11 0 [9,15,3,27,43] (by decide)
  have XxS:=zu 7 0 [6,3,39] (by decide)
  have XxT:=zu 14 1 [15,10,6] (by decide)
  have XxU:=zu 21 1 [20,23,5] (by decide)
  have XxX:=zu 22 1 [23,20,30] (by decide)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u72 := (R u8 (zs 7 (by decide)) 8)
  have u14 := (R u78 (zs 13 (by decide)) 78)
  have u23 := (R u87 (zs 22 (by decide)) 87)
  have u26 := (R u90 (zs 25 (by decide)) 90)
  have u94 := (R u93 (R u90 (R u78 (zu 29 1 [28,25,13] (by decide)) 78) 90) 93)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have u77 := (R u109 (R u93 (R u78 (zu 12 1 [13,28,44] (by decide)) 78) 93) 109)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xad:=bk107.2.1.1.1.1
  have Xaf:=bk107.2.1.2.2.2.1
  have Xah:=bk43.2.2.1.1.2.2
  have Xai:=bk1.2.1.2.2.1.1
  have Xaj:=bk107.1.2.1.1.2.1
  have Xam:=bk107.2.1.1.2.1.2
  have Xao:=bk45.1.2.2.1.2.2
  have Xat:=bk113.1.2.1.2.2.1
  have Xau:=bk45.1.1.2.2.1
  have Xav:=bk43.2.1.2.1.1
  have XaC:=bk113.2.1.1.1.1
  have XaF:=bk43.2.1.1.2.2.1
  have XaH:=bk45.2.1.2.2.1
  have XaM:=bk43.2.1.1.2.1.2
  have XaN:=bk49.2.1.1.2.1
  have XaP:=bk107.1.2.2.2.1.1
  have XaS:=bk43.2.2.1.1.2.1
  have XaT:=bk65.2.1.2.2.1.1
  have XaU:=bk107.1.2.1.1.2.2
  have XaV:=bk49.1.2.2.1.1
  have XaX:=bk43.2.1.2.1.2.2
  have XaZ:=bk45.1.2.2.1.1
  have Xbe:=bk113.1.2.2.2.2.1
  have Xbf:=bk45.1.1.2.2.2.2
  have Xbg:=bk43.2.1.2.2.2.2
  have Xbi:=bk45.2.2.1.1.2.1
  have Xbn:=bk43.1.2.2.2.1.2
  have Xbo:=bk113.1.2.1.2.1
  have Xbq:=bk43.2.2.1.1.1
  have Xbs:=bk45.2.1.2.2.2.1
  have Xbw:=bk43.1.1.2.1.2.2
  have Xby:=bk49.2.1.1.1.1
  have XbA:=bk107.1.2.2.1.2.2
  have XbC:=bk45.1.2.2.2.1
  have XbF:=bk65.2.1.2.2.2.1
  have XbH:=bk113.1.2.2.1.1
  have XbJ:=bk43.2.1.2.1.2.1
  have XbL:=bk45.1.2.1.2.2.1
  have XbQ:=bk113.1.2.2.2.1
  have XbR:=bk109.1.1.2.1.1
  have XbS:=bk43.2.1.2.2.1.2
  have XbU:=bk45.2.2.1.1.1
  have XbZ:=bk43.1.2.1.2.2.2
  have Xca:=bk49.2.1.2.1.1
  have Xcc:=bk107.2.1.2.1.2.2
  have Xce:=bk45.2.1.2.1.2.1
  have Xcj:=bk107.1.2.2.2.2.1
  have Xcn:=bk107.1.2.2.1.1
  have Xcp:=bk45.2.1.1.1.1
  have Xcu:=bk113.1.2.2.1.2.1
  have Xcw:=bk43.2.1.2.2.1.1
  have Xcy:=bk45.1.2.1.2.1
  have XcD:=bk113.1.2.2.1.2.2
  have XcF:=bk43.2.1.1.2.2.2
  have XcH:=bk45.2.2.1.1.2.2
  have XcM:=bk43.1.2.1.2.2.1
  have XcN:=bk49.2.1.1.2.2.2
  have XcP:=bk107.2.1.2.1.2.1
  have XcR:=bk43.2.2.1.2.1.2
  have XcT:=bk43.1.2.1.1.2.1
  have XcU:=bk113.1.1.1.2.1
  have XcV:=bk107.1.1.2.1.2.2
  have XcW:=bk107.1.2.2.2.1.2
  have XdR:=bk65.1.2.1.2.1.1
  have Xec:=bk65.1.2.1.1.2.1
  have Xeo:=bk1.2.1.1.1.2.2
  have Xeu:=bk43.1.1.1.2.2.1
  have Xev:=bk43.2.2.2.2.1.1
  have Xey:=bk65.1.1.1.1.2.1
  have XeJ:=bk65.1.2.2.1.2.1
  have XeK:=bk49.2.2.1.1.2.2
  have XeV:=bk1.2.1.2.1.1
  have Xfh:=bk65.2.1.2.1.2.2
  have Xfn:=bk107.1.1.1.2.1.2
  have Xfo:=bk43.2.2.2.1.2.1
  have Xfz:=bk45.1.1.2.1.1
  have XfC:=bk65.1.2.1.2.2.2
  have XfE:=bk1.1.2.2.2.2.1
  have XfN:=bk1.2.1.2.1.2.1
  have XfU:=bk43.1.1.1.1.1
  have XfZ:=bk65.2.1.2.1.1
  have Xgj:=bk1.1.2.2.2.1.1
  have Xgq:=bk45.1.1.1.2.2.2
  have Xgt:=bk65.1.2.2.1.1
  have XgF:=bk1.2.1.1.2.2.1
  have XgK:=bk43.1.1.1.1.2.2
  have Xhg:=bk107.1.2.2.1.2.1
  have Xhp:=bk43.2.2.2.2.1.2
  have Xhq:=bk113.1.1.1.1.2.1
  have Xhr:=bk109.1.1.2.1.2
  have Xhv:=bk45.2.2.2.2.2.2
  have Xhw:=bk43.1.1.2.2.2.1
  have Xhx:=bk49.1.2.1.2.1
  have Xhz:=bk113.2.2.1.2.2.1
  have XhJ:=bk107.2.1.1.2.1.1
  have XhR:=bk107.2.2.1.2.2.2
  have XhS:=bk113.1.1.2.1.1
  have XhX:=bk109.2.1.1.2.2.2
  have XhZ:=bk107.1.1.2.2.1.1
  have Xia:=bk49.1.2.2.2.2.2
  have Xif:=bk43.1.2.2.2.1.1
  have Xih:=bk107.2.2.1.1.2.2
  have Xir:=bk1.2.1.2.2.2.1
  have Xis:=bk49.1.1.2.1.2.1
  have Xiy:=bk113.1.2.1.1.2.2
  have XiB:=bk49.2.2.1.2.2.1
  have XiP:=bk113.2.1.2.1.2.2
  have XiW:=bk45.1.1.2.2.2.1
  have Xjc:=bk113.2.2.1.1.2.1
  have Xjn:=bk107.1.2.2.2.2.2
  have Xjo:=bk113.2.2.2.2.1.2
  have Xjs:=bk113.2.1.1.2.2.1
  have XjF:=bk43.2.2.2.1.2.2
  have XjH:=bk113.1.1.2.1.2.2
  have XjI:=bk109.1.1.2.2.2.2
  have XjN:=bk45.2.1.1.2.2.2
  have XjO:=bk45.2.2.2.2.2.1
  have XjP:=bk49.1.2.2.2.1
  have XjR:=bk113.2.1.2.2.2.1
  have XjW:=bk43.2.2.1.2.1.1
  have Xkf:=bk107.2.1.1.1.2.1
  have Xki:=bk49.1.1.1.1.2.2
  have Xkp:=bk107.2.2.1.2.2.1
  have Xkq:=bk113.1.2.1.1.1
  have Xkw:=bk107.1.2.1.2.1.1
  have Xky:=bk109.1.2.1.2.2.2
  have XkA:=bk107.1.1.2.2.2.2
  have XkB:=bk49.1.2.2.2.2.1
  have XkF:=bk43.1.2.2.1.1
  have XkI:=bk107.2.2.1.1.2.1
  have XkS:=bk49.1.1.2.1.2.2
  have XkV:=bk113.1.2.1.1.2.1
  have XkY:=bk49.2.2.1.2.1
  have Xle:=bk113.1.2.1.2.2.2
  have Xli:=bk113.2.2.2.1.2.2
  have Xlm:=bk113.2.1.2.2.1
  have Xlr:=bk113.1.1.1.2.2.1
  have Xlt:=bk45.1.2.1.1.1
  have Xlx:=bk45.1.2.2.1.2.1
  have Xlz:=bk49.1.2.1.2.2.2
  have XlB:=bk113.2.2.1.1.1
  have XlN:=bk113.2.2.2.2.2.2
  have XlR:=bk113.2.1.1.1.2.2
  have Xmf:=bk113.1.1.2.2.1
  have Xmg:=bk109.1.1.2.2.2.1
  have Xmi:=bk43.1.2.1.2.1.1
  have Xml:=bk109.2.2.2.1.2.1
  have Xmm:=bk49.1.2.2.1.2.2
  have Xmr:=bk49.2.1.2.1.2.1
  have Xmx:=bk107.1.2.1.2.2.2
  have Xmz:=bk49.1.1.1.2.1
  have XmI:=bk113.1.1.2.2.2.2
  have XmM:=bk107.1.2.1.2.1.2
  have XmP:=bk109.1.2.2.1.1
  have XmR:=bk107.1.1.2.2.2.1
  have XmS:=bk49.1.2.1.1.2.2
  have XmV:=bk43.2.1.1.1.2.1
  have XmZ:=bk49.2.1.1.1.2.1
  have Xni:=bk65.2.1.2.2.1.2
  have Xnj:=bk49.1.1.2.2.2.2
  have Xnn:=bk113.1.1.1.1.1
  have Xnp:=bk113.2.2.1.2.1
  have Xny:=bk113.2.2.2.2.1.1
  have XnC:=bk113.2.1.2.1.2.1
  have XnK:=bk113.1.1.1.2.2.2
  have XnO:=bk45.1.2.1.2.2.2
  have XnP:=bk45.2.2.2.2.1.1
  have XnS:=bk113.2.2.2.1.1
  have Xod:=bk113.2.1.1.2.2.2
  have Xoj:=bk107.2.1.1.1.2.2
  have Xot:=bk43.2.2.2.2.2.1
  have Xou:=bk113.1.1.2.1.2.1
  have Xoz:=bk109.2.1.1.2.1
  have XoA:=bk109.2.2.2.1.1
  have XoB:=bk107.1.1.2.2.1.2
  have XoC:=bk49.1.2.2.1.2.1
  have XoD:=bk43.2.1.1.1.1
  have XoF:=bk107.2.2.1.2.1.2
  have XoL:=bk107.1.2.1.2.2.1
  have XoN:=bk1.2.1.2.2.1.2
  have XoO:=bk49.1.1.1.2.2.1
  have XoU:=bk113.1.1.2.2.2.1
  have XoX:=bk49.2.1.2.2.2.2
  have Xpb:=bk109.1.2.1.2.1
  have Xpe:=bk49.2.2.2.1.1
  have Xpq:=bk45.2.1.1.1.2.2
  have Xpt:=bk113.2.2.1.1.2.2
  have XpC:=bk113.2.2.2.1.2.1
  have XpG:=bk113.2.1.2.1.1
  have XpL:=bk43.2.1.2.2.2.1
  have XpN:=bk113.1.1.1.1.2.2
  have XpO:=bk109.1.1.2.2.1
  have XpV:=bk45.2.2.2.1.2.2
  have XpW:=bk43.1.1.2.2.2.2
  have XpX:=bk49.1.2.1.2.2.1
  have XpZ:=bk113.2.2.1.2.2.2
  have Xqg:=bk113.1.2.2.2.2.2
  have Xql:=bk113.2.1.1.1.2.1
  by_cases h127 : (∃ i, (z i).2.val=62 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
  · have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
    have u95 := (R u127 (R u93 (R u87 (zu 30 1 [28,22,62] (by decide)) 87) 93) 127)
    have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
    have u125 := (R u127 (R u109 (R u93 (zu 60 1 [62,44,28] (by decide)) 93) 109) 127)
    have u63 := (R u127 (zs 62 (by decide)) 127)
    have u89 := (R (R (R (R u93 (R Xdz u77 77) 93) u94 94) u95 95) u125 125)
    have u85 := (R (R (R (R u93 (R XdA u77 77) 93) u94 94) u95 95) u125 125)
    have u81 := (R u113 (R u85 (R u65 (zu 16 1 [20,0,48] (by decide)) 65) 85) 113)
    have u86 := (R u93 (R u87 (R u85 XgZ 85) 87) 93)
    have u69 := (R u93 (R u87 (R u85 Xha 85) 87) 93)
    have u117 := (R u93 (R u87 (R u85 Xhb 85) 87) 93)
    have u25 := (R u89 XdB 89)
    have u91 := (R u93 (R u90 (R u89 XdC 89) 90) 93)
    have u73 := (R u93 (R u90 (R u89 XdD 89) 90) 93)
    have u121 := (R u93 (R u90 (R u89 XdE 89) 90) 93)
    have good : Claims4 f s10948 := ⟨⟨⟨⟨⟨(R u1 XdF 1),XdG,(R (R Xqo u22 22) u86 86),(R u1 XdF 1)⟩,⟨(R (R (R XdH u77 77) u95 95) u111 111),(R u127 (zu 63 1 [62,61,47] (by decide)) 127),(R Xqp u64 64),(R (R (R XdH u77 77) u95 95) u111 111)⟩,⟨Xac,XcZ,Xac,Xac⟩,⟨Xad,(R Xqq u76 76),Xad,Xad⟩⟩,⟨⟨(R u8 XdI 8),(R u127 (zu 54 1 [55,50,62] (by decide)) 127),(R (R Xqr u22 22) u86 86),(R u8 XdI 8)⟩,⟨(R u87 (R u85 XdJ 85) 87),XdK,(R Xqs u16 16),(R u87 (R u85 XdJ 85) 87)⟩,⟨Xae,(R (R (R Xqt u22 22) u76 76) u86 86),Xae,Xae⟩,⟨Xaf,(R (R Xqu u22 22) u86 86),Xaf,Xaf⟩⟩,⟨⟨(R (R u8 XdL 8) u16 16),XdM,(R Xqv u91 91),(R (R u8 XdL 8) u16 16)⟩,⟨(R (R Xda u25 25) u28 28),XdN,(R (R Xqw u28 28) u64 64),(R (R Xda u25 25) u28 28)⟩,⟨(R u8 Xag 8),(R Xqx u91 91),(R u8 Xag 8),(R u8 Xag 8)⟩,⟨(R u45 Xah 45),(R (R (R Xqy u22 22) u84 84) u86 86),(R u45 Xah 45),(R u45 Xah 45)⟩⟩,⟨⟨(R XdO u28 28),(R (R XdP u28 28) u64 64),Xqz,(R XdO u28 28)⟩,⟨(R u49 Xai 49),XdQ,(R u49 Xai 49),(R u49 Xai 49)⟩,⟨(R u109 Xaj 109),(R (R (R XqA u22 22) u76 76) u86 86),(R u109 Xaj 109),(R u109 Xaj 109)⟩,⟨(R (R (R u113 (R Xak u81 81) 113) u117 117) u121 121),(R (R (R XqB u22 22) u86 86) u91 91),(R (R (R u113 (R Xak u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Xak u81 81) 113) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨XdR,(R (R XdS u84 84) u124 124),(R (R (R XqC u22 22) u86 86) u124 124),XdR⟩,⟨(R u78 XdT 78),(R u127 (zu 63 1 [62,47,31] (by decide)) 127),(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u95 95),(R u78 XdT 78)⟩,⟨Xal,XqD,Xal,Xal⟩,⟨Xam,(R XqE u76 76),Xam,Xam⟩⟩,⟨⟨(R (R (R XdU u72 72) u76 76) u84 84),(R u127 (R u87 (zu 54 1 [50,62,22] (by decide)) 87) 127),(R (R XqF u22 22) u86 86),(R (R (R XdU u72 72) u76 76) u84 84)⟩,⟨(R u8 Xdb 8),XdV,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u28 28) u94 94),(R u8 Xdb 8)⟩,⟨Xan,(R XqG u76 76),Xan,Xan⟩,⟨Xao,XqH,Xao,Xao⟩⟩,⟨⟨(R (R XdW u14 14) u26 26),XdX,XqI,(R (R XdW u14 14) u26 26)⟩,⟨(R (R (R XqJ u23 23) u29 29) u63 63),XdY,(R (R (zp false [27,57,63] [] 0 0 (by decide)) u28 28) u64 64),(R (R (R XqJ u23 23) u29 29) u63 63)⟩,⟨(R u8 Xap 8),(R (R (R XqK u22 22) u76 76) u86 86),(R u8 Xap 8),(R u8 Xap 8)⟩,⟨(R Xaq u16 16),(R (R XqL u84 84) u91 91),(R Xaq u16 16),(R Xaq u16 16)⟩⟩,⟨⟨(R (R u78 (R XdZ u77 77) 78) u110 110),Xea,(R (R XqM u16 16) u64 64),(R (R u78 (R XdZ u77 77) 78) u110 110)⟩,⟨Xar,Xeb,Xar,Xar⟩,⟨Xas,(R (R XqN u76 76) u91 91),Xas,Xas⟩,⟨Xat,(R (R (R XqO u22 22) u86 86) u91 91),Xat,Xat⟩⟩⟩,⟨⟨⟨Xec,Xed,(R (R XqP u22 22) u86 86),Xec⟩,⟨(R Xee u23 23),(R Xef u124 124),(R (R (R XqQ u16 16) u28 28) u94 94),(R Xee u23 23)⟩,⟨Xau,XqR,Xau,Xau⟩,⟨Xav,(R (R XqS u84 84) u124 124),Xav,Xav⟩⟩,⟨⟨(R (R (R Xeg u69 69) u72 72) u86 86),Xeh,(R (R (R XqT u22 22) u86 86) u124 124),(R (R (R Xeg u69 69) u72 72) u86 86)⟩,⟨(R (R (R Xdc u72 72) u84 84) u86 86),Xei,(R (R XqU u28 28) u64 64),(R (R (R Xdc u72 72) u84 84) u86 86)⟩,⟨(R Xaw u111 111),(R XqV u84 84),(R Xaw u111 111),(R Xaw u111 111)⟩,⟨(R (R (R (R u109 (R Xax u77 77) 109) u110 110) u111 111) u125 125),XqW,(R (R (R (R u109 (R Xax u77 77) 109) u110 110) u111 111) u125 125),(R (R (R (R u109 (R Xax u77 77) 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u90 Xej 90),(R u90 Xek 90),XqX,(R u90 Xej 90)⟩,⟨(R (R (R XqY u16 16) u28 28) u64 64),Xaa,(R XqZ u64 64),(R (R (R XqY u16 16) u28 28) u64 64)⟩,⟨Xay,(R (R Xra u76 76) u84 84),Xay,Xay⟩,⟨Xaz,(R Xrb u84 84),Xaz,Xaz⟩⟩,⟨⟨(R (R (R u78 Xel 78) u94 94) u110 110),(R (R (R Xem u94 94) u110 110) u125 125),(R Xrc u94 94),(R (R (R u78 Xel 78) u94 94) u110 110)⟩,⟨XaA,Xen,XaA,XaA⟩,⟨(R XaB u110 110),(R Xrd u76 76),(R XaB u110 110),(R XaB u110 110)⟩,⟨XaC,(R (R Xre u22 22) u86 86),XaC,XaC⟩⟩⟩,⟨⟨⟨Xeo,(R Xep u117 117),(R (R Xrf u22 22) u86 86),Xeo⟩,⟨Xeq,XaD,(R (R (zp false [15,30,51] [] 0 0 (by decide)) u16 16) u95 95),Xeq⟩,⟨XaE,Xrg,XaE,XaE⟩,⟨XaF,(R (R Xrh u22 22) u86 86),XaF,XaF⟩⟩,⟨⟨(R u87 Xer 87),(R Xes u64 64),(R Xri u91 91),(R u87 Xer 87)⟩,⟨(R u90 Xdd 90),Xet,(R (R (R Xrj u28 28) u64 64) u95 95),(R u90 Xdd 90)⟩,⟨(R u8 XaG 8),(R (R Xrk u22 22) u86 86),(R u8 XaG 8),(R u8 XaG 8)⟩,⟨XaH,(R (R (R Xrl u22 22) u84 84) u86 86),XaH,XaH⟩⟩,⟨⟨Xeu,Xev,Xrm,Xeu⟩,⟨(R (R XaI u94 94) u95 95),Xew,(R (R XaI u94 94) u95 95),(R (R XaI u94 94) u95 95)⟩,⟨XaJ,(R (R (R Xrn u22 22) u76 76) u86 86),XaJ,XaJ⟩,⟨(R (R XaK u110 110) u111 111),(R Xro u84 84),(R (R XaK u110 110) u111 111),(R (R XaK u110 110) u111 111)⟩⟩,⟨⟨(R Xex u16 16),(R u127 (R (R (R (zl 62 1 [63,60,58,46,30] (by decide)) u95 95) u111 111) u125 125) 127),(R (R Xrp u16 16) u64 64),(R Xex u16 16)⟩,⟨XaL,Xrq,XaL,XaL⟩,⟨XaM,(R Xrr u76 76),XaM,XaM⟩,⟨XaN,(R (R Xrs u22 22) u86 86),XaN,XaN⟩⟩⟩⟩,⟨⟨⟨⟨Xey,Xez,(R (R Xrt u22 22) u86 86),Xey⟩,⟨(R u78 XeA 78),(R u127 (zu 63 1 [62,61,31] (by decide)) 127),(R Xru u64 64),(R u78 XeA 78)⟩,⟨XaO,Xrv,XaO,XaO⟩,⟨XaP,(R Xrw u76 76),XaP,XaP⟩⟩,⟨⟨(R u8 XeB 8),(R u127 (zu 54 1 [55,62,38] (by decide)) 127),(R (R Xrx u22 22) u86 86),(R u8 XeB 8)⟩,⟨(R u87 Xde 87),XeC,(R (R Xry u16 16) u64 64),(R u87 Xde 87)⟩,⟨XaQ,(R (R (R Xrz u22 22) u76 76) u86 86),XaQ,XaQ⟩,⟨(R (R Xhc u76 76) u124 124),(R (R (R XrA u22 22) u86 86) u124 124),(R (R Xhc u76 76) u124 124),(R (R Xhc u76 76) u124 124)⟩⟩,⟨⟨(R (R u8 XeD 8) u16 16),XeE,(R XrB u91 91),(R (R u8 XeD 8) u16 16)⟩,⟨(R (R (R (R Xdf u76 76) u84 84) u91 91) u124 124),XeF,(R XrC u28 28),(R (R (R (R Xdf u76 76) u84 84) u91 91) u124 124)⟩,⟨(R u8 XaR 8),XrD,(R u8 XaR 8),(R u8 XaR 8)⟩,⟨(R u45 XaS 45),(R (R (R XrE u22 22) u84 84) u86 86),(R u45 XaS 45),(R u45 XaS 45)⟩⟩,⟨⟨(R (R XeG u16 16) u28 28),(R (R XeH u28 28) u64 64),XrF,(R (R XeG u16 16) u28 28)⟩,⟨(R u113 XaT 113),XeI,(R u113 XaT 113),(R u113 XaT 113)⟩,⟨(R u109 XaU 109),(R (R (R XrG u22 22) u76 76) u86 86),(R u109 XaU 109),(R u109 XaU 109)⟩,⟨XaV,(R (R (R XrH u22 22) u86 86) u91 91),XaV,XaV⟩⟩⟩,⟨⟨⟨XeJ,XeK,(R (R XrI u22 22) u86 86),XeJ⟩,⟨(R (R XeL u72 72) u76 76),XeM,(R (R XrJ u16 16) u28 28),(R (R XeL u72 72) u76 76)⟩,⟨XaW,XrK,XaW,XaW⟩,⟨XaX,(R (R (R XrL u22 22) u84 84) u86 86),XaX,XaX⟩⟩,⟨⟨(R (R (R XeN u72 72) u76 76) u84 84),(R u127 (R u87 (zu 54 1 [62,38,22] (by decide)) 87) 127),(R (R XrM u22 22) u86 86),(R (R (R XeN u72 72) u76 76) u84 84)⟩,⟨(R u8 Xdg 8),XeO,(R XrN u28 28),(R u8 Xdg 8)⟩,⟨(R XaY u111 111),(R (R XrO u22 22) u86 86),(R XaY u111 111),(R XaY u111 111)⟩,⟨XaZ,XrP,XaZ,XaZ⟩⟩,⟨⟨(R u90 (R u78 XeP 78) 90),XeQ,XrQ,(R u90 (R u78 XeP 78) 90)⟩,⟨Xdh,XeR,(R XrR u64 64),Xdh⟩,⟨Xba,(R XrS u76 76),Xba,Xba⟩,⟨(R (R Xbb u16 16) u64 64),(R XrT u84 84),(R (R Xbb u16 16) u64 64),(R (R Xbb u16 16) u64 64)⟩⟩,⟨⟨(R (R (R u78 (R XeS u77 77) 78) u94 94) u110 110),(R XeT u64 64),(R (zp false [23,27] [40] 0 0 (by decide)) u28 28),(R (R (R u78 (R XeS u77 77) 78) u94 94) u110 110)⟩,⟨Xbc,XeU,Xbc,Xbc⟩,⟨(R Xbd u110 110),(R (R XrU u76 76) u91 91),(R Xbd u110 110),(R Xbd u110 110)⟩,⟨Xbe,(R (R (R XrV u22 22) u86 86) u91 91),Xbe,Xbe⟩⟩⟩,⟨⟨⟨XeV,XeW,(R (R XrW u22 22) u86 86),XeV⟩,⟨(R (R (R XeX u81 81) u84 84) u91 91),Xdi,(R (R (R XrX u16 16) u28 28) u95 95),(R (R (R XeX u81 81) u84 84) u91 91)⟩,⟨Xbf,XrY,Xbf,Xbf⟩,⟨Xbg,(R (R (R XrZ u22 22) u86 86) u91 91),Xbg,Xbg⟩⟩,⟨⟨XeY,XeZ,(R (R Xsa u22 22) u86 86),XeY⟩,⟨(R u90 (R u89 Xdj 89) 90),Xfa,Xsb,(R u90 (R u89 Xdj 89) 90)⟩,⟨Xbh,(R (R (R Xsc u22 22) u86 86) u91 91),Xbh,Xbh⟩,⟨Xbi,(R Xsd u124 124),Xbi,Xbi⟩⟩,⟨⟨Xfb,(R u90 Xfc 90),Xse,Xfb⟩,⟨Xbj,Xfd,Xbj,Xbj⟩,⟨Xbk,(R (R Xsf u76 76) u84 84),Xbk,Xbk⟩,⟨Xbl,(R Xsg u84 84),Xbl,Xbl⟩⟩,⟨⟨Xfe,(R (R (R Xff u94 94) u110 110) u125 125),(R (zp false [30,39] [40] 1 0 (by decide)) u95 95),Xfe⟩,⟨Xbm,Xfg,Xbm,Xbm⟩,⟨Xbn,(R Xsh u76 76),Xbn,Xbn⟩,⟨Xbo,(R (R Xsi u22 22) u86 86),Xbo,Xbo⟩⟩⟩,⟨⟨⟨Xfh,(R (R Xfi u86 86) u117 117),(R (R Xsj u22 22) u86 86),Xfh⟩,⟨Xfj,Xaa,(R (R Xsk u16 16) u95 95),Xfj⟩,⟨Xbp,Xsl,Xbp,Xbp⟩,⟨Xbq,(R (R Xsm u22 22) u86 86),Xbq,Xbq⟩⟩,⟨⟨(R u8 Xfk 8),(R Xfl u64 64),(R Xsn u91 91),(R u8 Xfk 8)⟩,⟨(R u90 Xdk 90),Xfm,(R Xso u28 28),(R u90 Xdk 90)⟩,⟨(R u8 Xbr 8),(R (R Xsp u22 22) u86 86),(R u8 Xbr 8),(R u8 Xbr 8)⟩,⟨Xbs,(R (R (R Xsq u22 22) u84 84) u86 86),Xbs,Xbs⟩⟩,⟨⟨Xfn,Xfo,Xsr,Xfn⟩,⟨(R (R Xbt u94 94) u95 95),Xfp,(R (R Xbt u94 94) u95 95),(R (R Xbt u94 94) u95 95)⟩,⟨(R Xbu u72 72),(R (R (R Xss u22 22) u76 76) u86 86),(R Xbu u72 72),(R Xbu u72 72)⟩,⟨(R (R Xbv u110 110) u111 111),(R (R Xst u84 84) u124 124),(R (R Xbv u110 110) u111 111),(R (R Xbv u110 110) u111 111)⟩⟩,⟨⟨(R Xfq u16 16),(R u127 (R (R (R (zl 62 1 [63,60,54,46,30] (by decide)) u95 95) u111 111) u125 125) 127),Xsu,(R Xfq u16 16)⟩,⟨Xbw,XaD,Xbw,Xbw⟩,⟨(R u43 Xbx 43),(R Xsv u76 76),(R u43 Xbx 43),(R u43 Xbx 43)⟩,⟨Xby,(R (R Xsw u22 22) u86 86),Xby,Xby⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Xfr 65) u69 69) u73 73) u81 81),(R (R Xfs u84 84) u124 124),(R (R Xsx u22 22) u86 86),(R (R (R (R u65 Xfr 65) u69 69) u73 73) u81 81)⟩,⟨(R u78 Xft 78),(R u127 (zu 63 1 [62,55,47] (by decide)) 127),(R Xsy u64 64),(R u78 Xft 78)⟩,⟨Xbz,Xsz,Xbz,Xbz⟩,⟨XbA,(R XsA u76 76),XbA,XbA⟩⟩,⟨⟨Xfu,(R u127 (R u87 (zu 54 1 [55,62,22] (by decide)) 87) 127),(R (R XsB u22 22) u86 86),Xfu⟩,⟨(R u87 (R u85 Xdl 85) 87),Xfv,(R (R XsC u16 16) u64 64),(R u87 (R u85 Xdl 85) 87)⟩,⟨(R XbB u110 110),(R (R XsD u76 76) u91 91),(R XbB u110 110),(R XbB u110 110)⟩,⟨XbC,(R (R XsE u22 22) u86 86),XbC,XbC⟩⟩,⟨⟨(R (R u8 Xfw 8) u16 16),Xfx,(R XsF u91 91),(R (R u8 Xfw 8) u16 16)⟩,⟨(R (R (R (R Xdm u14 14) u22 22) u26 26) u29 29),Xfy,(R XsG u28 28),(R (R (R (R Xdm u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u8 XbD 8),XsH,(R u8 XbD 8),(R u8 XbD 8)⟩,⟨XbE,(R (R (R (R XsI u22 22) u84 84) u86 86) u124 124),XbE,XbE⟩⟩,⟨⟨Xfz,(R (R XfA u28 28) u64 64),(R (R XsJ u16 16) u64 64),Xfz⟩,⟨(R u113 XbF 113),XfB,(R u113 XbF 113),(R u113 XbF 113)⟩,⟨XbG,(R (R (R (R XsK u22 22) u76 76) u86 86) u124 124),XbG,XbG⟩,⟨XbH,(R (R (R XsL u22 22) u86 86) u91 91),XbH,XbH⟩⟩⟩,⟨⟨⟨XfC,XfD,(R (R XsM u22 22) u86 86),XfC⟩,⟨(R u49 XfE 49),XfF,(R (R XsN u16 16) u95 95),(R u49 XfE 49)⟩,⟨XbI,XsO,XbI,XbI⟩,⟨XbJ,(R XsP u84 84),XbJ,XbJ⟩⟩,⟨⟨XfG,XfH,(R (R (R XsQ u22 22) u86 86) u124 124),XfG⟩,⟨(R u8 Xdn 8),XfI,(R XsR u28 28),(R u8 Xdn 8)⟩,⟨(R XbK u111 111),(R (R (R (zp true [19,21] [16] 0 0 (by decide)) u22 22) u84 84) u86 86),(R XbK u111 111),(R XbK u111 111)⟩,⟨XbL,(R XsS u124 124),XbL,XbL⟩⟩,⟨⟨(R u78 XfJ 78),(zu 57 1 [61,49,41] (by decide)),XsT,(R u78 XfJ 78)⟩,⟨Xdo,XfK,(R XsU u64 64),Xdo⟩,⟨XbM,(R (R (R (R XsV u22 22) u76 76) u84 84) u86 86),XbM,XbM⟩,⟨(R (R XbN u16 16) u64 64),(R XsW u84 84),(R (R XbN u16 16) u64 64),(R (R XbN u16 16) u64 64)⟩⟩,⟨⟨(R (R (R u78 (R XfL u77 77) 78) u94 94) u110 110),(R (R (zl 61 1 [60,63,57,53,45] (by decide)) u110 110) u125 125),(R XsX u28 28),(R (R (R u78 (R XfL u77 77) 78) u94 94) u110 110)⟩,⟨XbO,XfM,XbO,XbO⟩,⟨(R XbP u110 110),(R (R XsY u76 76) u91 91),(R XbP u110 110),(R XbP u110 110)⟩,⟨XbQ,(R (R (R (R XsZ u22 22) u86 86) u91 91) u124 124),XbQ,XbQ⟩⟩⟩,⟨⟨⟨XfN,XfO,(R (R (R Xta u22 22) u86 86) u124 124),XfN⟩,⟨XfP,XfQ,(R (R (R Xtb u16 16) u28 28) u64 64),XfP⟩,⟨XbR,Xdp,XbR,XbR⟩,⟨XbS,(R (R Xtc u22 22) u86 86),XbS,XbS⟩⟩,⟨⟨(R u8 XfR 8),XfS,(R (R (R Xtd u22 22) u86 86) u124 124),(R u8 XfR 8)⟩,⟨(R u90 (R u89 Xdq 89) 90),XfT,(R Xte u64 64),(R u90 (R u89 Xdq 89) 90)⟩,⟨(R u8 XbT 8),(R (R Xtf u22 22) u86 86),(R u8 XbT 8),(R u8 XbT 8)⟩,⟨XbU,(R (R (R (R Xtg u22 22) u84 84) u86 86) u91 91),XbU,XbU⟩⟩,⟨⟨XfU,(R (R XfV u121 121) u124 124),Xth,XfU⟩,⟨XbV,XfW,XbV,XbV⟩,⟨XbW,(R (R (R (R Xti u22 22) u76 76) u86 86) u91 91),XbW,XbW⟩,⟨(R (R XbX u110 110) u111 111),(R Xtj u84 84),(R (R XbX u110 110) u111 111),(R (R XbX u110 110) u111 111)⟩⟩,⟨⟨(R XfX u16 16),(R (R XfY u94 94) u110 110),(R (R (zp false [3,15,30] [] 0 0 (by decide)) u16 16) u95 95),(R XfX u16 16)⟩,⟨XbY,Xtk,XbY,XbY⟩,⟨XbZ,(R Xtl u76 76),XbZ,XbZ⟩,⟨Xca,(R (R Xtm u22 22) u86 86),Xca,Xca⟩⟩⟩,⟨⟨⟨XfZ,(R (R Xga u86 86) u117 117),(R (R (zp true [21,38,55] [] 0 0 (by decide)) u22 22) u86 86),XfZ⟩,⟨Xgb,Xgc,(R (R (zp false [15,30,57] [] 0 0 (by decide)) u16 16) u95 95),Xgb⟩,⟨Xcb,Xtn,Xcb,Xcb⟩,⟨Xcc,(R (R Xto u22 22) u86 86),Xcc,Xcc⟩⟩,⟨⟨(R u8 Xgd 8),(R Xge u64 64),(R Xtp u91 91),(R u8 Xgd 8)⟩,⟨(R (R u90 Xdr 90) u94 94),Xgf,(R Xtq u28 28),(R (R u90 Xdr 90) u94 94)⟩,⟨(R u8 Xcd 8),(R (R Xtr u22 22) u86 86),(R u8 Xcd 8),(R u8 Xcd 8)⟩,⟨Xce,(R (R (R Xts u22 22) u84 84) u86 86),Xce,Xce⟩⟩,⟨⟨(R Xgg u16 16),(R u127 bk107.2.2.2.2.2.2 127),Xtt,(R Xgg u16 16)⟩,⟨(R (R Xcf u94 94) u95 95),Xgh,(R (R Xcf u94 94) u95 95),(R (R Xcf u94 94) u95 95)⟩,⟨(R Xcg u72 72),(R (R (R Xtu u22 22) u76 76) u86 86),(R Xcg u72 72),(R Xcg u72 72)⟩,⟨(R u49 Xch 49),(R Xtv u84 84),(R u49 Xch 49),(R u49 Xch 49)⟩⟩,⟨⟨(R (R (R Xgi u77 77) u95 95) u111 111),(R u127 (R (R (R (zl 62 1 [60,58,54,46,30] (by decide)) u95 95) u111 111) u125 125) 127),(R Xtw u64 64),(R (R (R Xgi u77 77) u95 95) u111 111)⟩,⟨Xci,Xtx,Xci,Xci⟩,⟨Xcj,(R Xty u76 76),Xcj,Xcj⟩,⟨Xck,(R (R (R Xtz u22 22) u86 86) u124 124),Xck,Xck⟩⟩⟩⟩,⟨⟨⟨⟨Xgj,(R (R Xgk u84 84) u124 124),(R (R XtA u22 22) u86 86),Xgj⟩,⟨Xgl,(R u127 (zu 63 1 [62,55,31] (by decide)) 127),(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u95 95),Xgl⟩,⟨Xcl,Xcm,Xcl,Xcl⟩,⟨Xcn,(R XtB u76 76),Xcn,Xcn⟩⟩,⟨⟨(R (R Xgm u72 72) u76 76),(R u127 (zu 54 1 [50,62,38] (by decide)) 127),(R (R (R XtC u22 22) u86 86) u124 124),(R (R Xgm u72 72) u76 76)⟩,⟨Xds,Xgn,(R XtD u64 64),Xds⟩,⟨Xco,(R XtE u76 76),Xco,Xco⟩,⟨Xcp,(R XtF u91 91),Xcp,Xcp⟩⟩,⟨⟨Xgo,Xgp,XtG,Xgo⟩,⟨Xdt,(zb 30 1 (by decide)),(R (R XtH u28 28) u64 64),Xdt⟩,⟨(R u8 Xcq 8),XtI,(R u8 Xcq 8),(R u8 Xcq 8)⟩,⟨(R Xcr u64 64),(R (R (R XtJ u22 22) u84 84) u86 86),(R Xcr u64 64),(R Xcr u64 64)⟩⟩,⟨⟨Xgq,Xgr,(R (R XtK u16 16) u64 64),Xgq⟩,⟨Xcs,Xgs,Xcs,Xcs⟩,⟨Xct,(R (R (R XtL u22 22) u76 76) u86 86),Xct,Xct⟩,⟨Xcu,(R (R (R XtM u22 22) u86 86) u91 91),Xcu,Xcu⟩⟩⟩,⟨⟨⟨Xgt,Xgu,(R (R XtN u22 22) u86 86),Xgt⟩,⟨(R (R (R Xgv u81 81) u84 84) u86 86),Xgw,(R XtO u16 16),(R (R (R Xgv u81 81) u84 84) u86 86)⟩,⟨Xcv,XtP,Xcv,Xcv⟩,⟨Xcw,(R XtQ u84 84),Xcw,Xcw⟩⟩,⟨⟨(R u78 Xgx 78),Xgy,(R (R XtR u22 22) u86 86),(R u78 Xgx 78)⟩,⟨(R u87 Xdu 87),Xgz,(R XtS u28 28),(R u87 Xdu 87)⟩,⟨(R Xcx u111 111),(R (R (R XtT u22 22) u84 84) u86 86),(R Xcx u111 111),(R Xcx u111 111)⟩,⟨Xcy,XtU,Xcy,Xcy⟩⟩,⟨⟨(R u90 (R u78 XgA 78) 90),(R u90 XgB 90),XtV,(R u90 (R u78 XgA 78) 90)⟩,⟨(R (R (R Xdv u16 16) u28 28) u64 64),XgC,(R XtW u64 64),(R (R (R Xdv u16 16) u28 28) u64 64)⟩,⟨Xcz,(R (R XtX u76 76) u84 84),Xcz,Xcz⟩,⟨(R (R XcA u16 16) u64 64),(R XtY u84 84),(R (R XcA u16 16) u64 64),(R (R XcA u16 16) u64 64)⟩⟩,⟨⟨(R (R (R u78 (R XgD u77 77) 78) u94 94) u110 110),(R (R (R XgE u94 94) u110 110) u125 125),XtZ,(R (R (R u78 (R XgD u77 77) 78) u94 94) u110 110)⟩,⟨XcB,Xab,XcB,XcB⟩,⟨(R XcC u110 110),(R (R Xua u76 76) u91 91),(R XcC u110 110),(R XcC u110 110)⟩,⟨XcD,(R (R (R Xub u22 22) u86 86) u91 91),XcD,XcD⟩⟩⟩,⟨⟨⟨XgF,(zu 53 1 [49,61,37] (by decide)),(R (R Xuc u22 22) u86 86),XgF⟩,⟨XgG,Xcm,(R (R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94) u95 95),XgG⟩,⟨(R (R XcE u69 69) u117 117),Xdw,(R (R XcE u69 69) u117 117),(R (R XcE u69 69) u117 117)⟩,⟨XcF,(R (R Xud u22 22) u86 86),XcF,XcF⟩⟩,⟨⟨(R u87 XgH 87),XgI,(R Xue u91 91),(R u87 XgH 87)⟩,⟨(R u90 (R u89 Xdx 89) 90),XgJ,(R Xuf u64 64),(R u90 (R u89 Xdx 89) 90)⟩,⟨XcG,(R (R Xug u22 22) u86 86),XcG,XcG⟩,⟨XcH,(R (R (R Xuh u22 22) u84 84) u86 86),XcH,XcH⟩⟩,⟨⟨XgK,XgL,Xui,XgK⟩,⟨XcI,XgM,XcI,XcI⟩,⟨XcJ,(R (R (R Xuj u22 22) u76 76) u86 86),XcJ,XcJ⟩,⟨(R (R XcK u110 110) u111 111),(R Xuk u84 84),(R (R XcK u110 110) u111 111),(R (R XcK u110 110) u111 111)⟩⟩,⟨⟨(R XgN u16 16),(R u127 (R (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) u125 125) 127),(R Xul u16 16),(R XgN u16 16)⟩,⟨XcL,Xum,XcL,XcL⟩,⟨XcM,(R Xun u76 76),XcM,XcM⟩,⟨XcN,(R (R Xuo u22 22) u86 86),XcN,XcN⟩⟩⟩,⟨⟨⟨(R u8 XgO 8),XgP,(R (R (R Xup u22 22) u86 86) u124 124),(R u8 XgO 8)⟩,⟨XgQ,XgR,(R (R (R Xuq u16 16) u64 64) u95 95),XgQ⟩,⟨XcO,(R (R (R Xur u22 22) u76 76) u86 86),XcO,XcO⟩,⟨XcP,(R (R Xus u22 22) u86 86),XcP,XcP⟩⟩,⟨⟨(R u8 XgS 8),XgT,(R Xut u91 91),(R u8 XgS 8)⟩,⟨(R (R Xdy u25 25) u28 28),XgU,(R Xuu u28 28),(R (R Xdy u25 25) u28 28)⟩,⟨(R u8 XcQ 8),(R (R (R Xuv u22 22) u86 86) u124 124),(R u8 XcQ 8),(R u8 XcQ 8)⟩,⟨(R u45 XcR 45),(R (R (R Xuw u22 22) u84 84) u86 86),(R u45 XcR 45),(R u45 XcR 45)⟩⟩,⟨⟨(R (R XgV u16 16) u28 28),(R XgW u64 64),Xux,(R (R XgV u16 16) u28 28)⟩,⟨(R XcS u94 94),XgX,(R XcS u94 94),(R XcS u94 94)⟩,⟨(R u45 XcT 45),(R (R (R Xuy u22 22) u76 76) u86 86),(R u45 XcT 45),(R u45 XcT 45)⟩,⟨XcU,(R (R (R Xuz u22 22) u86 86) u91 91),XcU,XcU⟩⟩,⟨⟨(R (R (R XgY u77 77) u95 95) u111 111),(R u127 (zu 63 1 [62,61,55] (by decide)) 127),(R XuA u28 28),(R (R (R XgY u77 77) u95 95) u111 111)⟩,⟨XcV,XuB,XcV,XcV⟩,⟨XcW,(R XuC u76 76),XcW,XcW⟩,⟨XcX,(R (R XuD u22 22) u86 86),XcX,XcX⟩⟩⟩⟩⟩
    exact refute (finish_target 5 217 (init4 good) p10948 ok10948)
  · have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
    have good : Claims4 f s38733 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,Xtk,(R (zp false [6,20,63] [] 0 0 (by decide)) u64 64),bk1.1.1.1.1.2.1⟩,⟨(R u87 XuF 87),(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),(R XtW u64 64),(R u87 XuF 87)⟩,⟨Xhd,(R (R Xta u22 22) u124 124),Xhd,Xhd⟩,⟨Xhe,(zp false [9,53] [40] 1 0 (by decide)),Xhe,Xhe⟩⟩,⟨⟨(R (R (R XuG u72 72) u76 76) u84 84),(R (zp true [11,14] [16] 1 0 (by decide)) u76 76),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R (R (R XuG u72 72) u76 76) u84 84)⟩,⟨Xhf,(R (R (zp true [11,37,62] [] 0 0 (by decide)) u76 76) u127 127),Xhf,Xhf⟩,⟨Xhg,(R (zp true [26,61,62] [] 0 0 (by decide)) u127 127),Xhg,Xhg⟩,⟨Xhh,(zp false [20,54] [46] 0 1 (by decide)),Xhh,Xhh⟩⟩,⟨⟨(R XuH u77 77),(R (R (zp true [19,62] [16] 1 0 (by decide)) u84 84) u127 127),(zp false [17,39,53] [] 0 0 (by decide)),(R XuH u77 77)⟩,⟨(R XaI u94 94),(zp true [14,35,38] [] 0 0 (by decide)),(R XaI u94 94),(R XaI u94 94)⟩,⟨(R XbX u110 110),(R (zp true [35,61,62] [] 0 0 (by decide)) u127 127),(R XbX u110 110),(R XbX u110 110)⟩,⟨(R (R Xhi u124 124) u127 127),(zp false [3,5,23] [] 0 0 (by decide)),(R (R Xhi u124 124) u127 127),(R (R Xhi u124 124) u127 127)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [31,62] [16] 1 0 (by decide)) u127 127),(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Xhj,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u84 84) u127 127),Xhj,Xhj⟩,⟨Xhk,(zp false [3,20] [46] 0 1 (by decide)),Xhk,Xhk⟩,⟨Xhl,(zp false [3,33,57] [] 0 0 (by decide)),Xhl,Xhl⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 53 0 (by decide)),(zp false [6,51,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R u87 Xhm 87),(R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u84 84),(R u87 Xhm 87),(R u87 Xhm 87)⟩,⟨(R u8 Xap 8),(R (R (zp true [21,47,62] [] 0 0 (by decide)) u22 22) u127 127),(R u8 Xap 8),(R u8 Xap 8)⟩,⟨Xhn,(zp false [17,18] [46] 0 1 (by decide)),Xhn,Xhn⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),bk65.2.2.2.1.1⟩,⟨Xho,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u76 76) u124 124),Xho,Xho⟩,⟨Xbg,(zp true [31,38,41] [] 0 0 (by decide)),Xbg,Xbg⟩,⟨Xhp,(zp false [23,53] [46] 0 1 (by decide)),Xhp,Xhp⟩⟩,⟨⟨XgK,(R Xtr u22 22),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),XgK⟩,⟨Xbc,(zp true [14,38,55] [] 0 0 (by decide)),Xbc,Xbc⟩,⟨Xhq,(R (zp true [37,55,59] [] 0 0 (by decide)) u124 124),Xhq,Xhq⟩,⟨Xcm,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Xcm,Xcm⟩⟩,⟨⟨(R XuL u23 23),(zp true [35,61] [32] 0 1 (by decide)),(R (zp false [27,39,57] [] 0 0 (by decide)) u28 28),(R XuL u23 23)⟩,⟨Xhr,(R (zp true [19,38,61] [] 0 0 (by decide)) u84 84),Xhr,Xhr⟩,⟨(R (R Xfs u84 84) u124 124),(zp false [3,57] [46] 0 1 (by decide)),(R (R Xfs u84 84) u124 124),(R (R Xfs u84 84) u124 124)⟩,⟨Xhs,(zp false [5,6,23] [] 0 0 (by decide)),Xhs,Xhs⟩⟩⟩,⟨⟨⟨XdR,(zb 55 4 (by decide)),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),XdR⟩,⟨(R u87 Xdu 87),(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),(R u87 Xdu 87),(R u87 Xdu 87)⟩,⟨(R Xht u72 72),(zp true [26,35,38] [] 0 0 (by decide)),(R Xht u72 72),(R Xht u72 72)⟩,⟨XdM,(zp false [18,20] [40] 1 0 (by decide)),XdM,XdM⟩⟩,⟨⟨(R u8 XuM 8),(zp true [14,35] [32] 0 1 (by decide)),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),(R u8 XuM 8)⟩,⟨(R (R (R Xhu u22 22) u26 26) u29 29),(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),(R (R (R Xhu u22 22) u26 26) u29 29),(R (R (R Xhu u22 22) u26 26) u29 29)⟩,⟨Xcy,(zp true [31,55,61] [] 0 0 (by decide)),Xcy,Xcy⟩,⟨Xhv,(R (R (zp false [27,63] [46] 0 1 (by decide)) u28 28) u64 64),Xhv,Xhv⟩⟩,⟨⟨Xfz,Xqx,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),Xfz⟩,⟨Xhw,(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),Xhw,Xhw⟩,⟨Xhx,(R (zp true [38,55,62] [] 0 0 (by decide)) u127 127),Xhx,Xhx⟩,⟨Xhy,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Xhy,Xhy⟩⟩,⟨⟨XgQ,(zp true [38,41] [32] 0 1 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),XgQ⟩,⟨XcO,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u84 84) u127 127),XcO,XcO⟩,⟨Xhz,(zp false [5,51] [46] 0 1 (by decide)),Xhz,Xhz⟩,⟨XgM,(R (zp false [5,23,27] [] 0 0 (by decide)) u28 28),XgM,XgM⟩⟩⟩,⟨⟨⟨XfZ,(zb 59 5 (by decide)),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),XfZ⟩,⟨(R u93 XhA 93),(R (R (zp true [11,31,59] [] 0 0 (by decide)) u76 76) u124 124),(R u93 XhA 93),(R u93 XhA 93)⟩,⟨(R XcC u110 110),(zp true [26,38,61] [] 0 0 (by decide)),(R XcC u110 110),(R XcC u110 110)⟩,⟨Xfx,(zp false [20,23] [40] 1 0 (by decide)),Xfx,Xfx⟩⟩,⟨⟨(R u8 XgS 8),(R (zp true [19,26] [32] 0 0 (by decide)) u84 84),(R (zp false [17,23,27] [] 0 0 (by decide)) u28 28),(R u8 XgS 8)⟩,⟨(R u93 XhB 93),(zp true [14,26,38] [] 0 0 (by decide)),(R u93 XhB 93),(R u93 XhB 93)⟩,⟨(R u45 Xah 45),(zp true [35,38,61] [] 0 0 (by decide)),(R u45 Xah 45),(R u45 Xah 45)⟩,⟨XhC,(R (zp false [39,63] [40] 1 0 (by decide)) u64 64),XhC,XhC⟩⟩,⟨⟨XuN,(zp true [31,37] [32] 0 1 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),XuN⟩,⟨XhD,(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),XhD,XhD⟩,⟨Xbo,(R (zp true [47,59,61] [] 0 0 (by decide)) u124 124),Xbo,Xbo⟩,⟨XhE,(zp false [3,24,39] [] 0 0 (by decide)),XhE,XhE⟩⟩,⟨⟨XuO,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),XuO⟩,⟨XhF,(R Xsw u22 22),XhF,XhF⟩,⟨XeW,(zp false [6,39] [46] 0 1 (by decide)),XeW,XeW⟩,⟨XfB,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),XfB,XfB⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,Xtx,(R (zp false [6,27,39] [] 0 0 (by decide)) u28 28),bk1.1.1.2.1.2.1⟩,⟨(R u87 XhG 87),(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),(R u87 XhG 87),(R u87 XhG 87)⟩,⟨XhH,(R Xsj u22 22),XhH,XhH⟩,⟨XhI,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),XhI,XhI⟩⟩,⟨⟨(R (R (R XdU u72 72) u76 76) u84 84),(R (R (zp true [11,21] [16] 1 0 (by decide)) u22 22) u76 76),(R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64),(R (R (R XdU u72 72) u76 76) u84 84)⟩,⟨(R Xdy u28 28),(R (R (zp true [11,38,59] [] 0 0 (by decide)) u76 76) u124 124),(R Xdy u28 28),(R Xdy u28 28)⟩,⟨XhJ,(zp true [31,35,47] [] 0 0 (by decide)),XhJ,XhJ⟩,⟨XeQ,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),XeQ,XeQ⟩⟩,⟨⟨(R (R XdW u14 14) u26 26),(R Xtf u22 22),(zp false [17,51,54] [] 0 0 (by decide)),(R (R XdW u14 14) u26 26)⟩,⟨(R XcS u94 94),(R XsS u124 124),(R XcS u94 94),(R XcS u94 94)⟩,⟨XhK,(R (zp true [37,38,59] [] 0 0 (by decide)) u124 124),XhK,XhK⟩,⟨(R (R XhL u124 124) u127 127),(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),(R (R XhL u124 124) u127 127),(R (R XhL u124 124) u127 127)⟩⟩,⟨⟨XuQ,(zp true [35,38] [16] 1 0 (by decide)),(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),XuQ⟩,⟨XhM,(R XtY u84 84),XhM,XhM⟩,⟨XhN,(R (zp false [3,27] [40] 1 0 (by decide)) u28 28),XhN,XhN⟩,⟨XhO,(zp false [3,39,54] [] 0 0 (by decide)),XhO,XhO⟩⟩⟩,⟨⟨⟨XuR,(zb 53 4 (by decide)),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),XuR⟩,⟨(R u87 XhP 87),(R (R (R (zp true [11,19,62] [] 0 0 (by decide)) u76 76) u84 84) u127 127),(R u87 XhP 87),(R u87 XhP 87)⟩,⟨Xcz,(R (R Xtd u22 22) u124 124),Xcz,Xcz⟩,⟨Xgy,(zp false [17,23] [46] 0 1 (by decide)),Xgy,Xgy⟩⟩,⟨⟨(R u8 XuS 8),(R (zp true [11,55] [16] 1 0 (by decide)) u76 76),(R (R Xuq u16 16) u64 64),(R u8 XuS 8)⟩,⟨XhQ,(R (R (R (zp true [11,59,62] [] 0 0 (by decide)) u76 76) u124 124) u127 127),XhQ,XhQ⟩,⟨Xbq,(zp true [31,38,61] [] 0 0 (by decide)),Xbq,Xbq⟩,⟨XhR,(zp false [23,57] [46] 0 1 (by decide)),XhR,XhR⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [21,61] [32] 0 1 (by decide)) u22 22),(zp false [18,39,51] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨XcB,(zp true [14,41,47] [] 0 0 (by decide)),XcB,XcB⟩,⟨XhS,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u124 124) u127 127),XhS,XhS⟩,⟨XhT,(R Xul u16 16),XhT,XhT⟩⟩,⟨⟨(R u87 XuU 87),(zp true [37,41] [32] 0 1 (by decide)),(R XrC u28 28),(R u87 XuU 87)⟩,⟨XaE,(R (R (zp true [19,41,59] [] 0 0 (by decide)) u84 84) u124 124),XaE,XaE⟩,⟨(R (R XdS u84 84) u124 124),(zp false [5,9] [46] 0 1 (by decide)),(R (R XdS u84 84) u124 124),(R (R XdS u84 84) u124 124)⟩,⟨XeR,(zp false [5,6,54] [] 0 0 (by decide)),XeR,XeR⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 57 0 (by decide)),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.2.2⟩,⟨(R (R XhU u26 26) u29 29),(R XrU u76 76),(R (R XhU u26 26) u29 29),(R (R XhU u26 26) u29 29)⟩,⟨(R u109 XaU 109),(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),(R u109 XaU 109),(R u109 XaU 109)⟩,⟨XhV,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),XhV,XhV⟩⟩,⟨⟨XuW,(zp true [14,47] [16] 1 0 (by decide)),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),XuW⟩,⟨XhW,(R Xud u22 22),XhW,XhW⟩,⟨XhX,(R (zp true [31,61,62] [] 0 0 (by decide)) u127 127),XhX,XhX⟩,⟨(R u109 (R u93 XhY 93) 109),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R u109 (R u93 XhY 93) 109),(R u109 (R u93 XhY 93) 109)⟩⟩,⟨⟨(R (R (R u78 (R XeS u77 77) 78) u94 94) u110 110),(zp true [26,61] [16] 1 0 (by decide)),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),(R (R (R u78 (R XeS u77 77) 78) u94 94) u110 110)⟩,⟨XhZ,(R (R Xuh u22 22) u84 84),XhZ,XhZ⟩,⟨Xia,Xux,Xia,Xia⟩,⟨XdV,(zp false [3,18,51] [] 0 0 (by decide)),XdV,XdV⟩⟩,⟨⟨(R (R XuX u22 22) u23 23),(zp true [38,61] [32] 0 1 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R (R XuX u22 22) u23 23)⟩,⟨Xib,(R XsL u22 22),Xib,Xib⟩,⟨Xic,(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),Xic,Xic⟩,⟨Xid,(R (zp false [5,27,39] [] 0 0 (by decide)) u28 28),Xid,Xid⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,Xrg,(R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64),bk65.2.1.1.2.2.1⟩,⟨(R u90 Xie 90),(R Xsh u76 76),(R u90 Xie 90),(R u90 Xie 90)⟩,⟨Xif,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Xif,Xif⟩,⟨Xig,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Xig,Xig⟩⟩,⟨⟨(R u8 XuZ 8),(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(R (zp false [17,27,39] [] 0 0 (by decide)) u28 28),(R u8 XuZ 8)⟩,⟨Xdo,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Xdo,Xdo⟩,⟨(R u109 Xih 109),(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),(R u109 Xih 109),(R u109 Xih 109)⟩,⟨(R (R Xff u94 94) u110 110),(zp false [51,54] [46] 0 1 (by decide)),(R (R Xff u94 94) u110 110),(R (R Xff u94 94) u110 110)⟩⟩,⟨⟨Xva,(zp true [31,41] [32] 0 1 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),Xva⟩,⟨XaW,(R XqL u84 84),XaW,XaW⟩,⟨XcN,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u124 124) u127 127),XcN,XcN⟩,⟨Xii,(R (zp false [3,27,39] [] 0 0 (by decide)) u28 28),Xii,Xii⟩⟩,⟨⟨Xvb,(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),(R XsU u64 64),Xvb⟩,⟨Xij,(R Xqo u22 22),Xij,Xij⟩,⟨Xik,(R (zp false [6,63] [40] 1 0 (by decide)) u64 64),Xik,Xik⟩,⟨Xil,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Xil,Xil⟩⟩⟩⟩,⟨⟨⟨⟨Xey,(zb 48 3 (by decide)),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Xey⟩,⟨(R u87 Xim 87),(R (R (zp true [11,14,62] [] 0 0 (by decide)) u76 76) u127 127),(R u87 Xim 87),(R u87 Xim 87)⟩,⟨Xin,(R Xrx u22 22),Xin,Xin⟩,⟨(R u87 Xio 87),(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),(R u87 Xio 87),(R u87 Xio 87)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [11,26] [16] 1 0 (by decide)) u76 76),(R (R XrX u16 16) u28 28),bk1.2.2.1.1.2.2⟩,⟨Xip,(R Xqq u76 76),Xip,Xip⟩,⟨Xam,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),Xam,Xam⟩,⟨(R Xiq u26 26),(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),(R Xiq u26 26),(R Xiq u26 26)⟩⟩,⟨⟨(R u90 (R u78 Xvd 78) 90),(R (zp true [21,38] [16] 1 0 (by decide)) u22 22),(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),(R u90 (R u78 Xvd 78) 90)⟩,⟨(R u49 Xir 49),(zp true [14,37,41] [] 0 0 (by decide)),(R u49 Xir 49),(R u49 Xir 49)⟩,⟨Xis,Xsr,Xis,Xis⟩,⟨Xit,(zp false [3,6,30] [] 0 0 (by decide)),Xit,Xit⟩⟩,⟨⟨(R Xve u26 26),(zp true [35,55] [32] 0 1 (by decide)),(R (R Xrj u28 28) u64 64),(R Xve u26 26)⟩,⟨Xiu,(R (zp true [19,37,38] [] 0 0 (by decide)) u84 84),Xiu,Xiu⟩,⟨XcX,(zp false [3,30] [46] 0 1 (by decide)),XcX,XcX⟩,⟨Xiv,(zp false [3,51,54] [] 0 0 (by decide)),Xiv,Xiv⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,XcZ,(zp false [9,23,39] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Xds,(R (R Xss u22 22) u76 76),Xds,Xds⟩,⟨Xiw,(zp true [26,31,37] [] 0 0 (by decide)),Xiw,Xiw⟩,⟨XfS,(zp false [17,39] [40] 1 0 (by decide)),XfS,XfS⟩⟩,⟨⟨(R u78 Xvg 78),(R (zp true [11,61] [32] 0 1 (by decide)) u76 76),(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),(R u78 Xvg 78)⟩,⟨(R u93 Xix 93),(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),(R u93 Xix 93),(R u93 Xix 93)⟩,⟨XbC,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),XbC,XbC⟩,⟨(R XgW u64 64),(zp false [24,54] [46] 0 1 (by decide)),(R XgW u64 64),(R XgW u64 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [26,31] [32] 0 1 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨Xbm,(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127),Xbm,Xbm⟩,⟨Xiy,(zp true [38,41,61] [] 0 0 (by decide)),Xiy,Xiy⟩,⟨Xiz,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Xiz,Xiz⟩⟩,⟨⟨Xvi,(R (zp true [37,59] [16] 0 0 (by decide)) u124 124),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Xvi⟩,⟨XiA,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u124 124),XiA,XiA⟩,⟨XiB,(zp false [5,20] [40] 1 0 (by decide)),XiB,XiB⟩,⟨Xaa,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u28 28),Xaa,Xaa⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 57 5 (by decide)),(R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64),bk1.2.1.2.1.2.2⟩,⟨(R u90 XiC 90),(R (zp true [11,26,61] [] 0 0 (by decide)) u76 76),(R u90 XiC 90),(R u90 XiC 90)⟩,⟨XbG,Xsn,XbG,XbG⟩,⟨XiD,(zp false [18,39] [40] 1 0 (by decide)),XiD,XiD⟩⟩,⟨⟨(R u87 Xvk 87),(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(zp false [17,18,23] [] 0 0 (by decide)),(R u87 Xvk 87)⟩,⟨XiE,(R Xus u22 22),XiE,XiE⟩,⟨(R (R u109 (R Xax u77 77) 109) u110 110),XtV,(R (R u109 (R Xax u77 77) 109) u110 110),(R (R u109 (R Xax u77 77) 109) u110 110)⟩,⟨XiF,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),XiF,XiF⟩⟩,⟨⟨Xfe,(R (zp true [26,62] [16] 1 0 (by decide)) u127 127),(R (zp false [23,24,63] [] 0 0 (by decide)) u64 64),Xfe⟩,⟨XaO,(R (R Xuw u22 22) u84 84),XaO,XaO⟩,⟨Xcu,Xqz,Xcu,Xcu⟩,⟨XiG,(zp false [3,20,39] [] 0 0 (by decide)),XiG,XiG⟩⟩,⟨⟨(R u87 Xvl 87),(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),(zp false [30,33,39] [] 0 0 (by decide)),(R u87 Xvl 87)⟩,⟨(R XiH u110 110),(R (R XsZ u22 22) u124 124),(R XiH u110 110),(R XiH u110 110)⟩,⟨(R XiI u22 22),(zp false [6,18] [46] 0 1 (by decide)),(R XiI u22 22),(R XiI u22 22)⟩,⟨XiJ,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),XiJ,XiJ⟩⟩⟩,⟨⟨⟨Xvm,(zb 62 0 (by decide)),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Xvm⟩,⟨(R u90 XiK 90),(R (R (zp true [11,35,59] [] 0 0 (by decide)) u76 76) u124 124),(R u90 XiK 90),(R u90 XiK 90)⟩,⟨XcM,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),XcM,XcM⟩,⟨XiL,(zp false [20,33] [46] 0 1 (by decide)),XiL,XiL⟩⟩,⟨⟨(R (R u8 XdL 8) u16 16),(R (zp true [19,41] [32] 0 1 (by decide)) u84 84),(R (R (zp false [17,27,63] [] 0 0 (by decide)) u28 28) u64 64),(R (R u8 XdL 8) u16 16)⟩,⟨XiM,(zp true [14,31,37] [] 0 0 (by decide)),XiM,XiM⟩,⟨(R Xaq u16 16),(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),(R Xaq u16 16),(R Xaq u16 16)⟩,⟨(R XiN u64 64),(zp false [53,54] [46] 0 1 (by decide)),(R XiN u64 64),(R XiN u64 64)⟩⟩,⟨⟨Xgl,(zp true [31,55] [16] 1 0 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),Xgl⟩,⟨XiO,(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),XiO,XiO⟩,⟨XiP,(zp false [3,6] [46] 0 1 (by decide)),XiP,XiP⟩,⟨XiQ,(R (zp false [3,27,57] [] 0 0 (by decide)) u28 28),XiQ,XiQ⟩⟩,⟨⟨(R Xvn u94 94),(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),(zp false [39,53,54] [] 0 0 (by decide)),(R Xvn u94 94)⟩,⟨XaY,(R XtA u22 22),XaY,XaY⟩,⟨XiR,(zp false [9,23] [40] 1 0 (by decide)),XiR,XiR⟩,⟨XiS,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),XiS,XiS⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 51 1 (by decide)),(zp false [6,39,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R u87 XiT 87),(R (R XtX u76 76) u84 84),(R u87 XiT 87),(R u87 XiT 87)⟩,⟨(R u8 XaR 8),(R (R (zp true [21,41,62] [] 0 0 (by decide)) u22 22) u127 127),(R u8 XaR 8),(R u8 XaR 8)⟩,⟨(R u87 XiU 87),(R (R XsJ u16 16) u64 64),(R u87 XiU 87),(R u87 XiU 87)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [11,31] [32] 0 0 (by decide)) u76 76),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u28 28),bk65.2.2.1.2.1.2⟩,⟨XiV,(R XsA u76 76),XiV,XiV⟩,⟨XbJ,(zp true [31,37,55] [] 0 0 (by decide)),XbJ,XbJ⟩,⟨(R u90 Xfc 90),XtZ,(R u90 Xfc 90),(R u90 Xfc 90)⟩⟩,⟨⟨(R u90 (R u78 XgA 78) 90),(R (zp true [21,47] [16] 0 0 (by decide)) u22 22),(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),(R u90 (R u78 XgA 78) 90)⟩,⟨Xcs,(zp true [14,37,61] [] 0 0 (by decide)),Xcs,Xcs⟩,⟨XcU,(zp true [37,47,55] [] 0 0 (by decide)),XcU,XcU⟩,⟨XcZ,(zp false [3,9,39] [] 0 0 (by decide)),XcZ,XcZ⟩⟩,⟨⟨(R u90 Xvq 90),(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(R (R (zp false [27,33,63] [] 0 0 (by decide)) u28 28) u64 64),(R u90 Xvq 90)⟩,⟨XiW,(R (zp true [19,37,61] [] 0 0 (by decide)) u84 84),XiW,XiW⟩,⟨XiX,(zp false [3,51] [40] 1 0 (by decide)),XiX,XiX⟩,⟨XdN,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),XdN,XdN⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 55 1 (by decide)),(zp false [9,33,39] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R u8 Xdn 8),(R (R XrG u22 22) u76 76),(R u8 Xdn 8),(R u8 Xdn 8)⟩,⟨(R XiY u72 72),Xue,(R XiY u72 72),(R XiY u72 72)⟩,⟨(R Xfl u64 64),(zp false [17,53] [46] 0 1 (by decide)),(R Xfl u64 64),(R Xfl u64 64)⟩⟩,⟨⟨(R Xeg u72 72),(R XrO u22 22),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),(R Xeg u72 72)⟩,⟨(R (R u93 (R XdA u77 77) 93) u94 94),(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),(R (R u93 (R XdA u77 77) 93) u94 94),(R (R u93 (R XdA u77 77) 93) u94 94)⟩,⟨XaZ,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),XaZ,XaZ⟩,⟨(R (R XfA u28 28) u64 64),(R (zp false [27,53] [40] 1 0 (by decide)) u28 28),(R (R XfA u28 28) u64 64),(R (R XfA u28 28) u64 64)⟩⟩,⟨⟨(R (R XgV u16 16) u28 28),(zp true [26,41] [32] 0 1 (by decide)),(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),(R (R XgV u16 16) u28 28)⟩,⟨XiZ,(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),XiZ,XiZ⟩,⟨Xja,(zp true [38,47,61] [] 0 0 (by decide)),Xja,Xja⟩,⟨XgR,(R (zp false [3,17,27] [] 0 0 (by decide)) u28 28),XgR,XgR⟩⟩,⟨⟨Xeq,(zp true [37,61] [16] 1 0 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Xeq⟩,⟨Xjb,(R Xtv u84 84),Xjb,Xjb⟩,⟨Xjc,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),Xjc,Xjc⟩,⟨Xfd,(zp false [5,17,39] [] 0 0 (by decide)),Xfd,Xfd⟩⟩⟩,⟨⟨⟨XgF,XsO,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u28 28),XgF⟩,⟨(R u90 Xjd 90),(R (zp true [11,31,38] [] 0 0 (by decide)) u76 76),(R u90 Xjd 90),(R u90 Xjd 90)⟩,⟨Xje,(zp true [26,37,61] [] 0 0 (by decide)),Xje,Xje⟩,⟨Xjf,(zp false [18,53] [46] 0 1 (by decide)),Xjf,Xjf⟩⟩,⟨⟨(R u8 Xfk 8),(R (R (zp true [19,21] [16] 1 0 (by decide)) u22 22) u84 84),(zp false [17,18,54] [] 0 0 (by decide)),(R u8 Xfk 8)⟩,⟨(R u87 Xjg 87),(R (R (zp true [14,21,62] [] 0 0 (by decide)) u22 22) u127 127),(R u87 Xjg 87),(R u87 Xjg 87)⟩,⟨XaH,(zp true [35,38,41] [] 0 0 (by decide)),XaH,XaH⟩,⟨(R Xjh u64 64),(zp false [33,53] [40] 1 0 (by decide)),(R Xjh u64 64),(R Xjh u64 64)⟩⟩,⟨⟨(R XgN u16 16),(zp true [31,35] [16] 1 0 (by decide)),(R XtS u28 28),(R XgN u16 16)⟩,⟨Xji,(R (R XtJ u22 22) u84 84),Xji,Xji⟩,⟨XbQ,(R (zp true [41,61,62] [] 0 0 (by decide)) u127 127),XbQ,XbQ⟩,⟨Xjj,(zp false [3,23,39] [] 0 0 (by decide)),Xjj,Xjj⟩⟩,⟨⟨(R u93 (R u87 Xha 87) 93),(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),(R u93 (R u87 Xha 87) 93)⟩,⟨(R Xjk u110 110),(R Xsi u22 22),(R Xjk u110 110),(R Xjk u110 110)⟩,⟨Xjl,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Xjl,Xjl⟩,⟨XgX,(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),XgX,XgX⟩⟩⟩,⟨⟨⟨(R u8 XgO 8),(zb 62 3 (by decide)),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),(R u8 XgO 8)⟩,⟨(R (R u90 Xjm 90) u94 94),(R Xsv u76 76),(R (R u90 Xjm 90) u94 94),(R (R u90 Xjm 90) u94 94)⟩,⟨Xjn,XsF,Xjn,Xjn⟩,⟨Xjo,(zp false [20,51] [46] 0 1 (by decide)),Xjo,Xjo⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [19,59] [16] 1 0 (by decide)) u84 84) u124 124),(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk1.2.2.2.2.1.2⟩,⟨Xjp,XqH,Xjp,Xjp⟩,⟨Xjq,Xui,Xjq,Xjq⟩,⟨XeM,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),XeM,XeM⟩⟩,⟨⟨(R u49 XfE 49),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(zp false [23,51,54] [] 0 0 (by decide)),(R u49 XfE 49)⟩,⟨Xjr,(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),Xjr,Xjr⟩,⟨Xjs,(zp false [3,17] [40] 1 0 (by decide)),Xjs,Xjs⟩,⟨Xjt,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),Xjt,Xjt⟩⟩,⟨⟨(R Xvt u94 94),(R (R (zp true [11,14,19] [] 0 0 (by decide)) u76 76) u84 84),(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),(R Xvt u94 94)⟩,⟨Xju,(R XsM u22 22),Xju,Xju⟩,⟨Xga,(zp false [9,39] [40] 1 0 (by decide)),Xga,Xga⟩,⟨Xjv,(zp false [6,17,39] [] 0 0 (by decide)),Xjv,Xjv⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,Xum,(R (zp false [6,23,27] [] 0 0 (by decide)) u28 28),bk1.1.1.1.2.1⟩,⟨(R u87 XdJ 87),(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),(R u87 XdJ 87)⟩,⟨(R u8 XbT 8),(R Xuc u22 22),(R u8 XbT 8),(R u8 XbT 8)⟩,⟨Xjw,(zp false [9,53] [46] 0 1 (by decide)),Xjw,Xjw⟩⟩,⟨⟨(R (R Xgm u72 72) u76 76),(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),(R XtO u16 16),(R (R Xgm u72 72) u76 76)⟩,⟨Xjx,(R Xty u76 76),Xjx,Xjx⟩,⟨XbA,(zp true [31,35,37] [] 0 0 (by decide)),XbA,XbA⟩,⟨XdX,(zp false [20,57] [40] 1 0 (by decide)),XdX,XdX⟩⟩,⟨⟨Xgo,(R (R (zp true [19,62] [32] 0 1 (by decide)) u84 84) u127 127),(zp false [17,39,54] [] 0 0 (by decide)),Xgo⟩,⟨(R Xjy u94 94),(zp true [14,35,41] [] 0 0 (by decide)),(R Xjy u94 94),(R Xjy u94 94)⟩,⟨(R XcK u110 110),(zp true [37,38,41] [] 0 0 (by decide)),(R XcK u110 110),(R XcK u110 110)⟩,⟨(R (R Xjz u124 124) u127 127),(R (zp false [3,5,27] [] 0 0 (by decide)) u28 28),(R (R Xjz u124 124) u127 127),(R (R Xjz u124 124) u127 127)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [31,62] [32] 0 0 (by decide)) u127 127),(R (zp false [23,57,63] [] 0 0 (by decide)) u64 64),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨XbI,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),XbI,XbI⟩,⟨XjA,(zp false [3,23] [40] 1 0 (by decide)),XjA,XjA⟩,⟨XjB,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),XjB,XjB⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 53 1 (by decide)),(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.1.2⟩,⟨(R u87 XjC 87),(R (R Xra u76 76) u84 84),(R u87 XjC 87),(R u87 XjC 87)⟩,⟨Xba,(R (R XqT u22 22) u124 124),Xba,Xba⟩,⟨XjD,(zp false [17,20] [40] 1 0 (by decide)),XjD,XjD⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [11,41] [16] 1 0 (by decide)) u76 76),(R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u64 64) u94 94),bk65.2.2.1.1.1⟩,⟨XjE,(R XqE u76 76),XjE,XjE⟩,⟨XbS,(zp true [31,38,47] [] 0 0 (by decide)),XbS,XbS⟩,⟨XjF,(zp false [23,54] [40] 1 0 (by decide)),XjF,XjF⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (R (zp true [21,59] [16] 1 0 (by decide)) u22 22) u124 124),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk43.1.1.2.1.1⟩,⟨XjG,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),XjG,XjG⟩,⟨XjH,(zp true [37,55,61] [] 0 0 (by decide)),XjH,XjH⟩,⟨XaD,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u28 28),XaD,XaD⟩⟩,⟨⟨(R Xee u23 23),(R (zp true [35,62] [16] 1 0 (by decide)) u127 127),(R (R (zp false [27,39,63] [] 0 0 (by decide)) u28 28) u64 64),(R Xee u23 23)⟩,⟨XjI,(R (R (zp true [19,38,62] [] 0 0 (by decide)) u84 84) u127 127),XjI,XjI⟩,⟨(R XjJ u84 84),(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),(R XjJ u84 84),(R XjJ u84 84)⟩,⟨XcY,(R (zp false [5,6,27] [] 0 0 (by decide)) u28 28),XcY,XcY⟩⟩⟩,⟨⟨⟨XeJ,(zb 55 5 (by decide)),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),XeJ⟩,⟨XjK,(R (zp true [11,26,35] [] 0 0 (by decide)) u76 76),XjK,XjK⟩,⟨(R u45 XcT 45),(zp true [26,35,41] [] 0 0 (by decide)),(R u45 XcT 45),(R u45 XcT 45)⟩,⟨XjL,(zp false [18,20] [46] 0 1 (by decide)),XjL,XjL⟩⟩,⟨⟨(R u8 XfR 8),(zp true [14,37] [32] 0 1 (by decide)),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R u8 XfR 8)⟩,⟨(R (R (R XjM u14 14) u26 26) u29 29),(R (R (zp true [14,19,62] [] 0 0 (by decide)) u84 84) u127 127),(R (R (R XjM u14 14) u26 26) u29 29),(R (R (R XjM u14 14) u26 26) u29 29)⟩,⟨XjN,(R (zp true [31,55,62] [] 0 0 (by decide)) u127 127),XjN,XjN⟩,⟨XjO,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),XjO,XjO⟩⟩,⟨⟨Xgq,(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),(zp false [20,39,51] [] 0 0 (by decide)),Xgq⟩,⟨Xci,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u124 124) u127 127),Xci,Xci⟩,⟨XjP,(R (zp true [38,59,61] [] 0 0 (by decide)) u124 124),XjP,XjP⟩,⟨XeC,(zp false [3,18,23] [] 0 0 (by decide)),XeC,XeC⟩⟩,⟨⟨Xvz,(zp true [38,47] [32] 0 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Xvz⟩,⟨XjQ,(R Xuz u22 22),XjQ,XjQ⟩,⟨XjR,(zp false [5,54] [46] 0 1 (by decide)),XjR,XjR⟩,⟨XjS,(zp false [5,23,39] [] 0 0 (by decide)),XjS,XjS⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,Xdp,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk65.2.1.2.1.2.1⟩,⟨(R u90 XjT 90),(R (zp true [11,31,61] [] 0 0 (by decide)) u76 76),(R u90 XjT 90),(R u90 XjT 90)⟩,⟨(R XaB u110 110),(R (zp true [26,38,62] [] 0 0 (by decide)) u127 127),(R XaB u110 110),(R XaB u110 110)⟩,⟨XjU,(zp false [20,23] [46] 0 1 (by decide)),XjU,XjU⟩⟩,⟨⟨(R u8 XvB 8),(R (zp true [19,26] [32] 0 1 (by decide)) u84 84),(zp false [17,23,39] [] 0 0 (by decide)),(R u8 XvB 8)⟩,⟨(R u93 (R u87 XjV 87) 93),(zp true [14,26,41] [] 0 0 (by decide)),(R u93 (R u87 XjV 87) 93),(R u93 (R u87 XjV 87) 93)⟩,⟨(R u45 XjW 45),(R (zp true [35,38,62] [] 0 0 (by decide)) u127 127),(R u45 XjW 45),(R u45 XjW 45)⟩,⟨XjX,(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),XjX,XjX⟩⟩,⟨⟨(R XvC u77 77),(zp true [31,38] [16] 1 0 (by decide)),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R XvC u77 77)⟩,⟨XjY,(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),XjY,XjY⟩,⟨XjZ,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u124 124) u127 127),XjZ,XjZ⟩,⟨Xka,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u28 28) u94 94),Xka,Xka⟩⟩,⟨⟨XvD,(zp true [47,61] [16] 1 0 (by decide)),(R XrR u64 64),XvD⟩,⟨Xco,(R (R Xtz u22 22) u124 124),Xco,Xco⟩,⟨Xkb,(zp false [6,51] [46] 0 1 (by decide)),Xkb,Xkb⟩,⟨Xkc,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),Xkc,Xkc⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 48 0 (by decide)),(R (zp false [6,27,57] [] 0 0 (by decide)) u28 28),bk1.1.1.2.1.2.2⟩,⟨(R u87 Xkd 87),(R XrS u76 76),(R u87 Xkd 87),(R u87 Xkd 87)⟩,⟨(R u8 Xbr 8),(R (R Xup u22 22) u124 124),(R u8 Xbr 8),(R u8 Xbr 8)⟩,⟨(R Xke u23 23),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R Xke u23 23),(R Xke u23 23)⟩⟩,⟨⟨(R (R (R XeN u72 72) u76 76) u84 84),(R (R Xqt u22 22) u76 76),(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),(R (R (R XeN u72 72) u76 76) u84 84)⟩,⟨(R Xda u28 28),(R (zp true [11,38,61] [] 0 0 (by decide)) u76 76),(R Xda u28 28),(R Xda u28 28)⟩,⟨Xkf,XtG,Xkf,Xkf⟩,⟨Xkg,(R XsX u28 28),Xkg,Xkg⟩⟩,⟨⟨(R (R XvF u14 14) u26 26),(R (zp true [21,35] [16] 1 0 (by decide)) u22 22),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),(R (R XvF u14 14) u26 26)⟩,⟨Xkh,(zp true [14,35,61] [] 0 0 (by decide)),Xkh,Xkh⟩,⟨Xki,(zp true [37,38,61] [] 0 0 (by decide)),Xki,Xki⟩,⟨(R Xef u124 124),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R Xef u124 124),(R Xef u124 124)⟩⟩,⟨⟨(R (R XvG u22 22) u26 26),(zp true [35,41] [16] 1 0 (by decide)),(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),(R (R XvG u22 22) u26 26)⟩,⟨Xkj,(R (R (zp true [19,35,59] [] 0 0 (by decide)) u84 84) u124 124),Xkj,Xkj⟩,⟨Xkk,(R (zp false [3,27] [46] 0 0 (by decide)) u28 28),Xkk,Xkk⟩,⟨Xkl,(zp false [3,39,57] [] 0 0 (by decide)),Xkl,Xkl⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 53 5 (by decide)),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.2.1⟩,⟨(R u87 Xkm 87),(R (R Xti u22 22) u76 76),(R u87 Xkm 87),(R u87 Xkm 87)⟩,⟨Xay,(R (R (R (zp true [21,59,62] [] 0 0 (by decide)) u22 22) u124 124) u127 127),Xay,Xay⟩,⟨Xkn,(R (zp false [17,27] [46] 0 1 (by decide)) u28 28),Xkn,Xkn⟩⟩,⟨⟨(R u8 XvI 8),(R XqG u76 76),(R Xqs u16 16),(R u8 XvI 8)⟩,⟨Xko,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u76 76) u127 127),Xko,Xko⟩,⟨Xcc,(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),Xcc,Xcc⟩,⟨Xkp,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),Xkp,Xkp⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [21,62] [16] 0 0 (by decide)) u22 22) u127 127),(zp false [18,39,53] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨XaA,XtU,XaA,XaA⟩,⟨Xkq,(R (zp true [37,61,62] [] 0 0 (by decide)) u127 127),Xkq,Xkq⟩,⟨Xkr,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Xkr,Xkr⟩⟩,⟨⟨(R u87 XvK 87),(zp true [37,47] [16] 1 0 (by decide)),(R XsG u28 28),(R u87 XvK 87)⟩,⟨Xks,(R (zp true [19,41,61] [] 0 0 (by decide)) u84 84),Xks,Xks⟩,⟨Xkt,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Xkt,Xkt⟩,⟨Xku,(R (zp false [5,6,63] [] 0 0 (by decide)) u64 64),Xku,Xku⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 57 2 (by decide)),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk65.1.2.2.2.1.1⟩,⟨(R (R Xkv u26 26) u29 29),(R XsY u76 76),(R (R Xkv u26 26) u29 29),(R (R Xkv u26 26) u29 29)⟩,⟨(R u109 Xkw 109),(zp true [26,35,61] [] 0 0 (by decide)),(R u109 Xkw 109),(R u109 Xkw 109)⟩,⟨Xkx,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Xkx,Xkx⟩⟩,⟨⟨(R u87 XvM 87),(zp true [14,47] [32] 0 1 (by decide)),(R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64),(R u87 XvM 87)⟩,⟨Xdt,(R Xrh u22 22),Xdt,Xdt⟩,⟨Xky,XsT,Xky,Xky⟩,⟨(R u109 (R u93 Xkz 93) 109),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u109 (R u93 Xkz 93) 109),(R u109 (R u93 Xkz 93) 109)⟩⟩,⟨⟨(R (R (R u78 (R XfL u77 77) 78) u94 94) u110 110),(zp true [26,61] [32] 0 0 (by decide)),(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),(R (R (R u78 (R XfL u77 77) 78) u94 94) u110 110)⟩,⟨XkA,(R (R Xrl u22 22) u84 84),XkA,XkA⟩,⟨XkB,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),XkB,XkB⟩,⟨XeO,(zp false [3,18,54] [] 0 0 (by decide)),XeO,XeO⟩⟩,⟨⟨(R (R XvN u22 22) u29 29),(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),(R (R XvN u22 22) u29 29)⟩,⟨XkC,(R XtM u22 22),XkC,XkC⟩,⟨Xgu,(zp false [6,9] [40] 1 0 (by decide)),Xgu,Xgu⟩,⟨XkD,(R (zp false [5,27,53] [] 0 0 (by decide)) u28 28),XkD,XkD⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,Xsl,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk65.2.1.1.1.2.1⟩,⟨(R u90 XkE 90),(R Xtl u76 76),(R u90 XkE 90),(R u90 XkE 90)⟩,⟨XkF,(zp true [26,41,61] [] 0 0 (by decide)),XkF,XkF⟩,⟨XkG,(zp false [20,30] [40] 1 0 (by decide)),XkG,XkG⟩⟩,⟨⟨(R (R u8 XvP 8) u16 16),(R (zp true [19,37] [16] 1 0 (by decide)) u84 84),(R (zp false [17,27,51] [] 0 0 (by decide)) u28 28),(R (R u8 XvP 8) u16 16)⟩,⟨(R (R (R XkH u16 16) u28 28) u64 64),(zp true [14,26,61] [] 0 0 (by decide)),(R (R (R XkH u16 16) u28 28) u64 64),(R (R (R XkH u16 16) u28 28) u64 64)⟩,⟨(R u109 XkI 109),(zp true [35,41,61] [] 0 0 (by decide)),(R u109 XkI 109),(R u109 XkI 109)⟩,⟨(R (R XfY u94 94) u110 110),(zp false [51,57] [40] 1 0 (by decide)),(R (R XfY u94 94) u110 110),(R (R XfY u94 94) u110 110)⟩⟩,⟨⟨(R XdH u77 77),(zp true [31,47] [16] 1 0 (by decide)),(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),(R XdH u77 77)⟩,⟨XkJ,(R (R (zp true [19,26,59] [] 0 0 (by decide)) u84 84) u124 124),XkJ,XkJ⟩,⟨XaN,(R (zp true [55,61,62] [] 0 0 (by decide)) u127 127),XaN,XaN⟩,⟨Xet,(R XuA u28 28),Xet,Xet⟩⟩,⟨⟨XvQ,(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),(zp false [39,51,53] [] 0 0 (by decide)),XvQ⟩,⟨XkK,(R (zp true [21,35,38] [] 0 0 (by decide)) u22 22),XkK,XkK⟩,⟨XkL,(zp false [9,18] [40] 1 0 (by decide)),XkL,XkL⟩,⟨XkM,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),XkM,XkM⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,XuB,(zp false [6,30,39] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R u87 XkN 87),(R (R (R XsV u22 22) u76 76) u84 84),(R u87 XkN 87),(R u87 XkN 87)⟩,⟨(R u8 XcQ 8),(R XsB u22 22),(R u8 XcQ 8),(R u8 XcQ 8)⟩,⟨XkO,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u28 28),XkO,XkO⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [11,26] [32] 0 0 (by decide)) u76 76),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u28 28),bk1.2.2.1.2.2.2⟩,⟨XkP,(R (R (zp true [11,41,59] [] 0 0 (by decide)) u76 76) u124 124),XkP,XkP⟩,⟨(R u107 XkQ 107),(zp true [31,37,38] [] 0 0 (by decide)),(R u107 XkQ 107),(R u107 XkQ 107)⟩,⟨(R u90 XkR 90),(zp false [23,30] [46] 0 1 (by decide)),(R u90 XkR 90),(R u90 XkR 90)⟩⟩,⟨⟨(R u78 XvT 78),(R (zp true [21,38] [32] 0 1 (by decide)) u22 22),(R (zp false [18,23,27] [] 0 0 (by decide)) u28 28),(R u78 XvT 78)⟩,⟨(R u113 XaT 113),(zp true [14,37,47] [] 0 0 (by decide)),(R u113 XaT 113),(R u113 XaT 113)⟩,⟨XkS,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),XkS,XkS⟩,⟨Xdw,(zp false [3,6,39] [] 0 0 (by decide)),Xdw,Xdw⟩⟩,⟨⟨(R (R XvU u22 22) u26 26),(R (zp true [35,59] [16] 0 0 (by decide)) u124 124),(R (zp false [27,33,39] [] 0 0 (by decide)) u28 28),(R (R XvU u22 22) u26 26)⟩,⟨Xcv,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Xcv,Xcv⟩,⟨XdG,(zp false [3,33] [40] 1 0 (by decide)),XdG,XdG⟩,⟨Xfm,(R Xru u64 64),Xfm,Xfm⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 54 4 (by decide)),(R (zp false [9,23,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.1.1⟩,⟨(R u8 Xdb 8),(R (R Xtu u22 22) u76 76),(R u8 Xdb 8),(R u8 Xdb 8)⟩,⟨XcJ,(zp true [26,31,38] [] 0 0 (by decide)),XcJ,XcJ⟩,⟨XgI,(zp false [17,39] [46] 0 1 (by decide)),XgI,XgI⟩⟩,⟨⟨(R u78 XvW 78),(R (R (zp true [11,62] [16] 1 0 (by decide)) u76 76) u127 127),(R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64),(R u78 XvW 78)⟩,⟨(R u93 XkT 93),(R XsP u84 84),(R u93 XkT 93),(R u93 XkT 93)⟩,⟨Xcp,(zp true [31,41,61] [] 0 0 (by decide)),Xcp,Xcp⟩,⟨(R (R XkU u28 28) u64 64),(R (R (zp false [27,29] [40] 1 0 (by decide)) u28 28) u94 94),(R (R XkU u28 28) u64 64),(R (R XkU u28 28) u64 64)⟩⟩,⟨⟨(R XvX u76 76),(zp true [26,37] [16] 1 0 (by decide)),(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),(R XvX u76 76)⟩,⟨XbY,XqW,XbY,XbY⟩,⟨XkV,(R (zp true [38,41,62] [] 0 0 (by decide)) u127 127),XkV,XkV⟩,⟨XkW,(R (R Xrp u16 16) u64 64),XkW,XkW⟩⟩,⟨⟨XvY,(R (zp true [37,59] [16] 1 0 (by decide)) u124 124),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),XvY⟩,⟨XkX,(R Xro u84 84),XkX,XkX⟩,⟨XkY,(zp false [5,20] [46] 0 1 (by decide)),XkY,XkY⟩,⟨XkZ,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),XkZ,XkZ⟩⟩⟩,⟨⟨⟨XeV,Xdi,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),XeV⟩,⟨(R u90 Xla 90),(R (R (zp true [11,26,62] [] 0 0 (by decide)) u76 76) u127 127),(R u90 Xla 90),(R u90 Xla 90)⟩,⟨Xct,(zp true [26,37,47] [] 0 0 (by decide)),Xct,Xct⟩,⟨Xlb,(zp false [18,39] [46] 0 1 (by decide)),Xlb,Xlb⟩⟩,⟨⟨(R u87 Xer 87),(zp true [14,61] [16] 1 0 (by decide)),(R (zp false [17,18,27] [] 0 0 (by decide)) u28 28),(R u87 Xer 87)⟩,⟨(R u93 Xlc 93),(R Xqu u22 22),(R u93 Xlc 93),(R u93 Xlc 93)⟩,⟨Xbi,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),Xbi,Xbi⟩,⟨Xea,(zp false [30,39] [46] 0 1 (by decide)),Xea,Xea⟩⟩,⟨⟨XvZ,(R (zp true [26,62] [32] 0 0 (by decide)) u127 127),(R (zp false [23,27,30] [] 0 0 (by decide)) u28 28),XvZ⟩,⟨Xld,(R (R Xqy u22 22) u84 84),Xld,Xld⟩,⟨Xle,(R (zp true [41,55,62] [] 0 0 (by decide)) u127 127),Xle,Xle⟩,⟨Xei,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),Xei,Xei⟩⟩,⟨⟨(R u87 Xwa 87),(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),(zp false [30,39,54] [] 0 0 (by decide)),(R u87 Xwa 87)⟩,⟨(R Xlf u110 110),(R Xub u22 22),(R Xlf u110 110),(R Xlf u110 110)⟩,⟨(R Xlg u22 22),(zp false [6,20] [40] 1 0 (by decide)),(R Xlg u22 22),(R Xlg u22 22)⟩,⟨Xlh,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94),Xlh,Xlh⟩⟩⟩,⟨⟨⟨(R u8 Xwb 8),Xtn,(R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64),(R u8 Xwb 8)⟩,⟨(R u90 Xdk 90),(R Xrr u76 76),(R u90 Xdk 90),(R u90 Xdk 90)⟩,⟨XaM,XrB,XaM,XaM⟩,⟨Xli,(zp false [20,39] [40] 1 0 (by decide)),Xli,Xli⟩⟩,⟨⟨(R (R u8 XeD 8) u16 16),(R (zp true [19,47] [16] 0 0 (by decide)) u84 84),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R (R u8 XeD 8) u16 16)⟩,⟨Xlj,(zp true [14,31,38] [] 0 0 (by decide)),Xlj,Xlj⟩,⟨(R (R Xbb u16 16) u64 64),Xth,(R (R Xbb u16 16) u64 64),(R (R Xbb u16 16) u64 64)⟩,⟨(R Xlk u64 64),(zp false [53,57] [40] 1 0 (by decide)),(R Xlk u64 64),(R Xlk u64 64)⟩⟩,⟨⟨(R u78 XdT 78),XsH,(zp false [23,39,57] [] 0 0 (by decide)),(R u78 XdT 78)⟩,⟨Xll,(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),Xll,Xll⟩,⟨Xlm,(zp false [3,9] [40] 1 0 (by decide)),Xlm,Xlm⟩,⟨Xln,(R (R (zp false [3,27,63] [] 0 0 (by decide)) u28 28) u64 64),Xln,Xln⟩⟩,⟨⟨(R Xwc u94 94),(R (R (zp true [59,62] [16] 1 0 (by decide)) u124 124) u127 127),(zp false [39,53,57] [] 0 0 (by decide)),(R Xwc u94 94)⟩,⟨XbK,(R (R XqC u22 22) u124 124),XbK,XbK⟩,⟨Xep,(zp false [9,23] [46] 0 1 (by decide)),Xep,Xep⟩,⟨XfM,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),XfM,XfM⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 51 2 (by decide)),(zp false [6,39,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R u87 Xdl 87),(R (R (zp true [11,19,37] [] 0 0 (by decide)) u76 76) u84 84),(R u87 Xdl 87),(R u87 Xdl 87)⟩,⟨Xlo,(R XrM u22 22),Xlo,Xlo⟩,⟨(R u87 Xlp 87),(R (R XtK u16 16) u64 64),(R u87 Xlp 87),(R u87 Xlp 87)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [11,31] [32] 0 1 (by decide)) u76 76),(R (R (R Xtb u16 16) u28 28) u64 64),bk65.2.2.1.1.2.2⟩,⟨Xlq,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u76 76) u124 124),Xlq,Xlq⟩,⟨Xcw,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Xcw,Xcw⟩,⟨(R XfV u124 124),(zp false [23,51] [40] 1 0 (by decide)),(R XfV u124 124),(R XfV u124 124)⟩⟩,⟨⟨(R u90 Xej 90),(R (zp true [21,47] [16] 1 0 (by decide)) u22 22),(R (zp false [18,27,39] [] 0 0 (by decide)) u28 28),(R u90 Xej 90)⟩,⟨Xar,(R (zp true [14,37,62] [] 0 0 (by decide)) u127 127),Xar,Xar⟩,⟨Xlr,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Xlr,Xlr⟩,⟨Xls,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Xls,Xls⟩⟩,⟨⟨(R Xgv u84 84),(zp true [35,61] [16] 0 0 (by decide)),(R Xso u28 28),(R Xgv u84 84)⟩,⟨Xlt,(R (R (zp true [19,37,62] [] 0 0 (by decide)) u84 84) u127 127),Xlt,Xlt⟩,⟨Xlu,(zp false [3,51] [46] 0 1 (by decide)),Xlu,Xlu⟩,⟨XeF,(zp false [5,6,17] [] 0 0 (by decide)),XeF,XeF⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,Xrv,(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.2.1.2⟩,⟨(R (R Xlv u22 22) u23 23),(R (R (R XsK u22 22) u76 76) u124 124),(R (R Xlv u22 22) u23 23),(R (R Xlv u22 22) u23 23)⟩,⟨(R Xbu u72 72),(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),(R Xbu u72 72),(R Xbu u72 72)⟩,⟨(R Xge u64 64),(zp false [17,54] [46] 0 1 (by decide)),(R Xge u64 64),(R Xge u64 64)⟩⟩,⟨⟨XeY,(zp true [14,26] [16] 1 0 (by decide)),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),XeY⟩,⟨(R (R u93 (R Xlw u77 77) 93) u94 94),(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),(R (R u93 (R Xlw u77 77) 93) u94 94),(R (R u93 (R Xlw u77 77) 93) u94 94)⟩,⟨Xlx,(zp true [31,47,61] [] 0 0 (by decide)),Xlx,Xlx⟩,⟨Xly,(R (zp false [27,54] [46] 0 1 (by decide)) u28 28),Xly,Xly⟩⟩,⟨⟨(R XdO u28 28),(zp true [26,47] [16] 0 0 (by decide)),(R (R (zp false [20,27,63] [] 0 0 (by decide)) u28 28) u64 64),(R XdO u28 28)⟩,⟨XaL,(R Xsd u124 124),XaL,XaL⟩,⟨Xlz,(R (zp true [38,47,62] [] 0 0 (by decide)) u127 127),Xlz,Xlz⟩,⟨XlA,(zp false [3,17,39] [] 0 0 (by decide)),XlA,XlA⟩⟩,⟨⟨Xwg,(zp true [37,61] [32] 0 1 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Xwg⟩,⟨Xcb,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u84 84) u127 127),Xcb,Xcb⟩,⟨XlB,(zp false [5,30] [40] 1 0 (by decide)),XlB,XlB⟩,⟨XlC,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),XlC,XlC⟩⟩⟩,⟨⟨⟨Xeo,XtP,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),Xeo⟩,⟨(R u93 XlD 93),(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),(R u93 XlD 93),(R u93 XlD 93)⟩,⟨XlE,(R (zp true [26,37,62] [] 0 0 (by decide)) u127 127),XlE,XlE⟩,⟨XeE,(zp false [18,54] [46] 0 1 (by decide)),XeE,XeE⟩⟩,⟨⟨(R u8 Xwh 8),(R (R XtT u22 22) u84 84),(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),(R u8 Xwh 8)⟩,⟨XlF,(zp true [14,26,31] [] 0 0 (by decide)),XlF,XlF⟩,⟨Xbs,(zp true [35,38,47] [] 0 0 (by decide)),Xbs,Xbs⟩,⟨(R XlG u64 64),(zp false [33,53] [46] 0 1 (by decide)),(R XlG u64 64),(R XlG u64 64)⟩⟩,⟨⟨(R Xex u16 16),(zp true [31,35] [32] 0 0 (by decide)),(R (zp false [23,27,54] [] 0 0 (by decide)) u28 28),(R Xex u16 16)⟩,⟨XlH,(R (R (R (zp true [19,21,62] [] 0 0 (by decide)) u22 22) u84 84) u127 127),XlH,XlH⟩,⟨XcD,(R (zp true [47,55,59] [] 0 0 (by decide)) u124 124),XcD,XcD⟩,⟨XlI,Xsu,XlI,XlI⟩⟩,⟨⟨(R u93 (R u87 Xhb 87) 93),(zp true [47,55] [16] 0 0 (by decide)),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),(R u93 (R u87 Xhb 87) 93)⟩,⟨XlJ,(R Xtm u22 22),XlJ,XlJ⟩,⟨XlK,(zp false [6,30] [46] 0 1 (by decide)),XlK,XlK⟩,⟨XlL,(zp false [5,39,53] [] 0 0 (by decide)),XlL,XlL⟩⟩⟩,⟨⟨⟨(R u8 XdI 8),(zb 62 4 (by decide)),(R XsN u16 16),(R u8 XdI 8)⟩,⟨(R (R u90 XlM 90) u94 94),(R (zp true [11,37,47] [] 0 0 (by decide)) u76 76),(R (R u90 XlM 90) u94 94),(R (R u90 XlM 90) u94 94)⟩,⟨XcW,(R (zp true [26,55,62] [] 0 0 (by decide)) u127 127),XcW,XcW⟩,⟨XlN,(zp false [20,53] [40] 1 0 (by decide)),XlN,XlN⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [19,59] [32] 0 1 (by decide)) u84 84) u124 124),(zp false [17,33,39] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Xbj,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Xbj,Xbj⟩,⟨XlO,(R (zp true [35,55,62] [] 0 0 (by decide)) u127 127),XlO,XlO⟩,⟨XlP,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),XlP,XlP⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [31,61] [16] 1 0 (by decide)),(R Xte u64 64),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨XlQ,(R XrT u84 84),XlQ,XlQ⟩,⟨XlR,(zp false [3,17] [46] 0 1 (by decide)),XlR,XlR⟩,⟨XlS,(zp false [3,30,39] [] 0 0 (by decide)),XlS,XlS⟩⟩,⟨⟨(R Xwk u94 94),(R (R XqK u22 22) u76 76),(zp false [51,53,54] [] 0 0 (by decide)),(R Xwk u94 94)⟩,⟨Xbh,(R XtN u22 22),Xbh,Xbh⟩,⟨XlT,(zp false [9,39] [46] 0 1 (by decide)),XlT,XlT⟩,⟨Xab,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),Xab,Xab⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,Xrq,(zp false [6,23,39] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R u87 Xwm 87),(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),(R XqZ u64 64),(R u87 Xwm 87)⟩,⟨XcG,(R (R (zp true [21,37,62] [] 0 0 (by decide)) u22 22) u127 127),XcG,XcG⟩,⟨XlU,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),XlU,XlU⟩⟩,⟨⟨(R (R Xwn u72 72) u84 84),(R (R (zp true [11,19] [32] 0 1 (by decide)) u76 76) u84 84),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),(R (R Xwn u72 72) u84 84)⟩,⟨(R XlV u28 28),(R (zp true [11,38,47] [] 0 0 (by decide)) u76 76),(R XlV u28 28),(R XlV u28 28)⟩,⟨Xcn,(zp true [31,35,38] [] 0 0 (by decide)),Xcn,Xcn⟩,⟨XlW,(zp false [20,57] [46] 0 1 (by decide)),XlW,XlW⟩⟩,⟨⟨Xwo,(R Xsc u22 22),(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),Xwo⟩,⟨(R Xbt u94 94),(zp true [14,35,47] [] 0 0 (by decide)),(R Xbt u94 94),(R Xbt u94 94)⟩,⟨(R XaK u110 110),(zp true [37,38,47] [] 0 0 (by decide)),(R XaK u110 110),(R XaK u110 110)⟩,⟨(R (R XlX u124 124) u127 127),(zp false [3,5,30] [] 0 0 (by decide)),(R (R XlX u124 124) u127 127),(R (R XlX u124 124) u127 127)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R u113 bk65.2.1.1.1.1 113)⟩,⟨XlY,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),XlY,XlY⟩,⟨XlZ,(zp false [3,23] [46] 0 1 (by decide)),XlZ,XlZ⟩,⟨Xma,(zp false [3,39,51] [] 0 0 (by decide)),Xma,Xma⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 53 2 (by decide)),(R (zp false [6,57,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.1.1⟩,⟨(R u87 Xmb 87),(R (R (R (zp true [11,19,59] [] 0 0 (by decide)) u76 76) u84 84) u124 124),(R u87 Xmb 87),(R u87 Xmb 87)⟩,⟨XbM,(R Xsa u22 22),XbM,XbM⟩,⟨Xmc,(zp false [17,20] [46] 0 1 (by decide)),Xmc,Xmc⟩⟩,⟨⟨(R Xwr u77 77),(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),(R Xwr u77 77)⟩,⟨Xmd,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u76 76) u127 127),Xmd,Xmd⟩,⟨XcF,(zp true [31,38,55] [] 0 0 (by decide)),XcF,XcF⟩,⟨Xfo,(zp false [23,54] [46] 0 1 (by decide)),Xfo,Xfo⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (R Xuv u22 22) u124 124),(zp false [18,30,39] [] 0 0 (by decide)),bk43.1.1.1.2.1.2⟩,⟨Xme,(zp true [14,38,61] [] 0 0 (by decide)),Xme,Xme⟩,⟨Xmf,(R (zp true [37,55,62] [] 0 0 (by decide)) u127 127),Xmf,Xmf⟩,⟨Xaa,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),Xaa,Xaa⟩⟩,⟨⟨(R Xwt u23 23),(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),(R Xuu u28 28),(R Xwt u23 23)⟩,⟨Xmg,(R Xsg u84 84),Xmg,Xmg⟩,⟨(R (R Xmh u84 84) u124 124),(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),(R (R Xmh u84 84) u124 124),(R (R Xmh u84 84) u124 124)⟩,⟨XdY,(zp false [5,6,30] [] 0 0 (by decide)),XdY,XdY⟩⟩⟩,⟨⟨⟨XfC,(zb 56 2 (by decide)),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u28 28),XfC⟩,⟨(R (R Xdc u72 72) u84 84),(R XqN u76 76),(R (R Xdc u72 72) u84 84),(R (R Xdc u72 72) u84 84)⟩,⟨(R u45 Xmi 45),(zp true [26,35,47] [] 0 0 (by decide)),(R u45 Xmi 45),(R u45 Xmi 45)⟩,⟨Xmj,(zp false [18,23] [46] 0 1 (by decide)),Xmj,Xmj⟩⟩,⟨⟨(R Xwu u23 23),(zp true [14,38] [32] 0 1 (by decide)),(R (R Xry u16 16) u64 64),(R Xwu u23 23)⟩,⟨(R (R (R (R Xdm u14 14) u22 22) u26 26) u29 29),(R XrZ u22 22),(R (R (R (R Xdm u14 14) u22 22) u26 26) u29 29),(R (R (R (R Xdm u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u45 Xmk 45),(R (zp true [31,59,61] [] 0 0 (by decide)) u124 124),(R u45 Xmk 45),(R u45 Xmk 45)⟩,⟨Xml,(R Xrc u94 94),Xml,Xml⟩⟩,⟨⟨(R u78 Xwv 78),(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),(zp false [20,39,53] [] 0 0 (by decide)),(R u78 Xwv 78)⟩,⟨XcV,(R (zp true [14,61,62] [] 0 0 (by decide)) u127 127),XcV,XcV⟩,⟨Xmm,(R (R (zp true [38,59,62] [] 0 0 (by decide)) u124 124) u127 127),Xmm,Xmm⟩,⟨Xfv,(R (zp false [3,18,27] [] 0 0 (by decide)) u28 28),Xfv,Xfv⟩⟩,⟨⟨(R (R (R Xww u22 22) u23 23) u29 29),(R (zp true [38,59] [16] 1 0 (by decide)) u124 124),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),(R (R (R Xww u22 22) u23 23) u29 29)⟩,⟨Xae,(R XqB u22 22),Xae,Xae⟩,⟨Xmn,(zp false [5,57] [46] 0 1 (by decide)),Xmn,Xmn⟩,⟨Xew,(R (zp false [5,23,63] [] 0 0 (by decide)) u64 64),Xew,Xew⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,Xdw,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk65.2.1.1.2.1.1⟩,⟨(R u90 Xdj 90),(R (R (zp true [11,31,62] [] 0 0 (by decide)) u76 76) u127 127),(R u90 Xdj 90),(R u90 Xdj 90)⟩,⟨Xbn,Xtp,Xbn,Xbn⟩,⟨Xmo,(zp false [20,24] [40] 1 0 (by decide)),Xmo,Xmo⟩⟩,⟨⟨(R u8 Xwy 8),(R (zp true [19,31] [16] 1 0 (by decide)) u84 84),(zp false [17,23,51] [] 0 0 (by decide)),(R u8 Xwy 8)⟩,⟨(R u87 Xmp 87),(zp true [14,26,47] [] 0 0 (by decide)),(R u87 Xmp 87),(R u87 Xmp 87)⟩,⟨(R u45 XaS 45),(zp true [35,41,47] [] 0 0 (by decide)),(R u45 XaS 45),(R u45 XaS 45)⟩,⟨(R (R XgE u94 94) u110 110),(zp false [51,53] [40] 1 0 (by decide)),(R (R XgE u94 94) u110 110),(R (R XgE u94 94) u110 110)⟩⟩,⟨⟨(R Xgi u77 77),(zp true [31,38] [32] 0 1 (by decide)),(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),(R Xgi u77 77)⟩,⟨Xmq,(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),Xmq,Xmq⟩,⟨Xmr,(R (zp true [47,61,62] [] 0 0 (by decide)) u127 127),Xmr,Xmr⟩,⟨Xms,(R (zp false [3,27,30] [] 0 0 (by decide)) u28 28),Xms,Xms⟩⟩,⟨⟨Xwz,(zp true [47,61] [32] 0 1 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),Xwz⟩,⟨Xan,(R XuD u22 22),Xan,Xan⟩,⟨Xmt,(zp false [6,53] [46] 0 1 (by decide)),Xmt,Xmt⟩,⟨Xgs,(R (zp false [5,54,63] [] 0 0 (by decide)) u64 64),Xgs,Xgs⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 48 1 (by decide)),(R (R (zp false [6,27,63] [] 0 0 (by decide)) u28 28) u64 64),bk1.1.1.2.2.2.1⟩,⟨(R u87 Xmu 87),(R (R (zp true [11,14,59] [] 0 0 (by decide)) u76 76) u124 124),(R u87 Xmu 87),(R u87 Xmu 87)⟩,⟨(R u8 Xcd 8),(R Xqr u22 22),(R u8 Xcd 8),(R u8 Xcd 8)⟩,⟨(R Xmv u23 23),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R Xmv u23 23),(R Xmv u23 23)⟩⟩,⟨⟨XwB,(R (R Xrz u22 22) u76 76),(R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64),XwB⟩,⟨(R Xmw u28 28),(R (R (zp true [11,38,62] [] 0 0 (by decide)) u76 76) u127 127),(R Xmw u28 28),(R Xmw u28 28)⟩,⟨Xmx,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Xmx,Xmx⟩,⟨(R Xmy u26 26),(R (zp false [23,27] [46] 0 1 (by decide)) u28 28),(R Xmy u26 26),(R Xmy u26 26)⟩⟩,⟨⟨(R (R XwC u14 14) u26 26),(R Xug u22 22),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),(R (R XwC u14 14) u26 26)⟩,⟨(R u49 Xai 49),(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),(R u49 Xai 49),(R u49 Xai 49)⟩,⟨Xmz,(R (zp true [37,38,62] [] 0 0 (by decide)) u127 127),Xmz,Xmz⟩,⟨XmA,(zp false [3,6,23] [] 0 0 (by decide)),XmA,XmA⟩⟩,⟨⟨(R (R XwD u22 22) u26 26),(zp true [35,41] [32] 0 1 (by decide)),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u28 28) u94 94),(R (R XwD u22 22) u26 26)⟩,⟨XmB,(R Xrb u84 84),XmB,XmB⟩,⟨XmC,(R (zp false [3,27] [46] 0 1 (by decide)) u28 28),XmC,XmC⟩,⟨XmD,(R Xqp u64 64),XmD,XmD⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 54 0 (by decide)),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.2.2⟩,⟨(R u87 XmE 87),(R (R Xuj u22 22) u76 76),(R u87 XmE 87),(R u87 XmE 87)⟩,⟨Xbk,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u22 22) u127 127),Xbk,Xbk⟩,⟨Xeh,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Xeh,Xeh⟩⟩,⟨⟨(R (R XwF u14 14) u22 22),(R (R (zp true [11,59] [32] 0 1 (by decide)) u76 76) u124 124),(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),(R (R XwF u14 14) u22 22)⟩,⟨(R u90 XmF 90),(R (R XrL u22 22) u84 84),(R u90 XmF 90),(R u90 XmF 90)⟩,⟨XcP,(zp true [31,41,47] [] 0 0 (by decide)),XcP,XcP⟩,⟨(R (R XmG u124 124) u127 127),(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),(R (R XmG u124 124) u127 127),(R (R XmG u124 124) u127 127)⟩⟩,⟨⟨Xfn,(R (R (zp true [21,62] [16] 1 0 (by decide)) u22 22) u127 127),(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),Xfn⟩,⟨XmH,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),XmH,XmH⟩,⟨XmI,(zp true [38,41,47] [] 0 0 (by decide)),XmI,XmI⟩,⟨XmJ,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),XmJ,XmJ⟩⟩,⟨⟨(R XeX u84 84),(zp true [37,47] [32] 0 1 (by decide)),(R (R XtH u28 28) u64 64),(R XeX u84 84)⟩,⟨XmK,(R (R (zp true [19,41,62] [] 0 0 (by decide)) u84 84) u127 127),XmK,XmK⟩,⟨XeK,(zp false [5,17] [46] 0 1 (by decide)),XeK,XeK⟩,⟨XfK,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),XfK,XfK⟩⟩⟩,⟨⟨⟨Xec,(zb 57 3 (by decide)),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Xec⟩,⟨(R (R XmL u26 26) u29 29),(R Xua u76 76),(R (R XmL u26 26) u29 29),(R (R XmL u26 26) u29 29)⟩,⟨(R u109 XmM 109),(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),(R u109 XmM 109),(R u109 XmM 109)⟩,⟨XmN,(zp false [18,30] [46] 0 1 (by decide)),XmN,XmN⟩⟩,⟨⟨(R u87 XgH 87),(zp true [14,55] [16] 1 0 (by decide)),(R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64),(R u87 XgH 87)⟩,⟨XmO,(R Xsm u22 22),XmO,XmO⟩,⟨XmP,(zp true [35,37,41] [] 0 0 (by decide)),XmP,XmP⟩,⟨(R u109 (R u93 XmQ 93) 109),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R u109 (R u93 XmQ 93) 109),(R u109 (R u93 XmQ 93) 109)⟩⟩,⟨⟨(R (R (R u78 (R XgD u77 77) 78) u94 94) u110 110),(zp true [26,61] [32] 0 1 (by decide)),(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),(R (R (R u78 (R XgD u77 77) 78) u94 94) u110 110)⟩,⟨XmR,(R (R Xsq u22 22) u84 84),XmR,XmR⟩,⟨XmS,(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),XmS,XmS⟩,⟨XfI,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),XfI,XfI⟩⟩,⟨⟨(R (R XwG u23 23) u29 29),(zp true [41,47] [32] 0 1 (by decide)),(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),(R (R XwG u23 23) u29 29)⟩,⟨XmT,(R XqO u22 22),XmT,XmT⟩,⟨Xed,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Xed,Xed⟩,⟨XmU,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u28 28) u64 64),XmU,XmU⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 61 2 (by decide)),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk65.2.1.1.1.2.2⟩,⟨(R u90 Xdx 90),(R (zp true [11,35,47] [] 0 0 (by decide)) u76 76),(R u90 Xdx 90),(R u90 Xdx 90)⟩,⟨XmV,(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),XmV,XmV⟩,⟨XmW,(zp false [20,30] [46] 0 1 (by decide)),XmW,XmW⟩⟩,⟨⟨(R (R u8 XwI 8) u16 16),(R (zp true [19,37] [32] 0 1 (by decide)) u84 84),(R (zp false [17,27,53] [] 0 0 (by decide)) u28 28),(R (R u8 XwI 8) u16 16)⟩,⟨(R (R (R Xdv u16 16) u28 28) u64 64),(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),(R (R (R Xdv u16 16) u28 28) u64 64),(R (R (R Xdv u16 16) u28 28) u64 64)⟩,⟨XbE,(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),XbE,XbE⟩,⟨XmX,(zp false [51,57] [46] 0 1 (by decide)),XmX,XmX⟩⟩,⟨⟨(R u78 XeA 78),(zp true [31,47] [32] 0 1 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),(R u78 XeA 78)⟩,⟨XmY,(R (zp true [19,26,61] [] 0 0 (by decide)) u84 84),XmY,XmY⟩,⟨XmZ,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u127 127),XmZ,XmZ⟩,⟨Xna,(R (zp false [3,27,53] [] 0 0 (by decide)) u28 28),Xna,Xna⟩⟩,⟨⟨XwJ,(zp true [55,61] [32] 0 1 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),XwJ⟩,⟨Xnb,(R Xrt u22 22),Xnb,Xnb⟩,⟨Xnc,(zp false [9,20] [40] 1 0 (by decide)),Xnc,Xnc⟩,⟨Xeb,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u28 28),Xeb,Xeb⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 48 5 (by decide)),(R (zp false [6,30,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.1.1⟩,⟨(R u87 Xnd 87),(R (R (zp true [11,19,26] [] 0 0 (by decide)) u76 76) u84 84),(R u87 Xnd 87),(R u87 Xnd 87)⟩,⟨Xne,(R (R XtC u22 22) u124 124),Xne,Xne⟩,⟨(R u87 Xnf 87),(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u28 28),(R u87 Xnf 87),(R u87 Xnf 87)⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(R XsD u76 76),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u28 28),bk1.2.1.2.2.2.2⟩,⟨Xng,(R Xrw u76 76),Xng,Xng⟩,⟨Xnh,(zp true [31,37,41] [] 0 0 (by decide)),Xnh,Xnh⟩,⟨(R u90 XgB 90),(zp false [23,33] [40] 1 0 (by decide)),(R u90 XgB 90),(R u90 XgB 90)⟩⟩,⟨⟨(R u90 (R u78 XeP 78) 90),(R (zp true [21,41] [16] 1 0 (by decide)) u22 22),(zp false [18,23,39] [] 0 0 (by decide)),(R u90 (R u78 XeP 78) 90)⟩,⟨(R u113 Xni 113),(zp true [14,37,55] [] 0 0 (by decide)),(R u113 Xni 113),(R u113 Xni 113)⟩,⟨Xnj,(zp true [37,41,61] [] 0 0 (by decide)),Xnj,Xnj⟩,⟨Xdi,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),Xdi,Xdi⟩⟩,⟨⟨(R u90 XwM 90),(R (zp true [35,59] [16] 1 0 (by decide)) u124 124),(R (zp false [27,33,53] [] 0 0 (by decide)) u28 28),(R u90 XwM 90)⟩,⟨Xau,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Xau,Xau⟩,⟨Xez,(zp false [3,39] [40] 1 0 (by decide)),Xez,Xez⟩,⟨Xgf,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),Xgf,Xgf⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 54 5 (by decide)),(R (zp false [9,27,39] [] 0 0 (by decide)) u28 28),bk1.1.2.2.1.2.2⟩,⟨Xnk,(R (R Xuy u22 22) u76 76),Xnk,Xnk⟩,⟨XaJ,(zp true [26,31,41] [] 0 0 (by decide)),XaJ,XaJ⟩,⟨(R Xnl u64 64),(zp false [17,51] [40] 1 0 (by decide)),(R Xnl u64 64),(R Xnl u64 64)⟩⟩,⟨⟨(R u78 Xgx 78),(R (R (zp true [11,62] [32] 0 1 (by decide)) u76 76) u127 127),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R u78 Xgx 78)⟩,⟨(R (R u93 (R Xnm u77 77) 93) u94 94),(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),(R (R u93 (R Xnm u77 77) 93) u94 94),(R (R u93 (R Xnm u77 77) 93) u94 94)⟩,⟨Xao,(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),Xao,Xao⟩,⟨(R (R XdP u28 28) u64 64),(R (zp false [27,33] [40] 1 0 (by decide)) u28 28),(R (R XdP u28 28) u64 64),(R (R XdP u28 28) u64 64)⟩⟩,⟨⟨(R (R XwO u16 16) u28 28),(zp true [26,37] [32] 0 1 (by decide)),(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),(R (R XwO u16 16) u28 28)⟩,⟨XcL,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),XcL,XcL⟩,⟨Xnn,(zp true [38,47,55] [] 0 0 (by decide)),Xnn,Xnn⟩,⟨Xgc,(zp false [3,17,18] [] 0 0 (by decide)),Xgc,Xgc⟩⟩,⟨⟨XwP,(R (zp true [37,59] [32] 0 0 (by decide)) u124 124),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),XwP⟩,⟨Xno,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u84 84) u127 127),Xno,Xno⟩,⟨Xnp,(zp false [5,23] [46] 0 1 (by decide)),Xnp,Xnp⟩,⟨Xnq,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Xnq,Xnq⟩⟩⟩,⟨⟨⟨XfN,XqD,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),XfN⟩,⟨(R u93 (R u90 XdD 90) 93),(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),(R u93 (R u90 XdD 90) 93),(R u93 (R u90 XdD 90) 93)⟩,⟨Xnr,(zp true [26,37,55] [] 0 0 (by decide)),Xnr,Xnr⟩,⟨Xns,(zp false [18,51] [46] 0 1 (by decide)),Xns,Xns⟩⟩,⟨⟨(R XwQ u72 72),(zp true [14,61] [32] 0 1 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),(R XwQ u72 72)⟩,⟨(R u93 (R u87 Xnt 87) 93),(R (R XrA u22 22) u124 124),(R u93 (R u87 Xnt 87) 93),(R u93 (R u87 Xnt 87) 93)⟩,⟨XbU,(zp true [35,37,61] [] 0 0 (by decide)),XbU,XbU⟩,⟨Xnu,(zp false [30,53] [46] 0 1 (by decide)),Xnu,Xnu⟩⟩,⟨⟨XwR,(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),(R XrN u28 28),XwR⟩,⟨Xbz,(R (R XrE u22 22) u84 84),Xbz,Xbz⟩,⟨Xat,(R (zp true [41,59,61] [] 0 0 (by decide)) u124 124),Xat,Xat⟩,⟨Xfa,(R (zp false [3,23,27] [] 0 0 (by decide)) u28 28),Xfa,Xfa⟩⟩,⟨⟨(R u93 XwS 93),(zp true [41,61] [32] 0 1 (by decide)),(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),(R u93 XwS 93)⟩,⟨(R XbB u110 110),(R (R (zp true [21,26,62] [] 0 0 (by decide)) u22 22) u127 127),(R XbB u110 110),(R XbB u110 110)⟩,⟨(R Xnv u22 22),(zp false [6,20] [46] 0 1 (by decide)),(R Xnv u22 22),(R Xnv u22 22)⟩,⟨Xnw,(zp false [5,30,39] [] 0 0 (by decide)),Xnw,Xnw⟩⟩⟩,⟨⟨⟨(R u8 XwT 8),(zb 62 1 (by decide)),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R u8 XwT 8)⟩,⟨(R u90 Xnx 90),(R (R (zp true [11,35,62] [] 0 0 (by decide)) u76 76) u127 127),(R u90 Xnx 90),(R u90 Xnx 90)⟩,⟨(R u43 Xbx 43),(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),(R u43 Xbx 43),(R u43 Xbx 43)⟩,⟨Xny,(zp false [20,39] [46] 0 1 (by decide)),Xny,Xny⟩⟩,⟨⟨(R (R u8 Xfw 8) u16 16),(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R (R u8 Xfw 8) u16 16)⟩,⟨Xnz,(zp true [14,31,41] [] 0 0 (by decide)),Xnz,Xnz⟩,⟨(R (R XbN u16 16) u64 64),(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),(R (R XbN u16 16) u64 64),(R (R XbN u16 16) u64 64)⟩,⟨(R XnA u64 64),(zp false [53,57] [46] 0 1 (by decide)),(R XnA u64 64),(R XnA u64 64)⟩⟩,⟨⟨(R (R XeL u72 72) u76 76),(zp true [31,55] [32] 0 1 (by decide)),(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),(R (R XeL u72 72) u76 76)⟩,⟨XnB,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),XnB,XnB⟩,⟨XnC,(zp false [3,9] [46] 0 1 (by decide)),XnC,XnC⟩,⟨XnD,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),XnD,XnD⟩⟩,⟨⟨XwU,(R (R (zp true [59,62] [32] 0 1 (by decide)) u124 124) u127 127),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),XwU⟩,⟨Xcx,(R XrI u22 22),Xcx,Xcx⟩,⟨XnE,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),XnE,XnE⟩,⟨XnF,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),XnF,XnF⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 51 4 (by decide)),(zp false [6,39,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u87 XnG 87),(R (R (zp true [11,19,38] [] 0 0 (by decide)) u76 76) u84 84),(R u87 XnG 87),(R u87 XnG 87)⟩,⟨(R u8 XbD 8),(R (R XsQ u22 22) u124 124),(R u8 XbD 8),(R u8 XbD 8)⟩,⟨(R XnH u127 127),(R (R XqM u16 16) u64 64),(R XnH u127 127),(R XnH u127 127)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R XtE u76 76),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),bk65.2.2.1.2.1.1⟩,⟨XnI,(R XtB u76 76),XnI,XnI⟩,⟨Xav,(zp true [31,37,61] [] 0 0 (by decide)),Xav,Xav⟩,⟨XgL,(zp false [23,51] [46] 0 1 (by decide)),XgL,XgL⟩⟩,⟨⟨Xfb,(R Xsp u22 22),(R (zp false [18,27,51] [] 0 0 (by decide)) u28 28),Xfb⟩,⟨XnJ,(zp true [14,38,41] [] 0 0 (by decide)),XnJ,XnJ⟩,⟨XnK,(zp true [37,47,61] [] 0 0 (by decide)),XnK,XnK⟩,⟨Xab,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Xab,Xab⟩⟩,⟨⟨XwX,(zp true [35,61] [16] 1 0 (by decide)),(R Xtq u28 28),XwX⟩,⟨XbR,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),XbR,XbR⟩,⟨XnL,(zp false [3,53] [46] 0 1 (by decide)),XnL,XnL⟩,⟨Xfy,(zp false [5,6,18] [] 0 0 (by decide)),Xfy,Xfy⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,Xsz,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.2.2.1⟩,⟨(R u87 XnM 87),(R (R XtL u22 22) u76 76),(R u87 XnM 87),(R u87 XnM 87)⟩,⟨(R Xcg u72 72),(zp true [26,31,61] [] 0 0 (by decide)),(R Xcg u72 72),(R Xcg u72 72)⟩,⟨XgT,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),XgT,XgT⟩⟩,⟨⟨(R u8 XwZ 8),(zp true [14,26] [32] 0 1 (by decide)),(R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64),(R u8 XwZ 8)⟩,⟨(R u93 (R XnN u77 77) 93),(R XtQ u84 84),(R u93 (R XnN u77 77) 93),(R u93 (R XnN u77 77) 93)⟩,⟨XnO,(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),XnO,XnO⟩,⟨XnP,(R (zp false [27,57] [40] 1 0 (by decide)) u28 28),XnP,XnP⟩⟩,⟨⟨(R (R XeG u16 16) u28 28),(zp true [26,47] [32] 0 1 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R (R XeG u16 16) u28 28)⟩,⟨Xbw,(zp true [14,55,61] [] 0 0 (by decide)),Xbw,Xbw⟩,⟨XaV,(R (zp true [38,55,59] [] 0 0 (by decide)) u124 124),XaV,XaV⟩,⟨XnQ,(zp false [3,17,51] [] 0 0 (by decide)),XnQ,XnQ⟩⟩,⟨⟨Xfj,(R (zp true [37,62] [16] 1 0 (by decide)) u127 127),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Xfj⟩,⟨XnR,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u84 84) u124 124),XnR,XnR⟩,⟨XnS,(zp false [5,30] [46] 0 1 (by decide)),XnS,XnS⟩,⟨XfW,(zp false [5,18,39] [] 0 0 (by decide)),XfW,XfW⟩⟩⟩,⟨⟨⟨Xfh,XqR,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),Xfh⟩,⟨(R u93 XnT 93),(R (zp true [11,31,47] [] 0 0 (by decide)) u76 76),(R u93 XnT 93),(R u93 XnT 93)⟩,⟨(R Xbd u110 110),(zp true [26,38,55] [] 0 0 (by decide)),(R Xbd u110 110),(R Xbd u110 110)⟩,⟨XnU,(zp false [18,57] [40] 1 0 (by decide)),XnU,XnU⟩⟩,⟨⟨(R u8 Xgd 8),(R (zp true [19,26] [16] 0 0 (by decide)) u84 84),(zp false [17,20,39] [] 0 0 (by decide)),(R u8 Xgd 8)⟩,⟨(R u87 XnV 87),(zp true [14,26,35] [] 0 0 (by decide)),(R u87 XnV 87),(R u87 XnV 87)⟩,⟨Xce,XqX,Xce,Xce⟩,⟨XnW,(zp false [33,57] [46] 0 1 (by decide)),XnW,XnW⟩⟩,⟨⟨(R Xfq u16 16),(zp true [31,35] [32] 0 1 (by decide)),(R (R XqU u28 28) u64 64),(R Xfq u16 16)⟩,⟨Xcl,(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),Xcl,Xcl⟩,⟨XaC,XrF,XaC,XaC⟩,⟨XnX,(R Xtw u64 64),XnX,XnX⟩⟩,⟨⟨Xxa,(zp true [47,55] [16] 1 0 (by decide)),(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),Xxa⟩,⟨XnY,(R Xuo u22 22),XnY,XnY⟩,⟨XnZ,(zp false [6,33] [40] 1 0 (by decide)),XnZ,XnZ⟩,⟨XdQ,(zp false [5,39,54] [] 0 0 (by decide)),XdQ,XdQ⟩⟩⟩,⟨⟨⟨(R u8 XeB 8),(zb 62 5 (by decide)),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R u8 XeB 8)⟩,⟨(R (R u90 Xoa 90) u94 94),(R (R (zp true [11,37,59] [] 0 0 (by decide)) u76 76) u124 124),(R (R u90 Xoa 90) u94 94),(R (R u90 Xoa 90) u94 94)⟩,⟨Xad,(R (zp true [26,59,61] [] 0 0 (by decide)) u124 124),Xad,Xad⟩,⟨Xob,(zp false [20,53] [46] 0 1 (by decide)),Xob,Xob⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [19,61] [16] 1 0 (by decide)) u84 84),(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),bk65.2.2.2.2.1.2⟩,⟨XbV,(zp true [14,31,61] [] 0 0 (by decide)),XbV,XbV⟩,⟨Xaz,(R (zp true [35,59,61] [] 0 0 (by decide)) u124 124),Xaz,Xaz⟩,⟨XfF,(zp false [3,5,6] [] 0 0 (by decide)),XfF,XfF⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [31,61] [32] 0 1 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Xoc,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u84 84) u124 124),Xoc,Xoc⟩,⟨Xod,(zp false [3,18] [46] 0 1 (by decide)),Xod,Xod⟩,⟨Xoe,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),Xoe,Xoe⟩⟩,⟨⟨(R u87 Xxd 87),(R (zp true [11,14,26] [] 0 0 (by decide)) u76 76),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),(R u87 Xxd 87)⟩,⟨Xof,(R XqP u22 22),Xof,Xof⟩,⟨Xog,(zp false [9,51] [40] 1 0 (by decide)),Xog,Xog⟩,⟨Xen,(zp false [6,18,39] [] 0 0 (by decide)),Xen,Xen⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,XaD,(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),bk1.1.1.1.1.2.2⟩,⟨(R u87 Xxf 87),(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),(R u87 Xxf 87)⟩,⟨(R u8 XaG 8),(R Xrf u22 22),(R u8 XaG 8),(R u8 XaG 8)⟩,⟨Xoh,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Xoh,Xoh⟩⟩,⟨⟨(R (R Xxg u76 76) u84 84),(R (R Xur u22 22) u76 76),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R (R Xxg u76 76) u84 84)⟩,⟨(R Xoi u28 28),(R (zp true [11,38,55] [] 0 0 (by decide)) u76 76),(R Xoi u28 28),(R Xoi u28 28)⟩,⟨Xoj,(zp true [31,35,41] [] 0 0 (by decide)),Xoj,Xoj⟩,⟨Xok,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),Xok,Xok⟩⟩,⟨⟨Xxh,(R (zp true [21,31] [16] 1 0 (by decide)) u22 22),(zp false [17,51,53] [] 0 0 (by decide)),Xxh⟩,⟨(R Xcf u94 94),XrP,(R Xcf u94 94),(R Xcf u94 94)⟩,⟨(R Xbv u110 110),Xrm,(R Xbv u110 110),(R Xbv u110 110)⟩,⟨(R Xol u127 127),(zp false [3,5,39] [] 0 0 (by decide)),(R Xol u127 127),(R Xol u127 127)⟩⟩,⟨⟨Xxi,(zp true [35,37] [32] 0 1 (by decide)),(zp false [24,39,53] [] 0 0 (by decide)),Xxi⟩,⟨Xom,(R XsW u84 84),Xom,Xom⟩,⟨Xon,(R (zp false [3,27] [40] 0 0 (by decide)) u28 28),Xon,Xon⟩,⟨Xoo,(zp false [3,39,53] [] 0 0 (by decide)),Xoo,Xoo⟩⟩⟩,⟨⟨⟨(R u65 Xfr 65),(zb 53 3 (by decide)),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),(R u65 Xfr 65)⟩,⟨(R u87 Xop 87),(R (R Xsf u76 76) u84 84),(R u87 Xop 87),(R u87 Xop 87)⟩,⟨Xoq,(R (R (zp true [21,55,62] [] 0 0 (by decide)) u22 22) u127 127),Xoq,Xoq⟩,⟨Xor,(zp false [17,23] [40] 1 0 (by decide)),Xor,Xor⟩⟩,⟨⟨XfG,(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),(R Xsk u16 16),XfG⟩,⟨Xos,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u76 76) u124 124),Xos,Xos⟩,⟨XaF,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),XaF,XaF⟩,⟨Xot,(zp false [23,57] [40] 1 0 (by decide)),Xot,Xot⟩⟩,⟨⟨Xeu,(R (zp true [21,61] [16] 1 0 (by decide)) u22 22),(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),Xeu⟩,⟨XbO,(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),XbO,XbO⟩,⟨Xou,(R (zp true [37,59,61] [] 0 0 (by decide)) u124 124),Xou,Xou⟩,⟨Xov,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Xov,Xov⟩⟩,⟨⟨(R u87 Xxj 87),(zp true [37,41] [16] 1 0 (by decide)),(R (R Xqw u28 28) u64 64),(R u87 Xxj 87)⟩,⟨XcE,(R Xtj u84 84),XcE,XcE⟩,⟨(R (R Xgk u84 84) u124 124),(zp false [5,6] [46] 0 1 (by decide)),(R (R Xgk u84 84) u124 124),(R (R Xgk u84 84) u124 124)⟩,⟨Xow,(zp false [5,6,39] [] 0 0 (by decide)),Xow,Xow⟩⟩⟩,⟨⟨⟨Xgt,(zb 56 4 (by decide)),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Xgt⟩,⟨XdB,(R (zp true [11,26,38] [] 0 0 (by decide)) u76 76),XdB,XdB⟩,⟨(R u109 Xaj 109),Xri,(R u109 Xaj 109),(R u109 Xaj 109)⟩,⟨Xox,(R (zp false [18,27] [46] 0 1 (by decide)) u28 28),Xox,Xox⟩⟩,⟨⟨(R u87 Xxk 87),(zp true [14,41] [32] 0 1 (by decide)),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),(R u87 Xxk 87)⟩,⟨(R (R (R Xoy u14 14) u22 22) u26 26),(R Xtc u22 22),(R (R (R Xoy u14 14) u22 22) u26 26),(R (R (R Xoy u14 14) u22 22) u26 26)⟩,⟨Xoz,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u124 124) u127 127),Xoz,Xoz⟩,⟨XoA,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),XoA,XoA⟩⟩,⟨⟨(R (R u78 (R XdZ u77 77) 78) u110 110),(zp true [26,61] [16] 0 0 (by decide)),(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),(R (R u78 (R XdZ u77 77) 78) u110 110)⟩,⟨XoB,(R (R Xtg u22 22) u84 84),XoB,XoB⟩,⟨XoC,(R (zp true [38,61,62] [] 0 0 (by decide)) u127 127),XoC,XoC⟩,⟨Xgn,(zp false [3,18,39] [] 0 0 (by decide)),Xgn,Xgn⟩⟩,⟨⟨(R (R (R Xxl u22 22) u23 23) u29 29),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R (R (R Xxl u22 22) u23 23) u29 29)⟩,⟨XaQ,(R XrH u22 22),XaQ,XaQ⟩,⟨XfD,(R (zp false [5,63] [40] 1 0 (by decide)) u64 64),XfD,XfD⟩,⟨Xfp,(R (zp false [5,27,33] [] 0 0 (by decide)) u28 28),Xfp,Xfp⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 61 0 (by decide)),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk65.2.1.1.2.1.2⟩,⟨(R u90 Xdq 90),(R (zp true [11,35,37] [] 0 0 (by decide)) u76 76),(R u90 Xdq 90),(R u90 Xdq 90)⟩,⟨XoD,Xut,XoD,XoD⟩,⟨XoE,(R (zp false [20,27] [40] 1 0 (by decide)) u28 28),XoE,XoE⟩⟩,⟨⟨(R u8 Xxn 8),(R (zp true [19,31] [32] 0 1 (by decide)) u84 84),(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),(R u8 Xxn 8)⟩,⟨Xdh,XtF,Xdh,Xdh⟩,⟨(R u109 XoF 109),Xse,(R u109 XoF 109),(R u109 XoF 109)⟩,⟨(R (R Xem u94 94) u110 110),(zp false [51,53] [46] 0 1 (by decide)),(R (R Xem u94 94) u110 110),(R (R Xem u94 94) u110 110)⟩⟩,⟨⟨(R XgY u77 77),(zp true [31,41] [16] 1 0 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),(R XgY u77 77)⟩,⟨Xal,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),Xal,Xal⟩,⟨Xca,(R (zp true [55,59,61] [] 0 0 (by decide)) u124 124),Xca,Xca⟩,⟨XgJ,(R (zp false [3,27,33] [] 0 0 (by decide)) u28 28),XgJ,XgJ⟩⟩,⟨⟨Xxo,(R (zp true [47,62] [16] 0 0 (by decide)) u127 127),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Xxo⟩,⟨XoG,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u22 22) u127 127),XoG,XoG⟩,⟨XfO,(zp false [6,54] [46] 0 1 (by decide)),XfO,XfO⟩,⟨XoH,(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),XoH,XoH⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 XdF 1),(zb 48 2 (by decide)),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u1 XdF 1)⟩,⟨(R u87 Xde 87),(R (zp true [11,14,61] [] 0 0 (by decide)) u76 76),(R u87 Xde 87),(R u87 Xde 87)⟩,⟨XoI,(R (R (zp true [21,38,62] [] 0 0 (by decide)) u22 22) u127 127),XoI,XoI⟩,⟨XoJ,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),XoJ,XoJ⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [11,26] [16] 0 0 (by decide)) u76 76),(R (R (R XqQ u16 16) u28 28) u94 94),bk1.2.2.1.2.1.2⟩,⟨XoK,(R XuC u76 76),XoK,XoK⟩,⟨XoL,(zp true [31,35,61] [] 0 0 (by decide)),XoL,XoL⟩,⟨(R XoM u26 26),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R XoM u26 26),(R XoM u26 26)⟩⟩,⟨⟨(R (R Xxq u14 14) u26 26),(R (zp true [21,37] [32] 0 1 (by decide)) u22 22),(R XtD u64 64),(R (R Xxq u14 14) u26 26)⟩,⟨(R u49 XoN 49),(zp true [14,37,38] [] 0 0 (by decide)),(R u49 XoN 49),(R u49 XoN 49)⟩,⟨XoO,(zp true [37,41,47] [] 0 0 (by decide)),XoO,XoO⟩,⟨Xdp,(R (zp false [3,6,27] [] 0 0 (by decide)) u28 28),Xdp,Xdp⟩⟩,⟨⟨(R Xxr u22 22),(zp true [35,47] [32] 0 1 (by decide)),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u28 28) u94 94),(R Xxr u22 22)⟩,⟨XoP,(R (R (zp true [19,35,62] [] 0 0 (by decide)) u84 84) u127 127),XoP,XoP⟩,⟨Xck,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Xck,Xck⟩,⟨XoQ,(zp false [3,51,53] [] 0 0 (by decide)),XoQ,XoQ⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 54 1 (by decide)),(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.1.2.1⟩,⟨(R u87 XoR 87),(R (R Xrn u22 22) u76 76),(R u87 XoR 87),(R u87 XoR 87)⟩,⟨XbW,(zp true [26,31,35] [] 0 0 (by decide)),XbW,XbW⟩,⟨XeZ,(zp false [17,30] [46] 0 1 (by decide)),XeZ,XeZ⟩⟩,⟨⟨(R u78 Xxt 78),(R (zp true [11,61] [16] 1 0 (by decide)) u76 76),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R u78 Xxt 78)⟩,⟨(R (R (R Xdf u76 76) u84 84) u124 124),(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),(R (R (R Xdf u76 76) u84 84) u124 124),(R (R (R Xdf u76 76) u84 84) u124 124)⟩,⟨Xaf,XqI,Xaf,Xaf⟩,⟨XoS,(zp false [24,33] [46] 0 1 (by decide)),XoS,XoS⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [21,62] [32] 0 1 (by decide)) u22 22) u127 127),(zp false [18,51,53] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨XoT,(zp true [14,41,61] [] 0 0 (by decide)),XoT,XoT⟩,⟨XoU,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),XoU,XoU⟩,⟨XoV,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),XoV,XoV⟩⟩,⟨⟨XfP,(zp true [37,55] [32] 0 1 (by decide)),(R (R (zp false [27,54,63] [] 0 0 (by decide)) u28 28) u64 64),XfP⟩,⟨XoW,(R Xuk u84 84),XoW,XoW⟩,⟨XoX,(zp false [5,18] [46] 0 1 (by decide)),XoX,XoX⟩,⟨XgC,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),XgC,XgC⟩⟩⟩,⟨⟨⟨Xxv,(zb 57 4 (by decide)),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Xxv⟩,⟨(R u93 (R u90 XdC 90) 93),(R (R (zp true [11,26,59] [] 0 0 (by decide)) u76 76) u124 124),(R u93 (R u90 XdC 90) 93),(R u93 (R u90 XdC 90) 93)⟩,⟨XoY,(zp true [26,37,38] [] 0 0 (by decide)),XoY,XoY⟩,⟨XoZ,(zp false [18,33] [40] 1 0 (by decide)),XoZ,XoZ⟩⟩,⟨⟨Xxw,(zp true [14,55] [32] 0 1 (by decide)),(R (R XsC u16 16) u64 64),Xxw⟩,⟨Xpa,(R Xto u22 22),Xpa,Xpa⟩,⟨Xpb,(zp true [35,37,47] [] 0 0 (by decide)),Xpb,Xpb⟩,⟨Xgr,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Xgr,Xgr⟩⟩,⟨⟨(R (R (R u78 Xel 78) u94 94) u110 110),(R (zp true [26,62] [16] 0 0 (by decide)) u127 127),(zp false [23,24,39] [] 0 0 (by decide)),(R (R (R u78 Xel 78) u94 94) u110 110)⟩,⟨Xac,(R (R Xts u22 22) u84 84),Xac,Xac⟩,⟨XbH,(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),XbH,XbH⟩,⟨Xgz,(R (zp false [3,20,27] [] 0 0 (by decide)) u28 28),Xgz,Xgz⟩⟩,⟨⟨(R u93 (R u87 XgZ 87) 93),(zp true [41,55] [32] 0 1 (by decide)),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),(R u93 (R u87 XgZ 87) 93)⟩,⟨Xpc,(R XrV u22 22),Xpc,Xpc⟩,⟨(R Xpd u22 22),(zp false [6,17] [46] 0 1 (by decide)),(R Xpd u22 22),(R Xpd u22 22)⟩,⟨Xgh,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),Xgh,Xgh⟩⟩⟩,⟨⟨⟨Xxx,(zb 61 4 (by decide)),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Xxx⟩,⟨(R u90 Xdd 90),(R Xun u76 76),(R u90 Xdd 90),(R u90 Xdd 90)⟩,⟨XbZ,Xqv,XbZ,XbZ⟩,⟨Xpe,(zp false [20,33] [40] 1 0 (by decide)),Xpe,Xpe⟩⟩,⟨⟨(R u8 Xxy 8),(R (zp true [19,38] [16] 1 0 (by decide)) u84 84),(R (zp false [17,27,57] [] 0 0 (by decide)) u28 28),(R u8 Xxy 8)⟩,⟨Xpf,(zp true [14,31,35] [] 0 0 (by decide)),Xpf,Xpf⟩,⟨(R Xcr u64 64),(zp true [35,47,55] [] 0 0 (by decide)),(R Xcr u64 64),(R Xcr u64 64)⟩,⟨(R Xpg u64 64),(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),(R Xpg u64 64),(R Xpg u64 64)⟩⟩,⟨⟨(R u78 Xft 78),XrD,Xsb,(R u78 Xft 78)⟩,⟨Xph,(R (R (zp true [19,26,62] [] 0 0 (by decide)) u84 84) u127 127),Xph,Xph⟩,⟨Xby,(zp false [3,5] [46] 0 1 (by decide)),Xby,Xby⟩,⟨Xpi,(R (zp false [3,27,54] [] 0 0 (by decide)) u28 28),Xpi,Xpi⟩⟩,⟨⟨Xxz,(R (zp true [55,62] [32] 0 1 (by decide)) u127 127),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Xxz⟩,⟨Xpj,(R Xsx u22 22),Xpj,Xpj⟩,⟨Xpk,(zp false [9,20] [46] 0 1 (by decide)),Xpk,Xpk⟩,⟨XeU,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),XeU,XeU⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 51 0 (by decide)),(zp false [6,39,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R u87 Xpl 87),(R (R (zp true [11,19,31] [] 0 0 (by decide)) u76 76) u84 84),(R u87 Xpl 87),(R u87 Xpl 87)⟩,⟨(R u8 Xag 8),(R XqF u22 22),(R u8 Xag 8),(R u8 Xag 8)⟩,⟨(R u87 Xpm 87),(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),(R u87 Xpm 87),(R u87 Xpm 87)⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [11,31] [16] 0 0 (by decide)) u76 76),(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u28 28),bk1.2.2.1.1.1⟩,⟨Xpn,(R (R (zp true [11,41,62] [] 0 0 (by decide)) u76 76) u127 127),Xpn,Xpn⟩,⟨XaX,(zp true [31,37,47] [] 0 0 (by decide)),XaX,XaX⟩,⟨(R u90 Xek 90),(zp false [23,33] [46] 0 1 (by decide)),(R u90 Xek 90),(R u90 Xek 90)⟩⟩,⟨⟨(R u78 XfJ 78),(R Xrk u22 22),(zp false [18,23,51] [] 0 0 (by decide)),(R u78 XfJ 78)⟩,⟨(R u113 XbF 113),(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),(R u113 XbF 113),(R u113 XbF 113)⟩,⟨(R u49 Xch 49),(R (zp true [37,41,62] [] 0 0 (by decide)) u127 127),(R u49 Xch 49),(R u49 Xch 49)⟩,⟨XfQ,(R (zp false [3,9,27] [] 0 0 (by decide)) u28 28),XfQ,XfQ⟩⟩,⟨⟨(R u90 XxC 90),(R (zp true [35,59] [32] 0 0 (by decide)) u124 124),(R (zp false [27,33,57] [] 0 0 (by decide)) u28 28),(R u90 XxC 90)⟩,⟨Xbf,(R (R (zp true [19,37,59] [] 0 0 (by decide)) u84 84) u124 124),Xbf,Xbf⟩,⟨Xpo,(zp false [3,39] [46] 0 1 (by decide)),Xpo,Xpo⟩,⟨XgU,(R Xsy u64 64),XgU,XgU⟩⟩⟩,⟨⟨⟨Xgj,(zb 55 0 (by decide)),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Xgj⟩,⟨(R u8 Xdg 8),(R (R XqA u22 22) u76 76),(R u8 Xdg 8),(R u8 Xdg 8)⟩,⟨Xpp,(zp true [26,31,47] [] 0 0 (by decide)),Xpp,Xpp⟩,⟨(R Xes u64 64),(zp false [17,51] [46] 0 1 (by decide)),(R Xes u64 64),(R Xes u64 64)⟩⟩,⟨⟨(R u78 XxD 78),(R (zp true [14,19] [16] 1 0 (by decide)) u84 84),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),(R u78 XxD 78)⟩,⟨(R (R u93 (R Xdz u77 77) 93) u94 94),(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),(R (R u93 (R Xdz u77 77) 93) u94 94),(R (R u93 (R Xdz u77 77) 93) u94 94)⟩,⟨Xpq,XrQ,Xpq,Xpq⟩,⟨(R (R XeH u28 28) u64 64),(R (zp false [27,51] [46] 0 1 (by decide)) u28 28),(R (R XeH u28 28) u64 64),(R (R XeH u28 28) u64 64)⟩⟩,⟨⟨(R Xgg u16 16),(zp true [26,38] [32] 0 1 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),(R Xgg u16 16)⟩,⟨Xpr,(zp true [14,47,61] [] 0 0 (by decide)),Xpr,Xpr⟩,⟨(R u113 Xak 113),(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),(R u113 Xak 113),(R u113 Xak 113)⟩,⟨Xps,(zp false [3,17,23] [] 0 0 (by decide)),Xps,Xps⟩⟩,⟨⟨XgG,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),XgG⟩,⟨Xbp,(R (R Xst u84 84) u124 124),Xbp,Xbp⟩,⟨Xpt,(R (zp false [5,27] [40] 1 0 (by decide)) u28 28),Xpt,Xpt⟩,⟨Xpu,(R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64),Xpu,Xpu⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,XrK,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk1.2.1.1.2.1.2⟩,⟨(R u93 (R u90 XdE 90) 93),(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),(R u93 (R u90 XdE 90) 93),(R u93 (R u90 XdE 90) 93)⟩,⟨Xas,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),Xas,Xas⟩,⟨Xpv,(zp false [18,53] [40] 1 0 (by decide)),Xpv,Xpv⟩⟩,⟨⟨(R u8 XxF 8),(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),(zp false [17,18,51] [] 0 0 (by decide)),(R u8 XxF 8)⟩,⟨(R u93 Xpw 93),(R XsE u22 22),(R u93 Xpw 93),(R u93 Xpw 93)⟩,⟨XcH,(R (zp true [35,37,62] [] 0 0 (by decide)) u127 127),XcH,XcH⟩,⟨(R XeT u64 64),(zp false [30,54] [46] 0 1 (by decide)),(R XeT u64 64),(R XeT u64 64)⟩⟩,⟨⟨(R XfX u16 16),(zp true [31,35] [16] 0 0 (by decide)),(R XsR u28 28),(R XfX u16 16)⟩,⟨Xpx,(R (R (R XsI u22 22) u84 84) u124 124),Xpx,Xpx⟩,⟨Xbe,(R (R (zp true [41,59,62] [] 0 0 (by decide)) u124 124) u127 127),Xbe,Xbe⟩,⟨XfT,(zp false [3,23,33] [] 0 0 (by decide)),XfT,XfT⟩⟩,⟨⟨(R u93 XxG 93),(R (zp true [41,62] [16] 1 0 (by decide)) u127 127),(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),(R u93 XxG 93)⟩,⟨(R Xpy u110 110),(R Xre u22 22),(R Xpy u110 110),(R Xpy u110 110)⟩,⟨(R Xpz u22 22),(zp false [6,23] [46] 0 1 (by decide)),(R Xpz u22 22),(R Xpz u22 22)⟩,⟨XpA,(zp false [5,33,39] [] 0 0 (by decide)),XpA,XpA⟩⟩⟩,⟨⟨⟨(R u8 XxH 8),(zb 62 2 (by decide)),(R (R XrJ u16 16) u28 28),(R u8 XxH 8)⟩,⟨(R (R u90 XpB 90) u94 94),(R (zp true [11,37,38] [] 0 0 (by decide)) u76 76),(R (R u90 XpB 90) u94 94),(R (R u90 XpB 90) u94 94)⟩,⟨Xcj,(R (zp true [26,55,59] [] 0 0 (by decide)) u124 124),Xcj,Xcj⟩,⟨XpC,(zp false [20,51] [40] 1 0 (by decide)),XpC,XpC⟩⟩,⟨⟨XxI,(R XqV u84 84),(zp false [17,30,39] [] 0 0 (by decide)),XxI⟩,⟨XpD,(zp true [14,31,47] [] 0 0 (by decide)),XpD,XpD⟩,⟨(R (R XcA u16 16) u64 64),(R (zp true [35,55,59] [] 0 0 (by decide)) u124 124),(R (R XcA u16 16) u64 64),(R (R XcA u16 16) u64 64)⟩,⟨XpE,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),XpE,XpE⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),(zp false [23,51,53] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨XpF,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),XpF,XpF⟩,⟨XpG,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),XpG,XpG⟩,⟨XpH,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),XpH,XpH⟩⟩,⟨⟨(R XxK u94 94),(R (zp true [61,62] [32] 0 1 (by decide)) u127 127),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),(R XxK u94 94)⟩,⟨Xaw,(R (R (zp true [21,35,62] [] 0 0 (by decide)) u22 22) u127 127),Xaw,Xaw⟩,⟨Xfi,(zp false [9,33] [46] 0 1 (by decide)),Xfi,Xfi⟩,⟨XpI,(R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64),XpI,XpI⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 51 5 (by decide)),(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.1.1⟩,⟨(R u87 XpJ 87),(R (R (zp true [11,19,41] [] 0 0 (by decide)) u76 76) u84 84),(R u87 XpJ 87),(R u87 XpJ 87)⟩,⟨(R u8 Xcq 8),(R XtR u22 22),(R u8 Xcq 8),(R u8 Xcq 8)⟩,⟨XfH,(R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64),XfH,XfH⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),bk65.2.2.1.2.2.2⟩,⟨XpK,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u76 76) u127 127),XpK,XpK⟩,⟨XpL,(R (zp true [31,37,62] [] 0 0 (by decide)) u127 127),XpL,XpL⟩,⟨Xev,(zp false [23,53] [40] 1 0 (by decide)),Xev,Xev⟩⟩,⟨⟨XfU,(R (zp true [21,55] [16] 1 0 (by decide)) u22 22),(R (R (zp false [18,27,63] [] 0 0 (by decide)) u28 28) u64 64),XfU⟩,⟨XpM,(zp true [14,38,47] [] 0 0 (by decide)),XpM,XpM⟩,⟨XpN,(R (zp true [37,47,62] [] 0 0 (by decide)) u127 127),XpN,XpN⟩,⟨XcY,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),XcY,XcY⟩⟩,⟨⟨(R XxN u23 23),(zp true [35,61] [32] 0 0 (by decide)),(R (zp false [27,39,54] [] 0 0 (by decide)) u28 28),(R XxN u23 23)⟩,⟨XpO,(R (R (zp true [19,38,59] [] 0 0 (by decide)) u84 84) u124 124),XpO,XpO⟩,⟨(R XpP u124 124),(zp false [3,54] [46] 0 1 (by decide)),(R XpP u124 124),(R XpP u124 124)⟩,⟨XpQ,(zp false [5,6,20] [] 0 0 (by decide)),XpQ,XpQ⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,Xcm,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.1.2.2⟩,⟨(R u87 XpR 87),(R (R (R (zp true [11,21,62] [] 0 0 (by decide)) u22 22) u76 76) u127 127),(R u87 XpR 87),(R u87 XpR 87)⟩,⟨(R XpS u72 72),(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),(R XpS u72 72),(R XpS u72 72)⟩,⟨XpT,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),XpT,XpT⟩⟩,⟨⟨(R u8 XxP 8),(zp true [14,31] [32] 0 1 (by decide)),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R u8 XxP 8)⟩,⟨(R (R (R (R XpU u14 14) u22 22) u26 26) u29 29),(R (R XqS u84 84) u124 124),(R (R (R (R XpU u14 14) u22 22) u26 26) u29 29),(R (R (R (R XpU u14 14) u22 22) u26 26) u29 29)⟩,⟨XbL,(R (zp true [31,55,59] [] 0 0 (by decide)) u124 124),XbL,XbL⟩,⟨XpV,(R (R (zp false [27,63] [40] 1 0 (by decide)) u28 28) u64 64),XpV,XpV⟩⟩,⟨⟨(R (R XxQ u16 16) u28 28),(zp true [26,55] [16] 1 0 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R (R XxQ u16 16) u28 28)⟩,⟨XpW,(R (zp true [14,55,62] [] 0 0 (by decide)) u127 127),XpW,XpW⟩,⟨XpX,Xtt,XpX,XpX⟩,⟨XdK,(zp false [3,17,54] [] 0 0 (by decide)),XdK,XdK⟩⟩,⟨⟨Xgb,(R (zp true [37,62] [32] 0 1 (by decide)) u127 127),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),Xgb⟩,⟨XpY,(R (R (R (zp true [19,59,62] [] 0 0 (by decide)) u84 84) u124 124) u127 127),XpY,XpY⟩,⟨XpZ,(zp false [5,33] [46] 0 1 (by decide)),XpZ,XpZ⟩,⟨Xqa,(zp false [5,20,39] [] 0 0 (by decide)),Xqa,Xqa⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,XrY,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),bk65.2.1.1.2.2.2⟩,⟨Xqb,(R Xrd u76 76),Xqb,Xqb⟩,⟨(R XbP u110 110),(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),(R XbP u110 110),(R XbP u110 110)⟩,⟨Xqc,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),Xqc,Xqc⟩⟩,⟨⟨(R u8 XxS 8),(R (zp true [19,26] [16] 1 0 (by decide)) u84 84),(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),(R u8 XxS 8)⟩,⟨(R u93 (R u87 Xqd 87) 93),(zp true [14,26,37] [] 0 0 (by decide)),(R u93 (R u87 Xqd 87) 93),(R u93 (R u87 Xqd 87) 93)⟩,⟨(R u45 XcR 45),(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),(R u45 XcR 45),(R u45 XcR 45)⟩,⟨Xqe,(zp false [39,54] [46] 0 1 (by decide)),Xqe,Xqe⟩⟩,⟨⟨XxT,(zp true [31,37] [16] 1 0 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),XxT⟩,⟨Xqf,(R (zp true [19,26,35] [] 0 0 (by decide)) u84 84),Xqf,Xqf⟩,⟨Xqg,(R (zp true [47,55,62] [] 0 0 (by decide)) u127 127),Xqg,Xqg⟩,⟨Xqh,(R (zp false [3,24,27] [] 0 0 (by decide)) u28 28),Xqh,Xqh⟩⟩,⟨⟨XxU,XtI,(zp false [33,39,53] [] 0 0 (by decide)),XxU⟩,⟨Xqi,(R Xrs u22 22),Xqi,Xqi⟩,⟨Xqj,(zp false [6,39] [40] 1 0 (by decide)),Xqj,Xqj⟩,⟨XeI,(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),XeI,XeI⟩⟩⟩,⟨⟨⟨Xfu,(zp true [61] [16,32] 0 1 (by decide)),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Xfu⟩,⟨(R (R u90 Xdr 90) u94 94),(R (zp true [11,37,61] [] 0 0 (by decide)) u76 76),(R (R u90 Xdr 90) u94 94),(R (R u90 Xdr 90) u94 94)⟩,⟨XaP,(R (R (zp true [26,59,62] [] 0 0 (by decide)) u124 124) u127 127),XaP,XaP⟩,⟨Xgp,(zp false [20,54] [40] 1 0 (by decide)),Xgp,Xgp⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [19,61] [32] 0 1 (by decide)) u84 84),(zp false [17,39,51] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨XcI,(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),XcI,XcI⟩,⟨Xbl,(R (R (zp true [35,59,62] [] 0 0 (by decide)) u124 124) u127 127),Xbl,Xbl⟩,⟨Xgw,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Xgw,Xgw⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [31,62] [16] 0 0 (by decide)) u127 127),(R Xuf u64 64),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Xqk,(R (zp true [19,31,61] [] 0 0 (by decide)) u84 84),Xqk,Xqk⟩,⟨Xql,(zp false [3,20] [40] 1 0 (by decide)),Xql,Xql⟩,⟨Xqm,(zp false [3,33,39] [] 0 0 (by decide)),Xqm,Xqm⟩⟩,⟨⟨(R u87 XxX 87),(R (zp true [11,14,31] [] 0 0 (by decide)) u76 76),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),(R u87 XxX 87)⟩,⟨Xqn,(R XrW u22 22),Xqn,Xqn⟩,⟨XgP,(zp false [9,51] [46] 0 1 (by decide)),XgP,XgP⟩,⟨Xfg,(zp false [6,20,39] [] 0 0 (by decide)),Xfg,Xfg⟩⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
