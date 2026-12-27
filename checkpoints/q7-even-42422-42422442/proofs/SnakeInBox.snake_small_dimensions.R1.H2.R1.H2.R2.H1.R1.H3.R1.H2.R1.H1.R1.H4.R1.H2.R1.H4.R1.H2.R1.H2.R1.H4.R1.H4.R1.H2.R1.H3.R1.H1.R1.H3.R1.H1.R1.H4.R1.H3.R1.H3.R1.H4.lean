import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s23590 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113262784675918) (lf 57349) (lf 57349)) (node (lf 3557105701) (lf 7822338323837052616762) (lf 3557105701) (lf 3557105701)) (node (lf 130306155323589) (lf 765693303735009300) (lf 130306155323589) (lf 130306155323589)) (lf 16846332147)) (node (node (lf 110511187370119) (lf 918813495263854608) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040419495) (lf 1004393987374891044) (lf 16040419495) (lf 16040419495)) (node (lf 134704738771141) (lf 127554087092272) (lf 134704738771141) (lf 134704738771141)) (lf 3178773)) (node (node (lf 1187857) (lf 810734797835190300) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 747672308155727880) (lf 1515577) (lf 1515577)) (node (lf 2056347) (lf 8707718976887310499876) (lf 2056347) (lf 2056347)) (lf 3211625)) (node (node (lf 711652314142883974) (lf 7527109338470707314718) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 46734412161093) (lf 6789167508031340363788) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 936849882931986480) (lf 7449927719) (lf 7449927719)) (lf 107214866432028))) (node (node (node (lf 1089541) (lf 6641512492847125954576) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 954873080621727816) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028197556295) (lf 8707664924895688933396) (lf 61028197556295) (lf 61028197556295)) (lf 134705544077493)) (node (node (lf 7379454317793767399556) (lf 837753097467166744) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3959857203) (lf 950357389318963242) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038938879508502) (lf 114361827065936) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3522847)) (node (node (lf 114908697043081) (lf 918833285130780700) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638576115755) (lf 1098953083654111240) (lf 34638576115755) (lf 34638576115755)) (node (lf 1040479) (lf 6789203551122010554406) (lf 1040479) (lf 1040479)) (lf 3391869)) (node (node (lf 7969822190145161576596) (lf 927828392979054622) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 6912860231) (lf 7674647252368028483596) (lf 6912860231) (lf 6912860231)) (node (lf 15638241481) (lf 1044949469739221040) (lf 15638241481) (lf 15638241481)) (lf 878304192522305566))) (node (node (node (lf 13221601413) (lf 79173158928400) (lf 13221601413) (lf 13221601413)) (node (lf 57728186064937) (lf 116556689047636) (lf 57728186064937) (lf 57728186064937)) (node (lf 6510223439) (lf 765702107344224292) (lf 6510223439) (lf 6510223439)) (lf 8389615675)) (node (node (lf 5167620109) (lf 756688308737998872) (lf 5167620109) (lf 5167620109)) (node (lf 31339638464533) (lf 127558314950704) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288981) (lf 8560036937906308562980) (lf 6510288981) (lf 6510288981)) (lf 3178821)) (node (node (lf 29139004465171) (lf 109957605818396) (lf 29139004465171) (lf 29139004465171)) (node (lf 138001260109995) (lf 6051198665889813790732) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 6789203553321033809962) (lf 1876131) (lf 1876131)) (lf 878300893047848976)) (node (node (lf 1279038238836817932) (lf 7822320299542938452008) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 128106595147973) (lf 8707745985290935238668) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389501029) (lf 8781695112063214223410) (lf 8389501029) (lf 8389501029)) (lf 98966986031156))) (node (node (node (lf 7305658333200028598407) (lf 756683910691487760) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 122608164110348) (lf 15772115115) (lf 15772115115)) (node (lf 114912791199944) (lf 1062940782262845478) (lf 114912791199944) (lf 114912791199944)) (lf 115457101795695841518534718)) (node (node (lf 9961593097067773902854) (lf 900803494800850968) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 103915996881045) (lf 7674476113383164837896) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007691) (lf 6789203550022498926628) (lf 1007691) (lf 1007691)) (lf 3359063)) (node (node (lf 117110136283269) (lf 8456732700) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819325087) (lf 882793497290637324) (lf 12819325087) (lf 12819325087)) (node (lf 7852630117) (lf 7674728333653995716650) (lf 7852630117) (lf 7852630117)) (lf 878300893584719896)) (node (node (lf 8191210140627843072142) (lf 900818887963639860) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893197963) (lf 87970862727188) (lf 13893197963) (lf 13893197963)) (node (lf 131407344877774) (lf 1062963873886077008) (lf 131407344877774) (lf 131407344877774)) (lf 102265521143866)))) (node (node (node (node (lf 1204357) (lf 116561319788628) (lf 1204357) (lf 1204357)) (node (lf 810740302977712260) (lf 7822347331036307374138) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130306155323533) (lf 8560054943508725055508) (lf 130306155323533) (lf 130306155323533)) (lf 9224480056519836713138)) (node (node (lf 110510650499205) (lf 927820694518611984) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819161231) (lf 950357388916310052) (lf 12819161231) (lf 12819161231)) (node (lf 8117540287063797563540) (lf 828760198708920370) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3408153)) (node (node (lf 44531361898505) (lf 86869740339228) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638497305) (lf 7674593206973476683784) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321741) (lf 9003074047650059616292) (lf 6510321741) (lf 6510321741)) (lf 3375473)) (node (node (lf 10330573028832560988180) (lf 837756400431480862) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 117111747322053) (lf 8560054939110678544396) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257831) (lf 1098979471933243440) (lf 15638257831) (lf 15638257831)) (lf 116559171977244))) (node (node (node (lf 4630585349) (lf 7600743184681767469072) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 954875277631717452) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929432590) (lf 9002839851673342902292) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2023667)) (node (node (lf 11476770955) (lf 83571339657240) (lf 11476770955) (lf 11476770955)) (node (lf 837768498751226002) (lf 950363986388828202) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 2023641) (lf 134153036365940) (lf 2023641) (lf 2023641)) (lf 3162407)) (node (node (lf 936828446616682632) (lf 98964368424988) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105016045559987) (lf 7674674271766769500168) (lf 105016045559987) (lf 105016045559987)) (node (lf 12986944728738600517712) (lf 8707691956389057855526) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506557)) (node (node (lf 1269787) (lf 954849990877544478) (lf 1269787) (lf 1269787)) (node (lf 13490512007) (lf 7674674273965792755724) (lf 13490512007) (lf 13490512007)) (node (lf 1049465172316979368) (lf 1062977062656868400) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 954870333990141982))) (node (node (node (lf 7231862348606289805445) (lf 6862900443329807499280) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92919941079177) (lf 1004392885984198664) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436448841) (lf 103365100175396) (lf 5436448841) (lf 5436448841)) (lf 16846315707)) (node (node (lf 918813498284261508) (lf 7822230218754297856024) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973740197) (lf 1098994319501459506) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288921) (lf 846770199440212004) (lf 6510288921) (lf 6510288921)) (lf 3342661)) (node (node (lf 46732801155093) (lf 112156629106716) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150619963546) (lf 6789068428839538032652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 846777896424374314) (lf 1990891) (lf 1990891)) (lf 927848735286345744)) (node (node (lf 10478164980977407000588) (lf 918826691282436136) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128106595131529) (lf 765699907113009166) (lf 128106595131529) (lf 128106595131529)) (node (lf 893005) (lf 1062952878501363768) (lf 893005) (lf 893005)) (lf 98964368547892))) (node (node (node (lf 40133852274697) (lf 810727106085814288) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315267627) (lf 116008409235476) (lf 7315267627) (lf 7315267627)) (node (lf 696403) (lf 103365502828586) (lf 696403) (lf 696403)) (lf 3285391)) (node (node (lf 87420906365063) (lf 918817893310365720) (lf 87420906365063) (lf 87420906365063)) (node (lf 6936804533563976614036) (lf 7674512142180183867400) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827037) (lf 846777896021721124) (lf 1827037) (lf 1827037)) (lf 3391835)) (node (node (lf 7822230218758660702340) (lf 7822176178857304195102) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564833) (lf 6272631652368769122316) (lf 1564833) (lf 1564833)) (node (lf 15906709733) (lf 9003056036550084984874) (lf 15906709733) (lf 15906709733)) (lf 954852741401444376)) (node (node (lf 10805829777) (lf 918833286473154612) (lf 10805829777) (lf 10805829777)) (node (lf 59928551661581) (lf 1062937482922655764) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449944145) (lf 1099008064067895404) (lf 7449944145) (lf 7449944145)) (lf 102263037648954)))) (node (node (node (node (lf 1204359) (lf 13087244384) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 954865382027067450) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306960629901) (lf 828743699055116308) (lf 130306960629901) (lf 130306960629901)) (lf 13724936101522781798452)) (node (node (lf 110511187435657) (lf 954842294161932304) (lf 110511187435657) (lf 110511187435657)) (node (lf 130853293572238) (lf 950367284521107492) (lf 130853293572238) (lf 130853293572238)) (node (lf 729171) (lf 1062947379332612146) (lf 729171) (lf 729171)) (lf 3440925)) (node (node (lf 44533509398537) (lf 900812289282998300) (lf 44533509398537) (lf 44533509398537)) (node (lf 101716973658265) (lf 8707628889501600137224) (lf 101716973658265) (lf 101716973658265)) (node (lf 6241820701) (lf 801731996492890150) (lf 6241820701) (lf 6241820701)) (lf 3506545)) (node (node (lf 88520954929289) (lf 900806795214782494) (lf 88520954929289) (lf 88520954929289)) (node (lf 125908377247941) (lf 828739301008605196) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266164902) (lf 127555966140464) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 10939760668))) (node (node (node (lf 4630683653) (lf 684626316653428752) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 112158642536524) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125297806) (lf 8781532965983954173972) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2007225)) (node (node (lf 11476885643) (lf 7526983234382605828120) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 1062965521945559082) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728663) (lf 1062963872007028816) (lf 1728663) (lf 1728663)) (lf 3391789)) (node (node (lf 3422724115) (lf 927843783054671900) (lf 3422724115) (lf 3422724115)) (node (lf 103916399583387) (lf 1044938476770623496) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585320401457315920) (lf 8781695105466144456742) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408255)) (node (node (lf 3959660571) (lf 7527082322370501181480) (lf 3959660571) (lf 3959660571)) (node (lf 40136939708425) (lf 882808890453426188) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 1099008059235991600) (lf 15906726091) (lf 15906726091)) (lf 89620801880094))) (node (node (node (lf 2617368583) (lf 711647912404434960) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160357) (lf 1004403881100640264) (lf 128105521160357) (lf 128105521160357)) (node (lf 6510223433) (lf 1044925284241702948) (lf 6510223433) (lf 6510223433)) (lf 1711436586065756268)) (node (node (lf 1171471) (lf 7379535382582227583000) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 127558315638888) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564368537) (lf 801730896981262372) (lf 14564368537) (lf 14564368537)) (lf 3457357)) (node (node (lf 83418980840614172431630340) (lf 113256140750876) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564735) (lf 738678309214519308) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 855787294702420010) (lf 1990819) (lf 1990819)) (lf 89619862355984)) (node (node (lf 10551960982613777399830) (lf 954855488435683368) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8560262138234951729288) (lf 103363622862862) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307833233612) (lf 8707908139066776682552) (lf 130307833233612) (lf 130307833233612)) (lf 900827140340645946))) (node (node (node (lf 79791760533807327459983364) (lf 837748703850086416) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288637453) (lf 122606956314666) (lf 3288637453) (lf 3288637453)) (node (lf 1990867) (lf 1062942981286101034) (lf 1990867) (lf 1990867)) (lf 3178761)) (node (node (lf 113810124972175) (lf 927825092565123096) (lf 113810124972175) (lf 113810124972175)) (node (lf 9002857884217955877012) (lf 828750301493657608) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810587) (lf 8707691955289546227748) (lf 1810587) (lf 1810587)) (lf 3408225)) (node (node (lf 2080579607) (lf 6862999530218191224862) (lf 2080579607) (lf 2080579607)) (node (lf 1515681) (lf 846766899294666764) (lf 1515681) (lf 1515681)) (node (lf 16443613413) (lf 936846584397054000) (lf 16443613413) (lf 16443613413)) (lf 89620399226904)) (node (node (lf 319523) (lf 954862083492184116) (lf 319523) (lf 319523)) (node (lf 100344827939109294114947084) (lf 738671705970737172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315726385) (lf 8707908152260916215888) (lf 7315726385) (lf 7315726385)) (lf 109964250021960)))) (node (node (node (node (lf 1597579) (lf 13087260796) (lf 1597579) (lf 1597579)) (node (lf 15503515783) (lf 102263037886522) (lf 15503515783) (lf 15503515783)) (node (lf 8707854109071898132620) (lf 1071938082557001748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443662517)) (node (node (lf 7379382255801213173892) (lf 79173293932560) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 401449) (lf 122606686961702) (lf 401449) (lf 401449)) (node (lf 680007) (lf 936849888300892216) (lf 680007) (lf 680007)) (lf 3359007)) (node (node (lf 88520417992845) (lf 92367298560028) (lf 88520417992845) (lf 88520417992845)) (node (lf 1515689) (lf 882780298319101960) (lf 1515689) (lf 1515689)) (node (lf 14832804045) (lf 936839987327270950) (lf 14832804045) (lf 14832804045)) (lf 3449251)) (node (node (lf 101715094446217) (lf 918821193724297246) (lf 101715094446217) (lf 101715094446217)) (node (lf 8412670170696942895236) (lf 1071933684510490636) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282128667113555558440) (lf 1044939574134423600) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 878294296917508126))) (node (node (node (lf 11074084997) (lf 900799095143366672) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 954876379156611150) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750412365) (lf 8781695095570539806740) (lf 53331750412365) (lf 53331750412365)) (lf 2056315)) (node (node (lf 1946263563) (lf 711652312464211992) (lf 1946263563) (lf 1946263563)) (node (lf 64325255864371) (lf 14966816816) (lf 64325255864371) (lf 64325255864371)) (node (lf 1630359) (lf 1099008062188847212) (lf 1630359) (lf 1630359)) (lf 3391803)) (node (node (lf 12013707411) (lf 102263037575196) (lf 12013707411) (lf 12013707411)) (node (lf 138001528610995) (lf 8560226073697495678984) (lf 138001528610995) (lf 138001528610995)) (node (lf 1892581) (lf 855777391849898026) (lf 1892581) (lf 1892581)) (lf 878285499884830736)) (node (node (lf 12550660251) (lf 7527109343968265453608) (lf 12550660251) (lf 12550660251)) (node (lf 57729796874249) (lf 1071960074803331084) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 1062952878098710578) (lf 16040943787) (lf 16040943787)) (lf 107212987940894))) (node (node (node (lf 13355786375) (lf 7527028265980833103888) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962468488) (lf 1004392886252634124) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912858317001) (lf 91270202916902) (lf 114912858317001) (lf 114912858317001)) (lf 14093884496544902529118)) (node (node (lf 43431850270727) (lf 837753100017549336) (lf 43431850270727) (lf 43431850270727)) (node (lf 103916265447573) (lf 1062963868517163088) (lf 103916265447573) (lf 103916265447573)) (node (lf 761931) (lf 936838887815643172) (lf 761931) (lf 761931)) (lf 3391829)) (node (node (lf 117110136283283) (lf 116556554731548) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523341855) (lf 801728703997820940) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 1062952877561839658) (lf 7315726437) (lf 7315726437)) (lf 79173293465616)) (node (node (lf 87421577519247) (lf 7600896326860307644468) (lf 87421577519247) (lf 87421577519247)) (node (lf 5302231115) (lf 8707800029585975410702) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 1062953978281427006) (lf 1957999) (lf 1957999)) (lf 954865386523361338))) (node (node (node (lf 79791760605869320014209028) (lf 900799096754339856) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1351139265060618252) (lf 14161510560) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 64327135043605) (lf 12617777200) (lf 64327135043605) (lf 64327135043605)) (lf 3293455)) (node (node (lf 10671480967) (lf 83571205996568) (lf 10671480967) (lf 10671480967)) (node (lf 7986421811) (lf 738665108900970504) (lf 7986421811) (lf 7986421811)) (node (lf 2056403) (lf 936852087592583204) (lf 2056403) (lf 2056403)) (lf 3514795)) (node (node (lf 10671562903) (lf 810734800788160542) (lf 10671562903) (lf 10671562903)) (node (lf 1614019) (lf 6272640659568023879692) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 1098976173398310960) (lf 16443547813) (lf 16443547813)) (lf 107212585287704)) (node (node (lf 1368227) (lf 98964503003188) (lf 1368227) (lf 1368227)) (node (lf 130305886871749) (lf 8707601874500905631764) (lf 130305886871749) (lf 130305886871749)) (lf 1657385143260282928) (lf 954875284275494988))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 113262784905294) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 918836585008037946) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724033677) (lf 6567806583544469602324) (lf 114912724033677) (lf 114912724033677)) (lf 16443662515)) (node (node (lf 110512261111943) (lf 918813497142902800) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819193999) (lf 950352990869733412) (lf 12819193999) (lf 12819193999)) (node (lf 134705007206549) (lf 129753110380592) (lf 134705007206549) (lf 134705007206549)) (lf 3277077)) (node (node (lf 9346855575561) (lf 837756396002066460) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639465) (lf 6567788562548890320904) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956932425629850) (lf 7674728330355460833316) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309929)) (node (node (lf 1253401) (lf 7600896314765679738910) (lf 1253401) (lf 1253401)) (node (lf 97926681079912863791333380) (lf 846770197829599244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 1044936275599491120) (lf 16040927463) (lf 16040927463)) (lf 109964249595932))) (node (node (node (lf 872488965) (lf 6862873421732043227152) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 109959619280968) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465414) (lf 9002812830075578630164) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1103514964915290292)) (node (node (lf 1006739467) (lf 954846689523630104) (lf 1006739467) (lf 1006739467)) (node (lf 92487031319405306755432466) (lf 950360687853895722) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777875) (lf 127555966599272) (lf 1777875) (lf 1777875)) (lf 3178789)) (node (node (lf 114909770817677) (lf 927840484519739420) (lf 114909770817677) (lf 114909770817677)) (node (lf 11585104751532957909018) (lf 7674647250169005228040) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778271) (lf 7231952430489609371686) (lf 778271) (lf 778271)) (lf 3416479)) (node (node (lf 7969822186296669536392) (lf 927828393113272350) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 98531217785703672605851654) (lf 8707664920497642422284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241449) (lf 1062963868517138480) (lf 15638241449) (lf 15638241449)) (lf 900827138461597726))) (node (node (node (lf 11074183301) (lf 79173293146128) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128457) (lf 116556689277012) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750412305) (lf 90170691289124) (lf 53331750412305) (lf 53331750412305)) (lf 8523833459)) (node (node (lf 112709673787531) (lf 6862999526919656341528) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864357) (lf 130856849883184) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973385289) (lf 765702099828031524) (lf 5973385289) (lf 5973385289)) (lf 3195205)) (node (node (lf 46731190509587) (lf 109959484866588) (lf 46731190509587) (lf 46731190509587)) (node (lf 7010609527555859234970) (lf 6272559594774731063308) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 846774597889441834) (lf 1925351) (lf 1925351)) (lf 837759150552727568)) (node (node (lf 10478164980977407000588) (lf 900812290893873192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128107132035269) (lf 8781587004781436207116) (lf 128107132035269) (lf 128107132035269)) (node (lf 893029) (lf 8781713126461723738162) (lf 893029) (lf 893029)) (lf 107214464090164))) (node (node (node (lf 1122313) (lf 7527082309176361648144) (lf 1122313) (lf 1122313)) (node (lf 1053944578863022218) (lf 950352989393338382) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912791199888) (lf 93469226172458) (lf 114912791199888) (lf 114912791199888)) (lf 3162371)) (node (node (lf 87420906365067) (lf 900803496679899160) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702859460773) (lf 8707493781512778776584) (lf 134702859460773) (lf 134702859460773)) (node (lf 614427) (lf 846774597486788644) (lf 614427) (lf 614427)) (lf 3490135)) (node (node (lf 810731505810817156) (lf 6862945487022662680606) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819341473) (lf 1044923083876270092) (lf 12819341473) (lf 12819341473)) (node (lf 7315693637) (lf 8560172049193664806954) (lf 7315693637) (lf 7315693637)) (lf 878304192119652376)) (node (node (lf 8191210140077751713934) (lf 900818889842688052) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1679437) (lf 801728704534691860) (lf 1679437) (lf 1679437)) (node (lf 7449976937) (lf 1071971073140834384) (lf 7449976937) (lf 7449976937)) (lf 107214866972730)))) (node (node (node (node (lf 1335429) (lf 116559172321364) (lf 1335429) (lf 1335429)) (node (lf 1026919682362613922) (lf 927843784262795322) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 130306960629957) (lf 8707628896098669903892) (lf 130306960629957) (lf 130306960629957)) (lf 2007157)) (node (node (lf 92919001325701) (lf 927820696397660176) (lf 92919001325701) (lf 92919001325701)) (node (lf 16040583335) (lf 1004403882979688484) (lf 16040583335) (lf 16040583335)) (node (lf 9003002018649834406036) (lf 103366039699506) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3424537)) (node (node (lf 26939175837705) (lf 86869874556956) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416622761) (lf 8560036922513145774088) (lf 12416622761) (lf 12416622761)) (node (lf 8389402717) (lf 765703199339659302) (lf 8389402717) (lf 8389402717)) (lf 3408241)) (node (node (lf 10330573028832560988168) (lf 837756400565698590) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 112713432342661) (lf 8707628891700623392780) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 104466221613104) (lf 16040911015) (lf 16040911015)) (lf 116561319460892))) (node (node (node (lf 1409392645) (lf 7822104113566684741648) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128487) (lf 954875279510765644) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405666967695) (lf 1062952876085444628) (lf 131405666967695) (lf 131405666967695)) (lf 2023655)) (node (node (lf 13624254603) (lf 6641539518842936737816) (lf 13624254603) (lf 13624254603)) (node (lf 1089973376486105250) (lf 950367284923760682) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1777815) (lf 936853186835775550) (lf 1777815) (lf 1777815)) (lf 3211559)) (node (node (lf 936836693155233932) (lf 98964502642716) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 105016045559979) (lf 8560117987306438590472) (lf 105016045559979) (lf 105016045559979)) (node (lf 12986944728738600517712) (lf 9002839861568947552294) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539325)) (node (node (lf 2080612379) (lf 86869740879902) (lf 2080612379) (lf 2080612379)) (node (lf 15503843527) (lf 8707691942095406694412) (lf 15503843527) (lf 15503843527)) (node (lf 7315742795) (lf 1071984262045827120) (lf 7315742795) (lf 7315742795)) (lf 89620801650718))) (node (node (node (lf 1006706695) (lf 7379409277394614468624) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402149) (lf 1004393985495842824) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510223437) (lf 855774099891798052) (lf 6510223437) (lf 6510223437)) (lf 16846250171)) (node (node (lf 112159850864778) (lf 810731502253277208) (lf 112159850864778) (lf 112159850864778)) (node (lf 101716973740181) (lf 1044957721445335096) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973286937) (lf 7010528450110397169700) (lf 5973286937) (lf 5973286937)) (lf 3162439)) (node (node (lf 29139004465157) (lf 112158508154908) (lf 29139004465157) (lf 29139004465157)) (node (lf 9224227823600260169882) (lf 846758103201513484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 8560118005998136262698) (lf 1925315) (lf 1925315)) (lf 954852740864573456)) (node (node (lf 1279072873654419468) (lf 918826691416653864) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8560262142083443769540) (lf 87970460073998) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501005) (lf 1098981675520393272) (lf 8389501005) (lf 8389501005)) (lf 107214464319540))) (node (node (node (lf 40134926016521) (lf 810727106220032016) (lf 40134926016521) (lf 40134926016521)) (node (lf 2885984269) (lf 122606553661476) (lf 2885984269) (lf 2885984269)) (node (lf 679955) (lf 882798996190953514) (lf 679955) (lf 679955)) (lf 3293443)) (node (node (lf 9731956871) (lf 918817895189413912) (lf 9731956871) (lf 9731956871)) (node (lf 9002857885867424759972) (lf 738678308946083848) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810643) (lf 7010591500505180471332) (lf 1810643) (lf 1810643)) (lf 3490139)) (node (node (lf 954862087049461892) (lf 756691605259616286) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685090977) (lf 738667307924226060) (lf 12685090977) (lf 12685090977)) (node (lf 16443580645) (lf 9003074050948594499626) (lf 16443580645) (lf 16443580645)) (lf 954870333587488792)) (node (node (lf 10805780625) (lf 918833288352202804) (lf 10805780625) (lf 10805780625)) (node (lf 100344827939109294114947140) (lf 1071944682177413140) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449944113) (lf 8707908142365311565886) (lf 7449944113) (lf 7449944113)) (lf 107214866989114)))) (node (node (node (node (lf 1335431) (lf 10939777120) (lf 1335431) (lf 1335431)) (node (lf 10847144904496058220550) (lf 954865383906115642) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854109071898132676) (lf 103364025516052) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13724904574675183108148)) (node (node (lf 110512261177481) (lf 954842294296150032) (lf 110512261177481) (lf 110512261177481)) (node (lf 130854635782286) (lf 1044957720103157796) (lf 130854635782286) (lf 130854635782286)) (node (lf 729159) (lf 1098976176351641650) (lf 729159) (lf 729159)) (lf 3473693)) (node (node (lf 10035389090457605750796) (lf 918826688060915740) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12416622761) (lf 801715503818473480) (lf 12416622761) (lf 12416622761)) (node (lf 8389369933) (lf 828753594659766310) (lf 8389369933) (lf 8389369933)) (lf 3277173)) (node (node (lf 88520954912905) (lf 900806795349000222) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111747289221) (lf 103363488645132) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 129754989428784) (lf 1908841) (lf 1908841)) (lf 13087244316))) (node (node (node (lf 4630814725) (lf 756683904920027152) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061861) (lf 112158642765900) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092566125265038) (lf 8707800032884510294036) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1908953)) (node (node (lf 13624500363) (lf 7822131139562495524888) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 1098994318964588586) (lf 1482805) (lf 1482805)) (node (lf 2023647) (lf 1062977066146562152) (lf 2023647) (lf 2023647)) (lf 3457325)) (node (node (lf 82814444134824463330082835) (lf 954865381221548060) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 138001394393259) (lf 1062952875280138248) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 801734195516145706) (lf 942183) (lf 942183)) (lf 3473791)) (node (node (lf 3959676955) (lf 810740298346299432) (lf 3959676955) (lf 3959676955)) (node (lf 57729796874309) (lf 936852085981970444) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 846777896961245234) (lf 15906726059) (lf 15906726059)) (lf 86869740642334))) (node (node (node (lf 9597689991) (lf 711647914283483152) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 950373879711924232) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750363153) (lf 1062939682751217700) (lf 53331750363153) (lf 53331750363153)) (lf 1711436586065756252)) (node (node (lf 17043571204107) (lf 7527109335172172431384) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702322573477) (lf 129756533588076) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777865) (lf 828752495148138532) (lf 1777865) (lf 1777865)) (lf 3490125)) (node (node (lf 83418980840616371454885892) (lf 113258019799068) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228341791) (lf 747685508469276684) (lf 4228341791) (lf 4228341791)) (node (lf 1597603) (lf 882808892466692138) (lf 1597603) (lf 1597603)) (lf 107212048400400)) (node (node (lf 10551960982613777399822) (lf 92367299018792) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8560262142083443769480) (lf 936826793187737614) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906717900) (lf 8781695115361749106744) (lf 15906717900) (lf 15906717900)) (lf 918836589504331834))) (node (node (node (lf 79791760605864921497911300) (lf 837748703984304144) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315267621) (lf 14966587440) (lf 7315267621) (lf 7315267621)) (node (lf 1728659) (lf 1098971778305130538) (lf 1728659) (lf 1728659)) (lf 3293449)) (node (node (lf 13892722831) (lf 927825094444171288) (lf 13892722831) (lf 13892722831)) (node (lf 9002857885867424645268) (lf 103364831543304) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056415) (lf 9002839860469435924516) (lf 2056415) (lf 2056415)) (lf 3440993)) (node (node (lf 204823) (lf 7379508364282998194206) (lf 204823) (lf 204823)) (node (lf 104466222612640) (lf 7010501415318493364236) (lf 104466222612640) (lf 104466222612640)) (node (lf 15906676933) (lf 1044932977064558640) (lf 15906676933) (lf 15906676933)) (lf 83571205759000)) (node (node (lf 352291) (lf 954862085371232308) (lf 352291) (lf 352291)) (node (lf 100344827939109294114897932) (lf 6567779561946705330196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315529777) (lf 8781695128555888640080) (lf 7315529777) (lf 7315529777)) (lf 109964250038344)))) (node (node (node (node (lf 1335443) (lf 684626310076760080) (lf 1335443) (lf 1335443)) (node (lf 1035920284480454790) (lf 102263038115898) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854107422429315212) (lf 1098959680723877908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443547861)) (node (node (lf 7379454313395251101828) (lf 711652306021744664) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 401425) (lf 1004403883113906214) (lf 401425) (lf 401425)) (node (lf 974919) (lf 1062950677867495480) (lf 974919) (lf 974919)) (lf 3408159)) (node (node (lf 88520417992841) (lf 92367432777756) (lf 88520417992841) (lf 88520417992841)) (node (lf 1515673) (lf 936823494652854280) (lf 1515673) (lf 1515673)) (node (lf 14832795852) (lf 1044926379994775590) (lf 14832795852) (lf 14832795852)) (lf 3187075)) (node (node (lf 119307280490633) (lf 918821193858514974) (lf 119307280490633) (lf 119307280490633)) (node (lf 8412670172895966150788) (lf 1098955282677366796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257865) (lf 1062953972912341040) (lf 15638257865) (lf 15638257865)) (lf 810737553727979550))) (node (node (node (lf 13221568645) (lf 927820693310242832) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 113258019946574) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436465229) (lf 8781713109969049321492) (lf 5436465229) (lf 5436465229)) (lf 8523849851)) (node (node (lf 1946296333) (lf 7379454317788934766616) (lf 1946296333) (lf 1946296333)) (node (lf 29140480991253) (lf 116011630624816) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023575) (lf 747687701318516772) (lf 2023575) (lf 2023575)) (lf 3506491)) (node (node (lf 12013756563) (lf 918844280247222300) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 8707800026287440527368) (lf 105015911211163) (lf 105015911211163)) (node (lf 1925349) (lf 882798990016774186) (lf 1925349) (lf 1925349)) (lf 107212047613968)) (node (node (lf 12550627475) (lf 837761896110571560) (lf 12550627475) (lf 12550627475)) (node (lf 99135164195684672269221896) (lf 1098981672567603212) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846250155) (lf 1098981675117740082) (lf 16846250155) (lf 16846250155)) (lf 927848736896958504))) (node (node (node (lf 11208351879) (lf 7822176171160722800656) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962452104) (lf 950352989259120652) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912858316945) (lf 801732003874881574) (lf 114912858316945) (lf 114912858316945)) (lf 14093884496544902398014)) (node (node (lf 43432789811215) (lf 837753101896597528) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702859493557) (lf 720652915320127496) (lf 134702859493557) (lf 134702859493557)) (node (lf 1007709) (lf 1044925280483147812) (lf 1007709) (lf 1007709)) (lf 3424597)) (node (node (lf 99516071190661) (lf 116556688949276) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564859) (lf 828750301762093068) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 1071960076816597034) (lf 7852597349) (lf 7852597349)) (lf 107212048416784)) (node (node (lf 8191075032088930599054) (lf 837768495059386420) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893214411) (lf 8781587005880947834894) (lf 13893214411) (lf 13893214411)) (node (lf 7449927759) (lf 1071961177536184382) (lf 7449927759) (lf 7449927759)) (lf 954870335869190202))) (node (node (node (lf 84122371432583) (lf 900799098633388048) (lf 84122371432583) (lf 84122371432583)) (node (lf 1351139265060569100) (lf 14966816928) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 102762089264516544363790356) (lf 104464342564912) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3490065)) (node (node (lf 13892706439) (lf 83571340214296) (lf 13892706439) (lf 13892706439)) (node (lf 4228325415) (lf 846766899026231304) (lf 4228325415) (lf 4228325415)) (node (lf 1728667) (lf 1044938478649671716) (lf 1728667) (lf 1728667)) (lf 3539297)) (node (node (lf 10268893319) (lf 810734802667208734) (lf 10268893319) (lf 10268893319)) (node (lf 1630403) (lf 8707610877302113878028) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 103366441500720) (lf 15369543845) (lf 15369543845)) (lf 107212987154460)) (node (node (lf 1400995) (lf 98964503232564) (lf 1400995) (lf 1400995)) (node (lf 112713566560397) (lf 9002749779680795328532) (lf 112713566560397) (lf 112713566560397)) (lf 1657385142991847472) (lf 112163273277516))))) (node (node (node (node (node (lf 1106053) (lf 113262784921678) (lf 1106053) (lf 1106053)) (node (lf 99517145063557) (lf 918836586887086138) (lf 99517145063557) (lf 99517145063557)) (node (lf 130306960662733) (lf 6789167512429386874900) (lf 130306960662733) (lf 130306960662733)) (lf 16577880243)) (node (node (lf 84122371432581) (lf 918813497277120528) (lf 84122371432581) (lf 84122371432581)) (node (lf 16040583339) (lf 1004396186398179364) (lf 16040583339) (lf 16040583339)) (node (lf 134704470204565) (lf 130852622024752) (lf 134704470204565) (lf 134704470204565)) (lf 3293461)) (node (node (lf 26939175854093) (lf 954849988058529820) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825639449) (lf 6789149491433807593480) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 8560172045895129923620) (lf 1810525) (lf 1810525)) (lf 3342697)) (node (node (lf 31337759285257) (lf 7822257243650597011486) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681115941660810297348) (lf 7010528436916257636364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 1062950674377408560) (lf 16577798375) (lf 16577798375)) (lf 112163272884252))) (node (node (node (lf 1409359877) (lf 7379382255796850196496) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 109959619510344) (lf 57727112241189) (lf 57727112241189)) (node (lf 100948774286038799349235726) (lf 846777894947979284) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2023543)) (node (node (lf 9597722763) (lf 83569326391320) (lf 9597722763) (lf 9597722763)) (node (lf 102816485367955) (lf 116011094589482) (lf 102816485367955) (lf 102816485367955)) (node (lf 1827033) (lf 129754989854828) (lf 1827033) (lf 1827033)) (lf 3309861)) (node (node (lf 114909770817673) (lf 954862082686615580) (lf 114909770817673) (lf 114909770817673)) (node (lf 11585104751532957843482) (lf 8707664918298619166728) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827023) (lf 7674674288259443916838) (lf 1827023) (lf 1827023)) (lf 3441021)) (node (node (lf 7969822190145161576584) (lf 954849988864278558) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 13893181639) (lf 9002812825677532119052) (lf 13893181639) (lf 13893181639)) (node (lf 128108474212521) (lf 1071971067906097200) (lf 128108474212521) (lf 128108474212521)) (lf 918841536971112478))) (node (node (node (lf 13221666949) (lf 6198817656675055681552) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 8456732768) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436465169) (lf 801730904363253796) (lf 5436465169) (lf 5436465169)) (lf 8523833451)) (node (node (lf 112709673787525) (lf 7379508360984463310872) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864341) (lf 134154579509296) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973385241) (lf 6567806592340562624548) (lf 5973385241) (lf 5973385241)) (lf 3260741)) (node (node (lf 29139004497941) (lf 109959619084316) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029098) (lf 666609713886167052) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 8707664936990316838954) (lf 1990887) (lf 1990887)) (lf 878304191582781456)) (node (node (lf 1279072873654468628) (lf 7600977385056530694184) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 114912455598217) (lf 8707908114877520871436) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389501005) (lf 9003074055346641010738) (lf 8389501005) (lf 8389501005)) (lf 98964368424995))) (node (node (node (lf 13745036271621) (lf 7822230214356251344912) (lf 13745036271621) (lf 13745036271621)) (node (lf 3288686629) (lf 950349691261059092) (lf 3288686629) (lf 3288686629)) (node (lf 114912791167120) (lf 801734202898137130) (lf 114912791167120) (lf 114912791167120)) (lf 3187075)) (node (node (lf 9731956875) (lf 900803496814116888) (lf 9731956875) (lf 9731956875)) (node (lf 134702859460757) (lf 6124985639985762959368) (lf 134702859460757) (lf 134702859460757)) (node (lf 1007643) (lf 8707664933691781955620) (lf 1007643) (lf 1007643)) (lf 3539287)) (node (node (lf 954846693886673028) (lf 7379454321087469649950) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564861) (lf 1062937482385784844) (lf 1564861) (lf 1564861)) (node (lf 7852564549) (lf 8707746001783609655338) (lf 7852564549) (lf 7852564549)) (lf 918841536568459288)) (node (node (lf 88521357598865) (lf 900818889976905780) (lf 88521357598865) (lf 88521357598865)) (node (lf 44535388921869) (lf 828750302298963988) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449976913) (lf 1062977068025610344) (lf 7449976913) (lf 7449976913)) (lf 102263037575203)))) (node (node (node (node (lf 1597573) (lf 116561319805012) (lf 1597573) (lf 1597573)) (node (lf 1026913085091496068) (lf 927843786141843514) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 121509793800333) (lf 9002776801278559600660) (lf 121509793800333) (lf 121509793800333)) (lf 68727329300565)) (node (node (lf 110512261111941) (lf 927820696531877904) (lf 110512261111941) (lf 110512261111941)) (node (lf 104465014505614) (lf 116011094540324) (lf 104465014505614) (lf 104465014505614)) (node (lf 9002984002601856041108) (lf 855781796473192498) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3375389)) (node (node (lf 44531361882121) (lf 810740295393411100) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622745) (lf 9002758780282980319240) (lf 12416622745) (lf 12416622745)) (node (lf 6510321693) (lf 846770199574429734) (lf 6510321693) (lf 6510321693)) (lf 3457393)) (node (node (lf 88520954929301) (lf 7822320294045380313118) (lf 88520954929301) (lf 88520954929301)) (node (lf 125908377215173) (lf 9002776796880513089548) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781927) (lf 107764756545584) (lf 16577781927) (lf 16577781927)) (lf 10939531292))) (node (node (node (lf 4630618117) (lf 684626314640162832) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174537) (lf 954875279644983372) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125297862) (lf 1098981673104474132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023657)) (node (node (lf 10403045515) (lf 6862900447727854010392) (lf 10403045515) (lf 10403045515)) (node (lf 1089970077883973778) (lf 950373881993625642) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728711) (lf 1062953976402378814) (lf 1728711) (lf 1728711)) (lf 3309863)) (node (node (lf 936836693155233928) (lf 900822184887795740) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 103916399648939) (lf 882808890184990728) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585320401457348696) (lf 1062952877293404198) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359103)) (node (node (lf 1946378259) (lf 86869875097630) (lf 1946378259) (lf 1946378259)) (node (lf 13893165191) (lf 9002839847275296391180) (lf 13893165191) (lf 13893165191)) (node (lf 16040960235) (lf 1099005860212703280) (lf 16040960235) (lf 16040960235)) (lf 107212987695134))) (node (node (node (lf 2617319431) (lf 7526983229984559317008) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402121) (lf 950352988990685192) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750395921) (lf 882795697656070180) (lf 53331750395921) (lf 53331750395921)) (lf 138004951548090)) (node (node (lf 112159649513604) (lf 810731504132325400) (lf 112159649513604) (lf 112159649513604)) (node (lf 103915996995749) (lf 116012436914256) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564368585) (lf 8707628904894762926116) (lf 14564368585) (lf 14564368585)) (lf 3424585)) (node (node (lf 46731190509573) (lf 112158642372636) (lf 46731190509573) (lf 46731190509573)) (node (lf 12685107381) (lf 8707529812508821061644) (lf 12685107381) (lf 12685107381)) (node (lf 1925283) (lf 8707691958588081111082) (lf 1925283) (lf 1925283)) (lf 954870333050617872)) (node (node (lf 1302559) (lf 927833888658145320) (lf 1302559) (lf 1302559)) (node (lf 7969930299079227113608) (lf 1062937482520002574) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130307833233612) (lf 8560226100085774745656) (lf 130307833233612) (lf 130307833233612)) (lf 98966986276916))) (node (node (node (lf 40134926082057) (lf 7822257235954015617040) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315218469) (lf 122606687879206) (lf 7315218469) (lf 7315218469)) (node (lf 1745107) (lf 936842191719497770) (lf 1745107) (lf 1745107)) (lf 3318163)) (node (node (lf 113809185431687) (lf 918817895323631640) (lf 113809185431687) (lf 113809185431687)) (node (lf 9002857885867424759956) (lf 765699906710355976) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 7674674287159932289060) (lf 1810635) (lf 1810635)) (lf 3318163)) (node (node (lf 954862087250813060) (lf 756691607138664478) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1548473) (lf 6567779557548658819084) (lf 1548473) (lf 1548473)) (node (lf 15638241477) (lf 828760191729549360) (lf 15638241477) (lf 15638241477)) (lf 107212585041944)) (node (node (lf 88521290481808) (lf 918833288486420532) (lf 88521290481808) (lf 88521290481808)) (node (lf 100344237589254090412032012) (lf 1098966279941685268) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449747505) (lf 8781695118660283990078) (lf 7449747505) (lf 7449747505)) (lf 927851487487967304)))) (node (node (node (node (lf 1597575) (lf 13087260768) (lf 1597575) (lf 1597575)) (node (lf 11342766215) (lf 954865384040333370) (lf 11342766215) (lf 11342766215)) (node (lf 8117504253868195217548) (lf 1044916484390125588) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 112434676543674628493180980)) (node (node (lf 110512261243017) (lf 79173159485456) (lf 110512261243017) (lf 110512261243017)) (node (lf 130854635749518) (lf 1098994318561935396) (lf 130854635749518) (lf 130854635749518)) (node (lf 974937) (lf 103366442352696) (lf 974937) (lf 974937)) (lf 3490077)) (node (node (lf 10035389090457605734408) (lf 954855485616750620) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12416622745) (lf 828737101985349640) (lf 12416622745) (lf 12416622745)) (node (lf 6241755165) (lf 103365233475622) (lf 6241755165) (lf 6241755165)) (lf 3309941)) (node (node (lf 101715631349909) (lf 7822338308443889827870) (lf 101715631349909) (lf 101715631349909)) (node (lf 7822338331541218279556) (lf 882782497342357516) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274569) (lf 130854501072944) (lf 7047274569) (lf 7047274569)) (lf 10939777052))) (node (node (node (lf 9463472261) (lf 810727101253779472) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 954876377143345230) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092016033906830) (lf 8781587009179482718228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1908921)) (node (node (lf 7453250302387237781643) (lf 711652310450946072) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 122607894986800) (lf 31339638579237) (lf 31339638579237)) (node (lf 1826967) (lf 1071984265401319528) (lf 1826967) (lf 1826967)) (lf 3162419)) (node (node (lf 10134659219) (lf 102261024309276) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276715) (lf 7674701293364533772296) (lf 105015911276715) (lf 105015911276715)) (node (lf 942115) (lf 828755793683021866) (lf 942115) (lf 942115)) (lf 3506559)) (node (node (lf 10671579283) (lf 810740300225347624) (lf 10671579283) (lf 10671579283)) (node (lf 44535120437257) (lf 1044938477039058956) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846282987) (lf 8707691962986127622194) (lf 16846282987) (lf 16846282987)) (lf 107212987924510))) (node (node (node (lf 10134560903) (lf 711647914417700880) (lf 10134560903) (lf 10134560903)) (node (lf 828755251310133384) (lf 1004417075240370184) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436416017) (lf 1098968479770247204) (lf 5436416017) (lf 5436416017)) (lf 1711436586065690716)) (node (node (lf 43431850270731) (lf 7600896311467144855576) (lf 43431850270731) (lf 43431850270731)) (node (lf 134702322573461) (lf 129757338894444) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564270233) (lf 103365099257892) (lf 14564270233) (lf 14564270233)) (lf 3359055)) (node (node (lf 99516071190675) (lf 113258154016796) (lf 99516071190675) (lf 99516071190675)) (node (lf 8523341883) (lf 765699906978791436) (lf 8523341883) (lf 8523341883)) (node (lf 8929278100447367282850) (lf 936852087995236394) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 79173293203472)) (node (node (lf 10551960982613777367054) (lf 92367433236520) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8560262142083443753096) (lf 1062927584633159694) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 130307833233612) (lf 8781713129760258621496) (lf 130307833233612) (lf 130307833233612)) (lf 918841538850160698))) (node (node (node (lf 79791760605869319544422404) (lf 7527172381168909221904) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7315267597) (lf 122607493185586) (lf 7315267597) (lf 7315267597)) (node (lf 1744981) (lf 97867272699952) (lf 1744981) (lf 1744981)) (lf 3326217)) (node (node (lf 10671480971) (lf 954846692208443416) (lf 10671480971) (lf 10671480971)) (node (lf 4228325427) (lf 936836692550746120) (lf 4228325427) (lf 4228325427)) (node (lf 1826971) (lf 855787294299766820) (lf 1826971) (lf 1826971)) (lf 3473761)) (node (node (lf 253975) (lf 7527082316872943042590) (lf 253975) (lf 253975)) (node (lf 565315) (lf 8707601870102859120652) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 1062947375842476080) (lf 15906676901) (lf 15906676901)) (lf 107212585271320)) (node (node (lf 417827) (lf 954862085505450036) (lf 417827) (lf 417827)) (node (lf 130306155323595) (lf 6789140490831622602772) (lf 130306155323595) (lf 130306155323595)) (node (lf 7047094321) (lf 8781713142954398154832) (lf 7047094321) (lf 7047094321)) (lf 927853686511222860)))) (node (node (node (node (lf 1597587) (lf 5829855753602429288464) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 918844281589432392) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898083468) (lf 6789203541226405904404) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443547829)) (node (node (lf 7379454317793297612932) (lf 756688302966538264) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288670225) (lf 116009885630506) (lf 3288670225) (lf 3288670225)) (node (lf 581655) (lf 1098979474886524984) (lf 581655) (lf 581655)) (lf 3473695)) (node (node (lf 114909770817679) (lf 837768490630152220) (lf 114909770817679) (lf 114909770817679)) (node (lf 12416524441) (lf 1044909887320358920) (lf 12416524441) (lf 12416524441)) (node (lf 794719) (lf 1062940778772693030) (lf 794719) (lf 794719)) (lf 3219847)) (node (node (lf 6789122479188201341064) (lf 7822347315643144585246) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1630279) (lf 6789203536828359393292) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 1071961172301299760) (lf 15638257833) (lf 15638257833)) (lf 878300893987373086))) (node (node (node (lf 10000375941) (lf 954842291477118992) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 113258154393678) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750412361) (lf 9003074038853966594068) (lf 53331750412361) (lf 53331750412361)) (lf 8389615731)) (node (node (lf 42333143965709) (lf 7822176175558769311768) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412517) (lf 122608700391472) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002143725928598) (lf 6789149506826970382372) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 927851479636181020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001528610987) (lf 8781587002582412951560) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990885) (lf 1062942977795948586) (lf 1990885) (lf 1990885)) (lf 878288798419763216)) (node (node (lf 12550627467) (lf 837761897989619752) (lf 12550627467) (lf 12550627467)) (node (lf 99135754527527676485877768) (lf 7674701295563557027852) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15772246187) (lf 8707746006181656166450) (lf 15772246187) (lf 15772246187)) (lf 107213659029544))) (node (node (node (lf 11208417415) (lf 756683908678221840) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 1004396184787566604) (lf 1400875) (lf 1400875)) (node (lf 114912858284177) (lf 828753601639153702) (lf 114912858284177) (lf 114912858284177)) (lf 14093884496544365527102)) (node (node (lf 43432789794823) (lf 837753102030815256) (lf 43432789794823) (lf 43432789794823)) (node (lf 101716973625493) (lf 6272523563778688778248) (lf 101716973625493) (lf 101716973625493)) (node (lf 761883) (lf 1062939679261065252) (lf 761883) (lf 761883)) (lf 3490133)) (node (node (lf 117108257235077) (lf 8322285596) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819325087) (lf 103364831576076) (lf 12819325087) (lf 12819325087)) (node (lf 7047258181) (lf 1098981674580869162) (lf 7047258181) (lf 7047258181)) (lf 107212584484888)) (node (node (lf 8191210140627843104918) (lf 837768495193604148) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15772262603) (lf 738678309751390228) (lf 15772262603) (lf 15772262603)) (node (lf 8523735119) (lf 1044942878306795588) (lf 8523735119) (lf 8523735119)) (lf 102265520914490))) (node (node (node (lf 92918464454791) (lf 7600977371862391160848) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819194023) (lf 127558315409512) (lf 12819194023) (lf 12819194023)) (node (lf 102762974726248130400632852) (lf 107762877497392) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3522833)) (node (node (lf 13892837519) (lf 83571340443672) (lf 13892837519) (lf 13892837519)) (node (lf 7986470969) (lf 7674584199774221926408) (lf 7986470969) (lf 7986470969)) (node (lf 2056395) (lf 1062952877159186468) (lf 2056395) (lf 2056395)) (lf 3162467)) (node (node (lf 10671546515) (lf 810734802801426462) (lf 10671546515) (lf 10671546515)) (node (lf 1663171) (lf 765688905688498188) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 855785088431358000) (lf 7047274535) (lf 7047274535)) (lf 98966985670684)) (node (node (lf 1466531) (lf 900822188377571386) (lf 1466531) (lf 1466531)) (node (lf 130305886871693) (lf 747678905225494548) (lf 130305886871693) (lf 130305886871693)) (lf 1657384043480219696) (lf 112163273293900))))) (node (node (node (node (node (lf 1138821) (lf 116561319559252) (lf 1138821) (lf 1138821)) (node (lf 125906229469349) (lf 918836587021303866) (lf 125906229469349) (lf 125906229469349)) (node (lf 121510062301325) (lf 846770198366470164) (lf 121510062301325) (lf 121510062301325)) (lf 16846315699)) (node (node (lf 92918464454789) (lf 7822347307946563190800) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040419471) (lf 122606552743972) (lf 16040419471) (lf 16040419471)) (node (lf 9003002018649834406084) (lf 134151156957232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326229)) (node (node (lf 26939175854089) (lf 86867861291036) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825541145) (lf 7231871349203642138632) (lf 3825541145) (lf 3825541145)) (node (lf 6510321749) (lf 8707800041680603316260) (lf 6510321749) (lf 6510321749)) (lf 3285391)) (node (node (lf 10330573011789929414664) (lf 837756398552432670) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681115943859833552900) (lf 7231889365801174908940) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 1071957873766367280) (lf 15638257863) (lf 15638257863)) (lf 113262784528412))) (node (node (node (lf 2483101701) (lf 7526956208386795044880) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061863) (lf 927853679867445324) (lf 31339370061863) (lf 31339370061863)) (node (lf 100949364644900102929465358) (lf 8707691946493453205524) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1040503)) (node (node (lf 10403029131) (lf 83571205439512) (lf 10403029131) (lf 10403029131)) (node (lf 133603213615283) (lf 122608164356138) (lf 133603213615283) (lf 133603213615283)) (node (lf 1777863) (lf 130854501482606) (lf 1777863) (lf 1777863)) (lf 3326245)) (node (node (lf 720655664502898824) (lf 98962489376796) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11585104749883086422042) (lf 846777894142672904) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1826975) (lf 8560118003799113007142) (lf 1826975) (lf 1826975)) (lf 3473789)) (node (node (lf 7969822190145161560200) (lf 954849990743326750) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 15503794375) (lf 846777894411108364) (lf 15503794375) (lf 15503794375)) (node (lf 15638012073) (lf 1098992666072973360) (lf 15638012073) (lf 15638012073)) (lf 927848736225869854))) (node (node (node (lf 13221798021) (lf 6641539514444890226704) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335525) (lf 122606285029384) (lf 101716168335525) (lf 101716168335525)) (node (lf 53331750395977) (lf 828752502127525924) (lf 53331750395977) (lf 53331750395977)) (lf 8523833403)) (node (node (lf 79174300680324) (lf 7527082313574408159256) (lf 79174300680324) (lf 79174300680324)) (node (lf 64324987297813) (lf 1062972119552196658) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288969) (lf 6789167521225479897124) (lf 6510288969) (lf 6510288969)) (lf 3293509)) (node (node (lf 46731190542357) (lf 954875276826345500) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029082) (lf 6567707499954620760076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 9002812842170206535722) (lf 1892547) (lf 1892547)) (lf 918841536031588368)) (node (node (lf 1279072873654468620) (lf 918826689403387944) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 128107668906181) (lf 9003074034455920082956) (lf 128107668906181) (lf 128107668906181)) (node (lf 1024109) (lf 1044938479991849016) (lf 1024109) (lf 1024109)) (lf 98966986260532))) (node (node (node (lf 22541666230281) (lf 810727104206766096) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288686605) (lf 950352989795991572) (lf 3288686605) (lf 3288686605)) (node (lf 114912656949392) (lf 828755800662409258) (lf 114912656949392) (lf 114912656949392)) (lf 3195139)) (node (node (lf 113809185431691) (lf 7822338305145354944536) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702322458773) (lf 666607514862911496) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 9002812838871671652388) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3359067)) (node (node (lf 954862087250813074) (lf 7527028273677414498334) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564857) (lf 1098966279404814348) (lf 1564857) (lf 1564857)) (node (lf 6778560549) (lf 8707908131370195288106) (lf 6778560549) (lf 6778560549)) (lf 927848735823216664)) (node (node (lf 10805829785) (lf 7822338320538517733428) (lf 10805829785) (lf 10805829785)) (node (lf 59928820162629) (lf 103364831641620) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976881) (lf 1071986466303623276) (lf 7449976881) (lf 7449976881)) (lf 102265521160250)))) (node (node (node (node (lf 1138823) (lf 10939760736) (lf 1138823) (lf 1138823)) (node (lf 8412526037914533249156) (lf 927843786276061242) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130305886822541) (lf 801722100888240148) (lf 130305886822541) (lf 130305886822541)) (lf 68727329169461)) (node (node (lf 92919001391241) (lf 954842292282884112) (lf 92919001391241) (lf 92919001391241)) (node (lf 130854635782310) (lf 122608164306980) (lf 130854635782310) (lf 130854635782310)) (node (lf 9003002017000365523092) (lf 936846589766008882) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3391773)) (node (node (lf 44533509398541) (lf 837761893560287260) (lf 44533509398541) (lf 44533509398541)) (node (lf 1515701) (lf 7674611221371986198536) (lf 1515701) (lf 1515701)) (node (lf 8389369941) (lf 8707628905994274553894) (lf 8389369941) (lf 8389369941)) (lf 3482023)) (node (node (lf 84122774184073) (lf 900806793335734302) (lf 84122774184073) (lf 84122774184073)) (node (lf 117111478853765) (lf 801717702841729036) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 114361826410544) (lf 15503777959) (lf 15503777959)) (lf 13087014940))) (node (node (node (lf 2483200005) (lf 684626316519211024) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999399) (lf 112158508318796) (lf 57728185999399) (lf 57728185999399)) (node (lf 8191291231262545068174) (lf 8707718968091217477652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2007273)) (node (node (lf 11476787339) (lf 7379409281792660979736) (lf 11476787339) (lf 11476787339)) (node (lf 8929061900174174208146) (lf 1044951123436044330) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2023635) (lf 1062957274937262148) (lf 2023635) (lf 2023635)) (lf 3326247)) (node (node (lf 936836693155217544) (lf 918836583665713180) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 103916399648923) (lf 936852085713534984) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585320401457348688) (lf 8707908129171172032550) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3383707)) (node (node (lf 1946378251) (lf 86869875327006) (lf 1946378251) (lf 1946378251)) (node (lf 1646665) (lf 855787292689154060) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 1071986461069115440) (lf 16846266603) (lf 16846266603)) (lf 86869740380190))) (node (node (node (lf 4764803079) (lf 7822131135164449013776) (lf 4764803079) (lf 4764803079)) (node (lf 101716168319113) (lf 122604673695752) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436448785) (lf 936838893184614436) (lf 5436448785) (lf 5436448785)) (lf 14020088513050675347548)) (node (node (lf 112159850864772) (lf 810731504266543128) (lf 112159850864772) (lf 112159850864772)) (node (lf 134702859460787) (lf 122609506680912) (lf 134702859460787) (lf 134702859460787)) (node (lf 1777877) (lf 9002776810074652622884) (lf 1777877) (lf 1777877)) (lf 3391821)) (node (node (lf 46732801187861) (lf 954876376337989660) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685099188) (lf 9002677717688710758412) (lf 12685099188) (lf 12685099188)) (node (lf 1990851) (lf 9002839863767970807850) (lf 1990851) (lf 1990851)) (lf 107212048171024)) (node (node (lf 10551960965571011592206) (lf 954855488301465640) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8560226109437932765320) (lf 846766899428884494) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906717924) (lf 8707800052675719594040) (lf 15906717924) (lf 15906717924)) (lf 107214464335924))) (node (node (node (lf 79790579942186610048679940) (lf 837748701971038224) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315218445) (lf 116009886548010) (lf 7315218445) (lf 7315218445)) (node (lf 1728707) (lf 1044928582776586282) (lf 1728707) (lf 1728707)) (lf 3350935)) (node (node (lf 10671497359) (lf 7822347312344609701912) (lf 10671497359) (lf 10671497359)) (node (lf 9002839869819446395028) (lf 87970057420808) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056413) (lf 8560118002699601379364) (lf 2056413) (lf 2056413)) (lf 3375457)) (node (node (lf 1237015) (lf 756691607272882206) (lf 1237015) (lf 1237015)) (node (lf 1548449) (lf 6789140486433576091660) (lf 1548449) (lf 1548449)) (node (lf 15638241445) (lf 103366038798384) (lf 15638241445) (lf 15638241445)) (lf 83571205496856)) (node (node (lf 303139) (lf 927840485727911988) (lf 303139) (lf 303139)) (node (lf 100344827885064449117683724) (lf 6272631656766815633428) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315726417) (lf 8781713133058793504830) (lf 7315726417) (lf 7315726417)) (lf 954873085252239432)))) (node (node (node (node (lf 1204363) (lf 10939777148) (lf 1204363) (lf 1204363)) (node (lf 15503532199) (lf 102262903668794) (lf 15503532199) (lf 15503532199)) (node (lf 8707800064226900869260) (lf 1062930883168043028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13724936101521842143284)) (node (node (lf 6198790635083801870468) (lf 79173293703184) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288670225) (lf 950352991003951142) (lf 3288670225) (lf 3288670225)) (node (lf 729111) (lf 855785095008075832) (lf 729111) (lf 729111)) (lf 3522845)) (node (node (lf 79724190736521) (lf 92365419511836) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416524441) (lf 103363220209672) (lf 12416524441) (lf 12416524441)) (node (lf 8389369885) (lf 882796790993518630) (lf 8389369885) (lf 8389369885)) (lf 3342709)) (node (node (lf 119307817394325) (lf 918821191845249054) (lf 119307817394325) (lf 119307817394325)) (node (lf 8412634141899923931268) (lf 1062926485121531916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047028777) (lf 134153036005424) (lf 7047028777) (lf 7047028777)) (lf 13087260700))) (node (node (node (lf 10000343173) (lf 837748699420655632) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128485) (lf 954876379022393422) (lf 57727649128485) (lf 57727649128485)) (node (lf 1712209) (lf 8707908119275567382548) (lf 1712209) (lf 1712209)) (lf 1108019664322756792)) (node (node (lf 1155085) (lf 711652312329994264) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 14161510448) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023623) (lf 1071986464424575084) (lf 2023623) (lf 2023623)) (lf 3359035)) (node (node (lf 10403094675) (lf 102262903357468) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276699) (lf 7674728314962298044424) (lf 105015911276699) (lf 105015911276699)) (node (lf 106994141370981130044981282) (lf 103365501911082) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539327)) (node (node (lf 10671579275) (lf 810740300359565352) (lf 10671579275) (lf 10671579275)) (node (lf 57729259970569) (lf 1062952875548573708) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 9002839868166017318962) (lf 16040943819) (lf 16040943819)) (lf 89620801896478))) (node (node (node (lf 11208302727) (lf 6862945479326081286160) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468516) (lf 1004384090159480844) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6510223377) (lf 765703206855852070) (lf 6510223377) (lf 6510223377)) (lf 1711436585663037532)) (node (node (lf 17043571204103) (lf 7822257240352062128152) (lf 17043571204103) (lf 17043571204103)) (node (lf 103916265447589) (lf 130856850522222) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777817) (lf 855774093315014692) (lf 1777817) (lf 1777817)) (lf 3457359)) (node (node (lf 117108257235091) (lf 116554675683356) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823216705567) (lf 87970325856268) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 1044938479052324906) (lf 1876069) (lf 1876069)) (lf 89619862372368)) (node (node (lf 88521357615247) (lf 92367433465896) (lf 88521357615247) (lf 88521357615247)) (node (lf 1663051) (lf 1062952875682791438) (lf 1663051) (lf 1663051)) (node (lf 15906668748) (lf 9003074058645175894072) (lf 15906668748) (lf 15906668748)) (lf 927848738104918074))) (node (node (node (lf 79791760605869320014209030) (lf 7822320286348798918672) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7315169293) (lf 122607895838776) (lf 7315169293) (lf 7315169293)) (node (lf 64327672045637) (lf 101165807632432) (lf 64327672045637) (lf 64327672045637)) (lf 3211535)) (node (node (lf 13892706443) (lf 954846692342661144) (lf 13892706443) (lf 13892706443)) (node (lf 3825623079) (lf 1062937482117349384) (lf 3825623079) (lf 3825623079)) (node (lf 1728715) (lf 882808892064038948) (lf 1728715) (lf 1728715)) (lf 3490145)) (node (node (lf 10268893331) (lf 7600869293167915466782) (lf 10268893331) (lf 10268893331)) (node (lf 581699) (lf 9002749775282748817420) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1071954575231434800) (lf 16443547845) (lf 16443547845)) (lf 89620399243288)) (node (node (lf 1351843) (lf 98964368785460) (lf 1351843) (lf 1351843)) (node (lf 114912724082829) (lf 846766899831537684) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657385143260479568) (lf 8781713156148537688168) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 954875282128011340)))) (node (node (node (node (lf 7158066364012550996100) (lf 6198790635077291409424) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 954873080487510088) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 846774596413046804) (lf 1695823) (lf 1695823)) (lf 16443416757)) (node (node (lf 7379454317793767399558) (lf 810731499300290584) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1466419) (lf 122606955397162) (lf 1466419) (lf 1466419)) (node (lf 974871) (lf 107764757299268) (lf 974871) (lf 974871)) (lf 3490079)) (node (node (lf 88520417976457) (lf 900818886352863260) (lf 88520417976457) (lf 88520417976457)) (node (lf 1531963) (lf 1062924286098276360) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 1098969576328527910) (lf 778319) (lf 778319)) (lf 3375485)) (node (node (lf 7969714099905612644488) (lf 927828391100006430) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 5302198343) (lf 846774595876175884) (lf 5302198343) (lf 5302198343)) (node (lf 128108608430249) (lf 1062957271447273520) (lf 128108608430249) (lf 128108608430249)) (lf 837759151492251678))) (node (node (node (lf 11074117765) (lf 79171279880208) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061833) (lf 116556554829908) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436465225) (lf 747687708834709540) (lf 5436465225) (lf 5436465225)) (lf 8389615723)) (node (node (lf 5167521805) (lf 756688308603781144) (lf 5167521805) (lf 5167521805)) (node (lf 64324987412501) (lf 122609505796144) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 7674593222366639472676) (lf 1777753) (lf 1777753)) (lf 3547567)) (node (node (lf 1220629) (lf 954873077803057180) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 9002947931467330224136) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 1098971775351783466) (lf 1876163) (lf 1876163)) (lf 810737552788455440)) (node (node (lf 837756402512576650) (lf 837761898123837480) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 99135754527527676485861384) (lf 8707718963693170966540) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941613) (lf 8707908135768241799218) (lf 1941613) (lf 1941613)) (lf 927848737702264884))) (node (node (node (lf 13356032135) (lf 756683910557270032) (lf 13356032135) (lf 13356032135)) (node (lf 12550758539) (lf 116011094343692) (lf 12550758539) (lf 12550758539)) (node (lf 114912724066449) (lf 103365234393126) (lf 114912724066449) (lf 114912724066449)) (lf 14093884494345342271550)) (node (node (lf 9961593089371192508422) (lf 7822320290746845429784) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702591025317) (lf 846753704886501384) (lf 134702591025317) (lf 134702591025317)) (node (lf 680011) (lf 1098968476816900132) (lf 680011) (lf 680011)) (lf 3539285)) (node (node (lf 117110136316053) (lf 8456503324) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564831) (lf 855771899526365196) (lf 1564831) (lf 1564831)) (node (lf 7047258149) (lf 8707718980185845383210) (lf 7047258149) (lf 7047258149)) (lf 878288798956634136)) (node (node (lf 8191210140627843104910) (lf 7527172400960118521908) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13758980235) (lf 765699907515662356) (lf 13758980235) (lf 13758980235)) (node (lf 16040911055) (lf 1062957276816310340) (lf 16040911055) (lf 16040911055)) (lf 107214866743354))) (node (node (node (lf 92919001325703) (lf 7822338300747308433424) (lf 92919001325703) (lf 92919001325703)) (node (lf 11476983951) (lf 129757338665068) (lf 11476983951) (lf 11476983951)) (node (lf 102762974726246480931749908) (lf 114359947362352) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3391763)) (node (node (lf 7600770206283894702214) (lf 756691601501437980) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228276263) (lf 8707601867903835865096) (lf 4228276263) (lf 4228276263)) (node (lf 1663131) (lf 1098981674178215972) (lf 1663131) (lf 1663131)) (lf 3309923)) (node (node (lf 10671546503) (lf 7379535385880762466334) (lf 10671546503) (lf 10671546503)) (node (lf 1613893) (lf 6567806579146423091212) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 882806686598234160) (lf 7449927751) (lf 7449927751)) (lf 102265520603164)) (node (node (lf 1351717) (lf 900822188511789114) (lf 1351717) (lf 1351717)) (node (lf 121510062301381) (lf 6789149498030877360148) (lf 121510062301381) (lf 121510062301381)) (lf 7852679219) (lf 954876383787122766))))))
set_option maxRecDepth 524288 in
private def p23590 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189c1ac865a9cbf13242964e5d83661904291817505420d4c19186b90e461a6c0e847218e461c8272dc7250db611f2728c6f11c09387e36e86f90e52194a70dcafd1c092c3e26b831b161d1b6e38c86da967f11a4260847d1c3e381259dc721165f1c8c3984b1b83a2127c32d469188fa1b6c38c869103892c3e0f3817903412c26329852d15fb386c390469f8df21a7a574ce1d03892b86391868e94ab18ec3294a53838a1ad634c86a38e5e1a322c7c1b703b9163628c838909110bfe2c7858d0979017e0fc858f00bd0a8e3428b2300562bf40f78a5314aa2c6c17f826504e609c45878b3b15c22cbc0fd85b31cae02a41a283331c663964574802f057604c45848e5b04061a8c38d86b5054617fc7288b3e9cb729545298b1b00562bf41398b3b04ca2c3c59781fb0b660d141388ae11cae0ccc71985570ba9396601e80cc9ca702a40634b3d89720f3217fcb1b05fe2b84015827115f92cd62b485d085ff394c59a868516460c8458782ff050207ec18f8b3c85ff394c59a868505fe2c8a72ac1fb1ca92c260158afd163608cc11b8b089ca739647298b0e9cb300ac57e81fb163609c41398ae1165e2cec1958e568d0b1a1458d4b3d967a395e2d98e558152098a729cb1b0056099457e4e518ae21752067c0b10a05032e0658007019d39260fe813905aa38da722c4d30b4e18da1fdc5031bfa0fec06646c78dda1b1a720c0cd1c670ff420885029bf300f40b14b398752007a59bc37508f20e12342c685165d2ca60fe8df88d0b07f40158afd04e209941398ae1161e2cec054868496132ca431a8b388e2f133425e405f80be086a337c66f0e2d2bd62d685ce8d0306f40dd801e8ccf0d6c1a146638cc6000a2ebc1bb068d069e333800282a715d42e7402b9ca22c6c0fb802b0a7615d459d827504d22b845878b2f0152098c719832b16462cd40a98b29048e0bfa0a9cb1b005615d459d8269161e14ec0fb827515c202a41318e33034e2c8a015cb2f163607dc0fa8ae902a60084015803104222b8459b85d7167609a43408b0e8baf103c2eb4681859a2c8c16b8b29034f0bd417b8b3504fa2c220a9c1f515d22c6c0fb8153167609d41348ae1161e00fc0548211019a0b3459182e3167e02a40fb8a5314aa1a0423c81a68d030f8c59d8561015239040fb8a5314aa391c33281a7966e10341fd81a70b722cf20a9c1f515d239040fb815315c200fc10882e3059a2cfc59186810bae0f8c2078b370aca391c332468188ea11e459b839b86f2103c1cd466586ea159423c838682a707d45748b1b03ee099c58785b302a62cfc17182111c9239141318b230656199459a42ff85fe2c22332caf506d60bd459441f583ee010c170821082a72c6c1338b0f03ee16cc0a98211059a0b5c5918b2903ea2bd21b1c40b07f2140a0fac36305ea2cd20a9cb1b04ce2c3c72081f7000e011c7228263166e2c8c18f83750aca11e40fa85ff02620a8c35a86650d021b040a980c1070d39467208b1b03ee38d459b83751ca608341058021007e010c5708ae904ce09d45878b3b165e39142d982e316462cfc2ea856508f23942729ce35166e0dd47208b1b0aae15d42bc8b3b167e09d41348ae1161e2cbc01f8e4301520b841668ae91646033423c80311ca30f8c7238386883b107438a4e4f86f20e6a726c5830b51392e36287138e0e1c4a723c5ff0cd31b1433487130c25390e0fb803f041138c60fb8e309c5f07dc71746a98e361aa2720c2b3163607dc720820b041215d401f8b3b04ea2b82720ce43164639047238b289c830acc58d81f71c9639045874e4b848e2c247218b23056607dc7248e4d042214ec1318e4b165d39361598e49048e2c247218b23163607dc01f8ae104ea2cec59785b304c6392e19582ff1669392658d81f7000e02a41088ae10aea09d459d4e47856607dc15b82b915d22cfc0218579042138ce1348e33161d16c62d785b10a05390e7218b0f056607dc723853b0a7a2cbc19682af002e098a723c2b303ee084400380091c660abc2a482629c8b00fc5708007163607dc13a8b2f16761a1619686849c870acc58d81f71c83099c1348ae1167600fc2ba82109c7f18bc12c4e3d83ee180c2bc821100120ab271dc379008e15ec1cb4e3986f2011c2bd83988d0b16cc131466d899e123220ec66d0d09105e20e84ed082d38de30182ae9c6b07dc023857b041902ce2de80b304c538ce1968b2e9c6315e430182af00120842717c2a90556002429e82108ba7174c29d85d683e707cc02882129c5b1cbc34c4e2b809a15f410943c78a4a38521e0c3c7078212f2714ce290bea17cc6e84e299b0617bc6c24e278b6a1782712c64b0c9215522dbce0d03c60f560db801e879f0f5425383ce8b6b16dc2da85029c4713540d14e2189aa069270fc6f10db31c8c36c4e1d8d1e386e39186f09c330f8421a4e178a4a0e941ed8459085d38561d2843296032c0458a822f1639384e32d8e118d3e1be439a4e0f83620c8a0d3c34504c60ccc281419d834e12ac0ce4345866202c41314343868a14041a14e0d82fa06d40f14e0b83720772704c4b7095202541e84e0786ea114422583829c0b147426085070a59380e0ba81d087db142422683ec967b2cf459d85e71635380628e8457099214c26ffc4c90a5137f605380ab0a0537ee2a6853b008608426fcc1390559) (q (ReplayFast.packedGroup 6 0x2a40664f0f8b72098a750cea103153b0e023857b04213a8634586f30a613a761ec84229d272b843744e798b26096a723c50d1e2d38ae25b863687d70fac27086549bff0f6c2174b3f87ea140a397c4e303891c8e09f8e848e3b0c1c6ff471b806e00ec244405980b212f2387c3911cf91c1e021848c8e0b189c32c46ff8a3e3c3a37ec4d11d851a8e28b86a28a47147474940a18a46028237cc5111cf11bb615c8e468b6f149c2db46eb8a0e2cfa374c5171d411b9e28e8e9c8cc308c471541d38a46074a298c51d0a61084e0f8821287070dd41c1438586ea0e121c3c375070d109628f842488fb11a423e447f88d211fa297c51d0a5d196e290865a839f148c0e741d58a46075232ec5210cb9196629086588853148433044278a3e10a2211c51f0845080e28f842683df07bc10144e78df2139a33fc6f90cfd19ee37c867a8d2b1be434a41a78e3a069a361c71d0d851b4638786d08d671c3c35946cb8e461b2a099c72302651b3e39186ce8d631c8c35846e38e5e1b8a35bc72f0d6d1af635e87048d931af436446798dda19e2339c6ed0ce51a0e38386828a6f1c6c29b43a38e360e8a331c71b0cc514de37e85368dcb1bfc29b44e78dd6139a371c6e709cd1b2e37484e689431b94250467f8dc612821d1c6cb074504ce33f81329d9b191c0d98ecc8a5314742944f1982ea074629181d09e2f1324295c51d0a553c5600b82ae890f133428c84869cf705e40ee465f8a42197a2c7c5270b1d38f60fe8e7a8ccb00c43324e3783fa38da718c2d31c6138661698e3c9647149470c421183ee0842107c1f7041d0e661bc83988c1311c4304434583f60d1209ec4730279082e0fb820a841b07dc106420983ee082210dc1f90435123e236848e891311b4244448d88da12321cac37907290e5e1bc8396885f1494217426383f6098a218c525086110b6292842c8867149421944358a4a10d2342c68516450abe0fe82ae856307f415842ad83fa0ab2154c1fd05510aae0fe82aa83c3149c0f041db8a4e076a705c5271c15077629381dc83bf149c0ef4e5783f6395a059c1fb016538362938e0c9e2705dc0cf4f1181ee007a0f1c52703c50e9e1d384bc9e1f073c27184249bff05cc264851d03163a446ff441987b61062786c45f07993c2e16282c719d13b0e0d081a502ae3ada735c5271cd52b1623c8ac4882f16fc20b4e5b8c1e396a34cc6990e5e3b0a769c51d060e3b4a784c51714a51a4630786909e0f06ac7464f058e521b4e37c86d29cb711a428b8e5a9e071b743944f018356071272fc63b0a2e194a584c51d1611396e329814f1cb503a628e8e5e81c7038c074801e8d23145c348452d8a3a14b277fc52302e2074277ec511028e294a58dc1f716351c6609f8e828d9b1c6436646bf8df6294c34bc6bf0d2d3bee0d58e028e5b1cbc290872d0cb53be628e8e5f1def1bbc778c72f0e5a2cbe323852106aa3bc235ccb2f0d713bd628686471cdf06c41ab84979cde125c24a8e129de7148429486ef0e5e1cb4778c6270cb53bbe32383551c1d3bb609184129d0f149c1d2845d1d0d38562938e149dd7031400f4e1581fa385223dc46908f53ba603581149dcf14447674ee583ee0baa76fc2eb1dbe0bb2348c14f0d2119ae048812c8007000c376866a9dc714340d58e978a463a5a701c52306b2380a770c469027e11f2347c6f10e461a3c0e34edf8086083276ec4d5012204bc09680a5019a010401e83cd0972067a36ec6f90db919f635f867c8dab1cbc36a4edb806a031a76cce670e113b5e27284db0389121e23684868b1b11b42c64ed58082031a386c70f0e193b4e0b98e929da305e429381e503b606940d080e31da12c0668d824516013b460aa8eb69d9f051c0e2448b88da122a344c68903113b361ab8e138a42384a765c16102b2007a764c1b11d413b1e1ed85029d8b056c00f4eab8a3a142c31d8eaa9d871a340e34ec18d2a1be43944e139c26074275fc4d103413af627784f1068d3aee09f81c49cff034473f4eb98122388275bc08500f6007a75ac7230d711b8639786e109413ace2728e609d631ccc36bc70f0dad0fb61f684e3038d3abe034818a9d1b148c1ac8e8c9d5b0c340ce4eab8cb639a4296448b82be122a294c4c708a214a2754c0f11c2d3a9e23885029d4b16242d442a380d20a8a751c63b1cc13a860a281c49d3f01a40c34b1b8ade082a351c1ab0c760d5c0e286a316353a3631d8e8d1c053a7626384530a553a6e0798e169cbf143472f4e998bb20a4a74bce5f02e21bec0e886a18d7e1a8274acc9519520b0c6244e938a1a132472f81891d231bcc345c7190d153a3e31586290aa93a367088e609d17149c1b08e0a9ce339c434c4e89807a058c00b80cc8cdb11b43364e8781e210ba742c46d0a32122a741c46d0915121e1c484869d0315a42e74e7f816e049a73ec46d090d1bde37c86f6966b16b459a4e7b82720aa2529c1b103891a265708688814306ac0b88a5303a1027e04f80050141187630c861d0aa939e60a3869188d21a4273bc6410ca539d628e8e050dde1cbc34c8e029ce7135c0d04e6f8a4239ba738c72f0ddd2c6e2908b1a9cdf14b4377872f16371a643968b1a9cdb1ca437c8695038939ae0db80e303b5383e1508e0e9cd31bbc733c72f0e59399631d8e050dde1cbc3968e609cc718c41b94e618a42) (ReplayFast.packedGroup 6 0x217a357c6bd0d5d2b2e02980fe95272a4c5658ab5046e2a2a83dce0d06d2076a83cc2c119fd2a4e5498ac104762a1a549c23304822a4a83bc237047a2c5283ac2eb090a0ba21e2c3c51c7541ce36486749fff0d7c0f48ffea0e307ac1b9506f85820adc6684dcf9b9e0b0415b8ce49b9f33c415d8db4986730cc68382c11b9d0e761ce85d908693c862698f20a0db131c21e852aa0d704dc056801e9edb131c2984dcd888217743998659092a126c2958f6d08451cce39987350dae1bdc21184930a5532de26384510e590f265c98cd504ee364a01dc03b0ada0f241cb4cb59b9e36042f88dcc990b32dc64285f1196941a601f80cca0cf1c3437a50659aae33ec1328d90a0c733ec5da82711b21027601b809ca0c30bcc09c82b0a0bf001c00b8164a0bb006400680cca0b710242315059837e140a67acd8b19ea09cc6ec50578aea083282ac1e703b9414e2bc820aa0a333e45d982711b1d36de6fe8f489a132ddc684827519bd339e05985b9068a140a64bc08b00fe007a625cc97056a312a670c29918f51a260b984c90d11308e00b816a983b37f481080c697e730746118ce7058a2fca611c2c30582308a60ecdb7183a0b1c670504fa09e2db41328b8ea09f09ac1338cd0998b2dfc6998271198941362078e58a09700f40b550498a2a03040e441cb817621ba0e0c1c109ba072a413c4570896209a823c045003d4116101904389b214aa820c5090a5540fe284844b0a550fb637886cf15c214341f6503d8086011c244503b9f5e14b281cc50b0a1227aa81bc5c70b9227aa7eecfdd0de140d62708422a067078427f84b9086940c678388aaa05739f48158e82a05f06e40f6502d9d0639f409c902b808a058a814c4ef09e20d227d5c3591f563bea813c69f1df54096706902503c616dc27f83ad085d409625c817f085e0f8400f5023886610c425c84ff03c51636266858ca04300f4020848881c7401c07183d5a00e07840ef817f07a9407e07280eb003d4076043807d003d406e264852ca03311043964ffb83d23fea738c17503560d6473881d0a02f13f4209501586ba06e41a350138372077a808c4ab09720f42807c1711f9d03b61d680ed085d40361398ccaa01700241565009965e26a2755c6271d55401e0da817d03b9401630786ea9e5b141c79646a78d4e0e0a372c1b50dc9400e0be8e8a8d13051428686891d91400630382ac9e5305fc7944fff81de077a7feceef1d6a1cc45974ffb86be3fe607781e09fef0d7c0f04ff583563bfa7f8c5c51fe13fce05e8515038d3fc632086549fdf03f40ef44e789ce1ca270fce1f08f93fb65cd826b1a7d3fae2e586549fcb3f947f68feb1a6d3fb6132827117053fae1358b929fcb33547f28cc89fd309941398d589fcf09b46c94fe584ce2dc27f1c26504e22e327f0c0431f9315e410841899f9206222c3c5870b0a12f27efc50708f9238626084c5098623827eec6cf07e11cb6396852a9fb715d41084f039e06269a7ecc35913e93c0e1ac8a4294ab3c0c52a4fd78dee14aa7eacef10e3d3f4e0d88517038d3f4622b852e9f63143478046998d323bea291c1450a4539460a28fb08e5b1cb4377416d95c239420b3c16d0012059a7e7c1470a453f367168efa9f9703f470b4fc98d161bcc7024fc795c23c227dbc5111f6e38127e2c7210d353f0e01f80c69f8302bc00f4fbf8c76396a7dec5b302a53ed60a385111f693eee70e80e89f73051c28880e91f6f1bc45708f009f6b2ba40744fb3854e15527d8c30503113ebe70186ee9f5b141c2954e719ce238127d5ce110cbd3ea63078e769f4f38147d2c35303661bbc7168f18892f06cc1ab8647092d3e8e2ba85a5807e0842046c08d003d167e2cf85a50aa93e862dc85549ecf036c7b382029f3f09841a44f9d81b6073a7afc1b31ebd1c76033871c8d4f1b243534f9b835607427ccc1751d993e5e0ba81ce9f2b38742964f93814a031a7c8c3a508593e3e3788f2595c21c847924f8d89c20fc27c5c08f04b53e263948f878dee14ba371c3d90dc518a63148608872b01041ca4f8589760682795c5070982111c1c08f2a9f0703b400f4f2d9e5a11f27c0c1e301eb03d407c801e8b5716ac3714f7f842a01827bece710a553dee18e8f79811e06727bbc08f03493dd63138f269ee718ec382c5dd0e093dc62d185549c9f15ec7274f6f897606927b6c6d70de93dae0bc81a49ed30d4c0d98f189ecf138c0e74f65874a118a7b1ce670daa18ec2ee86590936109a7b0c05704ad3d7e1ab8efe9ebb01041cb4f5b9e06193a33fc52102e6189c33f87350cb13ac62118eb10cb13d6638d825a9eaf13f420d438d899a186c1c68e7c9eab0fc47a9c6d10d253d462d385a3072d3d3e00881629e9b1b5c34e4ee18c163b827a5c63b0cb13b5620980a51da93d2601e80c69e8f138432c4eb384be0d22701ce2d1cce3acc7014f458372078a7a1c01702c50eee24e83ba8e33182c38c4f41874a10ba79fc173060a062a79ec3df08293cee25581e29e7315c42e74f3787ba140a79ac0f302593cce0b881ab039d3cc6286852d03563cbe3778e2d039d39a6734852c9e5b1b64378852c9e5711ec36c86f10a5539fe2128e7f07e13ca60be801e9e4f18ec32d4f259dae194a791c4d30b4e3c8671583d09e3f138c21246e582fa04f2001c0030dc93c7628b8e769e37))) (q (ReplayFast.packedGroup 6 0x121c469512f83fa07ec1a1512d827e3c22895c0ed0d0144a63788ae11f61449e147829300b6086a892c5730ae239f2891c03d02c944862b985ce9ea7447c8858f531f19447e28b85cb2216447676086549bff116c6ff511b8c16123274bc3531d2d44662a185ce868b16cc1a25117a03e049a88ac5bf20fe09bc13a8d349c3f143c70f5113810e049a888c729221f1bdc2944e978a163a5a886c95912860e044a550f993fa43e45024f7f83763dfa1cac4030729442e28a80c1038d442631083918722123a883c0bb038d44162e3865080930e3c38d9021207a0122881c5c50a2e02f422781c721771a4c34b86d10e5642ea880c0b7025543fe285852c87d7144c1f54f55817a3d547f950fd8a263faa7e2cfc51ed12ce61bd8b38a1f716fc32843cb8ae615a41e550f98702284a87bc44f017e17241f84e1f8292387a1e3c45d078d43d66748db305763092879d037196543c60238e4ea1df010c10750ed8b9217f2875c45d1e6943a60218fdaa0c3418417550e78a7614f432650e582720aba871cf610106096a870c5c9053602fc5cb43f38b66098a1f7c3ef09b20fca86fc35306b2286286ec575041d436e06d8424a1b3014c04b50d79baa326a86ac6410c7626fa6eacbe9030a2bda6e8cd851ba217ac6ea50d3856a3082868c6410c762862252c4a50a05433e2b88573091d3e0e29e85490b99039e0738f82a19b15e41074717875a10d21d2c525074a1c5a865c57b0b49432638f8e671d453d867b0825aa18f2bf473b4f619ec20262862c30b06e53d961e88f65079d430e31d872ca1830e941f050bf840e0bca85ec50920353b360b88ecca17719547c6c4db1f1942e6131853b042111be1bd846f097942de2e485f8a16b14242944f1389a2055c7894f7f854a3dfa7c2cb9b08f22d1269dcd3b04ea099c6b24d3b9b3e09bc69d4f7f82ee04f2444c4a91f0901860bd806087530ea47bf43239b1a365c23c8c128623113c225843b111101e63988eb5064501de0af8310800301dc000807886230c447bc50b385e60ba430182b0a1631ec43da801ea0f704840ce507986c2404a83bc0f31e8311747a04e298a1a40ea65ace2919693fc62898ff09ca305cc728421983f208627f3c23b20ed05f60be907a88d70b1483c43a384ca3f9a099c46b02650dde1bb83a295af15dc56b505582f24152834c0a920d13a2e0bc8e8a9fc30b9c7f050358bba40d432e4fb7829e3eda857c52908a21bd438685fc9d17079c745471788da1c5a856c43d073e108a348c69109ca396a735c1e502f206947358eb6a15713242628806a153372415c8de8a14f171c2e487faa14b023c2d44e1f8c1e387a7ebcfd70e51420606087469be7117c8404df18c8e18ec3f14c299be236842f38df297f72fcc61482b517f5428e1bc837b09aa0f42850d0111c41127e1ab865b093e074219dc33b0a05427e84e8d4d04e634d284ec26504da3612844c6d10de942061bc837b012213541e6507f97222eac1348b808df306c437c505b899e12227cbc1791ee30c6c7394ec99c8e38747644f5b8ffa1fcc1c0880c87c3039c1f0842e9c0f143c7ad847c95af12141cc4ad18b3a3dc237cc4c50df1195e14d8abc8ca3194426d8656957b171c2fc4ab5861e0dca547c6ef1c5a3e5a539c0950b4e096a523cfaf0a5d273626d84e51d2d046e84b8a510b66046c111c53f0b9d046e528908d0152425c1118a4714920dcc08d90890502085472b84f309ea0d1c15382a50b6607ec840909c8447423484b8a511492291c1b98223056629cc2e98a87212e423429283e30812103c5678abd0ace00cc0f786a50d8e381c1c1843f139929ce84b8a510b6642342928a7315ae41fc2f08ad10a7217d42e88409159d29ce84b908d0a4a17b4567812320b5294655c8a8f154d29261ad8e56948f0dc453d4223948e2a045288222948f2ad45248371148d0b2e1658346948f29ac5238a72956b2ad4528c37114a1420627a84f3006a420414980a9003e098c1528346956b2ad4549439b808215cc1cd509d84b609542c482150aaa007c2b5803d05e51986168834683e307c43304a47846a291a528ca5114e5426e09080c6a13307ec131854b003d2a3e1328a8ea12f2b5455c8273151d415e01f905694e329ac539826514e142562b79093807e083253fca6b14fe09cc539509185c618da847c1b31dfd422e2b7908aa11b298454782711571422e12990838072083255ac24d21152a2e33986a494fb420c1464a6d8b16086a528c21d14d6087c11b8a6d211629f2527c3d90c763732524ca5114922a1c11c8a4e949308fc1198a4894a32ad4545823514a12a6e2938a9b14360d644c44a9b8a4e0d541a989ae8433151c10c801e9533162410d4a8195022ad4543822115312a068468a8104662a6a846c227043e2a2a845c5891497015c10d422394962a645278223150d292e525821f04522922525ca4b046a2a027ccc04b00e5046e057811a9597189c7cc44e989d2129416882d31d05046e292852704fe095408d8acaa113095c83f8294a10f142c24b50858a1a131c81d4e6f8a2e19047374581809a1602840c5250a4e029484050838b161782840c117159541fe2c185250b5a17822c0c581042541f6028857d04253eb60d5850d038539963508737165d216e2608fac8d1f1a3c29746bd908a218442e885b1cca) (q (ReplayFast.packedGroup 6 0x408438d81269e0b3c1432a50efa216139487e50b78372140a83cc13f1fd1410628891449fd3187c7c34f0b8a22051c0e141db8a02076a774cecb1d053a767608e5e8cb71a345708e670de2196c24a852c836b135c0da4e73852e3ba2245c61f091539ae01c819c9ccb03bc83c4e218af243ba6e5c2d11c7936ce2ae8e6a9b3b0254710415582ee05547394d999c6a39f2067c0b30b66033c1314cd584b6096410282151d65332626480e90de61a2c7284cc38206061a449c463090e1192448c2b51b89223e6cc8d9d0bc6366a038c6c90cea01c22c3c5871885221e1378cc290ff14e488c458798c609ac5ab45858812174a1e0c5850b0e0f042678398874721fc7f483a31a6d21fe66a8cfd04d2332243bc0090561213e1ae82b08c33186461246298c520ae41618ce28c5333a415e8db28c333c2c6e545558aaa389430c82a70c5120f6012855b076e11e41c290b70b31126e36a8e671d3a126c32c482b8a2e45223a6c37118f10a8641e888f0e9a20ac26482a11126189c28689cd0a5a224442786ef0de218ec1ae8e670d9e19642ec85dd110e03f47a29023097210dc21a83d707b621fc06091588e9b1d34150486d889614ba3a6ce8b109e20f40d588931d1a22422c4c5390b12188c31b474b96763fc226ac3571cca423a150c88f112621b459787350dee0a8426a830d236620aa26ac86d165e1cd437b862706aa191c3a6874b107a3bd428680e9109e20ac1af81e702f241540f081a101fa12fc26a88870e5a10f443b4afd95fa41028c9d19303c146ce074883c90cb0dbc5f242a190ca21b441e81b1112601e63238355054201e459751b19e6e1552739c3151ce546be10186ee810305ec0408e20a35b127c37751ab899239428d4c43920821b8c37751a786b6098a7aed0cf091e3a0c20784cd1eb93fbe5f38ca9058a3252725c5651c953cf62b6839887cf0f9c1da83829c9711e459b8e4b0c2d19a623c8669166d3abe2e785430b5119be337861280bb017c10d805d0979185606380a703b5025e0078007012d157e2af81ee879b132c757438986be3fba024c09109aa14641c4858d08be01241e681571672030c79e441d826211e42ff8151083a1852341c1510d060e1a7b2d1a71eca119a16ac2d51651469e2698466a34b04dc0df51a38a0e142428689469e5f06ac797852e951f06ac547852ea34307dc0fc831704a9467e2f08292a33b145428b8a2ea3372b84378852e9d5b07ac0488eac9fbb0f6421c85c51fba14ba8ccc55d076e00048398382a32f387478451958e521bdc42d519389ae0c6c0d0c1a50342014c01b906aa32300e42b7820ea31f3de404781f504a94636239846d02d53fde0bc81e71fed462e0bc8ffaa1df0b9c87751898aba07c48b7c3830d861aaa1e4c3c922dd0b2e330825705b20b2a330c2e10cc1122e268848aa30f16ec1314dbb9b7633fc15a8dca84071b547338202a30b384477f51838b6616bc1a45181a0b6188a8bfccd319de08ac65e4bf597ea0afc67943c9a2fe0f241388bb6a2ff09dc1398b92a2df33f48b783c8a08b05e40f38e2089b31424226852e89271c2438886d50dee14bc29884d90926108a371c51f0a121b8a213c46d08e2188a210c49908421b2a101c4270406126c7a34ed18012001c19682630a920aba735c3b7070506d618a8ed1036a39aa38bc0cb16c902860a380a08daf03ec38b469d8d3a411436b8493084d0756285852e83a7075437781d2a2fb1bc48bdc72122f3142c8a5470f8c36133c38743a981060ea27efc4c11fbd05f60da817c983b11b460e5121a2421052863c50b218e43fa86dc2d30c06188a844c50b229d127e0d98e671c5a191c24f4f4d82ea42220e9c0db08861bfc29884dd09b2124c0e98f4d21b545de22b8a469edb114c7b646ff888614bc0ea86ee884b110c06d84c70dce0e7c37784250daa1bfa8bac4410a5d45ce2ec9150a2e315e431150af8b2e42ba8b7c27516e145b63079104a2d715bc8b4c0430421459e10b82589d233a440c351658b66173a8b1c5710c450e467e4839104214586324864b15a238943158636a06b18ec32a459588e611c415640038b2a000a752c24b1d49197e32f849b2069457e12f80b4a2bb018c791471787b61c5a85fcad104b5384e18590be893b019c24e471d88ae1c724e6c4c902e20d64313903b139a137470950898c4e384a7c3c4cf1d093c7e7c38734893b0c1c0c541d58daa38b406d81d503a6127478f43efa1120fba860c45d2181456e26a9011034545662e583f0a2af064c12c51559442110474d8a38a2a737a46ae82691b2d388e0408e22a2a303cc22d843187b610c28a7cafd0ca91a0e34186c4a29b11cc23882b0a29719048a4c5c70ca9018610a80609d8f1494763514787261222750c45300d23a8285bc6c30e01410e14d90b68bfb0a6c2fe4f9187b611647c844258d3a38b436b86ef20861092753c5551c4a3a9a7b3c1cf1ece137436a86ef1e2d411634e8e2d0dae1bbc8224fad8a1a3e547d64b3d967a3ae21d5c3ab09793dbe2548f6e9d671a04759801ea28b051c23e5143828e3ec28a0c00b0036058a89fce83091e133471d50ed853243b256bc04515ad44f613b8c82a277114429851398af60e6289bc04304113dfe0aa8f7e809313540ae80489d773aec74151358356071a899d0670bf505360a68002a263) (ReplayFast.packedGroup 6 0x142c3df8379001a00743c381632236312a635c7ff10b62002044c0c5011204ba632c50d1d91318e09180ca98af16c474046c980860b84104455b8ab60edc3644c4b81d205147c74c418af2436a5efc2cd065a42e25e5c50b232a3ea25e4c4570cc52e065c88b6f04ca2e0259bc6f703a92bc60af8ebe95df183c7ef4aeda1162bc241ecee51dbd1c566e78c268e271304396470186be06de0f4852701de39947ff8ffb0e0213ec0db84ab097601742a1858b0e07098c149470183d203bc7328fff051a0a540db8f0e8ddb07ec0fc80ef06be0a32362c17922891b0e22085dd22b108861108d828d7313fc20946b58c3e1232308c61109b11abe2868fd08d5702f426c8e1d03811a260af848c8d0f057c7f4465f9cce1b542ee84450cbd1a0e04a85348cdf312c64644e789ce3fc230bc4cb1d3d184e81e8fc8894311a425041d183563ec435a81d08c2338747f9449d8c4e191c77786b9085107ce28781f285ab180c16a447585c6414a20ec41d1b02349410f8cec883b107466c8227197d107611082331a310fee18286888103024475c8081033a05dc82343e7805236ca1e2c1eb1eed060600a801d030211ba1c2cd27046e344a0f9c4c308f905a601b8168833713240a8c173093904c634f8f68814314440504001a396054413480011885042602083fa800304240a8826918fa1a1c098815104de09a42bd80471c6a07d410891b5059a2d5c63b8c8717c231d42b085ff000231fc2f78c8104960bdc62c4001808e15ec10882b31c6a08742018e3b1c9e0f148dc83af08ea2bbc0808613030a0004339871480eb06140128074826304240a8826f04d2472c63c8c4305ae31f48658b5682130544137826923961a1c0cd810918860b5c5ab91d9190104260a88269239604c46214071809600a42b183b507ce04240384131833605441348c8103e61a1c0a8826f04d216fc8d7856f03ea00a42b1803f0b4a46d415982cd18ee2f846438c75030a11e4098841d0b961a0a0f9c19b02a209a40f98aef211632020f9d1cb02a209a4621419b8d0e0dfc0a8826f04d2472c0f983af076e0ecc0cd838518860b5c3088e43041200e456d4611849e2bba0cdcc4300863f841708b5715de31fc09080cb018e101c0078017013205ac0cd8e7c8a67134473e438582a209a45f0815104d2472c62181f307660edc2b1815104de09a42df8385238e321c23c8b5715de31fc63b8121058a46dc1f186650d8a1c4c2e38616870b1a1c0a8826905c6321c0a8826918ee1a1c1668384870f1bb48e48386870b11e401881f307660edc2b1815104de09a42df8b5715de31fc63a81210dda46dc1f1838683e71a1c0a8826f04d2472c0f98c4316ae00fc72191b505660b84643866f17c107ce0a891cb070a00a410e856304de09a46218aef04922bb462c857d0d5e07ca1c2c68702a209bc13491cb070a14cc2be8c4316ae316401f8247049246d463b8aef190e184415982c5057216945f08c750b3314f45944385843a1a1c2b1815104de09a48e586ab18862d5c576803f15de46d4643883d0b322f8438082e107091aae10e86ab0ac605440f98b370e021c0c361867307060f8c10e815104d2472c6218c59237209240808f9915dd2cde10e85630b311aae2b191c30d552bb66218b57179600e48e6468782a209a463c4675876e00a42e491888cdf00c42e38e4a8c23158c01491c10d8a1c4c2e3861082a331a48e58c410d0e31ac2b18151075e19d42df91b318c646bc33785a48d9300c459b46758cea0b840188bde8d0f1b243438c668d93472c62080470af6084416b8c688d0f472c6208e350d0e315c12591ce8d0f472c62080470af6084417b8c65059a31a21c2c6c3070919d617082e317be31cc59b82e318e611e416682d718ca1bb46334151a3a22bb48e58c410b7e46cc63191af007e31a40a890951c6a08246378c6b05c20b5c1db824317be319c0ce8185117505468e58c4118c631a40a881f50cdf15bc8ea438580520edc1c28db308ea0f8c0b580171cb105468e58c410b7e46cc8d7803f18d246d4639856123a22bb45ef80250cea31ac71d9139081a11d41c882b3059a0b5c6328c67026217fc0c281510cde1a1a33ac025043a472c62085bf236646bc01f8c6318d246d4639856108f2474c364867523ae319c0c286ed179231941db82cd18de47662b785a4a3af09448eac5f118dd474e01291cb188216fc8d991af007e31a48da8c730ac22cdc33283b70b9631bc2b782510422319c15982cd030a107463251d1a396310484591cf98de17c463151cd822e3e4a8e5c27304da318a8e4c3e301952f2603a8001009604047c98bc8a38f15e42d291c5a36646ba8e1c6c3238317241c151bf98d209ac62451bd8a92188a62fc2f718bd1abe35785988d531aa40f84caf99660edc6574b55a37a2d541328b50a37b09c41338c40a3772d741338c68a373174c8db448183ea0b8c8da86232302120481e51b7a366032c8d751b585c63f228d9d1b304ea09bc63151b398e2099c64151af96ae2d941348b54a28b023c29a468f9c6a1232331c50d036202ec347453589ae45121bac08f024d04ce1ba856507061b0436287130c2214d42ff81330cc545668d7885aa28b0c740d251198a0e142c4f94feb8a2e3faa7a3cf47215943f60a3847a94a71434529502183d2399238dc0ef01c6)))) (q (q (ReplayFast.packedGroup 6 0x36c3dd816f151e1e5a0b7c0990312110c1ac81d2813302640c484430f72177424987bb0ef614bc37786fb0daa399c33e816f02661e8a0b7c7f10f320a742fd85932146018c05d81148267189c3a040999d161282032c1890886019439b876b10b61bbc73387751ee61de2032c0650992062422187bb0a561bcc34586ef001a1cdc21e80150132147c232817302de11a40998783073e01a41e686e105f21a120b7c2a30fdd04ce0b986f30d161bc457086ef1cce051c30b8ed70e0a1fca032c4c90312110c250869d0f7614ac379868b0de21b643778e670a96151c2f0835d001a007439b8165075e0f8c1bc86ff0bba080c06880d901aa3d140b78f730f26139c4048c31030e41048d5870500ca139409946ff89920de440687971032051c820869102e63b4c30587cf030e1ef4189915c8d3b10f40c4800d003a1cdc0f681650d3a1dec3d481470dfd1a7626484430f7614ac3778e2d0d3a05c47ce81ab0bba1e5a250c189084210f43a28781088612843b3875f0de11d9e6f887ea8ebf1f8c397c721105512860ea87e2887b1284210843d0ec60624006854b003a151c220875f0e5e1f4422f87810e6e05943ed81470bc230d2397c42109421e040c4842109421d7c21e87630a1a45d439b86ef0de21f6c36a8ae1028e1cba3afc5dd0fd51cbe39790ac8e8317747a3443d884212843dd87811be6062421087d10fd6131c21e852b0dde38b477d918b0f411bfe3dc81890a96151c2f08786894306243dd8741094211043cb83590c4e1e4c31d872d098e1bfa250c7410f76062425088191c061bbc8ba44a18e8206ac3dd90210312152c2a385e11d1a06ac2a38015088214bc0ba86ef0de23cbc7168ae10e42034478c8351052a086c41584a11dae07ac3aec13f1ef51d063dd902103121dec3dc86270f6a17747a587350dee03a4294875f1be61e8a39bc379001a007426785191cfa1d9c381c51920b5128622087b90ef212848948e468dff1e0c2648df30eb912860a284a10f9d1b8e74986f08d6b11e4615469d82e2036c221869d1ecd1a867d2852e8cbf1434767446f827e182c23746258d2a3c22290cb3b0ca9139e09f81470b1a202226acfbb1df911be28b8f090d2e1cac73b41e583ca3fe2214c6410a3e0f6427344218a4211bc3ba818908de10a426a84210886132477b85308a431084285818908de10a45fd84d4884320442378189085213543dd84210f1e11bc214818909aa0404006801906aa0d7c29080c701760dbc5af45218312152c2a385e10bba376a210c46f0eda062421087ac89ab1de440a84430f2e06c428684d4885311bc0c484290f761de440a87970362110426ace471d921bc43e78ae1038a12861bc813f028e1ad4406449d8a422fcc15c82bd17e910a624e842906aa189c264864703121eec80c442988520c7c2a580190a8e1d3c3d6835f01de098c8cf442989aa1272210c62702e20d5c0d986470a3e3d7c72e869b0d421f0c57087370852108431290ab0942201a312c379099e187c3c7912d09191276237854b0a8e1ce42f0846f063e152c00c849d0ebe0d7c0778702893b11bc0d98e8d0ee911be0c4851f06f2135c37187bb0dfe149c0f3817908de189432f873b0eb606c43238355100210a424e87310e821a2415084690d960f643a38379001a0df42a5853f06be07740f084f11f26173c20d48018eb617740c4465f8dfe062440088150f1e191c1aa865f0e3e20ac408480183ce3e5c09f87bb088620043cb81b115d214ba37fc7bb0dc6062462588030dc61eec0c486ff0e9e1cec77a875a8dff3da43508737165e1bfc40a4c4b8f5a1cf43dc8bfb88861ffa5f5c21b051920163148dba90070d4c1aa87b89003110c3dd87ff9e3e2cba3f8c0950b4e428a3ebcf7d1f351efe1608c888f771efc3c7851710211b8e3dd87bf0dc51eee3eb88148dc71b8c37787ba8faf1b8c38f86ef03121f5c3df8b2f0882216c2ee85530a521ccc1ec87f10f161e1402487828fe30c6c77a914b0fe202446f9904513311f5e3c788110a2e452a371ce670dc62cbc40a46e39de21b8c3dfc50b0f7d1b8e0c486e31be61fcc83686f10e42452c40c46e3831211043fe88190fae1e5c0d886e31fe2124457e47f586be41523f6cfc70e611f5e323864110311b160f286c48f7f14343c947bba2ea06223d3c6470bba19723c3c5dd17d51d9e30f81628e93131470f46b5899e1ad2344c61f09a21a22290cbf317f60adc15d8cf284a7094c8c841899002201462585210f7e06243b387ff0a0e13043a48c6b0dde399c81d8b2f0f4e3a2c3eb47498896114422b87f50fda37cc3a441898ffe13040a48173060a0622290c8030f0e1e9c29087d7100a421c40047878a421f5c3c387491896201440084571dee31aa3c3c5210fae312c3ff87870a220c3c0f488030c8220144008ef90c4e0d543b38cb702f23ae43f645218f0e148474587a7100a312c3ff8e71100114864028787061e312c3ff8767100213140a385210a2211a41bc80e91e5a1bbc37886f30c161b6434590fd0c4e05cc76986e1030e1eec03183b11e461fb2625c379099e200c625861f0f0e39f42468801100a14640af863b0fea1d9c07486f10e423faa625c80318e61f5c4028c4b18de3a2c3d34c738f7e1e1c7fe88049897200440184cf189531be31d8e610e6a409c3c34c4b8ece) (q (ReplayFast.packedGroup 6 0xfa44628ab1058a186455946a58652009c5418aa50602128c2579090865329340138a83154a0c043328a67030a128c25881a3153a08fc2368329049622f435282e3156611e471a8aaa8d4b009c58d8a828ccb11b4239804305c205aa194c329152d0bde17b8a96872b051c46d436b88da12b425183d107a6100c87842f785ee2a8216dc5790c6d0b6635286c70cc90936236839482d311b423982d9033205a204dc3b70e79015e16d8618805f1aa454b4027954a009c551836b14dd009e5378a9d04661f0c1948a9708da1f7c01380570f7e00d408f8a67005e09cc0658ab107c610241cd8aad1556159c0f786a50d8e0e0c1d783b30136093455740278fbe2a7411987c3004e29321cac3af076e0ee455583951559009e013846d04e62ac41cd87ef15562ab42b383b503de1a9436386730706041c1f18a630232032a083c04b020e01ca3f7c40918c51f7e54e827114b51f5e2f88ab08fab12bc25186368fa300f48c643298fa20bdc550847108e60ac41948aa48f7f11b423980370f7d1f4617d8aa88f870acc15a859515411efe0c98164894b128c25247bd8d5a19e406f47a984d22e0c0fa8b428f4b364c5c9826f1a6d1e8e88a907f04ce35323ccd1151b091e1e3c3827104ea099c66647878f062dd41328b8a8f0709a41398b688ecf38ec7108e7c8ecb0b0c448475f898a381a30cc571084d11ae235844f089621e2235c87508ae287219ec61908d62fdc1618c2c86770cf419d4747827205923a2cf85172914c684485308e832e043a08cd304ce331a3a0c27104d634d22c3cb550b0d044e14d81128e7b00a48c4473980524662399c4cb1d41062626081888113117c044406180fe01821bac1eb06e91c5e26290fc8e1f1b445ef46ff8b5a3a02368c2cd1da11a7e286919c8d3b14643874685800a438a1c8c51907211736263913a8b870b8402181628acb14343eb45618a2a158427184e1223a3fca2b0c515017a0fc47aa86d109ca1c9c32a44e78356441a250c0351f25122646781471255113601a80a921350b7602182dd04110b3e167832f027638da1c2c27304ea2d42177c519228d02fe1b680be844333c413a8b6e817f139c05f834f06be401c244854704c6008429d85430a9216cc1588221008e00e4118821d08ea16a41d782ef070a11342b084a1182208b457345619b1208b459044a18bfe15841168d85094235fa2b0cb1f163212862b08668889b35b41168b12870b089c1148aec85df0e14177823f1a522ffc6908d23094234aa177cb0d160e2c0c1778ae4870b345c5fe8d111a3e0bbe2b2844c846308c41778b01048208fc58542ef84622c1468982431a4d08c61778231045208ac595423185de2c541188d8285df089c117822d16390886177862f043f088410f917f044e08bc66d422184420e14119823b1a35088665e8cbb0482330210fc21f044a08822a3c1fb200e122484c801501f20f5228fc5270a0612c40ee44e785660d3a24dc53b237912260fd8007003202bc1ea40bf817e0d7c8038489015e03e484c83190936095c01c825889370d7c24480af200e03e484c82630a9202fc18c90070c5e0ac41a7820505dd10f65a48b4f05722d1a05fc489015e098c2d985490a8614ec1af900701f2426407e80ef069e3e5c01090070566126c05f85a90c5e0e2c1d782b109ce0a6c21e44e797c2320c63a8c8718fa12862e1844d8bfe19a205fc0bf10be24644de89d31392113433140bfa1aa02fc42b883310b206c488f40bf817e244c4dc89c5138e110c33140bf87c602fc2e5871689370db424d84a118f6316417d8c76894309cc13a84a118a200fc5b144a184ea09cc2508c3f16a2010401a8aeb0cea3132250c047007200fc5b08b530cea2b6a24dccad18c20bec64d4493990a124c2f385eb1965124e64185e3190112261af852703be13c427d850119ce0a5221ec81f10ae21844198ef910b910e615d87be88430d740789012879b0c6c26b81e71ed50f162608e5a85f305ac00f817b0df90b9e05d9080822702ec08942a39d3219620f2ce7d05ce12220e9c2d105a6123a0c4c1471e5905be0bc81e481930c5c1e2406580ca205403280c90f5a1e3c0d58e8d00ca2042064c0650f1e2054064874f031200342a580190a8e031c05d85e1053617745cc40c980ca108481087de80cb03240e98065204210843f5406580ca03240e982a305f2062421c85dd1be205ba17cc0c92042074a151c42120421f520e9c06503120a8c0e984410ffa3ebc297850d0f09074e03282a303a60be42e2881885f3062421c85090a5e1bc436783d907e203043cb41d3831210e40e942a3854606220e9c509148d063e120823b15f103fe0c781268193019406480fe82df14241ec87330936196437784950a5503fe2318015003203fc0c4816f0a96151c2f081d301b60a8e3d287b901321ed20e9c53f0a9617342218bd917b6179c5e940c980ca05bc0c480c9088620643fd85dd0926410a064c421031203243ea80990fd5032674584630a1606240b78443001a152c00c85470bc203240e987650ffa3c5c2ee86ef04062f0c0828da483a7142c04c8fdd017a1e5a0b7c1890e8e1d4c3ad80998a12293a032c43d00ca1d4c21e80990e7a1d6c75187350d3e3bec39d4099894210f40c487531d161ce426490ff0dde399c7b9875a80cb062422180650132) (ReplayFast.packedGroup 6 0x1e9e1ab87a68ecf40f43b390cd227d2c860ae82f88ccf07ec0fe86668b2b149c15682a90b2a181c85b4b1f9b8e3f9c6744b1d825a00d40954b1981da0f6c2c84b15955e412a57ecafd19f11d9658c8b1504e61d9258cc2b50572342258acb6d19a209d46724b1383d63dea583cb07161b413c6624b0b8e822c1e35282b50572296a582cbc7057e2e8a581d05706163e8a2c8c005001e0332254c4a709521642580c2671aad2bf66aa82651b1d2be6634826518f110b61bd837d085a0192576c25121292bae6bd8ba704ea37222ebc2a50bad2b9e86f898706aa26b2550c0a915412b96057812a95b702a48d34ab3823a0a52558cd971776099c6ae4aa79af6304c15b8d6e94c32ae4553826714c11e963d28ab11566099c5db4ab39ab22ac613a826917052abe00b80090199293e72182090072049a00dc00b003605aa430ca4f10c12ab60bb816a95570044002816a9553010c1364aa58002326a1eac0f507a921864308cd2836f06dc0779112954700f401f849c9397080414c8cd29227244c4e54a9d84121b24042478780022a743c38c82954300d40664a9d800231c23c3c26518a50e163c3838518a609c45b24787988644f45ab4615806a128430a426d8f0e09b254bc35f0d352a3e1338c0f18360ae46084a89807209241044a8384ea34ca537ca6f180a353c15f8d4094df29bc60682b71a8d29be16282b91805299e60082751685298e69f8b8d04ea35aa443c88704ce09bc60b4887968a09a45a647a392ce1b4410847998f461e6239ec6131cf902861ab80a084db1cf41368277110d09b65b5826d16f9272e4e58cd6949f427c5274a5b96ee099c6674a59801204ec7204a4f998e09a4678471584e6373c8698714949b09cc5d182b5175528767d88fcd0d190aee50e8a4d18220aec6b64a4d85820ad46074a1d99a641bc5f849e7802e002406349cb9b3609b469c49c5800e308a4e0c0a91cb126e615c8a8892df0b0452c42218442334a4b4c2c71822099460249678a7614f478a826292c715bc0fa4913922634041328d5e922709a480648c58af2169245ec24b1635224601c820890c3427469a48599822309c1348c0490af0a6c434481f86de320a16fc2df20a5083e40f820f1d2a3924401420f841e207e64a8c8b056a0ae415b8ca9189238845f34807868640041a44803992a31241608be690031ca434a81c08ac7115c2258858841f083c7f78e370012158a107c04321ca14f410747fd88ae3f5a042c1eb010a06723fdc17b1c45182615386088fe714642678e7c8fe31fc411c823f19b51fc66c1823519dd1d2e3a58b2e8fdf2c3c09f816d1e111a6e0f38179232639ea1f2c69b12d6258c1f288fe8d9745f4702465b8a163fc42258f8887cb25bc0d8850b0a3a190431383551e4e1ffc755865b0e62124426384c11e123f4c365896512d204fc1f2858d12cd1a6e3f881ab0d363a344df469b8fe21a6c32081ab02621fba34dc1ab0d363a344ea469b86a606ac0ba8f6903a23a3434d8e2d027e1c843778e051fe227447f489ca8fe3243c0d98e8d12351fbe74689b6872f0e5c24647df83d6023c8c782550ade096233bc44f0b8a15b20d3c0bb1ce5038607081a70ced1f5e18980931e451f5610285b68f870c5c64b819c8b5718fc2d586548f7f3d2c76c85f68e7b1e1c66e8d3d04d62e5a38cc517089e02f42e2856d1fe51afe28686bf1c091b1e0b3874705d51aee35d86c7199609bc5b946c784ee09b45c246bb977e34041358d5e8d4b1a943548d79056a337a354c2c305723342352cd8919a60af46b646699ae2360415c8da68ccb145c792456385a643321c1c563005a0e0a311c5191d8d12f626784bc8bff15d40fa456d89c6139478283f08ab706c488144f7a15236e2275c0051e9d0b8e22b82e288e3112c57e8ff085c7145c29782e30de10f467e882a0870f001c7a1436b8a2e3fcc2e280bd21750ca60d98e9682630d4c0988e0e85ef15b420942e38a2e18e42778ae10e42071438c865285af44842e9413182621aea166cd6f064234da126c3611f0105a6115907c805f16b479c4027804e2a0c017908b004e2a0c0178039154a13dc238846d08e613ac1268aab059a296c1718ab305ee05a416b824f14ce437423c8ab108360fa44f382bf055a2a8217bc02715062a943ea82e388e211b42bc82e30c450b36557824d155615740138a83005e00e455291b515660ca416b82e1059a0bdc5518a671542040423c8031070d0ca60138a83005e00e455291b5095e128c721824f0c6d0bde0138a83005e00e455291b515662abc1268aab0aba11b415982e1059a299c5508479006217fc150866902420ecc556424d804e2a0c017857b00722a94761820d05ae0b3412482f7154500be0138a83154a093455182d7005e015e1288b1a805f2abc194802715062a941268aa305ae12b42518ec307a20dac02b90e9156600bc533436b94b62a7413a8ab0805f29340138a83154a093455182d71d862aac1db8a9d048611b423c855b13821b04123802e86532a740138a83154a093455182d71f461f5a126ca4d154a009c54184b109460c043328a67034606141948aaf0d4a1aa452d803f06d609348da88c5058a2aca354c6a5004e2a0c7618a9d149a042c3528329155e009c5418aa5060219945338185094612c40d1823f095a2aac1e88739076e))) (q (ReplayFast.packedGroup 6 0xdae2258a46839f0dac50981cf130a1424746436b839e01b43f6836b0e96269a1b5c1cf00da1fb477a874b147d073e03681cf14860a843f685090ab62844225836a839f01b43f6851502a207ac1ec84990876287c51f8a13088e073a21dc15103d601b41ec84990fda285428a843a89330244875443b948228848888ff087b31fb41ec8a351412196c51b43d98fda145421d83d9147e284c0e7c52f0dde38b40e743d98a121fb43278091142a10ec0f5851507b217147f884290e3e1ca424c86d50da639fa327c50908c228543f6843b0a2a171421485d315b114260d581b1130905463ec89591146255c264806d0fda14243b485c5207e1bbc37886f31cce1c84345880903720d744ad863b0132189c7a5864f129e17643058fff01fa0a847a2902302a212ec233891506323912404c7d912ae228c40489048fb31da43ec81b900da1fb47ff82a1017a174c06585c911670a6c5cb45618b8a113c2b047d98fb223d44d288b28fb301b43f687d901d21bc446b892491ef13f427f834691af1c8457090ee8ed31da44ab88a3099224cc03687ed207e1bbc778895a8ed323dc50988d714561da247bc9f511ea01b43f6874b11ed27d63b4806d13ea132423887ec8ed31da450849f591ea3be452144df8362442a1cfc4cb073e177431384de934b3c1c47b48df9d161f664d28a3f1e0e2902036c9f507c601b44ab87d91422237c0dc8a3f0a2e290431d91490e3e399c382838914692d161ac8ce0947337241398ce893eb0f8c03689570fb228441b788df03d20a8451f81b90a4e2904313863b01760a6c2e3882b156e2e4c6c9871f082210247338c571b1e3d2c2f48d9091bf0f8c0368a4112ae26940d58e8d147d1f6e1b48d8a8fb30f8c03687688ed7145c4158ec1220d1da64ab8a410c8e2cbc3988721105628fa298c305184901b6036813112b62cbc398872122f225620c5c4510a6104c63f6806d031604c415085a18a1a1a843b58b0f027e0b1c521845723363c22163c50d0ed104c68c581eb0fb2168477a8a431ed204c471689f50dde055416345a18a1a26a459787350dee16823b5c9a90ed3115c3ff46a18a1a115c35043d1812242920c5c7ed031601b20e7cf69134d062e0c580e90de22b8426481b10a1a1f6c0e783d10542143407486f115c228b21e8c1e901de1bb40e380b7036e04ac071845b00c9062e47b8ef511661434323876b0ed22cbc1aa86270e6a32dc37b88df07a20d7c0c54a2d8362441a3edc35f039d1f6632386411485073e286852d0dde38b47338f69201101b603681cf12661f6474589048fb3256c4ac85c70a1614820e7c06d0fda073c3ed87d90a1a285451682a108ae14bc3778e03152e2612516c627231626147d585d90bba4544504480d8fb61f6454b43df81860f7c0de80e522bd1686294852f131a110474d899c8aab16842aa42db8ade0b6a0e7c06d039e1fb2405c43500c9073e745850d063628b44d48a430356073c1a68f7f058e1bbc3788e2d15c23c641a8907109ce0a82163c80b101a17340ea8a21086e115c22082a114723ab41ed90c101da3b120e7ce8b135205d418d850d039e0a8422b81d50de22b8427341cf93ea3a2c4d4850d039e17348aa81d4839f07ac0d586ef0de238b45708721039e07140e3910501a202dc16282c706ea293c6234b378dae3c441494a2d9d1628b44d3863b166e0a8422b872f03a92cde745863b10561c7c3948e670dee1c142e6899d1d362632516c50d0c4e40ec7838fab098e17642ee8a1f1f2228da4e8cb370e51239e18189d084071104101406d8fda01b4473444381863baa036c44300da284c515c933132a2852036c443099201b44ac90ff101224144ad835d0dde399c313863b0cb21764382894f07b628a607e8a01886a273e25c8f44901327344ad406d8886143407486f115c21c84036880903723ffc150893f1485202607486f10e42273c477831903723ffc150834d06ba44bc07486fb0cfa1bbc733880908ae02ec14d8113022a034403180691c1a287c2d38e1719aa28dc31c8704939f03a4379868b03723ffc150819b0de21c8447789ce927f441c272882a831707a404480e280db110c4928995135205cc2648f3101a226541a6866706b603a4379868b0de21c84570830f101a01b44e8837303da171c4158fb10ca218e409f860b05da0bcc15282a7040a3acc03e821519aa0a5414685b915a101b60b984c9060e066c0c582a100da288470b845f1472110414c8d80924b269c7818ee2884307a421048e78fda239c500892512b224cc0b98305099243fc3778e6712b6189c4e6863b0cb224142ec81b91ffe0a84399893f1f2217744a74a0191ce03a4379868b235627cc07486f30d1646ac4fa899581d2251e378872111df18ec41548e78fda110e45188f511ee143478388b311ae06e431d86271ffe0a848a4863b0e3e1ca473386f70cb207547b685d90886237c7c888ee8ff3160c14a47f7817607023f6c9471452239c5a78995168a280451687f90fee2c3c34d813f06a228ac3f68f749453251c5148b4514023be45164b4f945228b45a28a011dea251a5a3c6fb0cfa069a5a2c947145a28a4515863b1e0e265474588e701d21cbe39786f09657171c14d881f19491d9e5958766939317244e44b2b9c76079233fd03d1eb1148631d85211cc1137e75884df0cfd) (q (ReplayFast.packedGroup 6 0x28fc7df871f0e5212542618e670d2a3c9c32c81c906a217640d49055131e3e44382899e83b702ec4ce85190c2609e41a787dd0636135c0bc81db161e2dc45d38e3d056a2e7a13cc69d0a32267423680bb0c76135c74587ab0f5a189c477871f0e4e399c3598f270cb20d442ec85c705361c1413c899f04ba149436b8681075605dc59b41518d3e05444d5469f9d16194a34cc8090d3e06ac34c4769812215840f38769012215840a888008c27134476186130a6520060f3897910a226ac05d8517100201b44708677132d23860f38851135618ec23685190d3a26ac1b785c705361dac6c98ab90352239a2b0c8e111d223e42b0882c91c320b40488151116a245447c88cb012218ec511806d1f7e28fc24a88e10e3e399c32c85d91f22287a511c09112ae1464267863b200640ac30586271cbe1c7c73386590bb2290450fc70511e1245641680bb1196024447c8915100201b248ac957116a1a7428c846d0a4e20b481788f911ce171c14d881f1b2522ce22d83db22563b1a3aece8d0121076e2938a1f1f26076a354c0bb11651a4e2e385c911d517f64558fbf116d142615a8b8e82a306ac7018a430d1a054227bc139209511fe2e385208123295447d831b09ae27e40d58a450a2e17f427b806d029e183c284889722da1ca434a86dd209211fc0f98a3106fe288c048845f16791426307850889ef17f452281ab0d261aa42e9875d1462172c060831b09ae27e45db89151d861694462853d091a2ca427b49159462172c0608bb716422b623aeca450a2e17f434986a90ba628c42e580c1063627e40d58b651642245456c81c90eba2a72590ca31086e112476e8a2295b3145c48a81c9027e41ec61946a98636205440980490d3a14644ce82110d521bf606186fd02ee05ec22146a9948a171c5118815102627e43548ad913aa08042cb8cfd1d5e33ea56cca2b06ea02bc7f246a9948a171c236831b102a204c4fc834f1642275414c820113962b6466e8a870d520cbc4734b21945603941ba4ad9853208042cb8cdf0c5e336a349c5fd148a0c6c4fc88970176139c34986b30b8e142414d827b058631da2feca4513f207ac44b84e70d2e1cac56c8a310bfa45b40364ad98356440a2feca4503d6225c27386930e1a1acc05d831b09ae27e434e8519133a08442e385090536182c13d8e83090e08040c98a2313aa115473c85fc94570c5c5154a55935a03e447d41a1834207823b4c769112906be0d78896931b26344fb4a4386b23d323e0c091024d1a4609f81471f0e01b21ddc3bb0c2d0e7e21f839e898b131434840f99d162c3c3fa8ff7079a03f407c87c1006e019483547dd9ffa261a3e0c7dd10263ff43e04a4186be0e2407e9032947f183c72f48a3892a228c38f495792ae23ea51bc3671af528d65d38d7b04e233a24fac041082503b61ed845b01da27d2515c08f1e262c847bc4a2184ca099c6248fa316b9202605d8808943f032c28c8c1c832b06548ab4a159d0a38ea101c5dd040514262e3850909cd1e0e63d836f0fb51c5e13a87828c1304647c943e986022012042c30d01090e0e1f48382894319243044117822e1282288c5110e2d2676268899c8c9f193c66a45898a8a16221e0c5390781284e8978eb29423193c85f49158a2642ea040c379010112062bc848089cf145c27343d396720f4a172c58d05ca121a38dc0ef122a1c6a504c16105dd27d62218128939f38447fa480b86f60df440549a99ede18da1cbcf87072d269e340895a91130ae463a47238c161c8a01dc31509ae187c0af86870d120674444803a934b3adc88b499d82ba0bba4c6cf0713f11c66125828c8d5714bc2e6844b226223421b0c36101fa273c21746538e32285a26cc4cf0c3e3ba21f6c4d90d5618441f686f1027e13941bf87212236194a1f6c0bd07da13624c2c8fd07f627ea01dc03b0c6d256e236869d0a3238948d849598c563a3c7128f3687573b1c3258e251d1e0eaa1c7c38f091919de05e86772205255e46c8ffd1195253e27881a91d7524ce0608a2e924b10bc03247079d861c1a237c58d08de121a48ac1f903f60a32482c13f0c163e1a47ac4870b51239e2d885ce91bf115408a48a39cce3c9a3a4c63b0e912036032901e8f171e2c175480981822202400c14f0c1e3a740e041af90ce3ff443741ad81a2115c08940e189c613940d781ad1b9a03823ecc17b00f606923c5cee105d11e2605d8801105510c607e84308ed33c1c4284489829e122238ccffd13ed1b4e77b8e048c9f07e40fb82548b43295423e455b9c1a0ab228acbe7193e11e465443f787ee101c28145099d821942223c3e513a50c9e76b882a854303c46ff429f853e09bc19341cf840a42fa0a8c4db220d01b60a881cf0f161e240368a97120901b60e7895900da1fb42e285130a42256a0e7c44702a2073c745806d0fda145428482a1017a13643788ae1226a1c644d34509888e073c0a88e8b00da1fb428a81eb0a12269c2e289a9013218ec4ce86550e521bdc85a8499131914260e7806d0ba605440f587ed0a120c6c1ad80c10b922d9464d8cad162a0d647ec8b1311cd1426186834d0875111e0a888df039d10ee1ad907087b305ec0d2408582b602120e7c1cf02a220341ec81cf00da05443f682a1089e02f4587813f0876168451f443b836214542e290bb03910f660e7918b02a1) (ReplayFast.packedGroup 6 0x305c6cf84791b61287e2e389e90ca2386c09849f18a0e171c8a78e0493df142c584471b89e212ac38d49e98b8e03042258f5293c3216c8338abc864f051c19349d3826206c432f41df83be0784255894e9397142c8bc84411fad252e2e580c10a2e14ac37886cf0e423e347f5416d827e057c7d8816d00d924fe28b893e91bf3f148bc47fd8a161ff48bc451382c20e3e266838e88532c7401e88de85cb257485e85cd1c0a252c4a182e500d90a86289842881e303c415084b903c126ee0d583531ce926a67e2882a933f06a40d88fff1311265e17a8c76931f0dbc64d498d8a32442249fc6af0de22b84390893e92af45f407440bf84fe02fa499c1471699249631d8647126d2456036861f0d210c96323832491e329f414944db89b6290a384cf630e11176e2ed83a1084523a67ea88ee84f30a6c05d8be104f22d5a470c2db0b49237e2c290d6815f02bc84c43d5a00e0f5245ac5d9148121d673391730cb1219625b8e4487d70dfc367872107d5195e2ee84450cad21462e283f490131c841fa45a18a1e1682400c00115ed1fb60b884c91e611f7620f84608f7b03f40f647ab9aa6301c23c8d5c8ed3099c5d9475d86f60df449246e9951a2adc1388a5e84572d2c5d8847917750436113822b1b8d00ae0158b17172604346c746d796960adc5cf46c58962068a35cd1bf16b9170e2e18d911af6091458b46a9800a003c063405981523f0a02ac05500b11a7e27886b8821f013408745158a2a01b234cc4cf09a638e233dc4ef1ead11ae2b78e4c88ab11542354653a0c20aaa314c6291bba0ee4596462987660ed459845c98b92338c15b8bf68b930ad41608c1e897b11b425e41118b921fb2015c1110055078e79481e2822304440858bb28c370d0430382b0828b051412d43e587ca2462087c02300e500ae56f810f0055170e2e18b31047e371a2e1c24304822c9a2b0c2731bc914c662482731949132e0fd8e25230d0f0e1e18e3a898b115c2624169814605a402887bc898b112c2288874889311244404381929a0e044a243f58a2640d21ddc5c70b9228ba1c4c53d0a92173a184c5bb0c990c0e0008be884f3279c891416b80d2132c366868b077503e60008ca4812331e45ae82711891006e097801b01f227e44fb863b0a2e02444f8814710561e24394816b10cd024609780f913ee145c4fc863b012204fc181882b0e5205ae34a827902d50c0e09f878910cd024600d812f01f227dc4fc863b10561ca433d8303012209e613c81e906be0dca181c51710ce02ec14d867713d216344f0806911bd09e618c8700828b00d47b040f9825e006c0a280f90306059c1c44139a2e6267a07cc303003604bc0c180f90272174c7448ca516ba171c49941398d3a45a46248c7904ca09cc6349165194903e600d818306060e1c267812f06d203e42e98e8907ea0f243d2853d0c363b0c02190b91cfa2ca475e40f984f207a41b8801b03060c0c8a084eb025e1cdc34e916907ea047c2218139100a18a4317825b01f20c1458f4303803605140978c130606174c615827304ea09a45fb8b4b20d2301a181c01b028a04bc5f38371184a0c24609827903d2133c34e8f8705de0844305862f17ee03e4138825b023e2d2a13cc01b028a04bc0c1827902ce01b42628303112909e600d8145025e060c13c83871e9214c45ae80bb1012225434e85c722d232948b291be8a630e1c7a4837107ea186c34e85d310122bac1e48bbb00860ae40b18139173d0fd68b483ab879245947f24279982609e40658809169509e63818ec317ee09e4138840f16950e265f383710a610c0e14d8c1284f32fdc6158273182505ae7808978825f04bc048836f069e04bc0dc89f913ee18ec415871f1cce1c141c489ee81f3274c4b589d5035603e2097c01b06da0c1400d8183025e059c0a28864825f006c182801b028a060c1b7836d17ca31dc0978009027232240b58c4704e6099415e8c9b18ce32740fcc5b31e7105ae7618fc921d21fcc64d8e8902a309d45ad412f98ee2f942e18163188e00f41388b5a81f33a74374401b803603e4465918b003602464c68978803703e40a881f90036024409786c50fba3c1c329412f8636135c0f5816b025e080418d830319d107e600d834e835f22441048043033905ae7fe89ba82a3255c00dc0f902a20c6c00d843a825f414c4488b1b1351006e0a880f901220c6c26b81eb035e09e458987df011e032400d84b1096a05dc0b5904b001a010c1ba812f1f1603cc13f862f0b46169c230874104da45841fa84050a060cbc58341af8636135c0f582791626023c7b781af05b607d20d7ce8b04f20c6c3ef81f909ae032425c808f075605ec12d82170b460d6c589815702ba07ac1ac8f07102228ac3408e2507be097c0d743ab9626055c0ae81eb13561eb431d8627145620ac38f8e670e0a19644cf85d9203e2c8a13cc31b1d162a7413c835906ca0eac261cf0713a50eae100830319d509e64b583031395054607c81510121076e8a885dd11e1054647c85170b8e14840a841af92260d2c7c182ac82a3408445a40f98122054434c8561012203e434f89aa81f30544065856101f2214407c89970b96174c35441518ac202440d78151112906be0d781ab0eb906be2b081db10a23a2c0d741db8ed2158404881db01f225e20edc0bb0c76145c0ed806d029e))))) (q (q (q (ReplayFast.packedGroup 6 0x706220844b08a223bc44588831f9621ea0d3c75d163a038a070c39501c20f1a0bec5d91451038620c80e1127e23f2070c6af0df619f437886cf0dde399c22b835f010e44bc0dc830f0a1a24fc3ba829b0176044c08a80d100c605f47a284b902fe0384270863921ee284c1a4834711d6098415381cf117e069c471838b2022166c2aa40e18c4e1c1432c88f30bb210d41eb83db21ee23aa012c04b0a1a07040e3802501c110661af882f106218ec47786270e3e1ca473386f70e0a3d2c41485d901fa408c21b81d4878f0e5420c84570cc60f1a20cc82f10621ff441143c7927e236a1cac35f03d20e521d8c30f010e04fc0a382f30c3e01b21cac08715690626305861f031201b21c7c0e90de21c844ab893f11de21ca1a6c3db08b2385c76a8418864b130428682e4863f11a40a385110dc20ec40c342e59cd22cba170c909028e22da12ec395126d06860bc81a11cf50786206810883bf240c4e688a082df0de476540bf898211fa043c0bf010e05bc1a68a1682df02fc043895d02de23e4522835503be26ac0d886471e99077e408880f152d05be05f8087148a189c0b78ecd135505be05f8087148a0d544ae81b1165e1cc475a832504ba0dbc05f808706be05bc44a829b0f0505be05f80871022203c1ea870101de06dc10289130b0a2c72043c0bf02de021c1a68a18810f05bc05f808712be1904409881510561c7c7168a971ed226b2043c16f017e23ec320831f12be021c4d6882b0e3e38b486f908e810f05bc05f895f0a2e171c47d914b061e02fc4af87290d2a28b444b81e9102620541b2808701c505be1a6816f017e077c0f089351e0e261a0f0c94d00da143c47489072192452a0efc34d02de18ec05f81df11b224d44c3851711de06ac394911f0d2a280c77389150389077e0b780bf11d22b2c483416f82de079c1a68179017e2c3c1e6815b05c2077c8c5835f1fee18542a380fd00ca1a6c2a0854d0b9e0d5435d41df926a23bc59d81de82df0d34293863b017e05bc46c89350a2e171c0f0886f05361e2433b876b103e04fc0a38a03035201b428c846d219e239a0f0c34d11de1c7c73381e903bf18ec31387051e9622d450540878e0203bc043416f817e077c0f0835f06de1e3c3c6816e83c318ec47781b10e521dac88f8695105a220478486f90d21077e0f481de82df05bc1ea41df91d20d9405f878d0f1e038c0b7c005000e2cbc39887212296141428784d900d9021e0db8087085102fe0b780bf069a0f1c4a6806d0982077c4b08a1b135e0d4c0ba81d10aca04fc22b845111323ab451241df817e05bc1e3894d00da13041a681df126e38a44c441df929a01b428384c103be125c48441df8c8e3bd45e487b10f6a214c0f580850c4e0d540aa8cb70e5a407c4c884370cd505be05f83c7069a05bc4b08a1b1792462c44c416f817e0f1c186817903ce2bc4036834d02de3fdc07e80d10d8628320b7c17903ce05bc1af81e101fa0344361895282df05e40f38bc906be078406886c302de06b607e888a817f0f1c1a680bf035a0d340ef89371312236c286901b03561bc4570910b026228120efc1dd114e24248d682e483bb14340d88ef5116e1be407486f115c2137c0e28691133102fe1e3834d017e06b64b088fd1436143437c84c91f2a06c426f81c50d2228ca05fc1cd078e0d340ee893711b603a437886fb15c219f41af838f00da187c1a689370a1a1f8c3f0836f07aa06b4255816103be123405f8041008e161a1c7c1470cbe07044cf80bb10e106b67fd81e1035a21c20eec6d300da187c1af836f03ba12ac2c78ef90f221e4c59783d50e6a05841c786f70b9a250a2c7c8a70ee21dd428683d50ffe282422588ea83bb0dbc1af834d0b1e077427886d300da187c2678e7d1d060b840b085470b0e41343c3447f828e251220ac50b13e220ac03687290c3e1bdc35541b5836a10521e3c777069a0f1c20a834d0a161e0423f89028f030d34216894d00da130431d850b0c4e38a4477871f0e52399c37b87050cb214a481f89830bb225fc7c88980885b23bc38f87291c5a1bdc77d80e9115910562858939131606ac2e3893f13d221cc503813111ba07ac0b68f7b1d5a26fc4ff8299215d0f1e1a681b50c760d3428584150efe1e0431385c7206a1c7c3948e670dee1c1432c852912620d7c2ec892d0d3603f41e388a11c0220da20ac63b069a142c31388d102f2079c1e68b0f129a04fc03684c111de1c7c3948e670dee1b7432c885b207e11ec1af87f50bb210dc1bf81e109e213fc21681170d3610543e948d18c4e18ec28588ef127e1c7c3948e670dee1c1432c852901d223542ec88d11046117451841b58a161f9c3f589390b8e24fc43981b511ba03a43788ae10e42235c32a8651140e1fbc76b41318356406c3788ae11dce3ec409f8fe902611dde3bb87fd965e45ec39846f98c16187c37c806c8c4b1a4431247778eee1ff44a686cb00d925361b7803a8ffb1ff4485832911511ff63208957135222e23f7c60b0d211dde3bb81e7007601b426087ef0f2a1e5c3fe81b510851fbe0f3803b0fde01b24a2d19721fd1dde2858777115245e4264872908e21ff44e586f7129a210c4aa852907b63a1c4a2477786ca0dbc0d889570eee1de449f86cb13d220c403688ed01c6133c5044a3191aa38544684a2f909228ae49f89889447) (q (ReplayFast.packedGroup 6 0x1c8457081ab010e235c4158a1f1f6a3ec431c860b11da04fc1ef82ed05e60a9c152838f203a0be41258ad1078b0984146438f9c6a230414c832286ef0c8c6ef82671f7a354a193c37d00ca1de43ae907708b63d6c288425d861e02fc043843b04b90c96294852b1326110486089a2853f07f40fb83c684bb01b426080110a1a147412e89af05c222dc2968627031205cc76986ef0de21bcc4b686d90d16144418f837f0fae264212ec06d09820044286852d0de22b84390832704b9013e260850d0a5a1bc436c85110de61a2c0a38173030e00a476986ef1cce11a428e8627063e1964370857f009e01cc33885dd06ed097647788b8825304a44d741dd802222dc1fd897a825705c418f40e79f7220c205fc06d017e039c09581551f6e27720aace7100d904ae07380bf00da1304008897113163efc4c441299ffa25ea073c0bf00da3e9c03680e700220f144be40e7864a01b205fc06d0982004405f80e7025221247148872825307ac0aa8085061e021c008812b131606ac0948e748257135c0f587d9098238a4008850d0f3e26243d0801f02561bbc73383ed06e504ae2958529088225fc860898281cf02fc03681dd01ce1b2c44c40e789ae0c3c03681eb010a1f640aa8fa700da130400887b7135e1ee4238899b088609744d180e708b604aa12ec4c113950776369806c82530d4483840bf80da130400880bf03ba0e3c70286ef0de21bcc71686d90d160a7c4c488db04ba05c479985111f5a061c06880b700c604a422d845d21f10a7e036829f071f00443658e050de22b841c780111dea135445b41dd80da130400886150cd6077432089890cef38a450d4641802238143788ae1098211a404c898b11ba06ac0a38ed72351185603684c108d200440d8861503ba38148d486f10c8e1904570838f935e450c47e40bf817e208c1c78870817f004405f882f10a622641ab8ee2817f004405f881d1cde20c20eec06d002219dc0ee88d31f72260233bc06d03ba0044286829f131204c446d429f836a004421641dd9c0a1bc43908ae10dde1adc260801109aa0a7c0ee88fc853f06c4187850d0c8225147e98f1d0caa04fc305829f05d919ae70286f10e42185450788ef1419185626a86cb11e5056e0ad861480c30eb40304663829e1fda1f6c3511ee9053628683ec8287050c0a6431582be0c5430f86890d0e38ec179465f8de21aba327c1fd03ee0baa2d0c52908a2165c89943d586da1d320bcc50d08a62d1c373402586be0f52008c35f004a2c3c09f817920aa06a42868ae90d5d0016002801102c50e9e2f18da482f3009458783cd006e3a2c0f385a102f20d7c7fb900701ea193c39f41798b42009458783cd006e04fc18d8e8b03ce05e40aa8af100da13041d380f51fed193e3ab8ffd0e8516868c58024874f07dc2a887570ea2166c08ac60b0b4103be31583a681c30dc412d4025822a132407486f30d163944327811501de038443480e913f61f243e286fb0cfa1bc457081cd0049193e49f811501d21bcc34584c91ca2045407486f10e4203bc07088ef10d5188e79189e4883311b43114115883203bc41787730ede23f40e686af0de21bec570867d004b115c05d829b0226009408a4419927e03bc20c449193a221421e2c14f0d7d0a866558c8f05ea32620d3c2a1092211c2077c1e91cca03bc07486f30d1613240f480e11ca20f144fd89dd0f9e069a1e2c0e90de61a2c2648e510dde399c77c862713b63d2c2ec85dd148227620d3c169017e01b2077c1e91cca07a4070835f01de1bb40d38437078a23f446e88cf0ef2193a1e2c0e10a1a197c7fe88db0ec618ec0b483c500d9197e31381e90dda0d7c07781a7086e1d84461816906aa191c389806c8c9f2f2c0b4806c8c330c1c4eb4615840a0bca0b4c1e906be3fec38d8ffe820b04140b4420f84ea083a2cdc08720c1163e04390b28b131d74812456d810e20f218ec31d14e511560808454825f021c097456586ca28da2aacb190d51151e04390c489d3021c70944df810e41d2178c08705e10bb604382ec85e7021c17942eb810e0baa174c08705d10d3e043834e892f021c30c447f810e1f4222cc4e9023510a60438e428237021c08d42f9810e193a0b1c2f902c5073e25789588017002c0e741b786be06da1ebc01714b10f1e043878a8753021c5274393810e2a721c5c4dd0ad909361618968841f1ea438b42038c5616220e0c3170fbd06b67f18a5a82ff0acc10740e1810e0d7c0e081b9071644bc0d6845701c203a437a870d0df619f418781890536044c0688f45095612ec0bf86370b2617ec2ec880b052a2a640e2c4a115a218da0e0c1ad038224fc5e48a1a838306b422b80e101d21bec33e835f0a1a0c3c0c481c11df21f8c14d80bb02261f8408a80d10e3a018c03489bd13fa39142d384bb04b60ea43ea41c1932a03820d6c39501c206b444c875b0eae03a4378872115c20d7c043838f11ae20ac2e381b9110a139431c8ed70ca23ed41a3813f0c1601b41528e850a32123c2558393049903d607e806501e906b6070808706be0e540e281b9071644bc07486f10e42070437788ef035a3d1425584bb0ea60c3c0c486370942164c568820310bd0e2e3258f9e840703a437a870d1da643b43488882835b034410181ac838b03a43788ae10a1a0e3c43881b109be274c0e290791105) (ReplayFast.packedGroup 6 0x27fc22b86af05c6131c0ba86f10de63cc42128ae10e421b3406b80d3141e3ec40e38419027e052c0a08103129e1c0c305837f13de19441df863d0c7e1704001406b81aa02bc03580f79e0e277206dcc45056e311a06ac0af0d420182057c011015e28ac03040af80d600440948061009e197c57087211e12241478e406b809e1a1c05780610202004428681ed01aa236c4c484c901d23b8c0b886f306a23cc436680d101b628341ed8e170a8e27f403589bc81ab02bc030804f0022143430f8fe9090e1fcc09f837f01ee051c77a86e708a6035447e40f7916e264407b80fa815f013c343801100c20f8c027850d0c3e3fa424387f3027e0dfc0578113026204ae78388dc822722b44bf8e0101ef115c06ac16b0de502be02784cf002203540578f09098e1a34457849f11c9036600888ad199225c206ad0c70e46251205fc2751b1d02be26489450fde431a030c04f0d3a14641a78061017e06ac0578a1b0fce1fac43985c7036a277405c88dd0636184c0f586fd194a459435c40af809e018405f834f01aa036446f85190c26267418d84cf1032226440b89fb03d61f6437e817f10061ae41ba8157015d036602780d501b211bc4c240d981b2051c47e89fb08a2319206cc50d22f2255c394910f11c903561f1850d0d0e187c7f48131090e04fc47e88e5098e251205fc0110a1a262c4d788550f6e45e44ab872911721bdc024852913250186030804f017e163409f8a1c817f06ac7468ef5210a27f205cc6e301d1018602780110a1a018442489890f3e23bc39486f701d214a4456804912fd0186030804f0022143405c80bf03d6214c477846f0e52443c42540bf809e02e418d834f0d3a00447fe85190c26211c3ce879b0dfa0eaa05cc0110a1a0774477895708de1ca488788ae80c3013c343861f090e3fa409f80611dea0f8c286813111b618ec20a406180220184008850d14a62b8434b86f10e5645e407d4061931222b44bf863b0b8e13240c5404f80da143403084c1009e14b43788ae10cc5018603080bf002225ec03684c10a1a40ec4fd406181aa06ac09580b906b602fc7bf804f00da1304286852d0dde38b40aa881902ea3cc47ce80d1147a03644eb854700c2053c29280870cce0d6c5098681003e13bc27e864b04be02d414980b70bbe3eb430e8ea7027e13a206cc04f017e05e45128e170c2228ca06ac0bf002226bc00880bf00da013c09580b901aa2684260850d0a5a1bbc73386270f6a0d6c7bf808701b225b42a3814f00c2284c858863904be03dc15140d9802202fc036804f01aa26840bc899100da1304286804f0a5a1bec33e80bf0022115c080811301a2385c2e980cb21c2266206ac4c10a1a14b437a870d0de21b6457086ef1cce1b5422b80110f661ebc2ee86c30e0a04cc06c80d509ca1384322864308460e8414d85f90bf6156429b81430d8211ec1c181c280d7115c14e806b0b2e16841ce83bc82b73a3c0e2414f861a08140ad808b0c5e03820a3cef5144902e60a78147017201b42608676828f051c05c414f82da02e20a3c9bb00d904ae0a7806d1c0a13040278147025605b6036804f1c0a1bc457084e6828f1bcc34586f115c21bbc71681ab028e05c47998cc31e15053e008804f020207b403680bf05c209e205fc93f009d02e6036804f0982143429686f115c20404008850d145a28ba027c06d017e3edc03680bf009e02e4260850d207621aa05fc06d01720044027884710aa13047df8852809f013c0368fb7017d04ae71488fc817f02fc036804f1c0a1bc457081ab0172130409581eb063638a44fd87cf0f9a3ec44f4813f13da3dc40ce83df02ee3ada095c06d009e3814379868b0de21b6437780b90982143428e8e710912233c375847b1dc605c480783070c160dfc0c3830105fa26dc031812b0c4503ee2948990809f02e403684c10022143402781eb063603ec3db897d135e053c3078e5b08fa139436f86d90db61a5c3788725039214ac81f8529064a194405b84371336264c040841681f707ac008850d01f625ec0a7862702da138c2728dcd134212644c885291e561bbc43a899882db0044286816d134203cc24c89910a523cac378899915c2116c88081c882db004428686c30882034442d86ef0de21b547338ae1026607244c880b70f8103ee0f584c1002214347df863b11de1c7c3948e670dee1c142948977093225ca027c4c10022143407d852d0bfa1bcc345804f1ca225ea027c63b009d03ee008848912fa40144d7406181f60182073c0870bad037601c803705e501f61ad808705da13a417982a7054a0814509901f00fa085417c8295051a160c7d040b9831201b4260825d017238a444c40b980da0624702829f0de202e446b8884817301b4260818904ba1434702829f02ea3cc406887590eaa0c3c07386f10e422b8437786d50356021c234851d0b8e20ac50f816d1f6216ac0e384e10c7a182c30682f308f202e406e888d1c2e38e41bb40dd888203742ed8142853f39c412e40e7898238a4073425d8022214c0088855098214344a3852c8313097418780bf010e01b414f843b1c0a1bbc71681751f361bcc34586f10db21304286851d207623f40c485111f9e0dfc30c82fd0fae0c7c512429f861e02fc043843b04ba02fc03684c1061e0d6c0aa81751e62034470286f10db20c9c28684c1053e))) (q (ReplayFast.packedGroup 6 0x10dc1bd837d086a17641bc82e105a618dc246859300da053c153804f0e761e4c14d89e0854f204415385c70f7d0b862a5853f002a007400c800d058e42642e7808704460d7c063817506f2405475e867b20b6429c03682e1009e0b9c499876c85c31cec8708784858f152c29f85cf001a006406381d08447003400c80c7058e07442a58222858f05d42a5853f05c2173c16342e1803200342a591a702ea14fc108820d03da151a163c00d0032031c0f6838483a3003429f87a504da021c108417586360b8c163800d0a9e007400c801505c21e4c4088753009e004405d803b216220645ad82ad0f9605d41ac8b59056e0742170c2f105c60b1c006854b0a7e173c17e82e1010e08441c242e1801a14fc1e482e104210bf62a5853f0b9e0044745874f069e02ec2e38bb685e30b8c2a5853f0e76173c59542e383ce0b1c006854b0a7e0b8410882cb8b9e0b2a170c7bb06f21a24036814f05c2013c260903b0ef50b863d6878f1e0e2042165c36f07910b1e0068019018d0a9e3138814854b317462d82b5187d029608c80a51e923f0c17842a3800232946348a2118f10a7e1ee85b108250a7618b84d1012a096c7618613202238248ad83cf01920e94241889284f3142c86141dd83ba086212ed08d212e294419a8e56847308e46d08da90bca36aa11cc2390bde17a46d74239874e368a10ccc290bda17cc6fb41dd8bd617d46fa41d5857a311a0dac3710369070e0e1892a839321fc2b483d0838b03cc14941c38c7627c20dac53107a906c651c8d7a834f0f2472983a280bb0b4c02e418b9d861cf20c4c69d11e9061e00d892682ff14a481f893a82f30d541a9890a82e31464299416f889624ba0b6ca17148a191c4d583570f4e19748b98a3a81e703cc406416b9de624b20b0c5211151056e22a84c5089221e20aac59d22cd053e3cb804f10290536495801113f102362cf825b0d0a02320a5c843009e225a0a3c60f02921d7a0a1c851114611c20a0c5a70d060c7404a90f1202104c64fd89cd12f504ae494804f13ed04a65fb8cf708f233fa089c0951b3a2ab40ce410386b22402080c07f07b103ee495903b120103de07b84b9075a16da07bcb23086a13fc0f140ef89a603ba075c12f06e503961af844700060f9206cc4a70972069206bc00300350356027801a816b02d448b40d39522299423c8a94817b14f415640b992c224244e688a6816b246c44e89cd11fd02be4ea896b0986245a031c44108ae20ea022c003008a013c186835b00c50186179806105d9018e7bf815f010e187c2458689062a144c27783790ff6284a022c30f00060d6c008804503da151c05c8063013e013c2668087008a143430f8487016a02bc09f868f076102e6008804503da000c1ad8547010e004402281ed009e1434267861f017202d47f4869d1412121c09f820d15e63ec46248ae10de202f411c8c94817b14a445d40b5802207b405a40b9810e143405c83e3026102e605c8307192902e6286901b0de22b8426485631296139c7838884808b0c3c02240b58ba61a4c65240af899205c4748901a80bb0b4450a848c808b000c043866706b6013c00884cf0c3e017402280b904c202bc75e82eb1cfa081c1bc815a815f0d6c04386670172098430f84cf054e0a9422c861b067e02bc1bc8181091a18b416540af810e199c1ad807d15a20b2a022c61f099e021c1ad83730cce0854022828104be098413f880b038a3b2c2748e8e808b085410b861f099e021c81483431cfa3a0c15382a508b20b441bc8045203e3b2c4d3868114263d4427e825b023e02d202ec61f099e021c02e8ebd1b320baa02ec05d0172097c30f84cf010e0a9c1528459067e01841798161015e146439b869d039e256c80f87f90c6d02be2e980ae8173187c267808720520a3473e8e8301d603940b7405d8c3e133c02e828104be098413f880b01723fa4504869d02b208647d9856c8173187c26780870ba602e475e82eb0ada0e343b340b984be187c267808700c20bcc057ce5907910186168868e80bb187c267808708da40a41a18e7d1d060a9422c8379008a38d480f82930b1629b402e80610d3a3a3c04cc5ad074501862e985910791000e00180110a1a018404c898914360dac502409980c2013c2678003017a02e402780110a1a02bc4c0898b029a18ec2e28099109219544c181eb0e521bdc24c852912fd02be7838a07089617140ea86f115c21c847d886510c1602ba05cc0d9035603dc05c812a817b0184001804f0022034c01d868903d60dfc06a8f07130202f442440d5940e21cc05ec44b0b8a1abc05e83ee81a7018400880d3085a262a069c061000604ac07486f11e0e235c50340af827e0fac246406b88961242030c0030a1a01840358ef514663da471686ef10d901ae0308011135e000c4cc850d08961ffa030c0610d42000c0308ef5009e02bc03580d303d600ec32d8e5d13d9034e32d8884815f0ca4030406b8cb623b2030c1b1000600440308611058e266a030c003002202bc06983fb00c201ac0d880111ffa266c42a81a708e2268c26384991325034e00889750e9625f2057c04f0022255c030803b00d707ac426874b10a90186008865b1161000e06a80af00c2143400191771435000e03580d5015e018402780030b1a121c09f860b0cca197a001c4cf0356143478387e90fca) (q (ReplayFast.packedGroup 6 0x21c08a829f1bfa0cbc0dd805b007a058c6db405b801a021c7d18093022a127414d8293051e034408b805b033a110c410883510ce1fb4423412f809e04ba12ac5af0a76024c207841106ca0dbc43f8389010e125c8b19181000a13d416a834a83b3159c019823b07661a9c2af4005801a00f428c8115134e36dc6fe800482a3404c28f81d91c15030600681150e820304167895b02a209541358267150d09564b78a5681832c3415d8741056a0adc0604253951e10f20fac8bd051d056e59482ad180a303400482c31fb62fba0a8ca5d150a09c454f40c197de02561338b40812709ec12a836f00d6021c0ef8ec30182024c0fa89630a7a0544349831716520d9412980010382056c04a90a082b7056c233866904ea2ef45d482f51741054603583050126060c0438e8904aa0dbc1b6810582a231da049c09300da030418c827b04aa0dbc035808703be3b0c2e9834f054e1a4c0ce80951626032c0ad8467020a0cb419582a0854f0524182885920d20a9a049c27b04aa0dbc035808703be3b0c165834f060a0004834832d06da024c64482e1857e3272060c36d01810b2e24684d10d2504160828a63029e11e4533410584d209bc3a240c183be021c12a836f035e1a4c1b7808703be06bc1048429226e09ec12a806b00021b440608104841f0b2c17082b7041e3002170ca8316fd0b2e443826904de0adc5c7427b84f60d3a153cc1104ea2d2213dc00d06de09540ef8087118a3f848da8039000e11d408a80090f861a4c03583bb060a0db42e9879906ca05cc291862f04b209fc80985c70171049e3cc8277056e049a088c11104f636d415f8dd6853b021c3d1427b82220b1415b8dc484ef35d45d182671a8909561b785d306da095464d41c186ea09fc0e04255869e0dbc03581df0ba6021c12a88c51fc247145f4832d056e324212ac34f06de01ac2e98cb9058a0ae45f48c9104a60cb48e2425383be258c364836d06de021c0658b151d12023c7b784d10c6d07fe15b8ba2824f221c6054111987a308415c8c26820b044418280928183133c3834093887a09d4608406b8ba6021c81b836f1906174c0ef808703fe0dbc1b6806b020a024c09382530181049e1b7808721e50306043903703be174c45e89631636070486b88c70182227a082c36f06da021c81b8bc504a6258c86b819d04ed01ae2e981ff06de47142e981ff00d60dbc043903716c9024e14d808710c6030441a406b810e17d42c9829b0ba6077c0ff836f206e124c65882870126219c42b886300d621aa049cbcd010e049c1d48a8901263184230841f020907fe006836506de021c12a903903be10a42d2856f007e02dc81b81ff022a0a9c4f589fb08960a7437786f11c5a1ac4367827b07e2215c271806501c623344bd83591dfd0a76043844b0a5240fc42d89e3099227cc14e88cc854f021c81c81df085223142d283190ade02dc81b8ec303fe0a9c4f690350e521c9c37b86b30a5209ec4ef829b1e42024c43142a7801a021c81c81df0b4a14f401f9037022a112c1a78aaf0b2241a434082ad069613bc31c86550e521bdc81f885b097e062c036425583be10a4043831906de0d94075892683bf174c0f285d303be0db412a836f059602dc04390371d1209dc6ea8aa10f0d09de04388cb113e231c466844b071627a212ac1df0ba60db40439037131d077e2e9834f03be095413b831b10c208841b782a684ef0db413b425583be174c1808255019607ac165c787054f2704550819c83bf174c1b783850ba60d3c1b682cb03be0cb4153836f010e3a245ee82b718890b2e2e982c786de1e1a153c34f0ba621840ef836f188d09de84f81df865a077a12ac5d303c9044634981490221077e0ef89c104aa0a9c13b850917210a9e6ba82b51b0909561388a4c83bf1c5415d41d1810e17fc7358fda835b077c49c41a996162c320c0c31103021104222888083030c4443e8457144d05d6685827516f1053e69d8b8681eb1b9407a4125835a3fb466f4115822a0dbc0fd81f70f0e15342a085ce822b15340fd81f70a82173c1d1407b89de405a03cc00d03f63f02009c01300f6003c0ce4065863624a403289b503d6462c4fb897b00060d6c5a289fa80cb2c4c047801d03d601e476190e9117a42844f18065000232bc4004079811e096c58981eb0f8e24a4007806500f210ec06b4079801a2c4c0f587c7069e04ac1ad815702ba07142c3878708862cd2032c00d1626023c00e81eb0f8e09fc1ba89c10dfa04aa007c00d001e001200ec25922d6095200cc59b0ada21dc106401583ce0034587831b027e005401d806d09822a5c3ca864f022a1e4200ac00d1d160064006801d079a2c3c01b801500f206a43fa401d801a1e5454b40198efe2a5a00ac77d004900362a5853f02ea174482e82230032152c29f81750ba241740e8806506f60df42a9800d029e0074079843505021d7400a90990842469c292820d04220c641ba8547024a0964319862d0301088e1e481e586de0e120bac14f00ca116c2a9800d003a03cc3ae414f801a00640638065003a005411180fd06be0b1c84c9013029e152c29f82ca829f088c03280fd06be005400e8019001a0b1c84c8f45095606e40ba83790a7e08440a781650cc213bc0f2414f8a7e00341088015003a00641639099061e088c03280fd06be3d1425d84ab0eba) (ReplayFast.packedGroup 6 0x4c076816d21a203cc1ab80a10cba17640ed40f38356236447787290d2a3b9a076c1ab0e622b843908ee711de23e2046c01d126a249404683570f4e19748b98950811b24d40d9835700264614452401d811a03b4079801d00d903ce4ae85c712be18ec00988a5028e0e5449340ed920e0236076808d135903b604689ab11de1c7c733863b0c4e3d2c3828138811b0e5400d400d801a0232075c00d01ed0096006802480fb003403e40e5801a132a071c00d1165036600681e281af003407640d3801a1362064c00d039d002e006800a8183003474740ab801a4072047c00d05f102160068a1280f300348b04077801a2842035c00d15a10196006868080b700340714049801a187201dc00d1c49007e006801e803b00340b44013801a00ec18b81eb003a0d3c1b9808f01b2468426b8535020205dc024801301ae021403b80f3222e007c0a0812d015611840608434802700ec18b81eb003a0d3c1b980490026257c49a89490e962572024c00d0076023c0f5853502ee0c5c26b8101234201242218085222d004e01d831703d6004c00e834f06e60d4402d807700ca247449581431241016e01d81eb062e00741a7837306a22c4c09f806d0282468c260817f0de21b64390847b221a0e048bc863b02d5007600680130076023c8d08317162607ac26b8535020205dc21d806b0886016c0ae911680270034159803b062e07ac009808f1626468400e8093000a0d3c1ef80790382110c0bb853480f301e40bb914480f3003400f84431551007601d8317011e2c4c159801d03d60dcc13e828906ea00ec18b81eb06e60acc0478f6f09ae238402485d307450126006803b062e07ac009808f162600748d080c902ee0a24221837480770c6c006807903d6039407584d1022a068408980490076244448c891b122e23fc263845101a500ee0f580eb021a00ec00d410d81d60394089800d0006045408681eb0dfa10ec090c005070903ae07281eb0242013c075412180da01e448c891b0b8e143c48b80150a4223fa072c35b00f20392089c09320e1043626881eb035e02140af80610c420832069c3590c4e09e2060c09303d60dcc14285d3012607ac07c4079863601e2040ccfb0ac2364203cc21d03d601e41b98081035e0214106853b0aea15bc060811301a62b6c0868d911a2a08bc2b240ff9b0a03fc6d4410d821a048469782411a5104861348d0c81a7034c3d24113846204843d28aeb050a044c12082271a5e179c69841139b2208bc68a40ff845e3472060c079010208740f581af010a083429c856f1496170a040c1eb00f20dcc07f83a3079202a48d3853b0a8602a40fd821d04fa087c2d483d11d7202040ce80c11cb103fe2e9887f03d6087426b87d90436087c74081c90ad21bfc2d4854d0b6606941488089022501e6006821d072601e4549821f03d6021c08a81df069e004c26b805f043618ac10183df0dfa267425e8177134901e6006808703d608741c981df022a0014009834f0c5e01e47b88f8702ee016c2218201024901e600681eb0c5e08741c9808703be0454002801315322a04097846d0fe6062437e899d02ae0f04136807901fd04be1a78005043a0e4c043805b0402049427b82990d490496136832d0d4a1d941104103820624aa089c17701e5036e141812c81a72b948d340c1897212ac78640b9817210e406d40b997c62f9415a8bdc806f00dc4dc8a94806f0ad41618ac8800b0dbc00280371d0216cc1b285870dfe021c0fa40959496087a01bc037000a0dbc0498087012a034c02d4095801a0d3c01b800506ca0dbc43f83890126021c08a85bf022602547618fdb0aea17fc0e880091c4a1c0c8b1806d0182141c156834b14de094c0dc81490172058444d40c192be25743a488a4812b0d3c0028365006e21fc1c48093010e025401791630182449a04ac741024a06a416282c31652056c04a8bf08183003412b8215010e045428c869d099e19fc71289a70d0212cc1a5863716520302089c037000a0dbc0498087025e034e28c84cf0316161a01bc00506de024c0438fbd0b663ce42e7869d069e0cb4097805b093a1a9409f816709ae18dc7b7803700da0a6414d80d31082070448c40d3810e183c8b687290dba2bbc0f989170226250202dc06d025e021c09581c3124d00ce0198bad057a2e72019c2b505862e92002c09308220ff400285b3068a395c1998f391d02003e2528637095e12cc7194005810e3e8c049840f08120dbc0028f391d02173c2ab800f01260f8c0198c7d188631fc63b805b183636b416081d880b709340ec8c808067024c1f1805b01a6099463680330bea352a019c265046600cc6048c0d049a0762019c033058207640f782d91ad1034e62785f518a1016e02d8d050bea340a02dc2651ac617d46b0400f800a173c043809306ca0dbc43f869d20962aac0b389e7026a451426b821b034a045c1464005810e024c207840908220dbc43f83890a7616b42d7805b069e003c24b862f22c646040028abf158617a4560400f801a16bc049841106de021c7d1805b069e045453880d3007a11fc6db8e33001e1a02069c40f0e0601b40698e33065e0d941b78783132e31d2069cabb158a29a202dc34f010e3e8c049840f06ca0dbc12a8a7100b611b4013847f00da0994069405b801a16bc04983fd082205442d6840f0812)))) (q (q (ReplayFast.packedGroup 6 0xf40944035840207bc0ef81e51fca07c40928a51006a073c0f28fe5040207bc0ef81f1024a29440fa820b1b6e37f40a1420b86e60d6c873420183ca07bc0ef8fe503ea07c40928a5104160dcc1008db70a02080c873833905d60a8a105c1f103d9080e0fa88e684030bcc15141ef861e07940f741f183e607c418782f283e307cc0f8836705d607947f2812514a2077c2e9820106720cdc719420183e20d9c0ef81f30712166a0f8c1f303e2079455a41ff8bd217d46ca41f183ca3f94009803d06e21b1c0ef81e51fca07c42e941f3802607940ef81f303be07947f2812903eb10442e941f39fca3a240b381f1881e1fca094cfe51eba3f94036839b06461eac132812883df0dc415141eb87120ab20f2c1df03c70db400241df858e0e8a0eec879009e20e20ecc4a71c55018e0ec8063088a25420edc563138e113c42e41d980c620fa0eac0d512190066131853b0a9200620e8d1870a05073e06580c70822029c47341cd8aea010c10641c98b8e27220cec5b3234d02f6104820b001202f201ac035007a06720e3c59922d1070e26080fa822b112c22b84510882248441a891f1d52248a03cc11500f101262a88048825f045409741bb899e0e5a0d8c3d518ed0056008801482bf181c0af408f81ce023a064c4b30191002e189800a835f11cc1eb41ab804e2adc1348ad28313097c00f417585a243a20afc3410611049e5468ad304e62ada024c0490941042e5998b1704e62bea04dcfe1010e3b0c04d81ab188245c4085815f0a92070c18088c501763ce4093834f06560bd4617415f82ea3082085c087035645c430085491882057c2bc84270136070c23a821d1d86231405d8fe1056e06240c281b11e7206bc13b8dbd158e042c1a783310a06146c1f187390c5e36fa0d8c1751ae906260c481ab810e3b0c7f087030125062604d91b5007231040dd8b2482bf021c7618fe102ea13b424085490a8a15e47f080871d86062404d81c30602231423a80bb024e057c317828103560adc61b81b1182d06ae6df81ab1ae906be0ff8b4c8137026c0e18301236a00e423a8e3f1fc202ec8da80070e1e16fc0e18301050211d412581ae813716fc0e18087118a02ec7f085791c32083a039c1f10d5a19cc02683b70136438403941c386da0dbc04388c50376041464d41c189461b120ddcfe1010e3b0c0bac0870ba60e243819162829f09a40ba814f171219d456e41b7849e224201bc033188a0dbc1f44033856a0b0c180803707d200cc55186a504e609946e28d471e360d1472b83331c6500ce15a82c3060235e41388032836729ac53b82b514e906be0d781b31b0a35d415b8c16836706cc0db82b71832178c60a41b79b06178c6c341b39aee178c6b941af835e179c2f88c391b820adc6e941af9ba206bc15b8c37036317ac61d41af9b7e06ae2f58dc28353181c32641a5834a090411d8cd6834b33ac11b8d7c82ff1fc40bf823d19a5068664e81d51911062e2028b3e8313180c8c0417f84861fc20bbc2c5060505b616d821082d316c42b985d481d311143848656817702ec04381868177021c05d8013013a05dc0b4816d009e14340d5817f13f603a43788ae10e42235c7d881c713da04fc05b85191f0e133c0c5860b21f607920bfc17702d2021c05d8013139a02720b6c0870176004c04e817702d2273449540bb810e02ec0b68928817705dc0b48087035602ec4358e8d10d102ee0bb81690356143404380bb038e1a347168efb127e27ea0bbc34f010e00440dc89291ffe05b641a829b0b8e0f54002881e827b04f400f416b898213244644169810e05ac0b4897482d7021c4be897b02d622ac4bc85cb07ea1ca437b80e9120105a6043897902d625f44bd863b0a1622ac2648169108e14b44f786f10c16240457086910fed05ae0438979002625ec423893f120105a60438979002622ac264897d0c76240439790fe82c737646a882691b15058617d8d2c82bf07dc2bc86310c5e012412c8039042105762ba8af480b707dc0f4835f004a016c0db415b82b6254421f894082b71144220893c82af17840a4415194c636c41378b9a829308e40ee85f1043104c66c58baf04ce3542030c13111990176267861f00c20bb417985a700b9051e27d84f50a02029c6db81439db606720a0c48d018904e635480c700ca02a41a4412f818218da092c027156e0994546411386461eac13486b51bbd043655883230456099c60384791aa5031603a806c80b7031402d41018572315207bc85d002220ca079c13b067e163c15440ed845a160203ac323045609d46158ddf08f237a2038c97906b227e2010cde119f209cc6c7401d81260e8c1e480a900262a8472c80cd004201040508119024601d400e8cf9179e2bec5fb8cf706e201c200ec0a107920e8c55080b7003a2bfc68380ed01e633c40c288cb0896231a079c3191362112c4d940ed99ba08fc1b88cf080eb02840768b3318562f5c6f08d931bbe0dc411a804b076a159c0d881ef151601d2076c27317a2304c6c68b171b1e1d34038c071030a06c2050cca5189209cc63c409d913e2334467801120610236275809c803b2dd47448bf88037004c00e88fb148a257c50c801b21a220ac37c86250e510076046801d014201b400d81ab1fd204fc0768a170a2e39b447740ed839a004c1ab86a311f2273c0b640a1839a) (q (ReplayFast.packedGroup 6 0x146402b8369004a149c0f4800f1fca103c7ae803d1b6e39f47c985011e75003e00285d3001e002a012c00b000a174c01a800f8fe616cc2e98519081e0fe420082d68017009400280010712002c02b8371001e00d47f281e913ce448c17982ac801f0dc4002887f0ba616cc00e815f1d0200dc1fe800e806f174c00086e9211a418c7638e27031600da02bc005071200040398373010e015c01a408786ba194a039c00500020d9c18781eb200e00d40af809114f606ba005c0050ba60004208800b0121015e1b983350ca5002e00285d3082200047f285b31d02418c20284ed10fe00941b48371001607a4039905f07e60d8402b4073800a0e24000833d05e60534095855b01aa034407e892301d220d2005c3710a0a00b400085d308220dc451a8fe50b663a04831838902ce1b1c06e800b031e02bc02780b4804b00142e98001004a141420885191fca01b42d98e8120c60c6c1c48a350ca60cd47458373005a064c12d818f015e013c26088ff2076246a016c06d00020cf4179818701aa070a012c001005a3f940af8001000a174c012802d211a1ba40c58ec700023f942d9908d0dd2315c43f906300af178401b402d800a00942e983fd005a395c0548341094a01cc71984b500ad01ce258805780263b6c7a4819f06e2068a016c5d30812103c012800114a200d4092829f1d1606a471940258026000427884ff0276007401a8fe503ce051c1868594803b140427a84fb09e20cfc0674005800206d400083a3000a0cd419f8341079202a40939097003a00f47a48e59002607843f986c6803b00040939097079200742768109091e01b4000833d05e633d41b9812b0b8e288c14d80d5020607a441a401d85e6000419e8cf506e6049c84b83c90a0614140c3801d0026079c26b80cb02063a14027401d830e0274264852d0dde399c00e892b1252040c31d86270e0a19640be8922803b013c0088f87003a07b2002c00107460f2472a85490ca500060128057000200940f2836d000a024c1b2836f005a0d3c1988333024211fc53f83f70176124c65a828104310096000836d000a0dbc012809b010e3b0c04980511e92004c034c7f302cd01461c381711389009604d80bb238a0144039400186da00141b6836f0176000402b80b8800302ec04d806900a200040124033911e00cc2f885e71bd900ce0198dea804b0094552406980d202245f682b71925022615c82c517c501ce039808904ea04145ac82b916cd02266488cb90572326a039cc87111231da037c36302d101a664482e117c90146196829c806717ac6f7402582ee32e200ac015120624d449c802502de014200ac935126e171c00a88a1099224e4012892f207e20243784025926a24e4012883708ae00cc4818051948e137426d4033804a20dc019892d127224d400a88a11c021bbc7338fcb126224943824025806624b449a877f002606b40f48089004900ce49c89350066004c45081ad00a224c4492839e80a307a41af80f0806720dc14d893508a2131c49c877f0b9a1bbc37986d51cce380c3458133120624c400a80fd06be3834450806902e6066c79f87330c2e243c48e8301027e163c7f48937040a01b44f085d901d5008e011806e805b014405d808706da0d3c0f18033065a015c4b185a501361e64016807280af0d3c19681e4806718bc0f1836d06de014405d80870066258c2d2811100ae09d40a781b080af015c21e403381760db401941518026059a028c6350ad615bc29e808701760144594803386de00cc0d080ba80a314f42b7856b010e02ec24e82ab055a014405d849d065a021c0f940518ade15a405d856b093a0cb44f3826c80630ecc0a485ef050e0a0460b8bd519ba3474018822500a215f48b7821281cb063c0bf40e380420e8c1e480a903f617cc2fa85ed0102379c04c8f0f0b0617841428ebd11ee038c17b80e4829f053c16282b71af1053e60d82b9181d01ce0a882c5110e300202bc057174a0adc5d64057858a0afc5ce402d810e3b0c04d80bb005a053c4438269160a2f045e38031058a1e640db8ae3017a2dec114807300ae2f1205ec2470179053e04d802d010e3b0c05d8b8b14c62d0c15f82c516fe1e640db80bd04a2091c0a7402d8176099c13a82b31ad6087460591690a7a1b24016879905722ca46a2402d9d8635940db802d162108761598ec31aca0b1415f8d4d1a8a06dc58880bd005b00b410e8251048e359c0398d0e845b16bc326422b9af60ae46b741fb83ee07ec1d142278492292a110c3c9034e27d4065421f8bea0c8a10cc2a505f619ba100c03f0401082e2e490f4813316e404c41b3906220bc2e381b3041620a4416882f0a161ca437b871f1cce18ec87f852f092a131c32c88250bb23e44413420b83661c7c7338f73105d06ce41790350a2e206a0a1c24b2129009e0138a5f04ce2ada04ac095031d04065da85eb177100de01b85f50bd6378a01bc1431b1d00ce0d98033020200da101cd550ed2363a100c211061608320ffc10d00d907d65678acd0b6107c6256820283df12bc2598202831f09140c7403583be079401a8fe50ba6102457e802f039f18bc0ff9064828717a46ca403583be079409281f114a2080401a8fe503de050c0e7856906d2279c06380a703ea37f410582f30326038429c820f9f261aa45f5420b900e439a0a1cfe503ea) (ReplayFast.packedGroup 6 0xbac4e2821e805f00041f980b11cae423437480b30a060e24116402982f2005200ec3690061002e00e800a80470b2405e401f800200c400f802300520a043d283a318c6378401781431bc900a6000803106d2376404d81611b91008e000801f1b260a6414d809b1b9200c46f3805b0bda37846318bb70792008c84583c3023a2ccc5eb80a3009600a469680ed0d5a19cc33c810f01be0ebc3ee402980020f242b7824b041a18cc31780430281007e000803106d237646c9809b003e1e941e480230052379c02d85ed0ade378422f8ea50002007c0118d93013600c41b48dd90f4a00a46f385ed15663782014c00100523722011c0010f4a00c41b48dd901363724011802985020582011c00107922edc6c982990536016c8458b330046092c45e883310ba03dc422804510bd008e0008d931bce17b46f0829b00620da414c809b1b9234b414a804d01da1ab4339810f00460ebc0c187bd08c9007e0008d9300620da46ec809b1b92007c6f385ed1bc2048c0148059013100a600083a301420a4a00fc00107c6364c14c803106d2007c6f285f51bc2048c20384030d52377c020842b17ae029c02c828d14da092459983e7076e00a404e40a7800200c41b48dd9013602646e440418002364c01883691bb237942fa8de10246026c6e48ad315aa010404cc00505ea36e2020c059007e3f0c7c980a70b6a23c200fc00100620da42c1801f0bc202642dc803f212a092c304828c803f164c2ec8031003e10dc0918407080617dc38587110e421bdc0008ddf1b260a6c319862f1bd239f4036814b08ee216c81a8894803f00046c9803106d2026c569801f09de13c420685191bbe01b43178de908f230ac01e8041034e3e4c02c871921290106000803d07b6004c06181191e821d1c363834708d6092c787828c803f00042aa83db00620da40fd809b0826010400f8013018604647a0842f1e7a129c25b862f01a640b40b680e2803f00041ed8413008207ec1a682211f263cf402c91d90b12122c00f4073800201cc6f440b78002414205ac0011fc202d40fc8fe480430004010803106d23af205ac0011fc215c40fc8af50b0a2bf400081ce815f00d4056c1e90061028601f8f92813b41cc083405582f601540d1409b86e200c2049c2b10a92098a048c0010f490236000808d163615bc106800700321e92047c0010189023600085a7011a38e4062408d8ade133c0dd805d0e0d022604b8eda810f05447a440839c1a07b2040c259042e096c103803b011d01f605981d080e7365c13a8bba80df23dc05940698b8e016e6c98de50bd6379a02bcbb516023642023c10104ce17ac6ad40318062011c00080570ba6103c20885b300de0004018804700ae174c524840f01523d240098e6300d20004023803100ae292455a405780ae00c402380a90002028453c90691f86004c02d8a7b00fa02041b991a700e616ec2de8083224604dc1fb80da810714640ac833b20b1020618c82dc80fb00c40238001014241a401f807d0632080471a820905be263428a407d800229ec0188047015202847e19069007e29e402b8373234e14ec2a485bb042201f41768335050604b4158813b07ed01f601880010142011c0548373234e14ec849805704fa38fa039c19d234e37ec05040578002011c0188057014229247318031008e000402b80a114920dcc03981990ba60c641878167090e0232039c001008e00c402b80a10b66174c208840f00df173c2b890cf0a29015e02380310002015c0378367040206dc164853b0af6395447b8ebd20d21134209406f81520dcc8d3908b00ae16e4249405794922c0c1b940478062000407c85d3001e102457c8c491916415c5818373192a00046508c5f0002092c65185e90516329a018c001008e00040188fbd0121011e8dd8c788063329463c827516b9007e0f680f8801f00c409d8005004200fc0fe80a7003e14042e9800f02ea3e8c82b8b030d52016c03e81be806300142e9800f004200c40ba84111eba10241fe803f20ae2c0c2ba8001008e05740f781531c8a16bc0fa84a502b618dc027824b05220a3c7c9835b0035011e2e9802108120ff400285750a4a011c0f8842e808f00fc08b8f9302323cd2018cfa320ae2c0c0ba81fd1cae0d0403e8058804300040028021006238d402385d30802102c16881fd02a60e247de85af14c2009c037813b056206f403280470d323fa471c80830b4e0f4a01bc0ad052500c600285d3004200c4168800f000201b47de810c806314640e94021871200148058fda801f3f8430182d322e23b0c3814005800200140078fe503f20f22007c0050c06000400780210c620dcc12e8a49006a0d74427822d035d00be2f785f51b25008600080a1001f003c00085d3074602a406680410196318c002862f006d003e002800107c6003c1d19097024e00bc1a0833f03c20fdc317800100420e8c0548081006e3d242fa8d8d0aba00c201bc001010200841b880b7002607a408f810b01c20f3c1dc80e51222270c45d8965196a13240c28fac804b16e4012402f8002003c1d180a9024e425c1b880051c923c3c8c380f3004b0fdc3178148801f001400085710822003c72b8a51024a239c72b8035005e0da40eb8292801f003c00e81b90069003e00283690002460c79c400b9cae0d047194005800a174c000800b08da))) (q (q (ReplayFast.packedGroup 6 0x2540ea4011800600740038005004a00540548f49008a0ba400c85d3081221fc018800703da1aa40c38011022a243410d841c8033001c00280310006007401280a91e920ba4022801503da02240c3807d0022227c48680671069005626b80031d16001c00a800b044616cc1ad80050042009c2e781f91d024494175803d0032061c0d2804f1219002e0018e8b002a135c00380cb01523b6c7a480c70382068c17784b50016007401b800505d2011400c400b80160ba4013818703f244640164015806a001e00f80070ade083400d830f0c5e010a003c051003e014c0038e351f7a00740078003000200bc20d4007803e014401c801b061e014c2e9800704620a0471a827f00be00547b28432800f174c01c8053003e38d47b281db000d00e60298051003e006c18780311c6a07dc01c90830a7215d42bc805b003a003c0018001005e0bb420d8193044e40bc86c8097013e03641c680550d7a0a6c0e48d7505ea366a02ac30703661a4c14b80fe80a70164028c01f003a01448498539007e083a028c003001e009200dce430035010e01f8043001e0bb200fc01d00060144103801f007e00c40fb860900b201cc01d82170519014600f803f1d863e8c46280591f86032c0498051072201c4036401f8006003c012801f0b76006c10381f701821924035803b09e613e410280530062026c0f68f7f09ae017402a8188801300c404d800900b501760cb8195031a0bfa029c09b03ee000c00d800f003e081c10280250b76014c143827f01ea3f8401d864900d612a403c40538062000c0078025003608140f3902f03ee097c06c401f800607dc00d830b040e003c0128029037a007c03480e7040a019403780530b720172037c0ab00fe07b2029c01b040a07dc001800f005201941858025040e098410a829500a60176040804980d605540608048802b118c00a400f80360b4c16482d10006003c048806f040e01d402e84cf04c204ba03ac01b05a20b4c007800301220cfc0378205040e0b240fb806d00ea43c41cc8e450b4e032406083ff0b720522037ce350cda023a000c00100dd024e0009152811b00040934087800228d2042c001035501f6000810a80eb000403a4073800204e2038c001022501a6000901480c7000447b405b80022baa02bc0010ccd01360008804809700040424047800244ba022c001041501060009096807b00048314037800233d2019c001205100be0008ebc805700041a4402980020d1a012c0010685007e00083728037006c0368029004a007a014c0011d8631040e3800f00e900960008ec321d23ef40a9849b0219006e00d81c700363b0c70c866c8037006c00fc00101362bac00e80090061006e76185d321d21c0a00cc103009e01c200ac181000f007c00080bf1765000e000801b000e00740b180150006005c01540158002006c003801d02c600541aa801712c1001e0128031003a006c003803f0c12016472a81230a7616e484980330529001e0008007003a00c404d801b15d6002600f802905ea00045cf82751add001e012809b003638c46e580090562024c29e8605000e02a4000820d011a391431b81bb0d32031200bc5c7003d00260128e2f1c620074018809b0036005c0048f0f003200bc3048059052a048c019c24b029100be00080171e1e04ec0128dcb229a38c400e809b00360234019814900d22a6c21b802b00fa000c28280150ffe2582015ca4506aa285a014c001003e1f6c13a8bae804b006c012801f000a026c0158029000600ba012c00107460f2472a85bb0152425c0938031013600f47a48e59002607a48d2807d004a1464363402f85d2171c4fb40298002006c00f83a3079202a4002809b005600a47a482e90b8e24a2014c0010036007467a803103d200a2015c01b00020acc04d803100560e8c1e48127212e001410588050152395472c8f49010e461c0128123090a1a7a015c0010136007c1598ec3005608447e4853d005e43941578967002e1e948a980cd02260e44036402f80020acc01582110a763f240178e5522a608ac1348d490572350a017c00115d601cc11582b904ea2e7a015c0010566001c004803f00861e9457582630a920abc55382750dad009e000820b016a201200dc02f0aea174c01380b5005616947f4806d0036141c2608003002a1b2c17289608037174c015803f0aea45940ae801d00363e4c149402b804e15d48b2815d001e174c015800100060074098862f0036015c0238b931ade34dc19081ca80570004007857522ca0074098802702ba00543178057008e0b32013c00f0136010401380010aea45942e982ed1d861c0c0ff4027800215d48b28041003a009c53081530b5e05740fb80310136174c02181cd006e080c02281e90526075c2d883630a320a3c124824b00563c8c0254045800205742ba916502a616bc02081f7008600dc0228003003a2b9c098404b8c520772022c001003a04c410180310ba600a40f4843100c500de000802714c2007401885d3031604dc01b81e903ce075c0b280eb112500de00e8037234901062ba916502ba003c01885a5014a0074149402f8002003c018809b0ba600bc7f280af006a103c20889e703ce0e2402082eb1bf204a2020c571016a0ba48c0402f8002003c04d85d30b66395c1f9802f0a32101420580b71d02418c79c800100da) (ReplayFast.packedGroup 4 0x174c8348591155e03340e28085004a00cc14680650096008c2c584f3007615e471381d907c1001e000800306b600c408c8123023e00140fb80071c6a006c82b909300f6039c29c853b01ae055a003c00100060d6c0188123023e001401f81f70632096404082151d863e8c032807b00560a040a44005803a00c4000800d0446048c04681df0016001c0548003008e046c000801301360014017806305d60ba472c841315ae15dc26f912301ce04d4077803a801b0034005800703f2026c00282ea801b02bc000400b815a0002003c00306b6000c00380310002004c04d8005005e018c013804d008a088c0b384851dda3a22003c0010026061c003806d009e05ac28380fa800f061c000801300c2133c00b85d30a3202bc89291648003026c00a80110006001c02b835b006200140128001005e45941c485b304be168c03b8257042a09fc140800b05ae003404581930322019409e400d8b6600342328a0103d90036041800c8017004400a800306b6001c002802522ca168c0fc85d30812002c0a284d310ca0f2a00ac0110006001c0188223011a01040ef80a906b609840028001005e002c81785030c923b6c03b401180060054018902f000e00740028025005e00a427c84f30022021c11185d303f245942b9887f004e315c17587f3007a)) (q (ReplayFast.packedGroup 1 0x14000800f00110006000800306b600c408c811f000a07dc003856f15da476484a824b078a0122003c00100060d6c01881190246001401f81f7000e) (ReplayFast.packedGroup 0 0xe8003000a000400780251f7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23590 : (runProg 6 (evenMask 217) (s23590,get4 s23590 0) p23590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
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
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h56 h64 h78 h87 h88 h91 h96 h112 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have good : Claims4 f s23590 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4656 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z894 22),Z5726,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1981,(R Z7215 u88 88),Z1981,Z1981⟩,(R u113 Z2924 113)⟩,⟨⟨Z176,(R Z4878 u112 112),Z176,Z176⟩,⟨(R u87 Z1187 87),Z6296,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2195,(R (R Z7338 u16 16) u88 88),Z2195,Z2195⟩,Z3412⟩,⟨⟨Z353,(R Z5060 u78 78),Z353,Z353⟩,⟨Z1413,(R Z6794 u88 88),Z1413,Z1413⟩,⟨(R u109 Z2327 109),Z7464,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3794⟩,⟨⟨(R Z559 u91 91),Z5260,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1742,Z6961,Z1742,Z1742⟩,⟨(R u49 Z2588 49),(R Z7646 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4148 u78 78)⟩⟩,⟨⟨⟨Z35,Z4738,Z35,Z35⟩,⟨Z991,(R Z5806 u127 127),Z991,Z991⟩,⟨Z2008,Z7244,Z2008,Z2008⟩,Z2992⟩,⟨⟨Z193,(R Z4910 u78 78),Z193,Z193⟩,⟨(R u27 Z1255 27),Z6406,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u43 Z2225 43),(R (R Z7364 u16 16) u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3467⟩,⟨⟨Z392,(R Z5119 u78 78),Z392,Z392⟩,⟨Z1477,(R Z6827 u88 88),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7512,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3874⟩,⟨⟨Z614,(R Z5296 u126 126),Z614,Z614⟩,⟨(R u43 Z1801 43),Z6986,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u124 Z2668 124),(R Z7673 u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4766 u78 78) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1007,(R (R Z5856 u112 112) u127 127),Z1007,Z1007⟩,⟨(R u56 Z2057 56),(R Z7294 u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u22 Z267 22),(R Z4951 u127 127),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1321,(R Z6476 u88 88),Z1321,Z1321⟩,⟨(R u43 Z2243 43),Z7406,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3632⟩,⟨⟨Z465,(R (R Z5160 u78 78) u112 112),Z465,Z465⟩,⟨Z1510,Z6902,Z1510,Z1510⟩,⟨(R u113 Z2510 113),Z7578,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z4000⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5384,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1866,Z7018,Z1866,Z1866⟩,⟨(R u56 Z2745 56),Z7724,(R u56 Z2745 56),(R u56 Z2745 56)⟩,(R Z4450 u112 112)⟩⟩,⟨⟨⟨Z139,(R Z4798 u127 127),Z139,Z139⟩,⟨(R u87 Z1083 87),(R Z6068 u30 30),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z7316 u16 16),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,Z3237⟩,⟨⟨(R Z326 u23 23),(R Z5024 u112 112),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1350,Z6725,Z1350,Z1350⟩,⟨(R u45 Z2309 45),Z7434,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3716⟩,⟨⟨Z505,(R (R (R Z5192 u78 78) u126 126) u127 127),Z505,Z505⟩,⟨(R u87 Z1612 87),(R Z6925 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2527 49),Z7612,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z4072⟩,⟨⟨Z775,(R Z5620 u112 112),Z775,Z775⟩,⟨(R u109 Z1931 109),(R (R Z7176 u16 16) u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z7783 u30 30),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩,(R Z4546 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4688 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z930 u86 86),Z5732,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1985,Z7222,Z1985,Z1985⟩,Z2942⟩,⟨⟨Z180,(R Z4884 u112 112),Z180,Z180⟩,⟨(R u87 Z1191 87),Z6306,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2203,(R Z7343 u16 16),Z2203,Z2203⟩,Z3433⟩,⟨⟨Z360,(R (R Z5071 u78 78) u126 126),Z360,Z360⟩,⟨Z1427,Z6800,Z1427,Z1427⟩,⟨(R u45 Z2331 45),Z7484,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3826⟩,⟨⟨(R Z588 u16 16),(R Z5266 u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1768,Z6966,Z1768,Z1768⟩,⟨(R u113 Z2605 113),(R Z7650 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4744,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z995,(R Z5823 u112 112),Z995,Z995⟩,⟨Z2021,Z7255,Z2021,Z2021⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u65 Z226 65),(R (R Z4920 u78 78) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1301 u91 91),Z6418,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u107 Z2229 107),(R (R Z7368 u16 16) u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3498⟩,⟨⟨(R Z402 u88 88),(R (R Z5125 u78 78) u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1493,Z6842,Z1493,Z1493⟩,⟨(R Z2456 u64 64),Z7527,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3878⟩,⟨⟨Z618,(R Z5302 u127 127),Z618,Z618⟩,⟨(R u107 Z1819 107),Z6995,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2677 u120 120),(R Z7678 u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z4232⟩⟩,⟨⟨⟨Z87,Z4773,Z87,Z87⟩,⟨Z1018,Z5972,Z1018,Z1018⟩,⟨(R u56 Z2061 56),(R (R Z7298 u16 16) u30 30),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z295 u78 78),Z4985,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1335,Z6526,Z1335,Z1335⟩,⟨(R u43 Z2249 43),(R Z7414 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3641⟩,⟨⟨Z475,(R (R Z5167 u78 78) u112 112),Z475,Z475⟩,⟨Z1516,Z6907,Z1516,Z1516⟩,⟨(R u113 Z2515 113),(R Z7588 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4024⟩,⟨⟨(R Z696 u30 30),(R Z5395 u126 126),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1879,(R Z7055 u16 16),Z1879,Z1879⟩,⟨(R u56 (R u22 Z2750 22) 56),(R Z7737 u30 30),(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩,(R Z4463 u126 126)⟩⟩,⟨⟨⟨Z159,(R Z4836 u126 126),Z159,Z159⟩,⟨(R u22 Z1099 22),(R Z6186 u88 88),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7323 u16 16) u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3324⟩,⟨⟨Z331,(R Z5031 u112 112),Z331,Z331⟩,⟨Z1354,Z6758,Z1354,Z1354⟩,⟨(R u109 Z2313 109),(R Z7444 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3735⟩,⟨⟨Z509,Z5202,Z509,Z509⟩,⟨(R u128 (R u96 Z1661 96) 128),Z6933,(R u128 (R u96 Z1661 96) 128),(R u128 (R u96 Z1661 96) 128)⟩,⟨(R u113 Z2549 113),Z7625,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z4098⟩,⟨⟨(R u96 Z811 96),(R Z5627 u112 112),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1962,(R Z7184 u16 16),Z1962,Z1962⟩,⟨(R u56 Z2846 56),(R Z7792 u30 30),(R u56 Z2846 56),(R u56 Z2846 56)⟩,(R Z4551 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4704 u112 112) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z934 u86 86),(R Z5738 u112 112),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1989,(R Z7228 u88 88),Z1989,Z1989⟩,(R Z2968 u60 60)⟩,⟨⟨Z185,(R Z4892 u126 126),Z185,Z185⟩,⟨(R (R u87 Z1197 87) u88 88),Z6322,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u43 Z2210 43),(R Z7349 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3454⟩,⟨⟨Z372,(R Z5079 u78 78),Z372,Z372⟩,⟨Z1453,Z6814,Z1453,Z1453⟩,⟨(R u45 Z2336 45),(R Z7501 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3831⟩,⟨⟨Z596,(R Z5283 u126 126),Z596,Z596⟩,⟨Z1774,(R Z6972 u88 88),Z1774,Z1774⟩,⟨Z2626,(R (R Z7655 u30 30) u88 88),Z2626,Z2626⟩,(R (R Z4182 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4750 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z999,(R (R Z5831 u112 112) u127 127),Z999,Z999⟩,⟨Z2046,Z7275,Z2046,Z2046⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u65 Z237 65),Z4929,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1306 u91 91),Z6434,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2234 107),(R Z7384 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3528⟩,⟨⟨(R u1 Z414 1),(R Z5141 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1500,(R Z6851 u30 30),Z1500,Z1500⟩,⟨(R (R Z2460 u16 16) u64 64),Z7558,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3882⟩,⟨⟨(R u45 Z628 45),Z5344,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1841,(R Z7002 u30 30),Z1841,Z1841⟩,⟨(R u113 Z2713 113),(R Z7683 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4246 u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4779 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1030,Z5992,Z1030,Z1030⟩,⟨(R u56 Z2066 56),(R Z7302 u16 16),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z300,Z5003,Z300,Z300⟩,⟨Z1341,(R Z6584 u30 30),Z1341,Z1341⟩,⟨(R u107 Z2272 107),(R Z7423 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3675⟩,⟨⟨Z483,(R (R Z5173 u78 78) u112 112),Z483,Z483⟩,⟨Z1572,(R Z6917 u16 16),Z1572,Z1572⟩,⟨(R u113 Z2519 113),(R Z7597 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z4042 u126 126)⟩,⟨⟨(R Z747 u16 16),(R Z5407 u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1887,(R (R Z7109 u30 30) u88 88),Z1887,Z1887⟩,⟨(R (R Z2783 u86 86) u120 120),Z7759,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,Z4520⟩⟩,⟨⟨⟨Z163,(R Z4857 u126 126),Z163,Z163⟩,⟨(R u22 Z1107 22),(R Z6244 u16 16),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7328 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3351⟩,⟨⟨Z335,(R Z5037 u112 112),Z335,Z335⟩,⟨Z1358,(R Z6769 u16 16),Z1358,Z1358⟩,⟨(R u109 Z2317 109),Z7449,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3759⟩,⟨⟨(R u43 Z519 43),Z5236,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u128 (R u96 Z1670 96) 128),(R Z6937 u30 30),(R u128 (R u96 Z1670 96) 128),(R u128 (R u96 Z1670 96) 128)⟩,⟨(R u113 Z2553 113),(R Z7637 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z4114 u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5638 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1967,(R Z7190 u88 88),Z1967,Z1967⟩,⟨(R u56 Z2853 56),Z7833,(R u56 Z2853 56),(R u56 Z2853 56)⟩,(R Z4616 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4732 u126 126) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z981 87),(R (R Z5746 u112 112) u127 127),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1993,(R Z7235 u88 88),Z1993,Z1993⟩,(R u124 Z2976 124)⟩,⟨⟨Z189,(R (R Z4903 u126 126) u127 127),Z189,Z189⟩,⟨(R u56 (R u22 Z1214 22) 56),(R Z6356 u88 88),(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,⟨(R u43 Z2216 43),(R Z7356 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3460⟩,⟨⟨Z381,(R (R Z5086 u78 78) u126 126),Z381,Z381⟩,⟨(R u124 (R u96 Z1457 96) 124),(R Z6822 u88 88),(R u124 (R u96 Z1457 96) 124),(R u124 (R u96 Z1457 96) 124)⟩,⟨(R u109 Z2360 109),(R Z7506 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3861⟩,⟨⟨Z605,(R Z5290 u126 126),Z605,Z605⟩,⟨Z1781,(R Z6979 u88 88),Z1781,Z1781⟩,⟨(R Z2652 u60 60),(R Z7662 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4759 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1003,(R Z5842 u127 127),Z1003,Z1003⟩,⟨Z2051,Z7284,Z2051,Z2051⟩,Z3105⟩,⟨⟨(R u22 Z255 22),(R Z4936 u127 127),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1311,(R (R Z6460 u30 30) u88 88),Z1311,Z1311⟩,⟨(R u107 Z2239 107),(R Z7393 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3591⟩,⟨⟨(R u65 Z440 65),(R (R Z5147 u78 78) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1505,Z6869,Z1505,Z1505⟩,⟨(R u113 Z2506 113),(R Z7570 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3976⟩,⟨⟨(R u109 Z660 109),Z5365,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1856,(R Z7006 u30 30),Z1856,Z1856⟩,⟨(R u113 Z2720 113),(R Z7701 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4791,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1040 u88 88),Z6044,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2076,(R (R Z7308 u16 16) u88 88),Z2076,Z2076⟩,(R Z3232 u64 64)⟩,⟨⟨Z307,(R Z5007 u112 112),Z307,Z307⟩,⟨Z1345,Z6657,Z1345,Z1345⟩,⟨(R u45 Z2299 45),(R Z7428 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3708⟩,⟨⟨Z495,(R (R Z5181 u78 78) u126 126),Z495,Z495⟩,⟨(R u27 Z1591 27),(R Z6921 u16 16),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2523 49),(R Z7601 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z4047 u127 127)⟩,⟨⟨Z761,Z5601,Z761,Z761⟩,⟨(R u45 Z1892 45),Z7159,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2787,(R Z7772 u30 30),Z2787,Z2787⟩,Z4530⟩⟩,⟨⟨⟨Z167,(R Z4871 u112 112),Z167,Z167⟩,⟨(R (R u22 Z1119 22) u30 30),(R (R Z6258 u16 16) u30 30),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z2175,(R (R (R Z7334 u16 16) u30 30) u88 88),Z2175,Z2175⟩,Z3388⟩,⟨⟨(R u87 Z343 87),(R (R Z5049 u112 112) u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u27 Z1364 27),(R Z6781 u88 88),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u109 Z2323 109),(R Z7455 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3763⟩,⟨⟨(R u107 Z545 107),(R Z5242 u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6946,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7641 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z4120 u127 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5646 u112 112) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1975,Z7198,Z1975,Z1975⟩,(R (R u56 Z2864 56) u64 64),Z4628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4668 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z907,(R Z5727 u112 112),Z907,Z907⟩,⟨Z1982,Z7216,Z1982,Z1982⟩,(R u113 Z2928 113)⟩,⟨⟨Z177,(R Z4881 u126 126),Z177,Z177⟩,⟨(R u87 Z1188 87),Z6298,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2200,(R (R Z7339 u16 16) u88 88),Z2200,Z2200⟩,Z3417⟩,⟨⟨Z354,(R Z5062 u78 78),Z354,Z354⟩,⟨(R u27 Z1415 27),Z6795,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2328 109),Z7468,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3799⟩,⟨⟨Z565,Z5261,Z565,Z565⟩,⟨Z1754,(R Z6962 u30 30),Z1754,Z1754⟩,⟨(R u113 Z2602 113),(R Z7647 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4740,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z992,(R (R Z5810 u112 112) u127 127),Z992,Z992⟩,⟨Z2017,Z7246,Z2017,Z2017⟩,(R Z2997 u126 126)⟩,⟨⟨(R u1 Z195 1),(R Z4915 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1279,Z6410,Z1279,Z1279⟩,⟨(R u107 Z2226 107),(R (R Z7365 u16 16) u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3488⟩,⟨⟨Z394,(R Z5120 u78 78),Z394,Z394⟩,⟨(R Z1489 u30 30),Z6833,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7524,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3875⟩,⟨⟨Z615,(R Z5297 u127 127),Z615,Z615⟩,⟨Z1807,Z6988,Z1807,Z1807⟩,⟨(R u124 Z2669 124),(R Z7674 u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4767 u78 78) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1008,(R (R Z5862 u126 126) u127 127),Z1008,Z1008⟩,⟨Z2058,(R (R Z7295 u16 16) u88 88),Z2058,Z2058⟩,(R u45 Z3117 45)⟩,⟨⟨Z277,Z4980,Z277,Z277⟩,⟨Z1322,(R Z6484 u88 88),Z1322,Z1322⟩,⟨(R u43 Z2244 43),(R Z7411 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3633⟩,⟨⟨Z466,(R (R Z5163 u78 78) u126 126),Z466,Z466⟩,⟨Z1513,Z6904,Z1513,Z1513⟩,⟨(R u113 Z2511 113),(R Z7579 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4006⟩,⟨⟨(R Z693 u16 16),(R Z5385 u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1875,Z7024,Z1875,Z1875⟩,⟨(R u56 (R u22 Z2747 22) 56),Z7727,(R u56 (R u22 Z2747 22) 56),(R u56 (R u22 Z2747 22) 56)⟩,(R Z4452 u112 112)⟩⟩,⟨⟨⟨Z141,Z4830,Z141,Z141⟩,⟨(R Z1093 u86 86),Z6118,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R (R Z2099 u112 112) u120 120),(R (R Z7320 u16 16) u88 88),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,Z3317⟩,⟨⟨Z328,(R Z5027 u126 126),Z328,Z328⟩,⟨Z1351,Z6727,Z1351,Z1351⟩,⟨(R u45 Z2310 45),(R Z7435 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3722⟩,⟨⟨(R Z506 u78 78),Z5197,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u96 Z1654 96),(R Z6927 u16 16),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2528 49),Z7613,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z4080⟩,⟨⟨Z776,(R Z5623 u126 126),Z776,Z776⟩,⟨Z1943,(R Z7177 u16 16),Z1943,Z1943⟩,⟨(R u56 Z2841 56),(R Z7784 u30 30),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R Z4548 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4690 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z931 u86 86),(R Z5733 u112 112),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1986,Z7223,Z1986,Z1986⟩,Z2946⟩,⟨⟨Z181,(R Z4887 u126 126),Z181,Z181⟩,⟨(R u87 Z1192 87),Z6312,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2204,(R (R Z7344 u16 16) u30 30),Z2204,Z2204⟩,Z3434⟩,⟨⟨Z365,(R (R Z5072 u78 78) u127 127),Z365,Z365⟩,⟨(R u96 Z1450 96),Z6801,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u45 Z2332 45),(R Z7489 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3827⟩,⟨⟨(R Z590 u16 16),(R Z5267 u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1770,Z6967,Z1770,Z1770⟩,⟨(R u113 Z2614 113),(R (R Z7652 u30 30) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4745,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z996,(R Z5826 u126 126),Z996,Z996⟩,⟨Z2032,(R Z7261 u30 30),Z2032,Z2032⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u65 Z227 65),Z4924,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1302 u91 91),Z6422,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u107 Z2230 107),(R Z7371 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3500⟩,⟨⟨(R Z403 u88 88),(R (R Z5126 u78 78) u127 127),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1494,Z6843,Z1494,Z1494⟩,⟨(R Z2457 u16 16),Z7529,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3879⟩,⟨⟨(R u45 Z622 45),(R (R Z5305 u112 112) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1827 107),Z6997,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2687 49),(R Z7679 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩,(R Z4234 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4775,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1019,Z5976,Z1019,Z1019⟩,⟨(R u56 Z2063 56),(R Z7299 u16 16),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4986 u112 112),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1336,Z6552,Z1336,Z1336⟩,⟨(R u43 Z2251 43),Z7415,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3642⟩,⟨⟨Z476,(R (R Z5170 u78 78) u126 126),Z476,Z476⟩,⟨Z1518,(R Z6908 u30 30),Z1518,Z1518⟩,⟨(R u113 Z2516 113),Z7592,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4026⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5396 u127 127),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1884,(R (R Z7056 u16 16) u88 88),Z1884,Z1884⟩,⟨(R u22 Z2754 22),(R Z7739 u30 30),(R u22 Z2754 22),(R u22 Z2754 22)⟩,(R Z4464 u126 126)⟩⟩,⟨⟨⟨Z160,(R Z4837 u127 127),Z160,Z160⟩,⟨(R u22 Z1101 22),(R Z6236 u16 16),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7325 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3325⟩,⟨⟨(R u87 Z332 87),(R Z5034 u126 126),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1355,(R Z6764 u16 16),Z1355,Z1355⟩,⟨(R u109 Z2314 109),Z7445,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3739⟩,⟨⟨(R Z510 u78 78),(R Z5203 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u96 Z1663 96),(R Z6934 u88 88),(R u96 Z1663 96),(R u96 Z1663 96)⟩,⟨(R u113 Z2550 113),Z7628,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4100⟩,⟨⟨(R u96 Z820 96),(R Z5630 u126 126),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1964,(R Z7185 u16 16),Z1964,Z1964⟩,⟨(R u56 Z2847 56),Z7808,(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R Z4552 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4706 u112 112) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z959 u23 23),(R Z5741 u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1990,(R (R Z7229 u30 30) u88 88),Z1990,Z1990⟩,(R Z2970 u60 60)⟩,⟨⟨Z186,(R Z4893 u127 127),Z186,Z186⟩,⟨(R (R u87 Z1198 87) u88 88),Z6332,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u43 Z2212 43),(R Z7351 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3455⟩,⟨⟨(R Z377 u16 16),(R Z5080 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u124 Z1454 124),(R Z6818 u88 88),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2337 45),(R Z7502 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3847⟩,⟨⟨Z602,(R Z5284 u127 127),Z602,Z602⟩,⟨Z1775,(R (R Z6973 u30 30) u88 88),Z1775,Z1775⟩,⟨Z2628,(R (R Z7656 u30 30) u88 88),Z2628,Z2628⟩,(R (R Z4184 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4752 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1000,(R (R Z5837 u126 126) u127 127),Z1000,Z1000⟩,⟨Z2047,Z7279,Z2047,Z2047⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u65 Z239 65),Z4931,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,Z6442,Z1307,Z1307⟩,⟨(R u107 Z2236 107),(R Z7388 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3531⟩,⟨⟨Z429,(R Z5142 u78 78),Z429,Z429⟩,⟨Z1501,(R Z6852 u30 30),Z1501,Z1501⟩,⟨(R u49 Z2496 49),(R Z7567 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3884⟩,⟨⟨(R u45 Z634 45),(R Z5347 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1849,(R Z7003 u30 30),Z1849,Z1849⟩,⟨(R u113 Z2714 113),(R Z7688 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4247 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4782 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,Z6006,Z1031,Z1031⟩,⟨Z2067,(R Z7303 u16 16),Z2067,Z2067⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z302,Z5004,Z302,Z302⟩,⟨Z1342,(R Z6586 u30 30),Z1342,Z1342⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7424 u88 88),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3677⟩,⟨⟨Z484,(R (R Z5176 u78 78) u126 126),Z484,Z484⟩,⟨(R u27 Z1584 27),(R Z6918 u16 16),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u113 Z2520 113),(R Z7598 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R Z4044 u126 126)⟩,⟨⟨(R Z748 u16 16),(R (R Z5410 u112 112) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1888,(R Z7112 u88 88),Z1888,Z1888⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),Z7760,(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩,Z4522⟩⟩,⟨⟨⟨Z164,(R Z4858 u127 127),Z164,Z164⟩,⟨(R u22 Z1108 22),(R (R Z6248 u16 16) u88 88),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7330 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3357⟩,⟨⟨(R u87 Z336 87),(R Z5040 u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1359,(R (R Z6770 u16 16) u30 30),Z1359,Z1359⟩,⟨(R u109 Z2320 109),Z7451,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3760⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z5238,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u96 (R Z1672 u88 88) 96),Z6938,(R u96 (R Z1672 u88 88) 96),(R u96 (R Z1672 u88 88) 96)⟩,⟨(R u113 Z2554 113),(R Z7638 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z4115 u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5641 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1969,Z7191,Z1969,Z1969⟩,⟨(R u56 Z2856 56),Z7834,(R u56 Z2856 56),(R u56 Z2856 56)⟩,(R Z4620 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4733 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z986 u91 91),(R (R Z5752 u126 126) u127 127),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1994,(R Z7236 u88 88),Z1994,Z1994⟩,(R u124 Z2986 124)⟩,⟨⟨Z190,(R Z4904 u78 78),Z190,Z190⟩,⟨(R u56 (R u22 Z1217 22) 56),Z6364,(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,⟨(R u43 Z2222 43),(R Z7358 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3462⟩,⟨⟨Z384,(R (R Z5087 u78 78) u127 127),Z384,Z384⟩,⟨(R u124 (R u96 Z1458 96) 124),(R Z6823 u88 88),(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z7507 u88 88),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,Z3866⟩,⟨⟨Z606,(R Z5291 u127 127),Z606,Z606⟩,⟨Z1782,(R Z6980 u88 88),Z1782,Z1782⟩,⟨(R u124 Z2662 124),(R Z7663 u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4761 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,(R (R Z5845 u112 112) u126 126),Z1004,Z1004⟩,⟨(R u56 Z2052 56),Z7287,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u22 Z261 22),Z4943,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1315,(R Z6466 u88 88),Z1315,Z1315⟩,⟨(R u107 Z2240 107),(R Z7399 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3595⟩,⟨⟨(R u65 Z449 65),(R Z5157 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1506,Z6870,Z1506,Z1506⟩,⟨(R u113 Z2507 113),(R Z7571 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3980 u78 78)⟩,⟨⟨(R u109 Z663 109),(R Z5368 u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1859,(R Z7007 u30 30),Z1859,Z1859⟩,⟨(R u113 Z2725 113),(R Z7703 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4793,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1041 u88 88),Z6050,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2079,(R Z7309 u16 16),Z2079,Z2079⟩,(R Z3234 u64 64)⟩,⟨⟨Z309,(R Z5010 u126 126),Z309,Z309⟩,⟨Z1346,(R Z6715 u16 16),Z1346,Z1346⟩,⟨(R u45 Z2300 45),(R Z7429 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3710⟩,⟨⟨Z499,(R (R Z5182 u78 78) u127 127),Z499,Z499⟩,⟨(R u96 (R u87 Z1600 87) 96),(R Z6922 u16 16),(R u96 (R u87 Z1600 87) 96),(R u96 (R u87 Z1600 87) 96)⟩,⟨(R u49 Z2524 49),(R Z7602 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z4048 u127 127)⟩,⟨⟨Z772,(R Z5606 u126 126),Z772,Z772⟩,⟨(R u109 Z1918 109),Z7160,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2793 56),(R Z7773 u30 30),(R u56 Z2793 56),(R u56 Z2793 56)⟩,Z4532⟩⟩,⟨⟨⟨Z172,(R Z4874 u126 126),Z172,Z172⟩,⟨(R (R u22 Z1121 22) u30 30),(R (R Z6260 u16 16) u30 30),(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨Z2177,(R (R Z7335 u16 16) u88 88),Z2177,Z2177⟩,Z3397⟩,⟨⟨(R u87 Z345 87),(R (R Z5050 u112 112) u127 127),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u27 Z1365 27),(R Z6784 u30 30),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2324 109),(R Z7456 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3764⟩,⟨⟨(R u107 Z547 107),(R Z5245 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6955,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z7643 u30 30) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z4124 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5652 u126 126) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1976,Z7200,Z1976,Z1976⟩,(R (R u56 Z2865 56) u64 64),(R Z4644 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4672 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z923,(R Z5730 u126 126),Z923,Z923⟩,⟨Z1983,Z7217,Z1983,Z1983⟩,(R u113 Z2934 113)⟩,⟨⟨Z178,(R Z4882 u127 127),Z178,Z178⟩,⟨(R u87 Z1189 87),Z6300,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2201,(R (R Z7340 u16 16) u88 88),Z2201,Z2201⟩,Z3418⟩,⟨⟨Z356,(R Z5067 u78 78),Z356,Z356⟩,⟨(R u27 Z1416 27),Z6796,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨Z2329,Z7469,Z2329,Z2329⟩,Z3800⟩,⟨⟨Z579,Z5262,Z579,Z579⟩,⟨Z1755,Z6963,Z1755,Z1755⟩,⟨(R u113 Z2603 113),(R Z7648 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4742,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z993,(R (R Z5816 u126 126) u127 127),Z993,Z993⟩,⟨Z2018,(R Z7248 u30 30),Z2018,Z2018⟩,Z2999⟩,⟨⟨(R u65 Z221 65),(R (R Z4916 u78 78) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1286,(R Z6414 u30 30),Z1286,Z1286⟩,⟨(R u107 Z2227 107),(R (R Z7366 u16 16) u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3495⟩,⟨⟨Z397,(R Z5121 u78 78),Z397,Z397⟩,⟨(R Z1490 u30 30),Z6835,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7525,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3876⟩,⟨⟨Z616,(R Z5298 u112 112),Z616,Z616⟩,⟨(R u107 Z1815 107),Z6990,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2670,(R Z7675 u88 88),Z2670,Z2670⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4768,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1009,(R (R (R Z5868 u112 112) u126 126) u127 127),Z1009,Z1009⟩,⟨(R u56 Z2059 56),(R Z7296 u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u45 Z3119 45)⟩,⟨⟨Z286,Z4982,Z286,Z286⟩,⟨Z1323,(R Z6486 u88 88),Z1323,Z1323⟩,⟨(R u43 Z2246 43),Z7412,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3637⟩,⟨⟨Z471,(R (R Z5164 u78 78) u127 127),Z471,Z471⟩,⟨Z1514,(R Z6905 u88 88),Z1514,Z1514⟩,⟨(R u113 Z2512 113),Z7584,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4008⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5390,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1876,Z7027,Z1876,Z1876⟩,⟨(R u56 Z2748 56),Z7728,(R u56 Z2748 56),(R u56 Z2748 56)⟩,(R Z4461 u126 126)⟩⟩,⟨⟨⟨Z152,Z4832,Z152,Z152⟩,⟨(R u22 Z1096 22),Z6174,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R (R Z2100 u112 112) u120 120),(R Z7321 u16 16),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,Z3318⟩,⟨⟨(R u87 Z329 87),(R Z5028 u127 127),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1352,Z6750,Z1352,Z1352⟩,⟨(R u45 Z2311 45),Z7440,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3724⟩,⟨⟨(R Z507 u78 78),Z5199,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u128 (R u96 Z1655 96) 128),(R Z6928 u16 16),(R u128 (R u96 Z1655 96) 128),(R u128 (R u96 Z1655 96) 128)⟩,⟨(R u49 Z2530 49),Z7614,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4092⟩,⟨⟨Z808,(R Z5624 u127 127),Z808,Z808⟩,⟨Z1947,(R Z7178 u16 16),Z1947,Z1947⟩,⟨(R u56 Z2843 56),(R Z7787 u30 30),(R u56 Z2843 56),(R u56 Z2843 56)⟩,(R Z4549 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4692 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z932 u86 86),(R Z5736 u126 126),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1987,Z7225,Z1987,Z1987⟩,Z2963⟩,⟨⟨Z183,(R Z4888 u127 127),Z183,Z183⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z6314 u30 30),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2205,(R Z7345 u16 16),Z2205,Z2205⟩,Z3451⟩,⟨⟨Z366,(R Z5075 u78 78),Z366,Z366⟩,⟨(R u96 Z1451 96),Z6804,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u45 Z2333 45),(R Z7492 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3829⟩,⟨⟨Z592,Z5279,Z592,Z592⟩,⟨Z1771,Z6969,Z1771,Z1771⟩,⟨(R u113 Z2616 113),(R (R Z7653 u30 30) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R Z4170 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4746 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z997,(R Z5827 u127 127),Z997,Z997⟩,⟨Z2043,(R Z7263 u30 30),Z2043,Z2043⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R u65 Z231 65),Z4926,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1304 u91 91),Z6426,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2232 107),(R Z7373 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3505⟩,⟨⟨(R Z404 u88 88),(R Z5139 u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1497,(R Z6849 u30 30),Z1497,Z1497⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7535 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3880⟩,⟨⟨(R u45 Z625 45),(R (R Z5306 u112 112) u127 127),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u107 Z1828 107),Z6999,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2708 113),(R Z7680 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4236 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4776,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,Z5978,Z1025,Z1025⟩,⟨Z2064,(R Z7300 u16 16),Z2064,Z2064⟩,(R (R Z3153 u126 126) u127 127)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4989 u126 126),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1338,(R Z6578 u30 30),Z1338,Z1338⟩,⟨(R u107 Z2270 107),Z7419,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3654⟩,⟨⟨Z477,(R (R Z5171 u78 78) u127 127),Z477,Z477⟩,⟨(R u96 Z1546 96),Z6913,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2517 113),Z7593,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z4028⟩,⟨⟨Z724,(R Z5398 u112 112),Z724,Z724⟩,⟨Z1885,(R Z7064 u16 16),Z1885,Z1885⟩,⟨(R (R Z2781 u120 120) u126 126),Z7754,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,(R Z4466 u127 127)⟩⟩,⟨⟨⟨Z161,Z4853,Z161,Z161⟩,⟨(R u22 Z1102 22),(R Z6240 u16 16),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7326 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3326⟩,⟨⟨Z333,(R Z5035 u127 127),Z333,Z333⟩,⟨Z1356,(R Z6766 u16 16),Z1356,Z1356⟩,⟨(R u109 Z2315 109),Z7447,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3756⟩,⟨⟨(R Z511 u78 78),(R Z5206 u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u128 (R u96 Z1664 96) 128),Z6935,(R u128 (R u96 Z1664 96) 128),(R u128 (R u96 Z1664 96) 128)⟩,⟨(R u113 Z2551 113),(R Z7633 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z4104 u112 112)⟩,⟨⟨(R (R Z825 u78 78) u112 112),(R Z5631 u127 127),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1965,(R Z7186 u16 16),Z1965,Z1965⟩,⟨(R u56 Z2850 56),Z7809,(R u56 Z2850 56),(R u56 Z2850 56)⟩,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4708 u112 112) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z968 87),(R Z5742 u127 127),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1991,(R Z7233 u88 88),Z1991,Z1991⟩,Z2971⟩,⟨⟨Z187,(R (R Z4896 u112 112) u126 126),Z187,Z187⟩,⟨(R (R u87 Z1199 87) u88 88),Z6342,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2213 43),(R (R Z7353 u16 16) u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3456⟩,⟨⟨(R Z379 u16 16),(R Z5082 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u124 Z1455 124),(R Z6819 u88 88),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2338 45),(R (R Z7503 u30 30) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3848⟩,⟨⟨Z603,Z5286,Z603,Z603⟩,⟨Z1779,(R Z6975 u88 88),Z1779,Z1779⟩,⟨(R u56 Z2634 56),(R (R Z7657 u30 30) u88 88),(R u56 Z2634 56),(R u56 Z2634 56)⟩,(R (R Z4186 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4755 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1001,(R Z5838 u112 112),Z1001,Z1001⟩,⟨Z2048,Z7280,Z2048,Z2048⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z244,(R Z4932 u112 112),Z244,Z244⟩,⟨Z1309,(R Z6456 u88 88),Z1309,Z1309⟩,⟨(R u107 Z2237 107),(R Z7389 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3553⟩,⟨⟨(R u65 Z434 65),(R (R Z5143 u78 78) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1503,Z6857,Z1503,Z1503⟩,⟨(R u49 Z2503 49),(R Z7568 u88 88),(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3885⟩,⟨⟨(R u109 Z657 109),(R Z5350 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1850,(R Z7004 u30 30),Z1850,Z1850⟩,⟨(R u113 Z2718 113),Z7693,(R u113 Z2718 113),(R u113 Z2718 113)⟩,(R Z4248 u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4783 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1036 u88 88),Z6008,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u56 Z2068 56),(R Z7305 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z304,Z5005,Z304,Z304⟩,⟨Z1343,(R Z6588 u30 30),Z1343,Z1343⟩,⟨(R u107 Z2277 107),(R (R Z7425 u30 30) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3680⟩,⟨⟨Z488,(R (R Z5177 u78 78) u127 127),Z488,Z488⟩,⟨(R u27 Z1585 27),(R Z6919 u16 16),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u113 Z2521 113),(R Z7599 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z4045 u127 127)⟩,⟨⟨(R Z749 u16 16),(R (R Z5411 u112 112) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1889,(R Z7114 u88 88),Z1889,Z1889⟩,⟨(R (R Z2785 u86 86) u126 126),Z7763,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,Z4524⟩⟩,⟨⟨⟨Z165,Z4868,Z165,Z165⟩,⟨(R u22 Z1111 22),(R Z6252 u16 16),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2155,(R (R Z7332 u16 16) u88 88),Z2155,Z2155⟩,Z3359⟩,⟨⟨(R u87 Z340 87),(R Z5045 u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u27 Z1361 27),(R Z6773 u16 16),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2321 109),(R Z7453 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3761⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z5239,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6942,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7639 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z4116 u126 126)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5642 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1972,Z7192,Z1972,Z1972⟩,⟨(R u56 Z2859 56),Z7837,(R u56 Z2859 56),(R u56 Z2859 56)⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4734,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,(R Z5791 u112 112),Z989,Z989⟩,⟨Z1995,Z7238,Z1995,Z1995⟩,(R u124 Z2987 124)⟩,⟨⟨Z191,(R Z4905 u78 78),Z191,Z191⟩,⟨(R u56 Z1220 56),(R Z6402 u88 88),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u43 Z2223 43),(R Z7360 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3464⟩,⟨⟨Z388,(R Z5116 u78 78),Z388,Z388⟩,⟨(R u124 Z1459 124),(R Z6824 u88 88),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7508 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3868⟩,⟨⟨Z612,Z5292,Z612,Z612⟩,⟨Z1784,Z6982,Z1784,Z1784⟩,⟨(R u124 Z2663 124),(R Z7664 u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4762 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,(R (R Z5852 u126 126) u127 127),Z1005,Z1005⟩,⟨Z2054,Z7288,Z2054,Z2054⟩,(R u45 Z3111 45)⟩,⟨⟨Z262,Z4946,Z262,Z262⟩,⟨Z1316,(R Z6468 u88 88),Z1316,Z1316⟩,⟨(R u107 Z2241 107),Z7401,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3613⟩,⟨⟨Z455,(R Z5158 u78 78),Z455,Z455⟩,⟨Z1507,Z6871,Z1507,Z1507⟩,⟨(R u113 Z2508 113),(R Z7574 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3984⟩,⟨⟨(R u109 Z664 109),(R Z5371 u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1862,Z7010,Z1862,Z1862⟩,⟨(R u113 Z2726 113),Z7714,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4794 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,Z6052,Z1042,Z1042⟩,⟨Z2082,(R Z7310 u16 16),Z2082,Z2082⟩,(R Z3235 u64 64)⟩,⟨⟨Z318,(R Z5011 u127 127),Z318,Z318⟩,⟨Z1347,Z6718,Z1347,Z1347⟩,⟨(R u45 Z2301 45),(R Z7430 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3713⟩,⟨⟨Z500,(R (R (R Z5185 u78 78) u112 112) u126 126),Z500,Z500⟩,⟨(R u96 Z1601 96),(R (R Z6923 u16 16) u30 30),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u49 Z2525 49),(R Z7603 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z4052 u78 78)⟩,⟨⟨Z773,(R Z5607 u127 127),Z773,Z773⟩,⟨(R u109 Z1924 109),(R Z7173 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2795 56),(R Z7777 u30 30),(R u56 Z2795 56),(R u56 Z2795 56)⟩,(R Z4534 u112 112)⟩⟩,⟨⟨⟨Z173,Z4876,Z173,Z173⟩,⟨(R u87 Z1185 87),(R Z6276 u16 16),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2178,(R (R Z7336 u16 16) u88 88),Z2178,Z2178⟩,Z3399⟩,⟨⟨(R u87 Z346 87),(R (R Z5056 u126 126) u127 127),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u27 Z1367 27),Z6787,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u109 Z2325 109),(R Z7457 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3765⟩,⟨⟨(R u107 Z551 107),(R Z5246 u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6959 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7644 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4138 u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5723 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1979,(R Z7203 u88 88),Z1979,Z1979⟩,(R (R u56 Z2866 56) u64 64),(R Z4648 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4676 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,(R Z5731 u127 127),Z924,Z924⟩,⟨Z1984,(R Z7218 u30 30),Z1984,Z1984⟩,(R u113 Z2937 113)⟩,⟨⟨Z179,Z4883,Z179,Z179⟩,⟨(R u87 Z1190 87),(R Z6304 u88 88),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2202,(R (R Z7341 u16 16) u88 88),Z2202,Z2202⟩,Z3420⟩,⟨⟨Z359,(R (R Z5068 u78 78) u112 112),Z359,Z359⟩,⟨(R u27 Z1421 27),Z6799,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u45 Z2330 45),Z7475,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3823⟩,⟨⟨(R Z587 u16 16),(R Z5263 u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1756,Z6964,Z1756,Z1756⟩,⟨(R u113 Z2604 113),(R Z7649 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4743,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z994,(R Z5818 u112 112),Z994,Z994⟩,⟨Z2020,Z7253,Z2020,Z2020⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R u65 Z225 65),(R (R Z4919 u78 78) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1287,(R Z6416 u30 30),Z1287,Z1287⟩,⟨(R u107 Z2228 107),(R (R Z7367 u16 16) u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3496⟩,⟨⟨(R Z400 u88 88),(R (R Z5122 u78 78) u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1491 u30 30),(R Z6839 u30 30),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7526,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3877⟩,⟨⟨Z617,(R Z5301 u126 126),Z617,Z617⟩,⟨(R u107 Z1818 107),(R Z6992 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2674 124),(R Z7676 u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4771,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1017,(R Z5968 u16 16),Z1017,Z1017⟩,⟨Z2060,(R Z7297 u16 16),Z2060,Z2060⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4983,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1327,Z6520,Z1327,Z1327⟩,⟨(R u43 Z2247 43),Z7413,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3639⟩,⟨⟨Z472,(R Z5166 u78 78),Z472,Z472⟩,⟨Z1515,Z6906,Z1515,Z1515⟩,⟨(R u113 Z2513 113),Z7586,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4020⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5392 u112 112),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1877,Z7032,Z1877,Z1877⟩,⟨(R u56 (R u22 Z2749 22) 56),(R Z7736 u30 30),(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩,(R Z4462 u126 126)⟩⟩,⟨⟨⟨Z158,(R Z4833 u112 112),Z158,Z158⟩,⟨(R u22 Z1098 22),Z6182,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R (R Z2101 u112 112) u120 120),(R Z7322 u16 16),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,Z3319⟩,⟨⟨Z330,Z5030,Z330,Z330⟩,⟨Z1353,(R Z6752 u88 88),Z1353,Z1353⟩,⟨(R u45 Z2312 45),Z7442,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3733⟩,⟨⟨(R Z508 u78 78),Z5200,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u128 (R u96 Z1658 96) 128),(R Z6930 u16 16),(R u128 (R u96 Z1658 96) 128),(R u128 (R u96 Z1658 96) 128)⟩,⟨(R u49 Z2532 49),Z7623,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4096⟩,⟨⟨(R u96 Z809 96),Z5626,(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1955,(R (R Z7179 u16 16) u30 30),Z1955,Z1955⟩,⟨(R u56 Z2844 56),(R Z7791 u30 30),(R u56 Z2844 56),(R u56 Z2844 56)⟩,(R Z4550 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4702 u112 112) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z933,(R Z5737 u127 127),Z933,Z933⟩,⟨Z1988,(R Z7227 u88 88),Z1988,Z1988⟩,Z2965⟩,⟨⟨Z184,(R Z4889 u112 112),Z184,Z184⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z6316 u30 30),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2206,(R Z7347 u16 16),Z2206,Z2206⟩,Z3452⟩,⟨⟨Z369,(R Z5077 u78 78),Z369,Z369⟩,⟨(R u124 (R u96 Z1452 96) 124),Z6812,(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨(R u45 Z2335 45),Z7497,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3830⟩,⟨⟨Z593,(R Z5280 u112 112),Z593,Z593⟩,⟨Z1772,(R Z6971 u88 88),Z1772,Z1772⟩,⟨(R u113 Z2617 113),(R (R Z7654 u30 30) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4172 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4749 u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z998,(R (R Z5830 u112 112) u126 126),Z998,Z998⟩,⟨Z2044,Z7268,Z2044,Z2044⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u65 Z232 65),Z4928,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1305,Z6430,Z1305,Z1305⟩,⟨(R u107 Z2233 107),(R Z7379 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3506⟩,⟨⟨(R Z405 u88 88),(R Z5140 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1498,(R Z6850 u30 30),Z1498,Z1498⟩,⟨(R (R Z2459 u16 16) u64 64),Z7557,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3881⟩,⟨⟨(R u45 Z627 45),(R (R Z5312 u126 126) u127 127),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1837,(R Z7001 u30 30),Z1837,Z1837⟩,⟨(R u113 Z2712 113),(R Z7682 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R Z4245 u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4778,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1029,(R Z5984 u88 88),Z1029,Z1029⟩,⟨(R u56 Z2065 56),(R Z7301 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z4990 u127 127),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1340,(R Z6580 u30 30),Z1340,Z1340⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7421,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3672⟩,⟨⟨Z478,(R Z5172 u78 78),Z478,Z478⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),Z6915,(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨(R u113 Z2518 113),Z7595,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z4032 u112 112)⟩,⟨⟨(R Z746 u16 16),(R Z5406 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1886,(R Z7073 u30 30),Z1886,Z1886⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),Z7755,(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩,(R Z4468 u127 127)⟩⟩,⟨⟨⟨Z162,(R Z4854 u112 112),Z162,Z162⟩,⟨(R u22 Z1105 22),(R Z6242 u16 16),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7327 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3328⟩,⟨⟨(R u87 Z334 87),Z5036,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1357,(R (R Z6767 u16 16) u88 88),Z1357,Z1357⟩,⟨(R u109 Z2316 109),Z7448,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3758⟩,⟨⟨Z512,(R Z5207 u127 127),Z512,Z512⟩,⟨(R u128 (R u96 Z1667 96) 128),Z6936,(R u128 (R u96 Z1667 96) 128),(R u128 (R u96 Z1667 96) 128)⟩,⟨(R u113 Z2552 113),(R (R Z7634 u30 30) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z4113 u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5633 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1966,Z7189,Z1966,Z1966⟩,⟨(R u56 Z2852 56),Z7812,(R u56 Z2852 56),(R u56 Z2852 56)⟩,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4730 u126 126) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z969 87),(R (R Z5745 u112 112) u126 126),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1992,(R Z7234 u88 88),Z1992,Z1992⟩,(R Z2972 u60 60)⟩,⟨⟨Z188,(R (R Z4897 u112 112) u127 127),Z188,Z188⟩,⟨(R u22 Z1213 22),Z6350,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u43 Z2214 43),(R Z7354 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3458⟩,⟨⟨Z380,(R (R Z5083 u78 78) u112 112),Z380,Z380⟩,⟨(R u96 Z1456 96),(R (R Z6820 u30 30) u88 88),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u45 Z2339 45),(R Z7505 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3849⟩,⟨⟨Z604,(R Z5287 u112 112),Z604,Z604⟩,⟨Z1780,(R Z6978 u88 88),Z1780,Z1780⟩,⟨(R u56 Z2647 56),(R (R Z7658 u30 30) u88 88),(R u56 Z2647 56),(R u56 Z2647 56)⟩,(R (R Z4188 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4757 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1002,(R Z5841 u126 126),Z1002,Z1002⟩,⟨Z2049,Z7283,Z2049,Z2049⟩,(R u124 Z3102 124)⟩,⟨⟨Z247,(R Z4935 u126 126),Z247,Z247⟩,⟨Z1310,(R (R Z6458 u30 30) u88 88),Z1310,Z1310⟩,⟨(R u107 Z2238 107),(R Z7392 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3589⟩,⟨⟨(R u65 Z437 65),(R (R Z5146 u78 78) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1504,Z6863,Z1504,Z1504⟩,⟨(R u49 Z2505 49),(R (R Z7569 u30 30) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3886⟩,⟨⟨(R u109 Z659 109),(R Z5351 u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1853,(R Z7005 u30 30),Z1853,Z1853⟩,⟨(R u113 Z2719 113),Z7695,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4788,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1037 u88 88),Z6036,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u56 Z2069 56),(R Z7307 u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z305,Z5006,Z305,Z305⟩,⟨Z1344,(R Z6592 u30 30),Z1344,Z1344⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7426 u88 88),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3684⟩,⟨⟨Z489,(R (R Z5178 u78 78) u112 112),Z489,Z489⟩,⟨Z1588,(R (R Z6920 u16 16) u88 88),Z1588,Z1588⟩,⟨Z2522,(R Z7600 u30 30),Z2522,Z2522⟩,(R Z4046 u127 127)⟩,⟨⟨Z752,(R (R Z5417 u126 126) u127 127),Z752,Z752⟩,⟨Z1890,(R Z7141 u30 30),Z1890,Z1890⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),Z7764,(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩,Z4528⟩⟩,⟨⟨⟨Z166,Z4870,Z166,Z166⟩,⟨(R u22 Z1114 22),(R Z6256 u16 16),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2172,(R (R Z7333 u16 16) u88 88),Z2172,Z2172⟩,Z3384⟩,⟨⟨(R u87 Z342 87),(R Z5046 u127 127),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u27 Z1362 27),(R Z6775 u16 16),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2322 109),(R Z7454 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3762⟩,⟨⟨(R u107 Z542 107),Z5240,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6944,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7640 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z4118 u127 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5645 u112 112) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1973,(R Z7193 u30 30),Z1973,Z1973⟩,⟨(R (R u56 Z2861 56) u64 64),Z7843,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,Z4626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z990,(R Z5805 u126 126),Z990,Z990⟩,⟨Z1996,(R Z7239 u30 30),Z1996,Z1996⟩,(R u124 Z2988 124)⟩,⟨⟨Z192,(R Z4908 u78 78),Z192,Z192⟩,⟨Z1254,(R Z6404 u88 88),Z1254,Z1254⟩,⟨(R u43 Z2224 43),(R (R Z7363 u16 16) u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3465⟩,⟨⟨Z390,(R Z5118 u78 78),Z390,Z390⟩,⟨Z1466,(R Z6825 u88 88),Z1466,Z1466⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7510 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3873⟩,⟨⟨Z613,(R Z5293 u112 112),Z613,Z613⟩,⟨(R u43 Z1789 43),(R Z6983 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2664,(R Z7669 u88 88),Z2664,Z2664⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4763 u78 78) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1006,(R (R Z5855 u112 112) u126 126),Z1006,Z1006⟩,⟨(R u56 Z2055 56),(R Z7293 u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u22 Z263 22),(R Z4950 u126 126),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1317,(R Z6472 u88 88),Z1317,Z1317⟩,⟨Z2242,Z7405,Z2242,Z2242⟩,Z3620⟩,⟨⟨Z459,(R Z5159 u78 78),Z459,Z459⟩,⟨Z1509,Z6872,Z1509,Z1509⟩,⟨(R u113 Z2509 113),(R Z7576 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3998⟩,⟨⟨(R Z665 u78 78),(R Z5372 u127 127),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1863,Z7012,Z1863,Z1863⟩,⟨Z2734,Z7723,Z2734,Z2734⟩,Z4444⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4797 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1082 87),(R Z6066 u30 30),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2088,(R (R Z7311 u16 16) u30 30),Z2088,Z2088⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z323 u23 23),Z5023,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1348,(R Z6722 u30 30),Z1348,Z1348⟩,⟨(R u45 Z2306 45),(R Z7432 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3715⟩,⟨⟨Z501,(R (R (R Z5186 u78 78) u112 112) u127 127),Z501,Z501⟩,⟨(R u96 (R u87 Z1606 87) 96),(R Z6924 u16 16),(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,⟨(R u49 Z2526 49),Z7608,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4056⟩,⟨⟨Z774,Z5617,Z774,Z774⟩,⟨(R u109 Z1925 109),(R Z7175 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u87 Z2832 87),(R Z7778 u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩,(R Z4536 u112 112)⟩⟩,⟨⟨⟨Z175,Z4877,Z175,Z175⟩,⟨(R u87 Z1186 87),(R Z6280 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2180,(R (R Z7337 u16 16) u88 88),Z2180,Z2180⟩,Z3403⟩,⟨⟨Z348,(R Z5057 u78 78),Z348,Z348⟩,⟨(R u27 Z1371 27),Z6789,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2326 109),(R Z7459 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3773⟩,⟨⟨(R u107 Z556 107),Z5259,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1731,Z6960,Z1731,Z1731⟩,⟨(R u49 Z2587 49),(R Z7645 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z4146 u78 78)⟩,⟨⟨Z883,(R Z5724 u127 127),Z883,Z883⟩,⟨Z1980,Z7205,Z1980,Z1980⟩,(R u49 Z2902 49),Z4652⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23590 ok23590)
