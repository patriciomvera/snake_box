import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s10026 : Store4 := (node (node (node (node (node (lf 1161938600137375748) (lf 16040911015) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10671579283) (lf 16712130791) (lf 10671579283) (lf 10671579283)) (node (lf 1040447) (lf 3359063) (lf 1040447) (lf 1040447)) (node (lf 974919) (lf 139648580960286) (lf 974919) (lf 974919))) (node (node (lf 13490135177) (lf 16040960235) (lf 13490135177) (lf 13490135177)) (node (lf 123705863954585) (lf 2056435) (lf 123705863954585) (lf 123705863954585)) (node (lf 40136939708425) (lf 3285391) (lf 40136939708425) (lf 40136939708425)) (node (lf 8120901657) (lf 116561923440716) (lf 8120901657) (lf 8120901657))) (node (node (lf 7748434236364146507923) (lf 140203773485263) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339370061833) (lf 3244301) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551661581) (lf 3539325) (lf 59928551661581) (lf 59928551661581)) (node (lf 1663131) (lf 8560036922513145774088) (lf 1663131) (lf 1663131))) (node (node (lf 10671546503) (lf 7852679253) (lf 10671546503) (lf 10671546503)) (node (lf 1466533) (lf 3162419) (lf 1466533) (lf 1466533)) (node (lf 1745107) (lf 123155503644696) (lf 1745107) (lf 1745107)) (node (lf 193520556818512) (lf 8560036937906308562980) (lf 193520556818512) (lf 193520556818512)))) (node (node (node (lf 2483200005) (lf 136905372803301) (lf 2483200005) (lf 2483200005)) (node (lf 19059130388) (lf 13872496543862660726840) (lf 19059130388) (lf 19059130388)) (node (lf 4228325425) (lf 3318163) (lf 4228325425) (lf 4228325425)) (node (lf 1777863) (lf 123156577386536) (lf 1777863) (lf 1777863))) (node (node (lf 1155085) (lf 13429734148749317144652) (lf 1155085) (lf 1155085)) (node (lf 26940786663461) (lf 25502318700) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874296258756) (lf 3252619) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15101272265) (lf 123159127523406) (lf 15101272265) (lf 15101272265))) (node (node (lf 5704425477) (lf 1144046262788374734) (lf 5704425477) (lf 5704425477)) (node (lf 101716168319113) (lf 3408153) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929465414) (lf 3473791) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 14832804045) (lf 10738630676) (lf 14832804045) (lf 14832804045))) (node (node (lf 10330573028832560988180) (lf 16712114419) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1515577) (lf 3440961) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 8265096191712208519192) (lf 64327135043605) (lf 64327135043605)) (node (lf 123709958062240) (lf 828753594659766310) (lf 123709958062240) (lf 123709958062240)))) (node (node (node (lf 22541666164743) (lf 136905372803241) (lf 22541666164743) (lf 22541666164743)) (node (lf 10551960982613777399830) (lf 9187586568371679461560) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 21475295280) (lf 3473761) (lf 21475295280) (lf 21475295280)) (node (lf 1630359) (lf 1671244) (lf 1630359) (lf 1630359))) (node (node (lf 5301854223) (lf 69826572574799) (lf 5301854223) (lf 5301854223)) (node (lf 26940786663433) (lf 14093884496544365527102) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302231115) (lf 3449251) (lf 5302231115) (lf 5302231115)) (node (lf 16711884953) (lf 136353669906516) (lf 16711884953) (lf 16711884953))) (node (node (lf 14295441557) (lf 62129722499121) (lf 14295441557) (lf 14295441557)) (node (lf 1044936279962468488) (lf 3440925) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535523156041) (lf 8855148807692109463576) (lf 44535523156041) (lf 44535523156041)) (node (lf 778271) (lf 12751994942) (lf 778271) (lf 778271))) (node (node (lf 7969822190145161576596) (lf 16712114389) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1405189058262794264) (lf 3547567) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9003002018649834406084) (lf 92369580261406) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1925351) (lf 130854635290686) (lf 1925351) (lf 1925351)))) (node (node (node (lf 10268778629) (lf 8855486620552901755048) (lf 10268778629) (lf 10268778629)) (node (lf 8191210140627843104910) (lf 1007723) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1026932878649892996) (lf 3162467) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8120901717) (lf 2031736) (lf 8120901717) (lf 8120901717))) (node (node (lf 10805698701) (lf 8523735119) (lf 10805698701) (lf 10805698701)) (node (lf 57727112241161) (lf 1148553160883421374) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197963) (lf 3391869) (lf 13893197963) (lf 13893197963)) (node (lf 12765696389844098957338) (lf 9150593983432754987092) (lf 12765696389844098957338) (lf 12765696389844098957338))) (node (node (lf 10268893331) (lf 16175169768) (lf 10268893331) (lf 10268893331)) (node (lf 168232929878034) (lf 3359007) (lf 168232929878034) (lf 168232929878034)) (node (lf 62127843418185) (lf 109961363914776) (lf 62127843418185) (lf 62127843418185)) (node (lf 1826975) (lf 15839002732) (lf 1826975) (lf 1826975))) (node (node (lf 1269787) (lf 8523800679) (lf 1269787) (lf 1269787)) (node (lf 136351858360472) (lf 3457359) (lf 136351858360472) (lf 136351858360472)) (node (lf 974937) (lf 113260301500446) (lf 974937) (lf 974937)) (lf 15638241477)))) (node (node (node (node (lf 80273610948740) (lf 1908841) (lf 80273610948740) (lf 80273610948740)) (node (lf 10671579275) (lf 17114783987) (lf 10671579275) (lf 10671579275)) (node (lf 8523341855) (lf 3359067) (lf 8523341855) (lf 8523341855)) (node (lf 581655) (lf 9371954882630858309662) (lf 581655) (lf 581655))) (node (node (lf 13490266249) (lf 16040943787) (lf 13490266249) (lf 13490266249)) (node (lf 15100813471) (lf 2056427) (lf 15100813471) (lf 15100813471)) (node (lf 44535120437257) (lf 3457393) (lf 44535120437257) (lf 44535120437257)) (node (lf 15101272277) (lf 123158993305676) (lf 15101272277) (lf 15101272277))) (node (node (lf 1220629) (lf 140203773452495) (lf 1220629) (lf 1220629)) (node (lf 57728186064937) (lf 3293453) (lf 57728186064937) (lf 57728186064937)) (node (lf 12249124497688531386436) (lf 3359103) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224371956932425629850) (lf 828737101985349640) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1253401) (lf 8121131093) (lf 1253401) (lf 1253401)) (node (lf 1515685) (lf 3178809) (lf 1515685) (lf 1515685)) (node (lf 1990867) (lf 131951596797976) (lf 1990867) (lf 1990867)) (node (lf 123709958095064) (lf 828752495148138532) (lf 123709958095064) (lf 123709958095064)))) (node (node (node (lf 13221568645) (lf 132506789388457) (lf 13221568645) (lf 13221568645)) (node (lf 19059130380) (lf 1121531563521933528) (lf 19059130380) (lf 19059130380)) (node (lf 21475344440) (lf 3375457) (lf 21475344440) (lf 21475344440)) (node (lf 2023641) (lf 136350717116456) (lf 2023641) (lf 2023641))) (node (node (lf 1207006482449645572) (lf 131957302051020) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 31338833174565) (lf 2089087) (lf 31338833174565) (lf 31338833174565)) (node (lf 972888033719779464) (lf 3277175) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16711950553) (lf 136353267253326) (lf 16711950553) (lf 16711950553))) (node (node (lf 10182981044251920580612) (lf 1144046262788341966) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 828755251310133384) (lf 3424537) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100948774286038799349235726) (lf 3506559) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 794719) (lf 11007164452) (lf 794719) (lf 794719))) (node (node (lf 10330573028832560988168) (lf 16443662549) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825541145) (lf 3473729) (lf 3825541145) (lf 3825541145)) (node (lf 12544308436063486623812) (lf 9150539907251877609496) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1594336947366314084) (lf 1044926379994775590) (lf 1594336947366314084) (lf 1594336947366314084)))) (node (node (node (lf 40134926082057) (lf 136904835670185) (lf 40134926082057) (lf 40134926082057)) (node (lf 10551960982613777399822) (lf 1121531562716496056) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 3490145) (lf 1613893) (lf 1613893)) (node (lf 2023575) (lf 1736788) (lf 2023575) (lf 2023575))) (node (node (lf 10671480971) (lf 8523751535) (lf 10671480971) (lf 10671480971)) (node (lf 57727649128487) (lf 1148555360443678942) (lf 57727649128487) (lf 57727649128487)) (node (lf 12175328513094859710474) (lf 3539321) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1007691) (lf 139652204838996) (lf 1007691) (lf 1007691))) (node (node (lf 1237015) (lf 13577312605488510992432) (lf 1237015) (lf 1237015)) (node (lf 401449) (lf 3473693) (lf 401449) (lf 401449)) (node (lf 53331750412365) (lf 92369177608216) (lf 53331750412365) (lf 53331750412365)) (node (lf 1843423) (lf 129753110380624) (lf 1843423) (lf 1843423))) (node (node (lf 7969822186296669536392) (lf 2023543) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416524441) (lf 3162443) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834406036) (lf 1294366) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 133056612319460))) (node (node (node (lf 11342520453) (lf 9150666052579047833768) (lf 11342520453) (lf 11342520453)) (node (lf 8191210140627843072142) (lf 17114816755) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1026937276964839556) (lf 3260771) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 5973385241) (lf 2080894) (lf 5973385241) (lf 5973385241))) (node (node (lf 10805698697) (lf 140203907735787) (lf 10805698697) (lf 10805698697)) (node (lf 31339370061861) (lf 9408965512754617893054) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928551710733) (lf 3416479) (lf 59928551710733) (lf 59928551710733)) (node (lf 1810635) (lf 14966833214) (lf 1810635) (lf 1810635))) (node (node (lf 10671562903) (lf 9224480056519836713138) (lf 10671562903) (lf 10671562903)) (node (lf 1466515) (lf 3408159) (lf 1466515) (lf 1466515)) (node (lf 62128917192781) (lf 112160387203096) (lf 62128917192781) (lf 62128917192781)) (node (lf 1843297) (lf 16375873652) (lf 1843297) (lf 1843297))) (node (node (lf 253979) (lf 13798732086666477846630) (lf 253979) (lf 253979)) (node (lf 1126004372394033306) (lf 3391829) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 729111) (lf 116558836432926) (lf 729111) (lf 729111)) (lf 16443613413)))) (node (node (node (node (lf 872488965) (lf 136905372803303) (lf 872488965) (lf 872488965)) (node (lf 1302683) (lf 17114783975) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 3391835) (lf 17114325151) (lf 17114325151)) (node (lf 974871) (lf 1376296) (lf 974871) (lf 974871))) (node (node (lf 1006739467) (lf 1941613) (lf 1006739467) (lf 1006739467)) (node (lf 15100813465) (lf 25502367860) (lf 15100813465) (lf 15100813465)) (node (lf 57729259970569) (lf 3482023) (lf 57729259970569) (lf 57729259970569)) (node (lf 16711885013) (lf 136353133035596) (lf 16711885013) (lf 16711885013))) (node (node (lf 5704425491) (lf 1144046262788374758) (lf 5704425491) (lf 5704425491)) (node (lf 57727649128457) (lf 3178773) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062962225558880396) (lf 3383707) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15101305045) (lf 1044909887320358920) (lf 15101305045) (lf 15101305045))) (node (node (lf 10330428896601853558792) (lf 7852564565) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515669) (lf 3375425) (lf 1515669) (lf 1515669)) (node (lf 1728659) (lf 136349643374616) (lf 1728659) (lf 1728659)) (node (lf 1013431976714764448) (lf 1044925280483147812) (lf 1013431976714764448) (lf 1013431976714764448)))) (node (node (node (lf 11208351879) (lf 136904835899593) (lf 11208351879) (lf 11208351879)) (node (lf 19059081228) (lf 1121531563521933496) (lf 19059081228) (lf 19059081228)) (node (lf 21475344432) (lf 3408225) (lf 21475344432) (lf 21475344432)) (node (lf 1777815) (lf 139649252048936) (lf 1777815) (lf 1777815))) (node (node (lf 1171471) (lf 131957302001868) (lf 1171471) (lf 1171471)) (node (lf 57727112241189) (lf 14093884496544902529118) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 3408249) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15101272217) (lf 139651802185806) (lf 15101272217) (lf 15101272217))) (node (node (lf 10268876947) (lf 1974385) (lf 10268876947) (lf 10268876947)) (node (lf 1044936279962468516) (lf 3375389) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 999912930287337614) (lf 86871619387416) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 778319) (lf 11946688562) (lf 778319) (lf 778319))) (node (node (lf 10330573028832560971784) (lf 136905641205973) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8120639529) (lf 3506497) (lf 8120639529) (lf 8120639529)) (node (lf 12544182333624451366932) (lf 9150593950447406153752) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1892581) (lf 8560118003799113007142) (lf 1892581) (lf 1892581)))) (node (node (node (lf 10268778631) (lf 9150666052579048063176) (lf 10268778631) (lf 10268778631)) (node (lf 8191075032088930599054) (lf 1121530463204868280) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 46734412161093) (lf 3514795) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510288981) (lf 1835104) (lf 6510288981) (lf 6510288981))) (node (node (lf 10671480967) (lf 7584211023) (lf 10671480967) (lf 10671480967)) (node (lf 31338833174537) (lf 1148555360443547838) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893214411) (lf 3187075) (lf 13893214411) (lf 13893214411)) (node (lf 614427) (lf 136354475212896) (lf 614427) (lf 614427))) (node (node (lf 2080579607) (lf 13577312605488242360368) (lf 2080579607) (lf 2080579607)) (node (lf 925745) (lf 3490077) (lf 925745) (lf 925745)) (node (lf 62127843434573) (lf 1245208) (lf 62127843434573) (lf 62127843434573)) (node (lf 1827023) (lf 130852622024784) (lf 1827023) (lf 1827023))) (node (node (lf 7969822190145161576584) (lf 8523817079) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711622825) (lf 3391821) (lf 16711622825) (lf 16711622825)) (node (lf 9002984002601856041108) (lf 109961766567966) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7852630117))) (node (node (node (lf 92919001325701) (lf 9150666052578913616040) (lf 92919001325701) (lf 92919001325701)) (node (lf 8191210140077751713934) (lf 17114816747) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893181639) (lf 3178861) (lf 13893181639) (lf 13893181639)) (node (lf 8120967257) (lf 131956428636256) (lf 8120967257) (lf 8120967257))) (node (node (lf 9530605704) (lf 140203907735783) (lf 9530605704) (lf 9530605704)) (node (lf 57727649128485) (lf 3162371) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162629) (lf 3441021) (lf 59928820162629) (lf 59928820162629)) (node (lf 2056413) (lf 747672308155727880) (lf 2056413) (lf 2056413))) (node (node (lf 10268893319) (lf 2007157) (lf 10268893319) (lf 10268893319)) (node (lf 1990835) (lf 3490079) (lf 1990835) (lf 1990835)) (node (lf 62128917192777) (lf 113259898847256) (lf 62128917192777) (lf 62128917192777)) (node (lf 1585320401457315920) (lf 747687701318516772) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 221203) (lf 16712130803) (lf 221203) (lf 221203)) (node (lf 1564735) (lf 3424597) (lf 1564735) (lf 1564735)) (node (lf 974931) (lf 123155906297886) (lf 974931) (lf 974931)) (lf 7986864231)))) (node (node (node (node (lf 1409392645) (lf 132506789404841) (lf 1409392645) (lf 1409392645)) (node (lf 1269907) (lf 13872496543863466033208) (lf 1269907) (lf 1269907)) (node (lf 17047216286) (lf 3490139) (lf 17047216286) (lf 17047216286)) (node (lf 103367511432038938879508502) (lf 116559507521576) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 5033271307) (lf 7584194637) (lf 5033271307) (lf 5033271307)) (node (lf 15436406918) (lf 25502367852) (lf 15436406918) (lf 15436406918)) (node (lf 128106595131529) (lf 3178869) (lf 128106595131529) (lf 128106595131529)) (node (lf 14564368537) (lf 139651667968076) (lf 14564368537) (lf 14564368537))) (node (node (lf 5704458261) (lf 1080995317913796814) (lf 5704458261) (lf 5704458261)) (node (lf 57728185999369) (lf 3375385) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062970472097415308) (lf 3408255) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15101305037) (lf 8560117987306438590472) (lf 15101305037) (lf 15101305037))) (node (node (lf 10330573011789929414664) (lf 13724918087124272316500) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2007225) (lf 3408193) (lf 2007225) (lf 2007225)) (node (lf 1744981) (lf 139648178307096) (lf 1744981) (lf 1744981)) (node (lf 123709958095008) (lf 8560118002699601379364) (lf 123709958095008) (lf 123709958095008)))) (node (node (node (lf 1122313) (lf 136905372803273) (lf 1122313) (lf 1122313)) (node (lf 1302559) (lf 1121531563521802424) (lf 1302559) (lf 1302559)) (node (lf 175926021652528) (lf 3440993) (lf 175926021652528) (lf 175926021652528)) (node (lf 2023623) (lf 8855446054063609479208) (lf 2023623) (lf 2023623))) (node (node (lf 43432789794823) (lf 1957999) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339370061863) (lf 14093884496544902398014) (lf 31339370061863) (lf 31339370061863)) (node (lf 1044953874296258696) (lf 3424633) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16711885001) (lf 123159530176596) (lf 16711885001) (lf 16711885001))) (node (node (lf 10268876933) (lf 62129856946225) (lf 10268876933) (lf 10268876933)) (node (lf 1044928033423917192) (lf 3391773) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1071978770998050958) (lf 8264852997332330070040) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1040479) (lf 12349341752) (lf 1040479) (lf 1040479))) (node (node (lf 6789122479188201341064) (lf 16712114405) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8120639513) (lf 3522881) (lf 8120639513) (lf 8120639513)) (node (lf 12544308436063486623764) (lf 9371954879332323426328) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1925349) (lf 1044936275599491120) (lf 1925349) (lf 1925349)))) (node (node (node (lf 11342520455) (lf 9150666052579048063144) (lf 11342520455) (lf 11342520455)) (node (lf 8191210140627843104918) (lf 1040507) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 3539297) (lf 125908377247941) (lf 125908377247941)) (node (lf 5973385289) (lf 1966192) (lf 5973385289) (lf 5973385289))) (node (node (lf 13892837519) (lf 8523735147) (lf 13892837519) (lf 13892837519)) (node (lf 57728185999399) (lf 1148555359906676926) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772262603) (lf 3375485) (lf 15772262603) (lf 15772262603)) (node (lf 1007643) (lf 139653010145376) (lf 1007643) (lf 1007643))) (node (node (lf 2080563207) (lf 16175186152) (lf 2080563207) (lf 2080563207)) (node (lf 7583703081) (lf 3522845) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 116558433779736) (lf 62128917192783) (lf 62128917192783)) (node (lf 2089183) (lf 1310800) (lf 2089183) (lf 2089183))) (node (node (lf 7969822190145161560200) (lf 8523800691) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622809) (lf 3359055) (lf 16711622809) (lf 16711622809)) (node (lf 729159) (lf 112160789856286) (lf 729159) (lf 729159)) (lf 7315693637))) (node (node (node (lf 11342651529) (lf 7315742795) (lf 11342651529) (lf 11342651529)) (node (lf 10805829785) (lf 2089211) (lf 10805829785) (lf 10805829785)) (node (lf 15503843527) (lf 3309933) (lf 15503843527) (lf 15503843527)) (node (lf 6510288921) (lf 139651399532616) (lf 6510288921) (lf 6510288921))) (node (node (lf 3422724115) (lf 140203907735759) (lf 3422724115) (lf 3422724115)) (node (lf 57728185999397) (lf 3227907) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388872717) (lf 3506557) (lf 44535388872717) (lf 44535388872717)) (node (lf 1810587) (lf 6789149491433807593480) (lf 1810587) (lf 1810587))) (node (node (lf 10671546515) (lf 8121131123) (lf 10671546515) (lf 10671546515)) (node (lf 1515699) (lf 3522847) (lf 1515699) (lf 1515699)) (node (lf 696403) (lf 116558433779736) (lf 696403) (lf 696403)) (node (lf 193520556818520) (lf 6789149506826970382372) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 221195) (lf 17114800375) (lf 221195) (lf 221195)) (node (lf 516127) (lf 3490133) (lf 516127) (lf 516127)) (node (lf 679959) (lf 136350046027806) (lf 679959) (lf 679959)) (lf 16040927463)))))
set_option maxRecDepth 524288 in
private def p10026 : Prog := (q (q (ReplayFast.packedGroup 6 0x65418a42ad834a0ca2100c07b0825076606e842280ef0a5c081807683af0b740494075850a0a0c14d8429056d005604f805b00ea020c00a4181803e08620bcc185012105de0cd842a827304e41dd810103ae07640a4c0ff070104e60eb81d9020d049e0d680a508690036006809a8233055c1188119055a05e40c081dd066a052208cc34906960be4218814902ee0772005c00b03f2049c08c40a783de091a04dc0a7050a080415d4099832201840a68139000500ce1dc80330772026c04c806108050ee6040805f012d071e0e3801885e301ec1784369833a0da2163c055058e0bc21b4c19903420da21b5c36b033e0ee208ac11502d9090e0e683fd0779046e146818f04de04bc08d81288397011c0e5422188160a3208dc00b023507ee0fd822103e50906121824103e5100603d809087ef10c40ef4213859e105c10943bd80f602220a3c2bf028d096e10f825a868b09fc223433d803e01ba19dc27f05650cd617c8310835306a40f4433184220a32197c21101ea0a32195c10506410ca613880f5051d0c8614f82b48637061414341c38592019209bc13703850c66042809c862b098c1f9840102d509ee0e4827a860709d4160c297055d084e22282a4825b06bc10982c102590c0619e82a485f7066c131816f05f60ffc0c28300829706ac0f441318262052a171c03b00360c0a0d1c1c50346078a160c18f05210006000802a857b04d40a6427b834a010c138825083d7009415e82e282e309ec0f5400180020b0208bc11702e10c1e0218174860b06c422441cb839610ca14ac1d105290b660e582d8860707641fb41cd8396107a049c1d10125052e0e6814a82df057c0b7416b82be05aa157c1cf055d0ac60e782b0855b073c1564149839a05220dcc31503710b5618a82d480030ca400042f586620cba0f2c33b03c90bce19d82f484b70d1412d427b864209ea15fc335057d04ce19a8132857b0cd415e427b865609ea0f5c31b03d50afe18c81ea83730c1c0dc425b860606e20f2c305037104ce179813280030afc000409183a202420eec1cb03b907560eb840c82cb075c1de416382c6096a020c1650081074e0e981e482eb05840ba414d83aa05320f4c1d303d1053e0ea814e8577075c15d42b383ae0aca15bc1d7056d026e0ec809a812b076404a409783b2025a04cc1d901310ad60eb82b48573075c15c44238506108a04ec1d901391036142840c81070764041444d8226112e1128144886b074c21a444984fe03dc223c28f052609a4205441b8396106a019c033006a000a208c05b0625077e0e581de85e3074402a809082bb08bc0ae825480e3010c03842d785e20b5a1a1c345039e0d0c1574339839e0ce203bc41102f605e403b416d82be05b20f1c1d303c50b7e03d81d105bd01a602a8068807b00a401e42ff8086022217bc31505fd01b61a282f680cb01b40bd8064888b06dc0444325862e0bbc0884323864a0c8a203c18d080d092602d81d9013e025403a807100661112063c3eb018e0922222c04d0029110e07680d3021d11060238088887f015421ec0ff080b0744202443b84ea0a5c08084188873105c1734077839e01da20cc1cf08310fd60e5829707e901de03b8090886f0c7c08641e781fe042a00cc1d303cd005600c801500050cb613a841486030cb41434187868a0c040c3442f83a606a40f142ef85e20bba17cc32505f1107e0ce81de87eb0abc20f81de8627076408283f485b30b941768345062a0b64189842f01210b7e20d8055062e024417882de886b071c0f24433833e106c034830f05970cc41654405880a024218fc31f06850a6e14e829b03e5108e0b1829b04b50b7616e842302190cde0eb829f020a0aea0b9c161039205ca128c16102e507860e582e506160cdc08681e104a20a9a0b8c16102e110c618a8312852b01ec02a829501210b1e163806888170824205442f82f6077a216c26904de07ca215c047081f057c2074429847608f40f94427836201c2208c1cf03be0c2c1a282d906861042170c1cf05c1020e041803301290bee0cd815f05f510961f9810b0626108e18a82ec884306bc1078292883f0c2c20ec3450685104e08184128837067c0ef4419855e0d0c1a282e502150ce611982b085c30b8420a833902f20cec18681de882f0cec19c42fd86620bf220ac1cf052e0b84157833906760d1a17dc16f00d20b2617d833b0591104e0e7829705c20ce419d82db068e10460488185055d103e0b782fd06620b44044440d83fe0aca1fdc3fb0671102e13f81d7040a07cc14e823b0565102618a82dc859f0cec167440783260a3a202c10b05b20c7e1a282e485c30a5c152429581120b641a282cc845b074c116428d851a062c14a42bd857a0002162c2c5066a0b82184c1ff042d051e18e8228828b051c0dd814485870c7c18482c2845b07140d181e4845708ac0f7822c85470d1416c421d81da03bc1a9421b843a07b410d42238446091a150c2a3054207ca1fbc3f7013a100e041800288030c341ffc33b05f50ff616783fb86760c321fcc1a903a60fe40dd81e2823b075408e813502990fe608e81d302990ef614f82b68497074c0e381e284930ef41e180b7078907c612581f104910b1e16c8345058d01de15782dd062a0d2a037c077031a01ba1fbc05f010202721fac085012d0fce0e5819503bd) (q (ReplayFast.packedGroup 6 0x56413f814706a20d3c06a81af010203f4117810d022f089c17382eb082e0c8c103811704a5051e02381af01fa051c22283970183035411380c082b304f40bd807b06c205f4044839701fe01ec06a81b303ae04341ae802d05ce0fe40b4815906b105f607f8147859e0b9c0a3417b8376058a09ec14d027a0d440ad817a827b06540ef830d082e0ffc16780b1008e11140be813d054d05f6222808d028201d20bdc19503be0c341678351044e05ec0b4c41705e6089c0b4820682f7111403a416982d2050a095c0a3025502de05b821682f3015406a817a82ab05541ea4021804206020b6c01506f505360718396809f034c027414780fe0432071c0ff01aa013a067c0d101c6033a095c22b0625045e12e8203015d043e0fa8146817f040c160827704f205f414b81cf00f6080405f818505b6105c0f28119043e07d409d8146817f01ec05f407f81aa0e5a037c29f00dd01f614c825b054d004622682a6800b0a7c07d4001811a0224032800500fe01f40088000818f0ed41f983b0818b031410e80eb06c9031610e838a81870be41b4819503360db205bc0b70435030614482a6817f040c0bc82c0817b029419e40bb849e046205cc0cd01520e1205bc1f9025502d60f681ef048902ce087831f056101d603a81dc8163066c0b640af84fe07ea038c19b00e102b60e4811680630a7c01840ab815602b406380c301820f02056c0ab077e0fa406283ec815702ac05680b101660f1a056c0ab078602e41f740ab815e02dc05a83c4815302ac054814d015e02dc1f240ab815602f405d80bf07d502ae1ef83dd01860f82054c0a9015a02aa0c6c31303260cda017c10103190096012802f000103ce079819c8457064c195405d82020172049c07b012506e618682cf088105fe0bf81b8840b06ac12541a781d60e3a0bac271034e05d20fdc1ab051507de06a81f6815702ac1f7417580a205d2048c051012105460d5815083ef10dc15841c381de070a0e2c10302d5052e051814a823706ac217820f0842071408d41f381fe058a0f4c0ff02d5079e03d817683c30a04102829283a709640fd8256817b0fb405e83e8838f02940a5416b80f6066c0b54007814a001a0e1c04705f5013e03d804e82db011c0b641c182060b7a0ddc0fd035f09fc19041ad85fa06dc180409184e202420d4c1b101ee01ca0b7c27302dd00560d8801480ef01ec03b418580f6040c04582cd054610742008185058103b60e680ed064900fe052803e833b007c039412f835e04ba02ec2630659004e0758047002601720ccc10300f60a5c20c8197830a10120c8c09f08210286050803e831b0a5c19c404d809a0432030c10100130a5c0cf806103be0fd4185830d04f209dc20e841705620a9c152823703ea0024133417b81fe006603d8018826f04dc0f9417384fe0caa04dc27f0101026607b8426812b0a5c0f0841d0671018613a80ef083101760e18098806b017404f80350129003604d800d00c2027209fc297020601ec00c810d030a04fa0b7c1b1051d05361f183e701660f7a08ac037022a028c0dd81bf029a064404a4081853e0aca00ac0f70492020400a416b808e0b1a0b1c0470529045e13681a5022d0456051818c8133065c08a405f80be02620a9c103076505461088292827f0d0c1724119852e0a9a085c11906b902460d28172810f03fc221407587f60a9a00ec0f3003901c6023816e80df01d415a404f85b20432026c3f705d900ae026802a80970bfc128404181fe0f42018c2b303b210a2015c0870081007600e804f00dd002615f8326800f023c00382ab02060242003c009000e0edc003813f001201ec015804300a20ebc0cc8263081d00ae003813f001200ac07480ed00de007c1c4402b8012001c03d802b075e06641318031050e05441994031830a10f2015c009027e001c03d80310056074c1c4403184ba03fc0bd810a805704fc0d38009000e01ec0b98251009606ec07f80d303ae00b4018829b0751001e09f819d03be0c5c177830d082e0b3c18582a300f6090c0458043000e054c038816304c60adc15282a9053207dc0a080ff0126043401280d500560b0c114416383820d22038c0e9034e03fc0384153833a077c18b815185de079a09fc00900f604fc0a98360827f0d54072c0ff05bd03661358162809708ac1ec804b0721024608383d08097089c1cb4009801200fe0d681e8801300241788009007e08b41ab403f84c60802004c1c700120dac1b3400980f6054c004835a80330b740484009801203bc01f81a903d20f5c00c818b037a0acc11f835902a20d7201fc04b044e0024077822d00f60d7c13182a9067e0b5417b808b02d604fc01f404b801203bc1b14009801201ec21f403f84560f4a004c3cf01be039407380e3079a0f241ed83cb007e098c12f800900960b1406c41b381fe00c406a81d680e301ec048808900a601c20bdc17b0809050e15381b3028505ee174817b06350e3e06b811086d701ec0a9c0ef087d04c60a98130869303b41c3416b833205aa18dc2f506350cd608183b6865303541ce431581a603541c742f184ea0abe0818297055e0d2c20482f0853708fc0a7428988720432103c2270551036e0d080ef05110166103820b0535010606d80590081074e02881c181e60cf20c6c1d3031206340a681c101290be61b4836a856f) (ReplayFast.packedGroup 6 0x12a013c001000a01841ca4025811e05b41d7806106bd004e1b383970836056c18682cf05e6105c009402380b6027c02880988027081c12e822700260a9a00ac15b044e01d4009c143088a044c183401181d60e22002c173073500061cc8001038e001400880150002004c126810300f6073c0af8201052e09940c280bf068e0d2c167841703ca10240448119004e087c0498049008a04ec114802502660c72009c10101ee0df40ca82e107ea09740b740058002005400281c70702004c1db838d0292013a009c3b707e60c2c18682a3059e0ef4021801300a605242004013836203ca000c013002a00140008367069a03a40cc4001802603a400a8005007207140088001040a004c00a803704ba008c07a80288003004c00a837d01ea000201cc0e903d20e02009c011002a001401d8013007200061f9830f05960c3420b83ff059e01dc1a683710232011c05880eb011a05040004039800a004400a803b00260104102811b0052040c0b1813f01a60d4a014c0af0699004e01c83810052081408d8367071a0e9c009839e807700ec00280150072013403b834c809b07041b9403983b600e201dc005002200ec008801500820cc40a8825d04e6040420a404180820df40b183608083040c1be403b876e0cc41348211035607840e94029866a0e0c0b1836e802b00540a580288047011c10281ab0236083c074828b031e04bc094800f0226008c03240298022001401483550336011c1268297006e09841ca81df06160c3420e82cf07fe105c04680b10232050408083f5056209e411b810e80530edc1b3819503be011c18682cf07fe105c222808d01620a9c0148141022608940a283a680730d9c1db813d0701006614b82cd05ae006201bc177035a01c200cc41d068202ec1584011802200dc14b8019072d00de0028039011e041c01b80a5008100de0028397006e0d9a01cc1ab0702045405181f1086a0e5c1d683a7046a055201bc07b03a200140af80470336079c0b18055011209741308265059a0b4416982d705960bf4191834100d2019c058807d01d20424075800f02260e34096839f0242048c092818704aa07f40b84011800a004401b8077065204fa01bc14d076d0046008839706fa0e040ca804c805f04041c04011802a0e5c0088039006e011c222803b07e60c2c186841d082e00ba026c0d502020132017c2a7044e00bc1d3403b87460edc08080c08023004401b8089008e00e61b383610202025201bc2cd059e107418683f3005e0eda00cc233020207da008c397036e021400c8037002206dc0da836702160d82008c1f1036e066c031801101fa017c1d48057076d00460cd809d012e00e401d81df061a0ffc20b8011016100ee1d483b7047200ea031c053080e03a407a81cb062a0ea41db8239020202ca01bc037028e04d408e8189031e047c0a7828b051e02d407a821880bf03540264057846207da01dc10107e1006612e8019067e0a9200cc43105ee0fcc0388360800b001401f803b0032059c1da80c706fe0654185830d01fe0a8c167804d084a034c002806300f60ef420080930116011402480f100ae07aa01dc191000b00641b28005003207cc1bf4005825600641b28005003200ea002c105000a00641b24005808e001400c816701860a7c042800d076a077c185830d061e01b416783ff082e0b2c058811300be019c0e5800f01d20314068820b00dd017e029818306260c6401c802d006e0eac09883a5028a08940714005800a00641b2803b876a04f41bf4023859202c2002c085020a0a7c0028019001a017c0408023031a01cc01d80d101560e2a040c0f90192033a011c005004602041958037050a088a02fc105010a0a7c00c8005001a029c07c80cf00be063401d807280bf00140828085053e006400680a701f2033c011801b00be088c142832080bf00dc02f8318814f02a4066838a80470414042829f001a008c06f80e10171001606580050032039c0538337031a062c0c78285007602da073c0e700e701cc19b40e780320014053c1ff014e0c22002c005020a0592002c005019700dc040c32b00e704140c98318800b07fc1238223053a00140708023820a021407d4005803207fc12381ef042a008c14e8223020a0214006800501be032a00cc073060a0062039c019010201ca057c37106ea004c1bb40818102039c04dc0af03b2102a040c1ab068901ce00c80730102026c0abc23b047a10b2040c27f0642076407e822101d205ac212836080e7006413f832b064203f403980e9084a0df2039c09b047a08ec039842d051901ce13f809b047a08ec104842d00610066040803f072e020400c819503be0c5c177827f03220c4419181b101ee01cc1498269004101ce07b8191032a077c1888323062e0bbc0d8827f05220764010c0d5040609fc010810d041a03f407f82b9045e090412a815706f1008606a810d01fa03fc15c815d06e9006604081b104fe03dc147826f0526005414f81d50042035413f832101fa043417381b101ee0a3c12e8213008601cc029801906f902060b98080828f00dc15e40e3888a0a9a040c081028e038c0d5824b06b5038e0408147069a0e5c0718360828f07cc0a381ab04960dda0a3c1f3008e0df420d830d059e0ffc20b80b102260ddc222808d054e00a4225413d80f606e420d4081827a))) (q (q (ReplayFast.packedGroup 4 0x68c1d980130356078c0de81570675004e0d1809b076500460cc835f065e03ac1c3400b8012068c00480050002002c1bd801102a601ec1cb83b3033204fc00c808901d2035c02180bd070d00460dd827f053e0acc117839701aa043408b81270741002e000800b072e05e41af400b800a00041bd4009804a001400580130012004400a83728023004c048837d049a0cd403d81d1076e0e8c14b80bf030a0d1c1a5841708120464200813b02fd002601280050016004c00080110012005603b839a8013004c00a838100120d3200ac013005d004600280250016004c1be8015004209cc156801080430cd403d8197002900460088360802b0edc1578360802709fc0d2827105160824018400b804a09c40058027004a0014010801500ee0d9c03b81a508360c3400982cf074e09ec1de4015869a0e5c13881a508360c341678029062e0bbc20b82f3033e04e400a81a706e20ab4140827d00460dda010c005004e00940a6827103b20084074834d08360c5c177807f022100860d2827f05220d341cb841b06220c8c18b82ef0041009e0128271004e002c1cb817906c1002e07b84070015009e002837c804b00041c9400b84e201440ba80f7012206a4005828c8047058405681c9054204da002c14b000a0004012802700460d52014c1bf00f2) (ReplayFast.packedGroup 3 0x1ac019805305c50046101801104e6036a001c013000e001418582a3000603fc049802d00f60c341678355003e00f40454013800e001418b82ef0006000404383848023016410584290575000e0018372800f001c1ca400380220d54015808500b6027c0418035002600740014013820200041c2801305ca110a009c41d060500461aa81910735002e069800a800f000400381a300ba0e4a003c013000e00440048354800f001c000401380260044004803f02560d32009c01100120d9c05083808023068c1c9400b81da0002004c1c3000100160e680018732000400280090016071c00981a306f6004412e82008027)) (q (ReplayFast.packedGroup 1 0xc5c177830f05960bd40018001034203bc088800b001203541c28393072e003c06780110506037406c401380060004077843b0735003e007801b002e) (ReplayFast.packedGroup 0 0x1800101ca001a000c373000e004c14f8105010a0034082829f000a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10026 : (runProg 5 (evenMask 217) (s10026,get4 s10026 0) p10026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h23 h27 h64 h78 h87 h88 h90 h91 h93 h94 h104 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u94 (R u93 (R u90 Z1546 90) 93) 94)
  have u86 := (R u94 (R u93 (R u90 Z1550 90) 93) 94)
  have u126 := (R u94 (R u93 (R u90 Z1552 90) 93) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4321 u22 22) u27 27) u86 86) u91 91)
  have u81 := (R (R (R (R Z4322 u22 22) u27 27) u86 86) u91 91)
  have u33 := (R (R (R (R Z4323 u22 22) u27 27) u86 86) u91 91)
  have u97 := (R (R (R (R Z4324 u22 22) u27 27) u86 86) u91 91)
  have u72 := (R (R (R (R (R Z4801 u8 8) u22 22) u27 27) u86 86) u91 91)
  have u14 := (R (R (R (R (R Z5090 u22 22) u27 27) u78 78) u86 86) u91 91)
  have u32 := (R (R (R (R (R Z5444 u22 22) u27 27) u86 86) u91 91) u96 96)
  have u62 := (R (R (R (R (R Z5452 u22 22) u27 27) u86 86) u91 91) u126 126)
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have good : Claims4 f s10026 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u113 Z2614 113),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u109 Z657 109),(R u107 Z3033 107),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u32 (R u23 Z1581 23) 32),Z3716,(R u32 (R u23 Z1581 23) 32),(R u32 (R u23 Z1581 23) 32)⟩,⟨(R u43 Z2222 43),(R (R Z5257 u27 27) u91 91),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R u72 Z185 72),(R u113 Z2708 113),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z810,(R u109 (R u93 Z3150 93) 109),Z810,Z810⟩,⟨Z1841,Z3823,Z1841,Z1841⟩,⟨(R u43 Z2252 43),(R (R Z5681 u27 27) u91 91),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z455,Z2827,Z455,Z455⟩,⟨Z1006,Z3375,Z1006,Z1006⟩,⟨Z1962,Z3879,Z1962,Z1962⟩,⟨(R u109 Z2326 109),Z6801,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u107 Z556 107),(R u62 Z2952 62),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u94 (R u90 Z1338 90) 94),Z3553,(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z4997 u27 27) u91 91),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z7406,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2665,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R Z3077 u64 64),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46)⟩,⟨(R u32 Z1630 32),Z3756,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u107 Z2228 107),(R (R Z5358 u27 27) u91 91),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z247,(R Z2757 u22 22),Z247,Z247⟩,⟨Z990,(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64),Z990,Z990⟩,⟨(R Z1884 u104 104),Z3854,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u107 Z2273 107),(R (R Z5688 u27 27) u91 91),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u14 Z477 14),(R Z2837 u87 87),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1029,Z3433,Z1029,Z1029⟩,⟨Z2017,Z3884,Z2017,Z2017⟩,⟨(R u109 Z2360 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z588 u16 16),(R u90 Z2976 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1413,Z3616,Z1413,Z1413⟩,⟨Z2175,Z5042,Z2175,Z2175⟩,⟨(R (R Z2486 u104 104) u128 128),(R Z7502 u88 88),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨Z149,Z2672,Z149,Z149⟩,⟨(R Z747 u16 16),Z3102,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u32 (R (R Z1651 u16 16) u30 30) 32) u64 64),Z3761,(R (R u32 (R (R Z1651 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1651 u16 16) u30 30) 32) u64 64)⟩,⟨(R u107 Z2239 107),(R (R (R (R Z5446 u22 22) u27 27) u86 86) u91 91),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u23 Z320 23),Z2795,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z995,(R Z3235 u64 64),Z995,Z995⟩,⟨(R u45 Z1892 45),Z3861,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u107 Z2278 107),(R (R Z5695 u27 27) u91 91),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R u90 Z501 90),Z2856,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1040 u88 88),Z3454,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2050,Z4933,Z2050,Z2050⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z614,(R u90 Z2988 90),Z614,Z614⟩,⟨(R (R Z1437 u26 26) u27 27),Z3620,(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨Z2202,(R (R Z5196 u27 27) u91 91),Z2202,Z2202⟩,⟨(R u113 Z2511 113),(R (R Z7816 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z2677,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z774,(R u62 (R u45 Z3113 45) 62),Z774,Z774⟩,⟨(R Z1780 u97 97),Z3765,(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u43 Z2245 43),(R (R (R (R Z5451 u22 22) u27 27) u86 86) u91 91),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R u72 Z381 72),(R u23 Z2807 23),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z999,(R Z3262 u128 128),Z999,Z999⟩,⟨(R u109 Z1931 109),Z3874,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R u45 Z2312 45) u46 46),Z5854,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z2892 u88 88) u104 104) u128 128),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1279 u17 17) u26 26) u29 29),Z3460,(R (R (R Z1279 u17 17) u26 26) u29 29),(R (R (R Z1279 u17 17) u26 26) u29 29)⟩,⟨Z2061,(R (R Z4993 u27 27) u91 91),Z2061,Z2061⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z618,(R u43 Z3016 43),Z618,Z618⟩,⟨(R (R Z1464 u91 91) u96 96),Z3684,(R (R Z1464 u91 91) u96 96),(R (R Z1464 u91 91) u96 96)⟩,⟨(R u43 Z2213 43),(R (R Z5251 u27 27) u91 91),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z2628,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u109 Z659 109),(R u107 Z3037 107),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u32 Z1582 32),Z3733,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u43 Z2223 43),Z5306,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u72 Z186 72),(R u113 Z2720 113),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u72 Z812 72),(R u109 (R u93 Z3151 93) 109),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1850,Z3829,Z1850,Z1850⟩,⟨(R u107 Z2269 107),(R (R Z5682 u27 27) u91 91),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z459,Z2830,Z459,Z459⟩,⟨Z1007,Z3378,Z1007,Z1007⟩,⟨(R Z1964 u46 46),Z3880,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R u109 Z2328 109),(R Z6819 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z565,(R u62 Z2958 62),Z565,Z565⟩,⟨(R u94 (R u90 Z1344 90) 94),Z3581,(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z4998 u27 27) u91 91),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z7424 u88 88),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2667,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),(R Z3099 u128 128),(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46)⟩,⟨(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64),Z3758,(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64)⟩,⟨(R u107 Z2229 107),(R (R Z5360 u27 27) u91 91),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z2784 u86 86) u126 126),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z991,Z3211,Z991,Z991⟩,⟨(R Z1885 u104 104),Z3855,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u107 Z2274 107),(R (R Z5690 u27 27) u91 91),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨(R Z483 u26 26),(R Z2838 u87 87),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1036 u88 88),Z3434,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2018,Z3885,Z2018,Z2018⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z590 u16 16),(R u90 Z2982 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u32 Z1430 32),Z3617,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2176 u46 46),Z5044,(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7507 u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩⟩,⟨⟨⟨Z161,Z2674,Z161,Z161⟩,⟨(R Z748 u16 16),(R Z3103 u128 128),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1731,Z3762,Z1731,Z1731⟩,⟨(R u107 Z2240 107),(R (R (R (R Z5448 u22 22) u27 27) u86 86) u91 91),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u72 Z328 72),(R u23 Z2796 23),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z996,(R Z3258 u128 128),Z996,Z996⟩,⟨(R Z1913 u33 33),Z3864,(R Z1913 u33 33),(R Z1913 u33 33)⟩,⟨(R u45 Z2309 45),(R (R Z5697 u27 27) u91 91),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z512,(R Z2862 u64 64),Z512,Z512⟩,⟨(R u32 (R u23 Z1206 23) 32),Z3455,(R u32 (R u23 Z1206 23) 32),(R u32 (R u23 Z1206 23) 32)⟩,⟨Z2051,(R (R Z4940 u27 27) u91 91),Z2051,Z2051⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7384 u16 16) u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z615,Z2999,Z615,Z615⟩,⟨(R u90 Z1453 90),Z3661,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2204,(R (R (R (R Z5210 u22 22) u27 27) u86 86) u91 91),Z2204,Z2204⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨⟨(R u72 Z179 72),Z2679,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z775,(R u109 Z3143 109),Z775,Z775⟩,⟨(R Z1782 u97 97),Z3771,(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u43 Z2246 43),(R (R (R (R Z5453 u22 22) u27 27) u86 86) u91 91),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u72 Z384 72),Z2815,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1000,Z3263,Z1000,Z1000⟩,⟨Z1953,Z3875,Z1953,Z1953⟩,⟨(R u109 Z2315 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u107 Z545 107),Z2942,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 (R u90 Z1286 90) 93),Z3462,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨Z2063,(R (R Z4994 u27 27) u91 91),Z2063,Z2063⟩,⟨Z2435,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2435,Z2435⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z3021 u27 27),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u93 Z1518 93),Z3708,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u43 Z2214 43),(R (R Z5252 u27 27) u91 91),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2659,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u107 Z3042 107),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1614 93),Z3735,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u43 Z2224 43),(R (R (R (R Z5315 u22 22) u27 27) u86 86) u91 91),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u1 Z195 1),Z2734,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u72 Z821 72),(R (R u62 (R (R Z3181 u30 30) u46 46) 62) u64 64),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1853,Z3830,Z1853,Z1853⟩,⟨(R u107 Z2271 107),(R (R Z5684 u27 27) u91 91),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R u14 Z466 14),(R Z2835 u87 87),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1008,Z3412,Z1008,Z1008⟩,⟨(R Z1992 u104 104),Z3881,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u109 Z2356 109),(R Z6824 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z586 u16 16),(R u62 Z2963 62),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u94 (R u90 Z1345 90) 94),Z3614,(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z4999 u27 27) u91 91),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2483 u104 104),(R Z7429 u88 88),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2668,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R Z3100 u128 128),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46)⟩,⟨(R (R u32 (R (R Z1649 u16 16) u30 30) 32) u64 64),Z3759,(R (R u32 (R (R Z1649 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1649 u16 16) u30 30) 32) u64 64)⟩,⟨(R u107 Z2230 107),(R (R Z5362 u27 27) u91 91),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z300,(R (R Z2786 u86 86) u126 126),Z300,Z300⟩,⟨Z993,(R Z3232 u64 64),Z993,Z993⟩,⟨Z1887,Z3859,Z1887,Z1887⟩,⟨(R u107 Z2275 107),(R (R Z5692 u27 27) u91 91),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u90 Z488 90),Z2840,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1037 u88 88),Z3451,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2044 u104 104),(R (R Z4925 u27 27) u91 91),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z591 u16 16),Z2986,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u32 Z1431 32),Z3618,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2177 u46 46),Z5048,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u113 Z2506 113),Z7526,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z2675,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z772,(R Z3104 u128 128),Z772,Z772⟩,⟨Z1742,Z3763,Z1742,Z1742⟩,⟨(R u43 Z2243 43),(R (R (R (R Z5449 u22 22) u27 27) u86 86) u91 91),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u72 Z331 72),(R u23 Z2797 23),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z997,(R Z3260 u128 128),Z997,Z997⟩,⟨(R u109 Z1918 109),Z3866,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u45 Z2310 45),(R (R Z5699 u27 27) u91 91),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u43 Z519 43),(R Z2865 u64 64),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u32 (R u23 Z1210 23) 32),Z3456,(R u32 (R u23 Z1210 23) 32),(R u32 (R u23 Z1210 23) 32)⟩,⟨Z2052,(R (R (R (R Z4954 u22 22) u27 27) u86 86) u91 91),Z2052,Z2052⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7385 u16 16) u104 104),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z616,(R u43 Z3005 43),Z616,Z616⟩,⟨(R u90 Z1454 90),Z3672,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨Z2205,(R (R Z5249 u27 27) u91 91),Z2205,Z2205⟩,(R u49 Z2527 49)⟩⟩,⟨⟨⟨Z181,Z2680,Z181,Z181⟩,⟨Z776,(R u109 Z3145 109),Z776,Z776⟩,⟨(R u107 Z1815 107),Z3810,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u43 Z2248 43),(R (R Z5499 u22 22) u86 86),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z2818,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1002,Z3317,Z1002,Z1002⟩,⟨Z1955,Z3876,Z1955,Z1955⟩,⟨(R u109 Z2316 109),(R Z6794 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u107 Z547 107),Z2946,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 (R u90 Z1287 90) 93),Z3465,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z2066,(R (R Z4995 u27 27) u91 91),Z2066,Z2066⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z7399 u88 88),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R u107 Z3028 107),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1572,Z3710,Z1572,Z1572⟩,⟨(R u43 Z2217 43),(R (R Z5253 u27 27) u91 91),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2661,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z3075 u64 64),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1623 u87 87) u91 91) u96 96),Z3739,(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R (R Z1623 u87 87) u91 91) u96 96)⟩,⟨(R u43 Z2225 43),(R (R Z5357 u27 27) u91 91),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u1 Z201 1),(R u62 Z2748 62),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z988 u81 81) u87 87) u91 91),(R (R u62 (R (R Z3182 u30 30) u46 46) 62) u64 64),(R (R (R Z988 u81 81) u87 87) u91 91),(R (R (R Z988 u81 81) u87 87) u91 91)⟩,⟨Z1879,Z3842,Z1879,Z1879⟩,⟨(R u107 Z2272 107),(R (R Z5686 u27 27) u91 91),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u14 Z472 14),(R Z2836 u87 87),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1009,Z3432,Z1009,Z1009⟩,⟨(R Z1995 u104 104),Z3882,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u109 Z2357 109),Z6843,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z587 u16 16),(R Z2970 u26 26),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u94 (R u90 Z1346 90) 94),Z3615,(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨Z2155,(R (R Z5001 u27 27) u91 91),Z2155,Z2155⟩,⟨(R (R Z2485 u104 104) u128 128),Z7448,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z2671,Z141,Z141⟩,⟨Z724,(R Z3101 u128 128),Z724,Z724⟩,⟨(R (R u32 (R Z1650 u16 16) 32) u64 64),Z3760,(R (R u32 (R Z1650 u16 16) 32) u64 64),(R (R u32 (R Z1650 u16 16) 32) u64 64)⟩,⟨(R u107 Z2238 107),Z5408,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z318,Z2787,Z318,Z318⟩,⟨Z994,(R Z3234 u64 64),Z994,Z994⟩,⟨(R Z1888 u104 104),Z3860,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u107 Z2276 107),(R (R Z5693 u27 27) u91 91),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R u90 Z499 90),Z2844,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1038 u88 88),Z3452,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2046 u104 104),Z4932,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z612,(R u90 Z2987 90),Z612,Z612⟩,⟨(R u32 Z1432 32),Z3619,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2178 u46 46),Z5050,(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R u113 Z2507 113),(R Z7647 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z2676,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z773,(R u62 (R u45 Z3108 45) 62),Z773,Z773⟩,⟨Z1774,Z3764,Z1774,Z1774⟩,⟨(R u43 Z2244 43),(R (R (R (R Z5450 u22 22) u27 27) u86 86) u91 91),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u72 Z335 72),(R u23 Z2802 23),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z998,(R Z3261 u128 128),Z998,Z998⟩,⟨(R u109 Z1924 109),Z3873,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u45 Z2311 45),(R (R Z5701 u27 27) u91 91),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z2891 u88 88) u104 104) u128 128),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u32 Z1219 32),Z3458,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2057,(R (R Z4960 u22 22) u86 86),Z2057,Z2057⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z617,(R u43 Z3011 43),Z617,Z617⟩,⟨(R u90 Z1455 90),Z3680,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2212 43),(R (R Z5250 u27 27) u91 91),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u49 Z2528 49)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R u49 Z2687 49),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u72 Z808 72),(R u109 (R u93 Z3147 93) 109),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u107 Z1827 107),Z3816,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u43 Z2249 43),(R (R Z5679 u27 27) u91 91),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u1 Z414 1),Z2821,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1004,Z3321,Z1004,Z1004⟩,⟨Z1956,Z3878,Z1956,Z1956⟩,⟨(R u109 Z2317 109),Z6796,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u107 Z551 107),(R u62 Z2947 62),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u94 (R u90 Z1334 90) 94),Z3467,(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z4996 u27 27) u91 91),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z7401,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R u107 Z3031 107),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u32 (R u23 Z1580 23) 32),Z3713,(R u32 (R u23 Z1580 23) 32),(R u32 (R u23 Z1580 23) 32)⟩,⟨(R u43 Z2218 43),(R (R Z5255 u27 27) u91 91),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u113 Z2602 113)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10026 ok10026)
