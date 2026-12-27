import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s28925 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (node (lf 22542605918217) (lf 927851479636181020) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302231115) (lf 950349690858405902) (lf 5302231115) (lf 5302231115)) (node (lf 139104127393965) (lf 7010528450110397169700) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 900812294115631238) (lf 918841536971112478) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 97318390243469) (lf 9371846796239801221150) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406084) (lf 12617146428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880247) (lf 103365904662576) (lf 16577880247) (lf 16577880247))) (node (node (lf 1225005488064806920) (lf 1135017068199903304) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 2007229) (lf 7822320301741961707564) (lf 2007229) (lf 2007229)) (node (lf 6510321741) (lf 6936642381429482881036) (lf 6510321741) (lf 6510321741)) (lf 3244301)) (node (node (lf 86871821664394) (lf 9150503874056812068880) (lf 86871821664394) (lf 86871821664394)) (node (lf 1144019871287656606) (lf 139652204838996) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15638241477) (lf 738678309751390228) (lf 15638241477) (lf 15638241477)) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 1117009263874179100) (lf 15637749927) (lf 15637749927)) (node (lf 130305886871693) (lf 950367283447365652) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960177) (lf 7231970443788607258660) (lf 16040960177) (lf 16040960177))) (node (node (lf 24740957888523) (lf 12214255651) (lf 24740957888523) (lf 24740957888523)) (node (lf 4228259855) (lf 7379517376979811090472) (lf 4228259855) (lf 4228259855)) (node (lf 1777863) (lf 15570985064) (lf 1777863) (lf 1777863)) (node (lf 8523833459) (lf 8707718990081450033212) (lf 8523833459) (lf 8523833459))) (node (node (lf 10805715085) (lf 819734300642738192) (lf 10805715085) (lf 10805715085)) (node (lf 12282388647) (lf 7527136373262611120182) (lf 12282388647) (lf 12282388647)) (node (lf 1040479) (lf 7010501415318493364236) (lf 1040479) (lf 1040479)) (lf 3293467)) (node (node (lf 105014031999119) (lf 954849988058529820) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559217) (lf 9298077853035035983936) (lf 12953559217) (lf 12953559217)) (node (lf 15638257831) (lf 103364025614356) (lf 15638257831) (lf 15638257831)) (lf 3490125))) (node (node (node (lf 11074117765) (lf 13087408144) (lf 11074117765) (lf 11074117765)) (node (lf 1053936882281627786) (lf 8264916051025648255006) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405532684431) (lf 1044951123033391140) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528306045013) (lf 96768163708966) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 112711552868493) (lf 14227767331) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477609) (lf 7822284270745919422504) (lf 4362477609) (lf 4362477609)) (node (lf 8120901705) (lf 792721504474628104) (lf 8120901705) (lf 8120901705)) (lf 139104664527037)) (node (node (lf 5704491029) (lf 7084306408210998558736) (lf 5704491029) (lf 5704491029)) (node (lf 136352328237224) (lf 9298167919530025418806) (lf 136352328237224) (lf 136352328237224)) (node (lf 942181) (lf 7231916387398939181068) (lf 942181) (lf 942181)) (lf 3309861)) (node (node (lf 303139) (lf 900814488306286620) (lf 303139) (lf 303139)) (node (lf 46734412128261) (lf 9150512914241415659596) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257833) (lf 801734202898137130) (lf 15638257833) (lf 15638257833)) (lf 3391835))) (node (node (node (lf 13356032135) (lf 1597468) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350157) (lf 123155906297886) (lf 33538393350157) (lf 33538393350157)) (node (lf 1843401) (lf 1062965522348212272) (lf 1843401) (lf 1843401)) (node (lf 16980549861) (lf 8560136020396645777450) (lf 16980549861) (lf 16980549861))) (node (node (lf 87420906365063) (lf 17046986878) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953460881) (lf 9372080988917983051816) (lf 12953460881) (lf 12953460881)) (node (lf 679963) (lf 6936768480020026228744) (lf 679963) (lf 679963)) (lf 1148553160883421374)) (node (node (lf 10671546503) (lf 112159850332176) (lf 10671546503) (lf 10671546503)) (node (lf 35738356211743) (lf 138551887888456) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990851) (lf 127552744914956) (lf 1990851) (lf 1990851)) (lf 3359031)) (node (node (lf 15369314469) (lf 13422362652) (lf 15369314469) (lf 15369314469)) (node (lf 15503794375) (lf 950356287525617672) (lf 15503794375) (lf 15503794375)) (node (lf 68726792478765) (lf 1062952876890751036) (lf 68726792478765) (lf 68726792478765)) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 1144024264971190300) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 950363984509779982) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8523735147) (lf 93469494558756) (lf 8523735147) (lf 8523735147))) (node (node (lf 1812045835) (lf 1008893184392585246) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488486564) (lf 7822347315643144585246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002017000365523092) (lf 1044951124778221630) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2039929) (lf 8781505959779352690736) (lf 2039929) (lf 2039929))) (node (node (lf 97316511015053) (lf 1008918479804039244) (lf 97316511015053) (lf 97316511015053)) (node (lf 12684927125) (lf 9371900847131911159852) (lf 12684927125) (lf 12684927125)) (node (lf 8389369941) (lf 747685508469276684) (lf 8389369941) (lf 8389369941)) (lf 3408145)) (node (node (lf 10478164980977407000588) (lf 9298113855443775946768) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356260913) (lf 138555109113976) (lf 35738356260913) (lf 35738356260913)) (node (lf 15906676901) (lf 846764700808478740) (lf 15906676901) (lf 15906676901)) (lf 3293509))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289445) (lf 1144037459110920220) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906480269) (lf 1098994317488193556) (lf 15906480269) (lf 15906480269)) (node (lf 1941737) (lf 103365099356196) (lf 1941737) (lf 1941737))) (node (node (lf 42333143965709) (lf 1008906383028650038) (lf 42333143965709) (lf 42333143965709)) (node (lf 2886000655) (lf 9371765736944066543656) (lf 2886000655) (lf 2886000655)) (node (lf 2023635) (lf 1099009165123027054) (lf 2023635) (lf 2023635)) (node (lf 16980599019) (lf 127555966140476) (lf 16980599019) (lf 16980599019))) (node (node (lf 11879587985) (lf 918813493921284112) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841255) (lf 9298023804341949300790) (lf 105015642841255) (lf 105015642841255)) (node (lf 2089183) (lf 6272640659568023879692) (lf 2089183) (lf 2089183)) (lf 3473693)) (node (node (lf 8191210140627843072142) (lf 1144001175226662940) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 869299194305052832) (lf 9371873836529263165504) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15503777959) (lf 792723705108496420) (lf 15503777959) (lf 15503777959)) (lf 3539279))) (node (node (node (lf 13221798021) (lf 918841536031588368) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350187) (lf 100066161770526) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893214353) (lf 14161313828) (lf 13893214353) (lf 13893214353)) (node (lf 139104933028083) (lf 6567833617236861780010) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 918828891648401546) (lf 15033172003) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941055115281) (lf 7600959370658021179432) (lf 26941055115281) (lf 26941055115281)) (node (lf 14564368585) (lf 6493992579054663139336) (lf 14564368585) (lf 14564368585)) (lf 1139548160517701820)) (node (node (lf 14295408773) (lf 9150341744470226436112) (lf 14295408773) (lf 14295408773)) (node (lf 68723839311901) (lf 109964048269376) (lf 68723839311901) (lf 68723839311901)) (node (lf 942147) (lf 6936777489418304241676) (lf 942147) (lf 942147)) (lf 3162411)) (node (node (lf 1351843) (lf 1144008871808172060) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 9372062994310682837068) (lf 117111747322053) (lf 117111747322053)) (node (lf 9150634525732254580904) (lf 1044928582776586282) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408225))) (node (node (node (lf 2751602697) (lf 112163272884252) (lf 2751602697) (lf 2751602697)) (node (lf 59927477723173) (lf 7379562407478526738462) (lf 59927477723173) (lf 59927477723173)) (node (lf 1008919579920498832) (lf 950367285460631602) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2023543) (lf 8707718980185845383210) (lf 2023543) (lf 2023543))) (node (node (lf 927820697673220230) (lf 954868679756480547) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1378164161762451490) (lf 9150404810258172526636) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 104576584825608356753915930) (lf 8560090965708674318344) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3252619)) (node (node (lf 1261056275651919880) (lf 136349106503696) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 69823350956063) (lf 123158993305676) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315726437) (lf 747685508603494414) (lf 7315726437) (lf 7315726437)) (lf 3522871)) (node (node (lf 1368103) (lf 15033171996) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 950367282642059272) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429720636300764741676) (lf 12751994942) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 1117004865827602460) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551661581) (lf 1098994317085540366) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584176538450182222) (lf 8560081973902582349860) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10403029131) (lf 11275624488) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 9298113863140357341214) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 680007) (lf 1044951125180874820) (lf 680007) (lf 680007)) (node (lf 13872496543863466164312) (lf 107763951239216) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9731956873) (lf 1135030259721961507) (lf 9731956873) (lf 9731956873)) (node (lf 1098981675118133396) (lf 109963377180726) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 8389369885) (lf 882793497290637324) (lf 8389369885) (lf 8389369885)) (lf 3522833)) (node (node (lf 10478164998020038557708) (lf 756691601501437980) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1441187619047702576) (lf 7600959383852160712768) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9003074085041038983332) (lf 6494019607249497178132) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375433))) (node (node (node (lf 2483200005) (lf 107212047613968) (lf 2483200005) (lf 2483200005)) (node (lf 15637815465) (lf 8264898036627138740254) (lf 15637815465) (lf 15637815465)) (node (lf 8707854107422429315212) (lf 129756533358700) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852679219) (lf 127554355527716) (lf 7852679219) (lf 7852679219))) (node (node (lf 81000833945388945089052676) (lf 12886237248) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449436175) (lf 113260972589096) (lf 7449436175) (lf 7449436175)) (node (lf 1777753) (lf 6936606350433440595976) (lf 1777753) (lf 1777753)) (node (lf 68727732084797) (lf 134153036005436) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3422740499) (lf 1143993478645252112) (lf 3422740499) (lf 3422740499)) (node (lf 2039991) (lf 8265060179407863906358) (lf 2039991) (lf 2039991)) (node (lf 1585320401457348696) (lf 6567806579146423091212) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408159)) (node (node (lf 123708011454623) (lf 918826688060915740) (lf 123708011454623) (lf 123708011454623)) (node (lf 614467) (lf 9298167925027583557696) (lf 614467) (lf 614467)) (node (lf 66527500754985) (lf 1098968479770247204) (lf 66527500754985) (lf 66527500754985)) (lf 3473749))) (node (node (node (lf 2617319431) (lf 1144021517400522768) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 8264961087021922041886) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843407) (lf 1044951123167608870) (lf 1843407) (lf 1843407)) (node (lf 16443662549) (lf 8560081977201117233194) (lf 16443662549) (lf 16443662549))) (node (node (lf 1140973579) (lf 16643981347) (lf 1140973579) (lf 1140973579)) (node (lf 97318390276241) (lf 8265060171711282511912) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711885001) (lf 6272640657369000624136) (lf 16711885001) (lf 16711885001)) (lf 14093884496544902529118)) (node (node (lf 253975) (lf 9371720687753653223440) (lf 253975) (lf 253975)) (node (lf 11658900736126696652828) (lf 123158187999296) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1990885) (lf 8707709956493916209164) (lf 1990885) (lf 1990885)) (lf 3211569)) (node (node (lf 1351717) (lf 918834384642424860) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 9298167936022699835476) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040960235) (lf 846773497706807344) (lf 16040960235) (lf 16040960235)) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 136352529055772) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292645) (lf 8265006123018195828766) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 1098994319501459506) (lf 1728707) (lf 1728707)) (node (lf 7986896951) (lf 7010564485504485965872) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187857) (lf 1008911880586788928) (lf 1187857) (lf 1187857)) (node (lf 16308953267) (lf 109962706092076) (lf 16308953267) (lf 16308953267)) (node (lf 1810587) (lf 107761266884616) (lf 1810587) (lf 1810587)) (lf 3326211)) (node (node (lf 1269787) (lf 7527136352371890192400) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 116562057658446) (lf 8523341855) (lf 8523341855)) (node (lf 7852630117) (lf 6272631653468280750094) (lf 7852630117) (lf 7852630117)) (lf 3350935)) (node (node (lf 88859811120682653817520134) (lf 900825483422728220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12101460469257547055112) (lf 1098994316682887176) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 139104127639725) (lf 15973220462) (lf 139104127639725) (lf 139104127639725)) (lf 3162479)))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 128104447402149) (lf 1117005965339246620) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124504285601153036) (lf 950350790772703252) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17114718415) (lf 6936777502612443775012) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476885643) (lf 1135014319756378152) (lf 11476885643) (lf 11476885643)) (node (lf 7449485355) (lf 9298275992726942973982) (lf 7449485355) (lf 7449485355)) (node (lf 974871) (lf 14161576004) (lf 974871) (lf 974871)) (node (lf 16712016089) (lf 130853695766576) (lf 16712016089) (lf 16712016089))) (node (node (lf 88520417976457) (lf 1144052856904466556) (lf 88520417976457) (lf 88520417976457)) (node (lf 11437512784544503578662) (lf 123157516910646) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16980353237) (lf 6272631652368769122316) (lf 16980353237) (lf 16980353237)) (lf 3424537)) (node (node (lf 10551960982613777399822) (lf 864777994168942620) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691421857) (lf 9371846814931498893376) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047274535) (lf 8707655917696434176020) (lf 7047274535) (lf 7047274535)) (lf 3539273))) (node (node (node (lf 10000343173) (lf 878301992559493136) (lf 10000343173) (lf 10000343173)) (node (lf 10994736873683535806474) (lf 94568603549726) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12322920488879339945998) (lf 950357388916310052) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66528306159701) (lf 93469628776486) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 81000834017453136398098436) (lf 13423370312) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1450033) (lf 138549740404776) (lf 1450033) (lf 1450033)) (node (lf 729173) (lf 6051198663690790535176) (lf 729173) (lf 729173)) (lf 14020088513050675216444)) (node (node (lf 1946329107) (lf 9297870661063897497616) (lf 1946329107) (lf 1946329107)) (node (lf 1581225) (lf 8265096208204882935862) (lf 1581225) (lf 1581225)) (node (lf 15101304993) (lf 8707628891700623392780) (lf 15101304993) (lf 15101304993)) (lf 3522847)) (node (node (lf 123158188531870) (lf 1134999473395925020) (lf 123158188531870) (lf 123158188531870)) (node (lf 1613893) (lf 9150512912042392404040) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 1062940782262845478) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3424599))) (node (node (node (lf 11208302727) (lf 107214597963804) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964941) (lf 109961766567966) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758963857) (lf 14161330214) (lf 13758963857) (lf 13758963857)) (node (lf 136905641205973) (lf 6936777505910978658346) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 2080497675) (lf 16912449571) (lf 2080497675) (lf 2080497675)) (node (lf 11879686289) (lf 9298113868637915480104) (lf 11879686289) (lf 11879686289)) (node (lf 761883) (lf 7010510420318724866056) (lf 761883) (lf 761883)) (lf 115457101795695841518534718)) (node (node (lf 3691241495) (lf 9297978747454954586128) (lf 3691241495) (lf 3691241495)) (node (lf 16980091053) (lf 112163608428616) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 8707718963693170966540) (lf 1892547) (lf 1892547)) (lf 3227955)) (node (node (lf 10773348923200854310916) (lf 1116992771199516700) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670170696942895236) (lf 950337595827666952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772246187) (lf 11812470832) (lf 15772246187) (lf 15772246187)) (lf 3260771))) (node (node (node (lf 756683911430455428) (lf 756694358199435294) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 95119232770189) (lf 7822320294045380313118) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327135043605) (lf 1044951124644003900) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114800375) (lf 8560136023695180660784) (lf 17114800375) (lf 17114800375))) (node (node (lf 26939175837705) (lf 1135014321366990912) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466517) (lf 123156845821996) (lf 1466517) (lf 1466517)) (node (lf 2056347) (lf 7231763265011608305676) (lf 2056347) (lf 2056347)) (lf 3293449)) (node (node (lf 2080595979) (lf 7822320286348798918672) (lf 2080595979) (lf 2080595979)) (node (lf 140200686117023) (lf 139651802185806) (lf 140200686117023) (lf 140200686117023)) (node (lf 7852564517) (lf 96766553096206) (lf 7852564517) (lf 7852564517)) (lf 3473729)) (node (node (lf 8486322021408760414342) (lf 1008911876090232860) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595131529) (lf 950367282910494732) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484301) (lf 8560036937906308562980) (lf 16980484301) (lf 16980484301)) (lf 3277173))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 954873077803057180) (lf 57727112241189) (lf 57727112241189)) (node (lf 7181279307) (lf 950350790370050062) (lf 7181279307) (lf 7181279307)) (node (lf 9298226494919463764140) (lf 7231889378995314442276) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 900812294115631236) (lf 954870333990141982) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 130304007577765) (lf 8265060166213724373022) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117540287063797563540) (lf 14161510460) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783975) (lf 7231979457584931782704) (lf 17114783975) (lf 17114783975))) (node (node (lf 1225005488064790536) (lf 1135017070347386952) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 1351829) (lf 9150485875051465343020) (lf 1351829) (lf 1351829)) (node (lf 8389402717) (lf 8707529812508821061644) (lf 8389402717) (lf 8389402717)) (lf 3293453)) (node (node (lf 33537051025429) (lf 9298077826646756917264) (lf 33537051025429) (lf 33537051025429)) (node (lf 139650863194270) (lf 136354475212896) (lf 139650863194270) (lf 139650863194270)) (node (lf 15638241445) (lf 747685509006147604) (lf 15638241445) (lf 15638241445)) (lf 3195205))) (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 1135023662652096540) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832738501) (lf 1044951121959649300) (lf 14832738501) (lf 14832738501)) (node (lf 1958121) (lf 8560136017098110894116) (lf 1958121) (lf 1958121))) (node (node (lf 42333143932939) (lf 12215148598) (lf 42333143932939) (lf 42333143932939)) (node (lf 7449600049) (lf 7527091329569755938856) (lf 7449600049) (lf 7449600049)) (node (lf 2023641) (lf 1071986467847127148) (lf 2023641) (lf 2023641)) (node (lf 8523833451) (lf 104466221613116) (lf 8523833451) (lf 8523833451))) (node (node (lf 11879456909) (lf 9663905808) (lf 11879456909) (lf 11879456909)) (node (lf 12819292327) (lf 7600923349557583544374) (lf 12819292327) (lf 12819292327)) (node (lf 778271) (lf 8707601870102859120652) (lf 778271) (lf 778271)) (lf 3375389)) (node (node (lf 8191075032088930599054) (lf 1008893184392282140) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953559201) (lf 9371864829330008408128) (lf 12953559201) (lf 12953559201)) (node (lf 16040911047) (lf 107762072190996) (lf 16040911047) (lf 16040911047)) (lf 3359055))) (node (node (node (lf 13221601413) (lf 864780748316999696) (lf 13221601413) (lf 13221601413)) (node (lf 128654337392778) (lf 9150359766565317345310) (lf 128654337392778) (lf 128654337392778)) (node (lf 8781650092016033906830) (lf 1062965521542905892) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681444) (lf 8560090982201348735014) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 774698310208405636) (lf 14228414548) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288670225) (lf 8265006128515753967656) (lf 3288670225) (lf 3288670225)) (node (lf 729161) (lf 10738532360) (lf 729161) (lf 729161)) (lf 1139548161054703836)) (node (node (lf 46731190509573) (lf 7527028265980833103888) (lf 46731190509573) (lf 46731190509573)) (node (lf 1548349) (lf 9371954895824997842998) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 8707655913298387664908) (lf 876647) (lf 876647)) (lf 3326245)) (node (node (lf 319523) (lf 918828887084204060) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 9298086866831360507980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712016101) (lf 846770199171924010) (lf 16712016101) (lf 16712016101)) (lf 3440987))) (node (node (node (lf 1122313) (lf 107215269134364) (lf 1122313) (lf 1122313)) (node (lf 59927477755949) (lf 136350046027806) (lf 59927477755949) (lf 59927477755949)) (node (lf 15101141137) (lf 1098994319367241776) (lf 15101141137) (lf 15101141137)) (node (lf 16980549845) (lf 8707709972986590625834) (lf 16980549845) (lf 16980549845))) (node (node (lf 113810124972175) (lf 17047249022) (lf 113810124972175) (lf 113810124972175)) (node (lf 864788446778294416) (lf 100067101294636) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1007691) (lf 7010555456314998652936) (lf 1007691) (lf 1007691)) (lf 9408965512754617893054)) (node (node (lf 12282224791) (lf 113259361976336) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956087) (lf 139651399532616) (lf 69823350956087) (lf 69823350956087)) (node (lf 1597603) (lf 9003074034455920082956) (lf 1597603) (lf 1597603)) (lf 3408183)) (node (node (lf 11611185285) (lf 13690830876) (lf 11611185285) (lf 11611185285)) (node (lf 13490512007) (lf 950357387037261832) (lf 13490512007) (lf 13490512007)) (node (lf 68726792233005) (lf 1098981673909780540) (lf 68726792233005) (lf 68726792233005)) (lf 3228009)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 927853678659469340) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 950367283044712462) (lf 1679437) (lf 1679437)) (node (lf 69826438291535) (lf 6567833613938326896676) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2885787659) (lf 1008913529518686238) (lf 2885787659) (lf 2885787659)) (node (lf 8707655931444491223180) (lf 8265069173412979130398) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 729159) (lf 1062965523287736382) (lf 729159) (lf 729159)) (node (lf 66528440393833) (lf 9002866888664269963312) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9731956877) (lf 1144026468625399884) (lf 9731956877) (lf 9731956877)) (node (lf 16443220133) (lf 9150593961442522431532) (lf 16443220133) (lf 16443220133)) (node (lf 6241820701) (lf 765699906978791436) (lf 6241820701) (lf 6241820701)) (lf 3440913)) (node (node (lf 10478164998020038606868) (lf 9371954874934276915216) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1441187619047702576) (lf 139654620758136) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547845) (lf 10738630676) (lf 16443547845) (lf 16443547845)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 1597475) (lf 1409392645) (lf 1409392645)) (node (lf 11342749833) (lf 1144052852273938460) (lf 11342749833) (lf 11342749833)) (node (lf 130306960629957) (lf 14161182740) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941681) (lf 8560145024297365651492) (lf 1941681) (lf 1941681))) (node (node (lf 42334217707533) (lf 1135007172595253302) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449436199) (lf 105564391079976) (lf 7449436199) (lf 7449436199)) (node (lf 1630359) (lf 15973638254) (lf 1630359) (lf 1630359)) (node (lf 17114816755) (lf 9003074060844199149628) (lf 17114816755) (lf 17114816755))) (node (node (lf 6493974569610265067656) (lf 927820693310242832) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9076653868811560468630) (lf 9371810780636921724982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826975) (lf 6936723446222775697420) (lf 1826975) (lf 1826975)) (lf 3490077)) (node (node (lf 8191210140077751713934) (lf 819747494782369820) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1597507) (lf 8265096213702441074752) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 846766900637040676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375445))) (node (node (node (lf 7231862348606289805445) (lf 1008895936393117712) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 7084369466302363254814) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101190345) (lf 950362886608748582) (lf 15101190345) (lf 15101190345)) (node (lf 16712114419) (lf 6936768498711723900970) (lf 16712114419) (lf 16712114419))) (node (node (lf 918828891447050372) (lf 15033720928) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416605713) (lf 7822320299542938452008) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711885013) (lf 6936714436824497684488) (lf 16711885013) (lf 16711885013)) (lf 9335178535360133824700)) (node (node (lf 116558232961156) (lf 94567664025616) (lf 116558232961156) (lf 116558232961156)) (node (lf 68723570745373) (lf 112163071557696) (lf 68723570745373) (lf 68723570745373)) (node (lf 106994141370981130044981282) (lf 97865930522636) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244331)) (node (node (lf 1368227) (lf 12214255644) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 9372081008709192351820) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449976939) (lf 1062942981286101034) (lf 7449976939) (lf 7449976939)) (lf 3440993))) (node (node (node (lf 4899086345) (lf 116559171977244) (lf 4899086345) (lf 4899086345)) (node (lf 59926403915789) (lf 7527136360068471586846) (lf 59926403915789) (lf 59926403915789)) (node (lf 696403) (lf 1044951123972915250) (lf 696403) (lf 696403)) (node (lf 8523817079) (lf 104465013653546) (lf 8523817079) (lf 8523817079))) (node (node (lf 927828394321764490) (lf 954868679756505152) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11289920813158002606098) (lf 9297978762848117375020) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1827037) (lf 8781496930589865377800) (lf 1827037) (lf 1827037)) (lf 3285391)) (node (node (lf 153937533648916) (lf 138548129792016) (lf 153937533648916) (lf 153937533648916)) (node (lf 4228309023) (lf 136353133035596) (lf 4228309023) (lf 4228309023)) (node (lf 7852597349) (lf 792721504877281294) (lf 7852597349) (lf 7852597349)) (lf 3178813)) (node (node (lf 3691323431) (lf 16643981340) (lf 3691323431) (lf 3691323431)) (node (lf 57729259986953) (lf 1044951121154342920) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824868412175078228012) (lf 13154648132) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3244397)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 97318121824421) (lf 1135019264605519900) (lf 97318121824421) (lf 97318121824421)) (node (lf 12249124504285601153092) (lf 14161133582) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 17114718443) (lf 8707655926492527198244) (lf 17114718443) (lf 17114718443))) (node (node (lf 11476770955) (lf 13087604776) (lf 11476770955) (lf 11476770955)) (node (lf 3288686631) (lf 9371900839435329765406) (lf 3288686631) (lf 3288686631)) (node (lf 778263) (lf 1062965523690389572) (lf 778263) (lf 778263)) (node (lf 1693419988264484952) (lf 127555160834096) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 97317584773263) (lf 1135030259721961539) (lf 97317584773263) (lf 97317584773263)) (node (lf 1499191) (lf 112162400469046) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 1062937482385784844) (lf 15101305045) (lf 15101305045)) (lf 3293461)) (node (node (lf 1302559) (lf 774706000279355420) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 7822320312737077985344) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 6936741465019331723284) (lf 1892455) (lf 1892455)) (lf 3408201))) (node (node (node (lf 4630683653) (lf 756694357259911184) (lf 4630683653) (lf 4630683653)) (node (lf 128104984289417) (lf 9297915704756752678942) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695823) (lf 1728672) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 129753378816036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 81000834017446539126980612) (lf 12885450816) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600039) (lf 116559507521576) (lf 7449600039) (lf 7449600039)) (node (lf 6510288981) (lf 76974940848136) (lf 6510288981) (lf 6510288981)) (node (lf 68727732019261) (lf 127556100358206) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3422773267) (lf 6346391609265000529936) (lf 3422773267) (lf 3422773267)) (node (lf 12953510057) (lf 9298077847537477845046) (lf 12953510057) (lf 12953510057)) (node (lf 1585320401457348696) (lf 6936741460621285212172) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3440927)) (node (node (lf 123708011454609) (lf 927833887449874460) (lf 123708011454609) (lf 123708011454609)) (node (lf 1614019) (lf 9371954901322555981888) (lf 1614019) (lf 1614019)) (node (lf 66527500738633) (lf 11007164452) (lf 66527500738633) (lf 66527500738633)) (lf 3490133))) (node (node (node (lf 4764803079) (lf 107212987154460) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964965) (lf 9297978755151535980574) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101190289) (lf 1062965521677123622) (lf 15101190289) (lf 15101190289)) (node (lf 139104933028069) (lf 8707655929791062081578) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2080514063) (lf 16644333688) (lf 2080514063) (lf 2080514063)) (node (lf 11879686313) (lf 9298077839840896450600) (lf 11879686313) (lf 11879686313)) (node (lf 1117015867454554312) (lf 6494001586253917896712) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 14093884496544902398014)) (node (node (lf 188423) (lf 100065222246416) (lf 188423) (lf 188423)) (node (lf 12953559213) (lf 136352327729216) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 9002857861673805905932) (lf 1876163) (lf 1876163)) (lf 3244337)) (node (node (lf 10773096719422698307588) (lf 927841584031383580) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8412670172896167502018) (lf 9371954912317672259668) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906726059) (lf 1044931881311469616) (lf 15906726059) (lf 15906726059)) (lf 3539297))) (node (node (node (lf 92918464454791) (lf 138546787147804) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318390292621) (lf 9150449838557864919070) (lf 97318390292621) (lf 97318390292621)) (node (lf 1990867) (lf 14161428530) (lf 1990867) (lf 1990867)) (node (lf 8523800679) (lf 8707664940288851722288) (lf 8523800679) (lf 8523800679))) (node (node (lf 9346855575561) (lf 1008911876090257472) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089971177395601554) (lf 112161729380396) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728715) (lf 127552476479496) (lf 1728715) (lf 1728715)) (lf 3350935)) (node (node (lf 2080612379) (lf 7600923328666862616592) (lf 2080612379) (lf 2080612379)) (node (lf 11732696719620923899934) (lf 123159127523406) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 7315693637) (lf 7010510423617259749390) (lf 7315693637) (lf 7315693637)) (lf 3375425)) (node (node (lf 819747502366670982) (lf 918839882200645660) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12101532535098123534344) (lf 14161084424) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16980484325) (lf 16375873652) (lf 16980484325) (lf 16980484325)) (lf 3285391)))) (node (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 97318121824393) (lf 1135020364117164060) (lf 97318121824393) (lf 97318121824393)) (node (lf 12249124504285601103884) (lf 950356288330924052) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1144045712696983758) (lf 7010564478907416199204) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 13624500363) (lf 11544059948) (lf 13624500363) (lf 13624500363)) (node (lf 4228259879) (lf 9372080983420424912926) (lf 4228259879) (lf 4228259879)) (node (lf 103367511432038938879508502) (lf 1062977069569114216) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1121531563521933528) (lf 134152230699056) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 97316510998665) (lf 711647907975233552) (lf 97316510998665) (lf 97316510998665)) (node (lf 11437512784544503578646) (lf 136351656640566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16980353229) (lf 6493992581253686394892) (lf 16980353229) (lf 16980353229)) (lf 3473689)) (node (node (lf 10551960982613777367054) (lf 900806791724777500) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575601) (lf 7600977398250670227520) (lf 12953575601) (lf 12953575601)) (node (lf 7449927719) (lf 96766955749396) (lf 7449927719) (lf 7449927719)) (lf 3375437))) (node (node (node (lf 11074084997) (lf 9663963152) (lf 11074084997) (lf 11074084997)) (node (lf 94569476931722) (lf 7379472335485979164702) (lf 94569476931722) (lf 94569476931722)) (node (lf 12322920488879339913230) (lf 950362886474530852) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727329415253) (lf 6936768496512700645414) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 95117487743115) (lf 13691543628) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288703017) (lf 139649252048936) (lf 3288703017) (lf 3288703017)) (node (lf 6510288969) (lf 6567707497755597504520) (lf 6510288969) (lf 6510288969)) (lf 14020088513050138345532)) (node (node (lf 5704425491) (lf 9371657637358869921808) (lf 5704425491) (lf 5704425491)) (node (lf 2040001) (lf 9298113876334496874550) (lf 2040001) (lf 2040001)) (node (lf 1013431976714764448) (lf 9002776796880513089548) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178789)) (node (node (lf 1008911880453079184) (lf 1144006672784883740) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 46734412161093) (lf 9298086864632337252424) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282128667113555558440) (lf 1071947981517602854) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490135))) (node (node (node (lf 11208351879) (lf 286748) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350181) (lf 112160789856286) (lf 33538393350181) (lf 33538393350181)) (node (lf 1843405) (lf 14161362986) (lf 1843405) (lf 1843405)) (node (lf 16712114405) (lf 8707664936990316838954) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080497671) (lf 16912769148) (lf 2080497671) (lf 2080497671)) (node (lf 106114751733905) (lf 9371900844932887904296) (lf 106114751733905) (lf 106114751733905)) (node (lf 778315) (lf 8560036922513145774088) (lf 778315) (lf 778315)) (lf 1148555360443678942)) (node (node (lf 3691175943) (lf 9371765723749927010320) (lf 3691175943) (lf 3691175943)) (node (lf 138551351550124) (lf 116561655005256) (lf 138551351550124) (lf 138551351550124)) (node (lf 1990891) (lf 104463000387596) (lf 1990891) (lf 1990891)) (lf 3277107)) (node (node (lf 11611218085) (lf 1135007169977434140) (lf 11611218085) (lf 11611218085)) (node (lf 8412670172895966150788) (lf 950340894362599432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9224444023324234301610) (lf 11946688562) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309923))) (node (node (node (lf 900799099506311300) (lf 10940039198) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125925) (lf 8265042151815214858270) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726248130400632900) (lf 1062965523153518652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130791) (lf 8707709976285125509168) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035244958226898321416) (lf 1144021520621748288) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 2007219) (lf 136350985551916) (lf 2007219) (lf 2007219)) (node (lf 9224371956932425629850) (lf 720657313635139596) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326217)) (node (node (lf 10404098780955983101962) (lf 9150485859658302554128) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200551833759) (lf 123159530176596) (lf 140200551833759) (lf 140200551833759)) (node (lf 6778560549) (lf 8781496933888400261134) (lf 6778560549) (lf 6778560549)) (lf 3506497)) (node (node (lf 1035927981061849222) (lf 1116998268757737500) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270217) (lf 1062965519932293132) (lf 14564270217) (lf 14564270217)) (node (lf 16980484269) (lf 6494019616045590200356) (lf 16980484269) (lf 16980484269)) (lf 3309941))))) (node (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 1117002666804314140) (lf 26940786663433) (lf 26940786663433)) (node (lf 7181295691) (lf 950356287928270862) (lf 7181295691) (lf 7181295691)) (node (lf 1957999) (lf 8560054952304818077732) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 1008893184392323102) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 9298077834343338311710) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 12617244732) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783927) (lf 8560145030894435418160) (lf 17114783927) (lf 17114783927))) (node (node (lf 79724190736521) (lf 1144024269602144328) (lf 79724190736521) (lf 79724190736521)) (node (lf 2007205) (lf 7822338316140471222316) (lf 2007205) (lf 2007205)) (node (lf 6510321693) (lf 81373255860236) (lf 6510321693) (lf 6510321693)) (lf 3326221)) (node (node (lf 33537050976269) (lf 9150512881256066826256) (lf 33537050976269) (lf 33537050976269)) (node (lf 139650796011678) (lf 138553498501216) (lf 139650796011678) (lf 139650796011678)) (node (lf 16443613413) (lf 765699907515662356) (lf 16443613413) (lf 16443613413)) (lf 3227973))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (node (lf 11879653541) (lf 1144030862041055260) (lf 11879653541) (lf 11879653541)) (node (lf 15906480325) (lf 1062965520469164052) (lf 15906480325) (lf 15906480325)) (node (lf 16040927409) (lf 8707709969688055742500) (lf 16040927409) (lf 16040927409))) (node (node (lf 15944059559941) (lf 12214362166) (lf 15944059559941) (lf 15944059559941)) (node (lf 7449485327) (lf 7600878305864728363048) (lf 7449485327) (lf 7449485327)) (node (lf 1777815) (lf 1099008065611399276) (lf 1777815) (lf 1777815)) (node (lf 17114833147) (lf 8707746011679214305340) (lf 17114833147) (lf 17114833147))) (node (node (lf 10805715081) (lf 864770297587531792) (lf 10805715081) (lf 10805715081)) (node (lf 12819292311) (lf 7822284278442500816950) (lf 12819292311) (lf 12819292311)) (node (lf 1843423) (lf 9002749775282748817420) (lf 1843423) (lf 1843423)) (lf 3391773)) (node (node (lf 8191210140627843104918) (lf 1116979577059786780) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557105825) (lf 8265069192104676802624) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040911015) (lf 134150351650836) (lf 16040911015) (lf 16040911015)) (lf 3440975))) (node (node (node (lf 11074183301) (lf 878307490117713936) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 9297933719155262193694) (lf 1417261) (lf 1417261)) (node (lf 13893214409) (lf 1071972720797663268) (lf 13893214409) (lf 13893214409)) (node (lf 13724918087124272316500) (lf 103365233573926) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 918813498284261508) (lf 14227767363) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362477585) (lf 9371810772940340330536) (lf 4362477585) (lf 4362477585)) (node (lf 991321) (lf 6125057697579801018376) (lf 991321) (lf 991321)) (lf 1139548161054703804)) (node (node (lf 10182981046450943836164) (lf 7822176171160722800656) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738221912093) (lf 9372062982216054931510) (lf 35738221912093) (lf 35738221912093)) (node (lf 942187) (lf 9002803818478277361676) (lf 942187) (lf 942187)) (lf 3162407)) (node (node (lf 352291) (lf 954857684640038940) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 9298167931624653324364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241449) (lf 855777398426681386) (lf 15638241449) (lf 15638241449)) (lf 3318163))) (node (node (node (lf 4899020807) (lf 109964249595932) (lf 4899020807) (lf 4899020807)) (node (lf 59926672416781) (lf 138549069316126) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646737) (lf 11811840048) (lf 1646737) (lf 1646737)) (node (lf 16443547861) (lf 9002857878166480322602) (lf 16443547861) (lf 16443547861))) (node (node (lf 711647915559436422) (lf 900827140743299136) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466419) (lf 7822239236948668891180) (lf 1466419) (lf 1466419)) (node (lf 614427) (lf 8560081958509419560968) (lf 614427) (lf 614427)) (lf 3162371)) (node (node (lf 819742003734659206) (lf 116557896908816) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592287) (lf 113263388508236) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 129751768203276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424567)) (node (node (lf 15369347237) (lf 13825064988) (lf 15369347237) (lf 15369347237)) (node (lf 8486430125394151096454) (lf 950362884595482632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788191944845590604) (lf 12617777212) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 954875276826345500) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336231399437) (lf 1062965520066510862) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 6936768495413189017636) (lf 8523735143) (lf 8523735143))) (node (node (lf 2885804043) (lf 1134996726899245086) (lf 2885804043) (lf 2885804043)) (node (lf 8707709976289488486540) (lf 9298086841542593069086) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 974937) (lf 14161526846) (lf 974937) (lf 974937)) (node (lf 1693419988264583272) (lf 104465416306736) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88520417992841) (lf 1144030866671910996) (lf 88520417992841) (lf 88520417992841)) (node (lf 16443220117) (lf 9372062976718496792620) (lf 16443220117) (lf 16443220117)) (node (lf 8389369933) (lf 792721504743063564) (lf 8389369933) (lf 8389369933)) (lf 3457297)) (node (node (lf 10478164998020038606860) (lf 9298275985030361579536) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187619047702576) (lf 139654889193596) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547813) (lf 6936714443421567451156) (lf 16443547813) (lf 16443547813)) (lf 3293511))) (node (node (node (lf 2483134469) (lf 89619861569552) (lf 2483134469) (lf 2483134469)) (node (lf 15637749925) (lf 92369580261406) (lf 15637749925) (lf 15637749925)) (node (lf 130305886822541) (lf 116011094507580) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908913) (lf 8707718976887310499876) (lf 1908913) (lf 1908913))) (node (node (lf 42334217805837) (lf 1135014320695902262) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228210703) (lf 109962437656616) (lf 4228210703) (lf 4228210703)) (node (lf 2023575) (lf 16376291444) (lf 2023575) (lf 2023575)) (node (lf 17114816747) (lf 129754989428796) (lf 17114816747) (lf 17114816747))) (node (node (lf 3422724115) (lf 1116971880478375952) (lf 3422724115) (lf 3422724115)) (node (lf 1581239) (lf 9298059833138968330294) (lf 1581239) (lf 1581239)) (node (lf 1843297) (lf 8707610877302113878028) (lf 1843297) (lf 1843297)) (lf 3522845)) (node (node (lf 106113677910161) (lf 11274616860) (lf 106113677910161) (lf 106113677910161)) (node (lf 565315) (lf 9298113881832055013440) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 882795697656070180) (lf 1908841) (lf 1908841)) (lf 3391829))) (node (node (node (lf 1105927) (lf 1134996725959720976) (lf 1105927) (lf 1105927)) (node (lf 59926672416811) (lf 7527091324072197799966) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695945) (lf 950363986120392742) (lf 1695945) (lf 1695945)) (node (lf 139104664576213) (lf 7010555475006696325162) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 918828891648401540) (lf 15033172035) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737416572945) (lf 8265042157312772997160) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101272265) (lf 8560027915313891016712) (lf 15101272265) (lf 15101272265)) (lf 1139544861982818492)) (node (node (lf 1237015) (lf 8264916043329066860560) (lf 1237015) (lf 1237015)) (node (lf 1423172670715166748) (lf 113262583201856) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1892581) (lf 7010609501709550452748) (lf 1892581) (lf 1892581)) (lf 3260715)) (node (node (lf 1400995) (lf 864791188308672540) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 8265096221399022469198) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315742763) (lf 1098971778305130538) (lf 7315742763) (lf 7315742763)) (lf 3473761))) (node (node (node (lf 40134926016521) (lf 116561319460892) (lf 40134926016521) (lf 40134926016521)) (node (lf 59927477723149) (lf 7600923336363444011038) (lf 59927477723149) (lf 59927477723149)) (node (lf 679955) (lf 1062965522482430002) (lf 679955) (lf 679955)) (node (lf 8121147447) (lf 107763548586026) (lf 8121147447) (lf 8121147447))) (node (node (lf 927828394321764486) (lf 954870336271843392) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1378164161560985618) (lf 9371765739143089799212) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1810643) (lf 103363220307976) (lf 1810643) (lf 1810643)) (lf 3293443)) (node (node (lf 153937533648904) (lf 139647641436176) (lf 153937533648904) (lf 153937533648904)) (node (lf 8523341879) (lf 138552156323916) (lf 8523341879) (lf 8523341879)) (node (lf 7047258181) (lf 1071944681774759950) (lf 7047258181) (lf 7047258181)) (lf 3309885)) (node (node (lf 3691307015) (lf 16912449564) (lf 3691307015) (lf 3691307015)) (node (lf 57729259970569) (lf 1062965519663857672) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484331) (lf 15570567272) (lf 16980484331) (lf 16980484331)) (lf 3309933)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 1144026463994478620) (lf 11342766245) (lf 11342766245)) (node (lf 12249052438445024641036) (lf 116009215361044) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 17114718439) (lf 9002803831672416895012) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624254603) (lf 900827139132686376) (lf 13624254603) (lf 13624254603)) (node (lf 4228259883) (lf 9298167906335885885470) (lf 4228259883) (lf 4228259883)) (node (lf 974919) (lf 1071972722945146948) (lf 974919) (lf 974919)) (node (lf 1693419988130267224) (lf 9003074054247129382960) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10805715087) (lf 1135030264486920288) (lf 10805715087) (lf 10805715087)) (node (lf 34638307680295) (lf 113261912113206) (lf 34638307680295) (lf 34638307680295)) (node (lf 16980386013) (lf 1098966279404814348) (lf 16980386013) (lf 16980386013)) (lf 3375385)) (node (node (lf 10551960965571011592206) (lf 819741997224149020) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223011888) (lf 8265042170506912530496) (lf 175926223011888) (lf 175926223011888)) (node (lf 7449944167) (lf 6936768486617095995412) (lf 7449944167) (lf 7449944167)) (lf 3424585))) (node (node (node (lf 4630814725) (lf 878294295977984016) (lf 4630814725) (lf 4630814725)) (node (lf 8560081976655523119240) (lf 9371702681051725103134) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12322920488879339946054) (lf 1826976) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2007157) (lf 6494019617145101828134) (lf 2007157) (lf 2007157))) (node (node (lf 81000834017453136398098442) (lf 13087801408) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449403407) (lf 123156577386536) (lf 7449403407) (lf 7449403407)) (node (lf 5973385289) (lf 6936615357632695353352) (lf 5973385289) (lf 5973385289)) (lf 68727329366077)) (node (node (lf 7748434236364146507923) (lf 86871082516496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688375) (lf 9371864823832450269238) (lf 16711688375) (lf 16711688375)) (node (lf 193520556818524) (lf 7010528436916257636364) (lf 193520556818524) (lf 193520556818524)) (lf 3473695)) (node (node (lf 105563922088080) (lf 954855485616750620) (lf 105563922088080) (lf 105563922088080)) (node (lf 1630403) (lf 9150503904843137646664) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 792724804620124198) (lf 66527500509225) (lf 66527500509225)) (lf 3539285))) (node (node (node (lf 4765048839) (lf 107213926793244) (lf 4765048839) (lf 4765048839)) (node (lf 33538124898317) (lf 9371765731446508404766) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695889) (lf 1071972720931880998) (lf 1695889) (lf 1695889)) (node (lf 139104933028053) (lf 9002803834970951778346) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 43432789811215) (lf 16643981379) (lf 43432789811215) (lf 43432789811215)) (node (lf 106114751766673) (lf 9298086847040151207976) (lf 106114751766673) (lf 106114751766673)) (node (lf 761931) (lf 6567788562548890320904) (lf 761931) (lf 761931)) (lf 14093884496544365527102)) (node (node (lf 450583) (lf 7379517363785671557136) (lf 450583) (lf 450583)) (node (lf 16980123837) (lf 138551351017536) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 103363488743436) (lf 1876131) (lf 1876131)) (lf 3326257)) (node (node (lf 10773348923201055662114) (lf 954863182198259740) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7822338331541218279556) (lf 9372081019704308629600) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040943787) (lf 1062946279820984368) (lf 16040943787) (lf 16040943787)) (lf 3162467))) (node (node (node (lf 92918464454789) (lf 138551552344092) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304007577771) (lf 9298023791147809767454) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728659) (lf 950363987596787772) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 7010609521500759752752) (lf 8523800631) (lf 8523800631))) (node (node (lf 26939175854093) (lf 1008913531800387648) (lf 26939175854093) (lf 26939175854093)) (node (lf 1548467) (lf 113261241024556) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 5460875833932270125068) (lf 2056403) (lf 2056403)) (lf 3547567)) (node (node (lf 1946378259) (lf 9298023783451228373008) (lf 1946378259) (lf 1946378259)) (node (lf 106115691372703) (lf 136353267253326) (lf 106115691372703) (lf 106115691372703)) (node (lf 7315693605) (lf 7010528438015769264142) (lf 7315693605) (lf 7315693605)) (lf 3408193)) (node (node (lf 1035927981128999074) (lf 927847081589604380) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15638012101) (lf 950340894631034892) (lf 15638012101) (lf 15638012101)) (node (lf 15906676941) (lf 6494001601647080685604) (lf 15906676941) (lf 15906676941)) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 128104984289447) (lf 1144027563506122780) (lf 128104984289447) (lf 128104984289447)) (node (lf 130305886871749) (lf 950357387842568212) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960233) (lf 8707664933691781955620) (lf 16040960233) (lf 16040960233))) (node (node (lf 1155085) (lf 13087637548) (lf 1155085) (lf 1155085)) (node (lf 3288653839) (lf 94569274638376) (lf 3288653839) (lf 3288653839)) (node (lf 1777875) (lf 1071984268823871592) (lf 1777875) (lf 1777875)) (node (lf 2056315) (lf 103366038880306) (lf 2056315) (lf 2056315))) (node (node (lf 9731940489) (lf 756683904920027152) (lf 9731940489) (lf 9731940489)) (node (lf 11437512780695877238806) (lf 138550679928886) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 794719) (lf 6567779557548658819084) (lf 794719) (lf 794719)) (lf 3490073)) (node (node (lf 105014166282383) (lf 918821190502694940) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575585) (lf 7822338327135587500096) (lf 12953575585) (lf 12953575585)) (node (lf 6912794663) (lf 8560136008302017871892) (lf 6912794663) (lf 6912794663)) (lf 3391821))) (node (node (node (lf 13221568645) (lf 10939924496) (lf 13221568645) (lf 13221568645)) (node (lf 128654404575394) (lf 7527046288075924013086) (lf 128654404575394) (lf 128654404575394)) (node (lf 100949364644899552838074382) (lf 950363985986175012) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727597867109) (lf 7010555472807673069606) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 112709673787531) (lf 13691805772) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362477613) (lf 7379562412976084877352) (lf 4362477613) (lf 4362477613)) (node (lf 8120967257) (lf 9002677715489687502856) (lf 8120967257) (lf 8120967257)) (lf 14020088509751603462204)) (node (node (lf 46731190509587) (lf 6715371526736136437776) (lf 46731190509587) (lf 46731190509587)) (node (lf 2039977) (lf 9371900852629469298742) (lf 2039977) (lf 2039977)) (node (lf 843877) (lf 93467883945996) (lf 843877) (lf 843877)) (lf 3195173)) (node (node (lf 1008911880453079184) (lf 819749693805658140) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 46734143692805) (lf 8265096218100487585864) (lf 46734143692805) (lf 46734143692805)) (node (lf 16712016103) (lf 11141382182) (lf 16712016103) (lf 16712016103)) (lf 3539287))) (node (node (node (lf 13355835527) (lf 1335324) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 113260301500446) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101173905) (lf 950362887279837232) (lf 15101173905) (lf 15101173905)) (node (lf 16712114389) (lf 7010609518202224869418) (lf 16712114389) (lf 16712114389))) (node (node (lf 5301854223) (lf 16912449603) (lf 5301854223) (lf 5301854223)) (node (lf 12953460905) (lf 9298167911833444024360) (lf 12953460905) (lf 12953460905)) (node (lf 680011) (lf 6494019600652427411464) (lf 680011) (lf 680011)) (lf 1148555360443547838)) (node (node (lf 10671546515) (lf 105562780467216) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 123158724870216) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 8707745985290935238668) (lf 1925315) (lf 1925315)) (lf 3309875)) (node (node (lf 125905692598437) (lf 1144014369366392860) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302198343) (lf 950349690455752712) (lf 5302198343) (lf 5302198343)) (node (lf 1941613) (lf 855787294031331388) (lf 1941613) (lf 1941613)) (lf 3342691))) (node (node (node (lf 7379454313395251101828) (lf 13087522846) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304812884139) (lf 9150485867354883948574) (lf 130304812884139) (lf 130304812884139)) (node (lf 102762089264516544363790356) (lf 1071972722408276028) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130743) (lf 8781496952580097933360) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224988445433233416) (lf 918844280247222307) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1548453) (lf 138550008840236) (lf 1548453) (lf 1548453)) (node (lf 1810525) (lf 6272559594774731063308) (lf 1810525) (lf 1810525)) (lf 3178765)) (node (node (lf 10671579283) (lf 9298059812248247402512) (lf 10671579283) (lf 10671579283)) (node (lf 105565935550622) (lf 136353669906516) (lf 105565935550622) (lf 105565935550622)) (node (lf 15906709733) (lf 103363622961166) (lf 15906709733) (lf 15906709733)) (lf 3522881)) (node (node (lf 1384489) (lf 1135012667535654940) (lf 1384489) (lf 1384489)) (node (lf 15638012041) (lf 1098994316951322636) (lf 15638012041) (lf 15638012041)) (node (lf 15906480301) (lf 6567806592340562624548) (lf 15906480301) (lf 15906480301)) (lf 3342709))))) (node (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 1135017065582231580) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772262603) (lf 950362884998135822) (lf 15772262603) (lf 15772262603)) (node (lf 69826438324303) (lf 8707628904894762926116) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1006739467) (lf 1008895937332641822) (lf 1006739467) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 9371864810638310735902) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9002984002601856041108) (lf 14966816828) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 8707718983484380266544) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520417992845) (lf 954875284275494988) (lf 88520417992845) (lf 88520417992845)) (node (lf 2007189) (lf 9150539918246993887276) (lf 2007189) (lf 2007189)) (node (lf 6241820749) (lf 738678309214519308) (lf 6241820749) (lf 6241820749)) (lf 3375377)) (node (node (lf 10478020865789331144716) (lf 9298086833846011674640) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1581121) (lf 139653010145376) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 792721505279934484) (lf 15906676933) (lf 15906676933)) (lf 3260741))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 97318121808009) (lf 1135030259721961500) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758931085) (lf 1071972719723921428) (lf 13758931085) (lf 13758931085)) (node (lf 1958065) (lf 9002857874867945439268) (lf 1958065) (lf 1958065))) (node (node (lf 24740957921293) (lf 13087719478) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228210727) (lf 9297978760649094119464) (lf 4228210727) (lf 4228210727)) (node (lf 1728711) (lf 15839420524) (lf 1728711) (lf 1728711)) (node (lf 16980599027) (lf 107764756545596) (lf 16980599027) (lf 16980599027))) (node (node (lf 11879456905) (lf 900799095143366672) (lf 11879456905) (lf 11879456905)) (node (lf 12282290327) (lf 8265006136212335362102) (lf 12282290327) (lf 12282290327)) (node (lf 1827023) (lf 90169349013516) (lf 1827023) (lf 1827023)) (lf 3440925)) (node (node (lf 8191210140627843104910) (lf 1134993975837704220) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953460897) (lf 9298086860234290741312) (lf 12953460897) (lf 12953460897)) (node (lf 16577781927) (lf 765702107344224292) (lf 16577781927) (lf 16577781927)) (lf 3457359))) (node (node (node (lf 13221666949) (lf 900827137522073616) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 9371720695450234617886) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695949) (lf 1098994318561935396) (lf 1695949) (lf 1695949)) (node (lf 13724936101522781798484) (lf 104464745218086) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7527046280383705464964) (lf 14228676692) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416605737) (lf 7527172394363048755240) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101272277) (lf 6272631650169745866760) (lf 15101272277) (lf 15101272277)) (lf 1139548161054572732)) (node (node (lf 14295408787) (lf 8264898028930557345808) (lf 14295408787) (lf 14295408787)) (node (lf 68723839311917) (lf 9372080996614564446262) (lf 68723839311917) (lf 68723839311917)) (node (lf 876611) (lf 96766418878476) (lf 876611) (lf 876611)) (lf 3227943)) (node (node (lf 417827) (lf 1116987273641295900) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 9371954907919625748556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712016073) (lf 882798996190953514) (lf 16712016073) (lf 16712016073)) (lf 3375457))) (node (node (node (lf 4899020805) (lf 112155286593564) (lf 4899020805) (lf 4899020805)) (node (lf 33538124849165) (lf 139648580960286) (lf 33538124849165) (lf 33538124849165)) (node (lf 1843345) (lf 950362887414054962) (lf 1843345) (lf 1843345)) (node (lf 9298276040563618513108) (lf 103365502009386) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7600770206283894702214) (lf 918841539252813888) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1378131176212152338) (lf 8264961094718503436332) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1007643) (lf 96766150443016) (lf 1007643) (lf 1007643)) (lf 3227907)) (node (node (lf 153933104447496) (lf 123154966773776) (lf 153933104447496) (lf 153933104447496)) (node (lf 8523358271) (lf 116561923440716) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 134149814779916) (lf 1876069) (lf 1876069)) (lf 3506487)) (node (node (lf 8412490009117514285188) (lf 14227767324) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 950363984107126792) (lf 1646665) (lf 1646665)) (node (lf 13429788191944845590572) (lf 1062953976402378814) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342697)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 1008918473160097820) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710733) (lf 1071972719321268238) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523735119) (lf 7010555471708161441828) (lf 8523735119) (lf 8523735119))) (node (node (lf 9597722763) (lf 1135014319085289502) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 8265096195010743402526) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 729111) (lf 14966833214) (lf 729111) (lf 729111)) (node (lf 1693419988264583256) (lf 8707746005082144538672) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 97316511015049) (lf 1117015865977405536) (lf 97316511015049) (lf 97316511015049)) (node (lf 16443023509) (lf 105565330604086) (lf 16443023509) (lf 16443023509)) (node (lf 6241755165) (lf 846764700271607820) (lf 6241755165) (lf 6241755165)) (lf 3490065)) (node (node (lf 85837127663780156267462668) (lf 9372080975723843518480) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 175926223028284) (lf 7527172407557188288576) (lf 175926223028284) (lf 175926223028284)) (node (lf 15369543845) (lf 6936723450620822208532) (lf 15369543845) (lf 15369543845)) (lf 3342663))) (node (node (node (lf 4630618117) (lf 79169333723152) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 7379454321087469649950) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306960629901) (lf 116011631378500) (lf 130306960629901) (lf 130306960629901)) (node (lf 130857723297968) (lf 104464611000356) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 80999653353768227677749252) (lf 12885426211) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600043) (lf 112161460944936) (lf 7449600043) (lf 7449600043)) (node (lf 9076798002143725928598) (lf 720652915320127496) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2072701) (lf 130854501072956) (lf 2072701) (lf 2072701))) (node (node (lf 1812127763) (lf 1134986279256293392) (lf 1812127763) (lf 1812127763)) (node (lf 1499305) (lf 9371846809433940754486) (lf 1499305) (lf 1499305)) (node (lf 1585320401457348696) (lf 6494019602851450667020) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359007)) (node (node (lf 123705863954577) (lf 900812289282998300) (lf 123705863954577) (lf 123705863954577)) (node (lf 581699) (lf 9371900858127027437632) (lf 581699) (lf 581699)) (node (lf 66527500755017) (lf 1062939682751217700) (lf 66527500755017) (lf 66527500755017)) (lf 3424597))) (node (node (node (lf 1006706695) (lf 1135014318145765392) (lf 1006706695) (lf 1006706695)) (node (lf 33538124898341) (lf 7822239229252087496734) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893181585) (lf 950367284655325222) (lf 13893181585) (lf 13893181585)) (node (lf 16980549875) (lf 7231916403891613597738) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171471) (lf 15033983072) (lf 1171471) (lf 1171471)) (node (lf 11215908654132547092496) (lf 9371846801737359360040) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 16711950553) (lf 90169080578056) (lf 16711950553) (lf 16711950553)) (lf 2089087)) (node (node (lf 188435) (lf 9297933711458680799248) (lf 188435) (lf 188435)) (node (lf 1423205656064000028) (lf 116561118134336) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 1925349) (lf 7231970430594467725324) (lf 1925349) (lf 1925349)) (lf 3457325)) (node (node (lf 1466531) (lf 900819985864507420) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 9150593983432754987092) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449960523) (lf 11409817642) (lf 7449960523) (lf 7449960523)) (lf 3490145))) (node (node (node (lf 4899282953) (lf 123158389325852) (lf 4899282953) (lf 4899282953)) (node (lf 90673421238059478307651596) (lf 7822284265248361283614) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1745107) (lf 1071972721737187378) (lf 1745107) (lf 1745107)) (node (lf 8523800691) (lf 129753781469226) (lf 8523800691) (lf 8523800691))) (node (node (lf 927828394254614662) (lf 1008911876090232867) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12282388627) (lf 105564659515436) (lf 12282388627) (lf 12282388627)) (node (lf 2056413) (lf 104462731952136) (lf 2056413) (lf 2056413)) (lf 3318163)) (node (node (lf 153937533632520) (lf 7379562399781945344016) (lf 153937533632520) (lf 153937533632520)) (node (lf 69823216672799) (lf 139651667968076) (lf 69823216672799) (lf 69823216672799)) (node (lf 7047258149) (lf 10738581518) (lf 7047258149) (lf 7047258149)) (lf 3244351)) (node (node (lf 6912663591) (lf 17046683676) (lf 6912663591) (lf 6912663591)) (node (lf 12101532535098123534404) (lf 1071972718918615048) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906726061) (lf 15839002732) (lf 15906726061) (lf 15906726061)) (lf 3342701)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 92919941079177) (lf 954876376337989660) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249124496039062568972) (lf 950349691261059092) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911055) (lf 96768029491236) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 1134999476013858856) (lf 11476787339) (lf 11476787339)) (node (lf 3288686607) (lf 9371954882630858309662) (lf 3288686607) (lf 3288686607)) (node (lf 581655) (lf 1098994320709419076) (lf 581655) (lf 581655)) (node (lf 16712114409) (lf 129754184122416) (lf 16712114409) (lf 16712114409))) (node (node (lf 11879456911) (lf 1144052852273938467) (lf 11879456911) (lf 11879456911)) (node (lf 11437260579116744491030) (lf 116560447045686) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14832804045) (lf 10738565132) (lf 14832804045) (lf 14832804045)) (lf 3408153)) (node (node (lf 10551960982613777399830) (lf 10603446300) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575613) (lf 9298059838636526469184) (lf 12953575613) (lf 12953575613)) (node (lf 7047274567) (lf 7010555462912068419604) (lf 7047274567) (lf 7047274567)) (lf 3457353))) (node (node (node (lf 9463472261) (lf 819744752043212816) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 6715389548831227346974) (lf 1400875) (lf 1400875)) (node (lf 12322848423038629232654) (lf 950350791846445092) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727597867123) (lf 6936741474914936373286) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 81000834017453136196747268) (lf 13422362659) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7449600015) (lf 136350717116456) (lf 7449600015) (lf 7449600015)) (node (lf 8120901717) (lf 78074452492296) (lf 8120901717) (lf 8120901717)) (lf 14020088513050675347516)) (node (node (lf 1220629) (lf 7084261372214724771856) (lf 1220629) (lf 1220629)) (node (lf 16711606441) (lf 9298086854736732602422) (lf 16711606441) (lf 16711606441)) (node (lf 193520556818520) (lf 7231889365801174908940) (lf 193520556818520) (lf 193520556818520)) (lf 3490079)) (node (node (lf 123156108132496) (lf 1008898681950502940) (lf 123156108132496) (lf 123156108132496)) (node (lf 1663171) (lf 9298077857433082495048) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004680) (lf 846768000148668454) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3359063))) (node (node (node (lf 9597689991) (lf 100066497314844) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723179) (lf 105563719991326) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679561) (lf 1098994318696153126) (lf 1679561) (lf 1679561)) (node (lf 16980582645) (lf 96768432144426) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301739535) (lf 16644595832) (lf 5301739535) (lf 5301739535)) (node (lf 12953460909) (lf 8265096200508301541416) (lf 12953460909) (lf 12953460909)) (node (lf 1007709) (lf 6936723444023752441864) (lf 1007709) (lf 1007709)) (lf 14093884494345342271550)) (node (node (lf 2080563219) (lf 7527091316375616405520) (lf 2080563219) (lf 2080563219)) (node (lf 139101174472877) (lf 139650862661696) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925351) (lf 7231979437793722482700) (lf 1925351) (lf 1925351)) (lf 3162419)) (node (node (lf 88255274378863047984037892) (lf 1008906378532012060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 9372081032898448162936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16846250155) (lf 1071953479075741744) (lf 16846250155) (lf 16846250155)) (lf 3195235))) (node (node (node (lf 110512261177481) (lf 139651063988252) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915460059301) (lf 9371810767442782191646) (lf 103915460059301) (lf 103915460059301)) (node (lf 1744981) (lf 950367286131720252) (lf 1744981) (lf 1744981)) (node (lf 16712130803) (lf 7231970450385677025328) (lf 16712130803) (lf 16712130803))) (node (node (lf 26939175854089) (lf 1116999922857476160) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466533) (lf 116559775957036) (lf 1466533) (lf 1466533)) (node (lf 2056395) (lf 720654015100207116) (lf 2056395) (lf 2056395)) (lf 3211529)) (node (node (lf 1946378251) (lf 9371810759746200797200) (lf 1946378251) (lf 1946378251)) (node (lf 140200686117047) (lf 138552290541646) (lf 140200686117047) (lf 140200686117047)) (node (lf 7852564549) (lf 7010555459613533536270) (lf 7852564549) (lf 7852564549)) (lf 3440961)) (node (node (lf 1035920284480454790) (lf 954868679756480540) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13490495625) (lf 950362884863918092) (lf 13490495625) (lf 13490495625)) (node (lf 15906676909) (lf 6567788577942053109796) (lf 15906676909) (lf 15906676909)) (lf 3178869)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 11342766217) (lf 1008922871206674460) (lf 11342766217) (lf 11342766217)) (node (lf 112713566560397) (lf 950362885400789012) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958125) (lf 7010609514903689986084) (lf 1958125) (lf 1958125))) (node (node (lf 15944059559947) (lf 918841537910636588) (lf 15944059559947) (lf 15944059559947)) (node (lf 7449485351) (lf 100066832859176) (lf 7449485351) (lf 7449485351)) (node (lf 1827033) (lf 1099005866588143720) (lf 1827033) (lf 1827033)) (node (lf 8523849851) (lf 8560145037491505184828) (lf 8523849851) (lf 8523849851))) (node (node (lf 97317584773261) (lf 774698303697944592) (lf 97317584773261) (lf 97317584773261)) (node (lf 11437512784544503480342) (lf 139650191573046) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 778319) (lf 6936714439023520940044) (lf 778319) (lf 778319)) (lf 3522841)) (node (node (lf 105014032031895) (lf 927828389891653660) (lf 105014032031895) (lf 105014032031895)) (node (lf 106115691323553) (lf 8265060184905422045248) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040927463) (lf 8707709960891962720276) (lf 16040927463) (lf 16040927463)) (lf 3457357))) (node (node (node (lf 10000375941) (lf 9664225296) (lf 10000375941) (lf 10000375941)) (node (lf 1053936882281627786) (lf 7600833264370896437278) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16040714383) (lf 950367284521107492) (lf 16040714383) (lf 16040714383)) (node (lf 68727597867093) (lf 8560081975002093977638) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95117487743109) (lf 13826023502) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702993) (lf 7527136365566029725736) (lf 3288702993) (lf 3288702993)) (node (lf 794713) (lf 765699906710355976) (lf 794713) (lf 794713)) (lf 139104664527069)) (node (node (lf 1946329093) (lf 92368640737296) (lf 1946329093) (lf 1946329093)) (node (lf 16711688361) (lf 9150593966940080570422) (lf 16711688361) (lf 16711688361)) (node (lf 876645) (lf 6936768482219049484300) (lf 876645) (lf 876645)) (lf 3227941)) (node (node (lf 123158188531856) (lf 11543085084) (lf 123158188531856) (lf 123158188531856)) (node (lf 55531042086981) (lf 9372081006510169096264) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257865) (lf 792727003643379754) (lf 15638257865) (lf 15638257865)) (lf 3359067))) (node (node (node (lf 11208417415) (lf 548892) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 116558836432926) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679505) (lf 950367285326413872) (lf 1679505) (lf 1679505)) (node (lf 139104664461525) (lf 7231970447087142141994) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 87420906365067) (lf 16913031292) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879653521) (lf 9371954888128416448552) (lf 11879653521) (lf 11879653521)) (node (lf 1007699) (lf 7010528434717234380808) (lf 1007699) (lf 1007699)) (lf 1148555359906676926)) (node (node (lf 12282159251) (lf 109960827043856) (lf 12282159251) (lf 12282159251)) (node (lf 4362592311) (lf 136352864600136) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 107761535320076) (lf 1925283) (lf 1925283)) (lf 3326259)) (node (node (lf 11342749829) (lf 12885426204) (lf 11342749829) (lf 11342749829)) (node (lf 98531217785703672605851654) (lf 950350789967396872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68726792478797) (lf 882808891795603516) (lf 68726792478797) (lf 68726792478797)) (lf 3178857))) (node (node (node (lf 900812293645844612) (lf 878307491057238046) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130303739125901) (lf 9298059819944828796958) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632852) (lf 1098994320172548156) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783987) (lf 9002857881465015205936) (lf 17114783987) (lf 17114783987))) (node (node (lf 1225005488064806924) (lf 1008916278633300040) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1548437) (lf 139649520484396) (lf 1548437) (lf 1548437)) (node (lf 6510321749) (lf 6493920523659648335884) (lf 6510321749) (lf 6510321749)) (lf 3195149)) (node (node (lf 10671579275) (lf 9371846788543219826704) (lf 10671579275) (lf 10671579275)) (node (lf 139650863194294) (lf 138552693194836) (lf 139650863194294) (lf 139650863194294)) (node (lf 16443580645) (lf 8781505941087655018510) (lf 16443580645) (lf 16443580645)) (lf 3547567)) (node (node (lf 26940786663461) (lf 1144019866924613660) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 950340894765252622) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127590573) (lf 6936741473815424745508) (lf 139104127590573) (lf 139104127590573)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p28925 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1314288846b028218fc23f900d9fe21a3a7bfc5211efd3fee23581411ff5051e0a481470041402e28c86caa01302a40c44f8d8a3a140c34f8f8ca00f1cbc40e819709ce1b4a802c16b1e761a3a801c8151005400639587d110313b4676881969fff1a147efc5291fbd3ff62358ffb8c7e11fa7fcc511098a18fc7b24ff7832e3fd67a883929fe710fc0754f959e9e0e42275c4f109d63e527f8cee910053dc63358f709ec3147425e85031ec13fbe23583bb08f51d8640f87609fdb200c3474feb9f1620023dbc81f0f6e126a7f4c67f0d0615927f3c2e506353f967c783929f03139c7c0477d8efe1df27f1c8250f4f1fd43d34fe1828218fc7b74fdf8d4a1b727eec06b02d93f6e33185190d8d3f661af838e9faf05040b54fc18a460dbc7e04fd586d63af2299c4bd0a0a14ca7c6c6d31f1a14ca098c319063e04c41764fd380d605a27e8c5ed0d521b0a7e0c69f1f823af2298c4bb0a61121628c84849f9f141404a4f2b88de3caa7e6c09502a21f4c0cb87398efe1ce27e5c4f90d8d3f2640387649f8f141425f809502d63f163e58fc3900e1c627e0cecf1f013d4e7a981969f7f1a7c1a48f7c9f530d9c7d44fbd8ee61dec40f87d10e5e1f3c0cb84d90a653df61b18f7d1f093d3e7a7881c9f5314842828fa89f7714a41bc81a509f21b727cccf990e5d3ee635686ab0ac93ede23986ab0c653ed628e85308e2711bc3894fb388de145c2424fb188de12121e4c3c9090114d628e87c70a693ebe3bd873703313eb623784809f571f443e74fa9897e3e442994fa783163e9639287169f4705cc0a88f49032d020e76a816a8103020400280829f4314543634f5f8b863d7a7cfc2c507153e7629180d30335194e325865b0ac9192633c85290c92194c3528f9c9ecb05042358f649f3b1b6c7cdc6130c2a15927b5c5211ed53e6640f87c69f2f14ac1ba8f9582c606927b5c5330f8e207c397881d1ed53dbe25c846b1edd1da63bf87689f273afc7c8c38f1f1f1f3c3e8877a9f1b1f1c7c5c81f10393e2628d85f90d913e1e1a48f4a9f0b148433a83630da53e0e3e38ebe9f03148433a836f0da53dfe3698f7d903a207c3b9838e9ecf14947b34f7b9dba1ae27bcc81510253dde054806b195d1eb63d68793902a1e4a3d7c8070f5d3dd62858f7388d612cc23f8eeb1d7d3dc6290869f1e961b4c409881510413dbe23f816b1edb1eb440a87169ed7065c24c86d29ed31eb440a87309ecf133c7ac4f6588fe3d8e3d788070e4e062a7b0c6b90a663b7676e88129ebf19e429485bd0aca1ab430986da9ebb18d435c4f5b8c92194c2b247378fa21cda392c8150e493d6628a853a9eaf1f3c3e888089eab0d847628f53871e3d463978f4f903e1dca7a6c5290cf21b727a5c69f0d713d260c5872f103e1c8a7a3c17f0349075e01a81d69e8b145c1e484829e8713140b64f4181263bfa2d4c5a90b4e12ba79fc6850db91ff60e585a90ff93cf62af855700b207da79dc8091e731f4438e4f378126030a79ac7570e753cce08480c28483174c049827f04811d463a8873c8d831b042c28602819b026427d40c98192001c0664f318ba608f2797c5a1043a1fba796c19306f93cae28984848f13025c11f43c7875a10441e3441f89f6024420f80ca885f1f143c444218196108421784fa8bd717342f54f2984e60902793c08b016d0f161d6847907893c960e0857903a93c8e2e585e69e43021c07a80ae9e3f132425747fd80c207e2379c6f30ff91f8e3ff87e28dff203c37f46e58dca000a78ec05b047e155c0fd4f1b8ffe1faa1edc3b3085a0f6a78cc3ad0aee11e41e3442b8992121220ec42b083a13ea3abc80d0ead3c5e0b686f58dea1c7a3fdc647028a1bbc3fd4f158b961654788c5e70fd3152c3f4880d0fa91b3678887568d8b1b1427786cc9e270ecc1ed47f9875a0f1c32387870fe71fcc3fc4f11901a1daa3f7c05b03ed1d4640787508e8f07cc0fa800f0aae090a3a2c6f30fdd1ba640687448b471fa42f444418dd21d1a02ec3b500ba11042d183e49e13084c0e48f0f03ce15342a78f089e1f001400381f70aae08fa3adc5d3047d0b9e09682e68dd71bac3ad4f0d876601242c783d69e170ecc024858f07b11c4e26584868ddf1bbc3894749901a1d22784c1f7001e08fa381c7c50e053c1e3808f058ffe1e12781c1c90092163c0f34f018fd61cfe3ff873e8bb315d401881d88137176404d82409dff175411f4cdf8e0e336640f872e81db161c36140eb81d6003c0764cd199b2334466e829b19bd336677f8cd9052a334a77fc2a70526338a77ec0970ba6090a77dc66b0d263be61c98ef7900a201c3bb47978fea1e5a77ac52508de131c2574ccd840e07fc6664ef38a4a133c29d4ef1812609cc0614eef8bae08fa765cecb03563bb60bf80209dd71f24774c8150f593b9e285847d1dcb0624771c7af100e1c9a770c505031214c476fc7251dbb20543e44edb88021052249c49909261b4a76cc5d504853b5e0b68ed58e5e207c38a4ed38d0a0e0a768c6d31d9f1cdc3e888269d9b02641204ecb82ba05f40d54ec993d20d1457c4ec7815203fa762c52302e63b022f8c5f10bfe1592761c4c50d1d3b061b08ebc9d7f147425984ff0a653af60ac81969d77140420a4eb98a3a12fc29b4eb78a0214be28e8095897e14ba048c091012a13ea75ac1c103ad) (ReplayFast.packedGroup 6 0x1f642a547bf8faa152a3dec7db0a951eee3eb854a89d31f0c27447b98f7e13a23c7c7c109d1126e3de849a8f1b1ee424d47218f76126a1efc78d07bd1bc63c783de82f71c840bd40038de2000a373c6e7000542a62cc81f1838607c2298c51d0a61429e0ac81978a46065a1e4c4c90a2e0f2236bc5210dad3d663368ec29d83148c76044818a3212027a3c52b1e8d3d062948f589e3300cc78c4789839a1e223f7c1cb0fdd3bf60e68f409ddf073477e4ed9839a3bba766c1cd1db10f4e1d983d287b30ecc1ec463388e618ca29dc1cd1d9904d623a813483cf07240f341f9839607e20fdc1cb03f508ee0e6823a8a4f149429d41f7839607da0fac1cb03e907ce0e581f2891311bc244448388de120a243c46f090d10261db840887ab0ecc1ea43d787660f5a1f2c3b507c9090e0e68242847b073411e423f839a08fa221c52708851b8e29486e28db714a436d46df8a521b7a179c1cf05e506a629581a8834714ac0d141a58a5606920d3c52b034d1b7629486dc8dc314a43704f4d8d4a3d321bbc3771ffd3ede33f8fb6848307341204f2f83963cba04dc1cd01353c261388f08835714ac0d550a587c212ba851c19509ca10da850c155012b12fc28e816d1f8a025284fc4bf1d7e3c5c3e9509d89a2426e2e3869aa13300dc03c5097824a020284ac155063d1206237865f0901424e32f864d1f3542463528f3ea11f17b47f4502786da3e327e0c47918c53c6e28e90268f0b17a478d87848f9f05cc7e047a18fa21e823c9c3dd1db60fc43c9879c8e33147404a87cf0f961f4440388090e3242227e7c51d1f9d038606f80e100413fee26285111ff54226262806f0b6a4222397c81f0e5e3f52846c1731fa9421e336868e9027204c35c50859f4e059a83fc3711da141f6262806f0b6a05b479d8692a0eb11740da50738a4605440cb506f826e059a822cf85205b3d3c1c94fe5826e3ec27adc5b50d252c0e35486a70ac9127e27884f90d95121654e8485093e132c26884cf16062be23cac8070f292c0e28e8af115ee01bc0a08fcf0eff3f140b34485890a127c35286790a521b6c30a8613113622747ad90450d36187417a86c4890b2bbc54e848508c21dfc57c46778aca3d6c33b869a8eff14747f28afe8e3f17cc843471d8e32201c3bb838e890b127c54e906f0a3a2bc40378fcf0f96201c38c8167026e05042428af6893f2bbc54e8b030e3a127c266902d15f1127e54e8b030e3a1a94251849f0db612c483984c70c32226c578889d15ee2bd4037907502820f74579816707761c7c1f8877f0f3141d6352851b20f941ce578907515f11c7638e84cd099241ca396c77f0e5941ce57c8af702823afc3e588070e32059c034846512951c7683984b115f62bfc5788af90cd601bc2da84c70d262bdc40481410fa21c740b34b0395de2a74581846115f241fc816cafb0d4a40b479f9084a117061407d4b03953a2bbc845908d1606423c57c4b038d4a40b483a8b02a11f1454831508d95f62bfc3ee8a38a117422c3528f3f0681422e54e907320df2bc457c806f08ce116c040894b019241bc5795089a0b605b2843c5ed0ac940b628e86a50a661f1c40f872f0a5228e47628ae30d0a40b436e50858a3a14cc3e787d10ef62b8c841c2c121030d7c1c9507f88c22bec57c851d0a661f3c3e8877b20462bfa83ec5f90d8641ee32786611f3541e63498801103b207c290881d0da541de2928f58a0eb12ec294851d15f614cc2da87c70f9e207c3e8872f10121a4c835866909322b8c36e8f3f06ba28e40b98196a0e741cc57847598ffe1d62839c4bb0a3a2bec57f85330b6a19ac838cf570d2541be0548cb2a0db17e43624f6b9ed6123c2468ed08e1701b4385506b8cda1a4a834c1eb1b693cfe295837b1e7d1e463d1879088fb11ac23e506781520632832d03d0729418e292853b20c3119c0da505f8a1641760a08f6e9fef148c7fb505b89321a4a81bc7250ee91d9639988070eca4072385d03702021e54403870aa0b30d0c0c550578f461c1a82ac4cb0909401e1a18f888fbb0da4335852302a213143ee90068ddb000c3e286eca0a714140b98fcd8a463f3277fc1cd1dfd41462be8564a09f01a40b6502d86ba40b2826c13703153af6291836f1d793f562918fd4a097143c054810303221c2639287088f671f443d947118efe1c42824cfc30e151e8e40f87a28eb700dc061416f839a1d6a0b3c16f091e059a823c36d203933460378cd0a08b19e432490438d363edc7af50418ec21dca81fc4e709ae062a81ec16b20773f0c3bb448588de121281cc48f091a0c7a1e4c46f07913d162378f44a06f16d4260806d07e70f741f950358fa640ce3be8394a0630d8c1c7502f85820d7c1c5502d8582406a815c51b0bf21b0a2dec67b0b7a1a6a814c4af0d36171c1f2502782aa3f1a80dc51d203512061e58480885711bc28c8663085540963e787d10ef6408e16083670725121632a84849fcb0b041b38fe4a0431d843e34fd789723f5a7f2cfe51f9d407e16083948fbb207c3b988010e2a0e4c349821102d904c62a581310fba1dc43af501d83d60c7a80dcfe50a6540661608392a02f055418e820902d940560a0818aa02705441b28f538a463d4a808c66b0d3e0d9c7bf50038d1e204e80188129f5f148c16280d31f5e0e42768c5211da140162629004a01f)) (q (ReplayFast.packedGroup 6 0x43428c2c4d909ae3b428bec769105140160aa9004899b13342934deb87da37aa8aec66d201d028e0a280a30dd920561b08159102a0e3a499c93315ed434e0408cb2a16b1984362500986de414a772c15922b9253e392818c92672bbc85a81b1036626fc28581410972253c2308ee5126628ec035900921a618cc23f516d8c0a18ba869c63506aa1b12804c50b0bba17e451e80a921a53b9623081410a1605447b7815102e612e40a0850b0c6a252c578806b06aa05a436287170bf21c948048af2929f253c5774aeb9f863f5a4a7c94f15d628e44a58ee515f9253e8c28141129d207640e87c6a16b26fc57790b522f943560348166a16b2be485a81ad02820ccc54e894b00d21dfc75f50b5a2ea28e27f6c63f0d1d2bae19a8afa948b18d485a494f929e2bac7f68a4495d705447728aeb22da4472772c15102e63b947fd90a301e643524a7cfed129d461619d8afa813f02a404f83c30f16000a8c1c041018546068be89be8fb7025c3ed517f8afa1b128becaf922ee2b8a8b8cee922e145ee0a08feca2f31efc3c0517782823c6a397c72f0f8d45d60a891738282207a8b8cffb15f545be0b98fd519b21f1c7e7516d8e2a33648ae516b812608fa75ecebd0f8d45a63b08714a133016484c5167876e13ea8b2c0dd0329458e7e38f571d7d458603681009f3b0dc47ce515f9f323afa3d6c1510d3e19ac3d64f3b8c7e3cea813c675204d45761b58f9ca2b719ac34751598b0a455e2e88564a2ab3d5c7ac51538f7a10bc1e1512181aa448421c515181aa03f28a7c069214145363c587429b373a4423c8d9aa297161c1eb51498cda1a428a3c173032d43462838edb21a211ea8a2c72319b21e8c891d1230329450e0698198a283162c1e9513f901244f67d58fb4a277023c06150c38e4a3de4861513989c6106289bc173031544d67d5852ea11f17cc847513380860f52898c58b07b144be1ee8f30a19713fc25983bb219544b602d81faa257035c21b5105a20a1b2a2d1c7bf0b4544a635291278cf21b6a892c67521893c4e2c78f128f9b1e9c3e65123892e10da890c4e50329447e1ae86dc8f270eec3c94ee7898e3b9a87cc0a921f144060a88173220144760aa8fd6a2370dec0d25119a01a11fa88bc63508fd445602183d6a1e743cc4125113886a3f8c368511182a203540b487a59f861e92887c08f018d443625681a4a217411c23f51098f2a0fc2883c4c30c6a12241dc90efa1de0fc2882c4f70861440e342837b0dc5440606981948f3f1e7c39450ff80ae01ea869c4c30776050486984e5100943f63d38734a1f7126434750f98a1e1c943ce81890d03139420a46339eda059a178c68105e218ca87bc4e30da143d627386d29f0302440634ebd99b23e2c7c08ebca1e71e9c21c50f18d3e19ac36847ad81a60dc40cd8ecf0da5057e3d6847a826b057c09a4ccd812e3bfa3d2c7330f4a333279dd0e51e763d62877c49702d943b626590550caa04dc7d681690772125c1f850eb8cd61b4a874c60f0dad3f9631a8fe4a1cf16f458186c6a1b30eec86c50e582aa05b2871c66b1f1943861ee84368f771eec3f050df807a0f5286ec08f0195435686a87aa9dcb14440a08ee51ff5436e0a881730329436627f863f1dd73afc775847aa1af14147da81730f8e435666c8194a1a70eec23e841321a31e7c3d850cf83d208d2866c43b1fc61b52865c47d1dd21f247da50c982ba0082863c66b218b1a7c36950c3a07e1ae21f4c8170d710bbe3c683e908f904d61778134a183162c1eb4ff19fe211ea85fc3dd08753fb625c863f0a1211fc7b78ee909323fb285ec66d097211ac31f85091eb2200440187b71dd20fa423d47519d6a1d4416750bb880210da85cc4e5086d42de7da8eeb08fd42d62ee86c49e3b143c0a08fd707763c72859c6ed0f7942c679a82eaa15f1a1436e50ad87d61eda855c58107ad416e7e187b9098a416c7eb50a3898a05047fd90479eda05a2403c10d00ea201a7e3c63f1eb13ef67e187cb0a6d3e8e66c8f878f8e14da7b9c6a50db53d9684986da9e63100421a4f299f5a3ec40a483d69e47011c1eb4f1d9eda11f2787c6e70e013b9e2898526807300e401e84829dc319747d64ecb8c6a04dc2434ccd8a3e428a40fc51d1f8d205628e8fbc901f148c7d1480d8a163d923fcc5770ff1201e2958eca900b11ac77347ff8a3a3b823fac675208d1fc627f8f7283af15ec0eb47e78a223e1a299c51d0a651d1e0e687468fb7073478e47d98ad23c8a3ebc1cd1e611f560e68f28878f15cc1e347d1840a3332173c1c705cd1f160e68f0e8bb307042ec41998a46066229bc51d0a6d0bae0e382ea85d3071c17442ed838e0bb211cc1c504710f0e1d683c283ab07040ea41d98382076221bc51f086d11fe235847e88f711ac23d46d38a421b4a0cac5230329066e291819a8dab148436a46d18a421b4236cc5210db110f628f843c8877147c21d44358a3e10d221cc51f0871074e0e081d28e431f44390470f8fa21c3a395c7d10e551b9e3ff86e68f77203c3dd4783901e1e0a39ec80f0e791e7e3fa879e8e9f1fd43a7470d8fea1c323c6c8070f191ee640388048f1f20543c7479d902a1e723b8c81f0f711bc63b886f08f871dc43f3478b8ee21e2a1efc7c507bd05ee3e2817a8df31f1437c47bf901a1efa372c80d0dc91f0640687f08a97) (ReplayFast.packedGroup 6 0x48bc69583150122224c15d86211c6a38ec1278df481230b941aa86a51fbe34a47ed8091244e423a048c3550d4a1b7c7ef8d29067217fc2e8922f1a5612a429486610d7e48449098f891f0218840484017800e005c0a54011800a00440a54d2b86aa1a9436f85ff1a523f6c3108ddc9a531a941aa85ff1fbe19fc36f86c50cc234a444d889d1f3534a62ff83550d4a1b2428d8f4d1fbe1b7c36284fd0a2a198474f921d0bfe0d5435286c90a360ddc7a68fdf0dbe0c5436284fd0a2a198474f80c91d0e34a419c8dc49a5334b469482571a553a7e74386350cfe19a474f861305c2484418291a91d4248aa74fcafb15f238ae25e918c9b8b1a0c0fa43158d4a0d547ef867f0dbe0ddc6e283151c561b1433092169cbb228c4538fe89c573f7c6e28377062a228c453908e9b8b17fc1aa8fdf0d4a1b7c6e28e5d0ba248c48e48339245e187474f8e8504b638aa8e4d1c91cb948c635283551fb617fc6ee91c98d4a188436f4e5d8bfe0d5435283770d9214648e48ddd1cba0b6c54e81eb15c547267ef86a50dbe17fc1aa86c90d8a1984743851b0cfe353475091c92457032c00c8f9aa3933f7c33f86a50dbe002c7cd4ea1803600340654e87839a1754915823e9cbb17fc1aa86a50d92146c72e4ddd870e24cc1d44dc58bfe0d5435286df1bba1b2428d8e731b8a03246a68e5d8192356c70fc94b137e02a45794d4d9a9a387c73482551ab1387e12b826d1a6935367508e5d04b235326e2c6a50dbe17fc74383551bba39cc36282db239237141828e2d1c3e095c70051c9953a080c1828e2e9bbb1a9436f86211d0d37161aa8dc51cba09446a6811f1bb93716133824f1a6a047c6e24e879fbe17fc1aa8339070e1a941d48e870dbe17448e4922f8b1248440f351c986aa472454e8e8d1c5e096c7514e878d921b1428c830512663a1c9178e2d04c6387a917c25b04be3a82743ce0f1d0e09a473a522d807648962c481e68bff0d5435285ff238d472610182071c1d17fe2ff830506aa17ec36245ff8a320b941aa86a50dbe3f7c8e485d10d7e17fc9089213244947261aa86a50dbe0b5c14482910baa4722915c01b1fd148a628d85190032002c0e481cd244e1afc144828f05aa0312913c1c9003a002c912c14b0621488e38887d2884302a40814091848a0ea48d481ad0122060421052219aaa09447334f81848a14a43108e731f0246a290ed21d243f02b40538960a43b248c05589e2a43709ac6ff494f929e1cc232fc9eb014e25a2076c5190cbe03b47d652199dbe063290bc8a3114e3e6a90ace171a4e099471950719a2e37bc12c8dce8a77026c2ea853b09f539ce2ea823c9cb708246fa4e49a0e23ed270ec36b1635382e7248e0b1ce6091c70e4e0b849a094c7054e499cb6392412f8dfca427007400f8fe8a423002c0068fe8a41f143c056818ea25b1694896419195f2029c4b34187830e13640c8520d897a3ed2905c5190be6197c3615209887213547da520786f20382902c5011f69480e0219201811e03128ffc0cf029a068a8fec635079147ee25f806b0a6e47e67e290e4a3ef1f942dd51f5887e18ba3ddc7bb0b7547ce0228049090547c631a8f56a3df07ec34185a50dc547b60ac866d097a0dbc8c2d1851d7b3af47da4f658d923d9436351eb8242351a8f0c6dd06ba414a802c7b91f8647827a2c4c907923d1431a8137200947a60e181c70639465e8cb87c8a3cf0d2c0c651e58b5e02528f1c5031f69137626e843682d713140b551e1898a3d647f2816aa00b19b48024feb8d3e1a3c7f586d0a3bf13247a24dbb873a37620aec29d1b7500fe01f8043090503860ae80e0a19343240d14f658d4a423c7b240e181c23bb60ae81a9034e058477651dd9fd21b828edc08f01d1100e26e840108061edc3de805307bd11b6281852e81471ad420c40958a0612fc28e809502d600941f5806507da1edc26e846d082a104c2ef87bd0dde028a8ecc5bb0f861d0a8ebc0df1d99475604b8ecca2bf336484644ab894a12ac1ff514da2be429a7abcf591eae3f3a867c5ad219d05f633a8f8c82bb05f40ae81a4a16f13fc85b4a45a29a0f0a3ffc36b01050296259850b01523ed43ff87c909ca1e747748419148a11fa04fc0a5013d474e2dd80710df21f928e8c7c91f9d473e2008438a39b0a248e5c2912393024c12151c78bf61b22864c1612191471603581668107050425c81730105470e88685271f77128c2528fbaa21b13c42778379221a47061bc86dca2db17748b651bf89461b72806c63f20194176285815520b946f60b99072a377131403590e4a37319ac807500da01a11ea041c1590106429a888c3dd222146de39f8700a36b178c35d51b38cda19ac5a351b1894a149a8d7c5fb052146a68d491b1235e392c1338d2ea363091c12e825b1a6546be12782511a7d46a68d48e0d1a3609546fd51a9a35234641308dfea35b091c12f825b1cc546ae12782531cf546a612582491a3d395673f8d4504aa39528d3c3711491469658d91a386d60db453351a18bf60a228cfc151010641ca8cec06b012944460359110a337135c7da5199a19e0c7a5e7c4b9098a12fc5e751978f3a10628bfc57f22fd4656127825b1cad464e40e8fb4a32305540b5518f877611f28c6d13f0d1d462e335866d1685462626287b91f861a4c24c816aa30f001c11f50d18776))) (q (q (ReplayFast.packedGroup 6 0x157a447c5b50a0e0eec44751f78cd641f21efc3df23ed4a36588806b12a54a2e1238db287c30f842d545ef8bde1592944c0d3057e03fa775c3bb1dd54a1e7e686d2a50b139c0cc528386c22c7a7c0cf8114cd40b61b3902d218d4a06002800701c949fe06983651fea066a87ec40101aa065487e8436a4fb0e4c820831aa4f733647c5927aa273135c89c527b86d249e687584e720e549de2628692a4eb17042e28fb8a4e7384c8d58e52a4e319b43358b2a9a8b0ed423884ae911f12dc4474cff9a8a11e467f4eb38a9e155c2e44e2f99de3acc1078e2e9b2b39dc73f84791b2921b602b803700f921ae23585070f1d1a56435886d00410fbe42c88570041057e0af83ee8a971bac2a5468d8d1a123434a526f8dae3fc67f191ce911f3fc434a488d911a223c01051b1834e06a427891b0a4db14341dd900ca4d714847c587b709be43aa8c7c507231d49a60ed823483ab08340ea4e4384d6390a72ec6851cb9499e2828ebc9c3f487470f4feb8cd63faa833c50f20cd4996262904ea1b312ec86c4faf86ca3eba8e4c363239146ae12391aaa34f469c36791a2a4c7131483550e5898a439289bc505226d1bc61d786f087bf0ebc1ef526186aa496292fc69f1f09426610d909885f7024c17d525d812e08ea88dc1632235075e0e081d684eb09d43eb43c7805e0f1a8e5c4c72395470e0d891c2890313242404ef59dea118402e4fe18a223f82695c69f06d23daa33fc6830cfe3ee46954f1f88de3c7a21ac3dd0869496e20090e0a4b3195c3624df9898e144c7d64ce5844e079a66dc0cf00c604aa662c4f90d911f466628ce50fa237e41058cdaa4af12640cb519783a234a413485fe9c7f140420091971d7d38462fd83590d8933966628ce51c22080471f490d8452492a485c90b120a0eec48647d581261f528e5c5130905203605380a914791af625c880c8d6f1adc26b86bca1d305cc8e547398e7220a48744fcd89ae139c7e643db8086161c1ed5255a3462c7a927c23b047a001c92752538bb6159279acf3505d9426608d9098991f0e4c7a786d687070e1c294852b0706323a928c1cd047e1574010522580824892927c54f03cd4936049823aa497160c924c04103cd491e81a8ebea48b16840fa52438c620bb2920c6f30e8548fe2c1822f247b00ec0f35233844648ca91dc6f90e8148e623c8a22a46f0ff403e51b7a36e0762534ca6f077629a291ac631025a0baa919c5a100b207e2858c631025a42c40ec52319e6a0762917c02d03b148ae2d281f486a30d44057876d8e061db2914c05b03e5489e2e585e8a44301640fb521b80b207ca90bc0590b4207da909c04f00e1484625f91909f030da41b18a48991f3e046474c358a4a30d429581b8a36f46dc05752018e0602ba8e5c69f1ed547261b78a56a31b173404582389fbf01642d281f69f0314a4295836706ca299a0f8c05103e107562b7859523b2075278ac5950b753a7e02c80209d0f05cc2828188903b140c34f881d0a5d39e62d287ee9cc300b40e9431986e228e218bc31909320c5a72dc02f07863c1c0584e59804e3ad2728c5d304ea1e22721c5751c363c042f44e238b2a15bc8ec8e1b805a3ad22a1c3f71e1914f629e85430bd1386630786d49c1700dc08292009c0b132c28c86551f590fe61fc8581007a0f626fec57d0b0a1a6a6fbc4bb23c537d625d85369bbb15a478a4d1d80b647ba674c16306ea06b40d44cd5904a209c3d38fab086a122c7da4cd39f223ed22e8cd3f1c1a09ac73d455fa39608f2204c03d0b020fe41eb42fb84f2010406540918d4a1b7c1aa8091081217442af86c90d8a146400d82fb060a3b343138cd28abf157c28d851908121744006855d0036154c1aa86a50dbe0e1c66a85fb019624cc3108339047e079c8d44cd586aa1a9436f86210751157e20485d11fbe007c33f837705e633a41aa8529081217441db8fdf09521a9427d800d0aba007c00d855301221b7c31085fb067208fc1d48ddd03ce157c68e4cc98d4a0d547c4455f818606b40c04409999207341aa81cf0abe072400e800b003202447ef84a90d4a1b7c29483871f1218641708409075206b40c084fb0a32052c18892290d7e382c4994cc9839a07240e7809106aa1a9436f8cc90c3a1b24312851919a7382c1448ddc99930ce404881cd039e07240e58891199237f470d82a71bed332600581cb039e004c03c8cd48b17161c2c586c4998b3324106820704223312664ccc9041e080c66945d186aa17447ef8661211e1b12698cd311bea3a02664ce5b199137d670b82671a8d371670a82671a8934c66988e2904ba3552698c25b04c2349a2e8cfdf0d4a1b7c1aa8d3119d20ce46e280911fd217442ea86c50512377417d8e0a9b8b1a0c33f83050d8a17442f8922e9a9335247308e23048e39e26a4cd490492096c7024d499c22093c7284ce986aa1a947ed4cd599d2083c1018cd499d3390c1008ce89a631a9431386de9a3b34746a48e5904ce34c26a4c24f04a2352268ecdfd1c32095468e4d2d9a5a382469e82671ccd34b66968255049e349a696d2211c5134ae7cd86de9a5334a46958d3304a6347a695c259243534a66a88e2504a2398a2ffc5ff04aa099c70345ff9a72093c69143158b121b12048cfdf06ee0ce46e280910d4a1b7c2ff8e7281230d5435286df1fbe34a419c85ff0ba2) (ReplayFast.packedGroup 6 0x23a2478c15124f6017447890af07ce4a8c2878ac5158647dc5d94ac5a4f60174829871906e22b12857c8f124f6017447484c5169242bc09b814108562d3a857c15102e6207c960919e91e323a4352927b00ba42bc478909290d7103443550afa6460d748579092a64705440b9907320a61ccc5758baaa1271a241a048f18d4a482c34286dd0db60d7482988f511e2424c1788f9aa60b1a944588b51116a482c829835d0cfd4bc67d8848909923c3233fc67f0db943667c590d887a30f4424452a397462e3c9518abea5af4bac5ab527b80ba277a8f0cdb303fe36f28cdc635210d44fe7bf8f2da65a0e3a02ec05d06ca3cb46f4405d865e017289ec6a523c12026400919b101141e6318812d08f200cc3fd4c33890643047d84adf87ba37d4349c7c70f463cc2269d13d0ef50f9633583e50d26135c89f43e58cd641e202ec46726460f940b987dd00ba4bbc2698ade8fbb054426085230cd649ec1b48ed110021c5483984df0d263d0c96b873289a74c8c1f2815102e61304037816d0e2a336497843e580ba0f944db930513750f963ee89ee80bb119c02e43258282467a02ec4d311d24c8c1f3868908aa30cc352852906821a1436e86db064a0c8c30a84af1b7a01741f28d6f001e3b341548dce89a723a4344932307ce134c331851909461a9495a86c2a66b1dd41ca5333998636cc1008dbca65f12f4997533182b20d840cd504da09a3ec2997c7730ef6466e7c58fab2335073e0e781cb06554cb63ba8725207d4a0e1b49282a5174a2c6e7532388ce4c8a995c6631e554ca6197912c8287050c8595327865e0b0455a532388ca4c8a805c66320154c9681583011f114c8e5ae88e913c214cc3e38cd91d8a2c44982905316c60d747ff53218d4a40aa98fc34325854bce0a892f28e5f12f439791e2a63b17f416c8290a6370dc40cc530f87ba0fc280ec15906d640722c2c5870b0a3eb23b2c15906d61d947ea42efa4f241cc38a87ab0e660bbc0b451e585fe0c047d8500183b60b441484ddb89de4b82475c51111d523a6233930f11d22d42475c34b0bc64c4480086ba91d34c3c5aa930f263a23a40b985051f9e1f2439288eb02a21f1c66c8fd51bb543669438b569bb7345c40f81851bb523ae04e80c111d523a623288e8973b18d424348eb831a0d2c57748e98a0612f498791e521b2478c3e387c90f961e743dc8fc3263e054438c917315822e7447488eb065e2c94336931b1ead4c7e8ba8b92a1b327cc4fb90d913e14c7698789dea3cb11dc9878b49263a0cbc8f289df1eae2c3a8f2cb49263a0cbc31e863713be22cc4578b4b161e05447e7866d0f8e1f243e5879d0f723f0c8f29262a63b140c98c4ed782a23b5c0ca531ba4c618dc31e91e4a6331c64555531780ae00827f6c4b71fd949b6260926c9313288c50383bb142525f64c4897d0776260a8cdd19b21d54c561b081591fed4c4e3df87f6a623143c056818ca61f4c3c0b99311079a13141b2919f02823b9c5bf5311879a4c445c243bd877a11f2988d2ef261f0f344f6530d858a0402977c36520a50f3697783cd098a05448f187c719b20d9493f819b12460374985c45513c90f361e689e89bb737941ad82451bb54c262b781d8a3e704dc8c44f3b865e26b26edc30105ea0bf46f98ddb1b6618f4173803124611506176854103b10f3622d83cc911f03ac6b743cd879a4bbc4f143cda5de148c0a884c508c23b9c1e689e113ce3cec4e543cd865e27844f3888f1359012e02d80e4807f0f3401c803f23e6012a809c17320254c1e34e86ba8f3f10043cf8414a60b12f41b4866b02a249ec7e693038f8e4bfc7685301897a478a7fec5091ff9442688487caa5ff13647da52fd8a0638aa819d033101543ee24790faa5f7037492d52f98a1a1aec2718412a5ef3764661820b1b654bd61e68020a28b03542009145031940de81b83949f5f05cc7d752f382e64bc61b28196a5df05cc1a49012a5db0b341c952eb86de2c3a852c3bb21494ba638887b4a14b12dc283847a8d0f1a1c85252e78b0e0f4a447c63f111d4b96163838ca5c71a94970c37d0db94b7e15e838c9df33be434750bd858a03fa7a8cf51033540b6162902c9e7742f479d4f2b898e3caa96ec4951e614b6e0a8927ea5b3076c1a052d787d61e32954c4c7007e4aa237fc6ff0ded4b563bb8392a5a7177c85950f5898a19ac1b490f48923148c24850fd8d0a1b6a248c40101aa43f40ca84910f1e1cc2968c2471c514b3e34f8b56a59b0da41b08b42a597076c8d752c98c7e1ae2963c371218d49fe162927ea4f333647c59278a58b1e8c21e52c38d4a471a960cb5106d22e1a95fc54f0bee090c14552bd80de05b288cc4b722314aee1139248a573015c07252b79f161b5a789c0491e254ad630f86daa56701ac66152b185863762957d049020143d6347880119b23e2c87a9072a55b023c07252ab83e607d402f85a8a553131c79590c123950f8e1f18f1ea54f096c719441b839207341434417882e135420d50ab87ea42aa7fec4b71ff94a962e98242a54719ac0a8907ca543015c03c529f8a9e156c33352498b1a0a0492446cd8d9a0d32194c32905e54a761399296a5371a14370529989461b8a94bc093018d4a1e3358371250d4a5683e8a7aa5271614333454b86360c7c176859d0a954a467338e5704b63822947c2890d52)) (q (ReplayFast.packedGroup 6 0x4e2e0798168a71304dc795538780260064074470b8e162ae28dbc36506be29228d5cf07016d396e1f68e5a9a1b34346d4510b84d615d48db4f3584b237ea686cdbf04a23432712c36902e61a7c1a48f7f09323d4a1f9c3dd0a3e130c23581410a16442c0b486350e2a1c6c3db87970cd20fcc2d6869a9c1b4d4c73986da9bff37fc8d691ab1c9537fe7068e25049a37fa674c0e319d10bce3128f348013002417950b58be642d2950c10f2541386e2ba826b1c3543ce30780d721e61b428a9c51522a54b763d18f8b25b94e161b890e2a7070dc493c538186964c429bfc39707423a329a8c5fb26a1438e25e90e2a6fb134c1c84cd38a0612fc669537b8efa0e3a929c67506c644fa030c06103ed454e3528679256a19243614f359ebe1aac8934dd79d5a38a41298e6698673fa47b948f189760f744784039807230ca6dbc3ad22a5360e33c86e08a7f14fc2a28f3503b135b62d087ee92f311c423984f309ea494a4a2c94500de01a44bc4d6987ea0f4a3fec245047515063a5873f0eb215020fcc2690bb1017e3fe81f900be12ba0aecd691bae05746b64d699ad20a9415a8db49ad335ac14f8d689b03003c003807c9a1334246c38d8103fe360a684cd091b5606146834d099b6e061468681ff1a1136de6e881ff1b6d4de6007800700f134a61a48afc8bff34a42ff826d04ae3462175c63105d548ee014923b00e14d260b1934926ef13e40d553758b0217227eec4c31fb94dce1bc80908c6718cc4364bb38f4633640b98bb28f3f143c7958df9026e0ee43cf81868bd7094c2f547f988f218c43fc53718402082c720536f99da0fb475352a5850e4a94148536d8822390a506c4ff0a021414506536b82e64da63368764a47748ec0eb4e49897a392297ec66d25f94d9e39287c90a5d4d9625e90d681ff488c07f4f5d9eba3caa9b1c2c521014bd6027802301e601c268fc097048517462e88d1e826b04d497a8486a3df47bc68e8161035500fe264803e828b06140a253478f463e2c9a353618c3244a29afcf8b0f46183c96ed2dd0da14d7600781f6a6b700ac0c280aea6b3083470d4db1830a270a2e8cdb10ba2096c12e8d508ba336c46a182670ba136c6134826b04be34fa68fcdb11a3e346c13685d09a3f098c68f4db19c26348c1308e249b5b36c46c084791b594d5e3528fa0a6ab19d418f53538bae08f29a8c35924b14d3e20080d708724d3682b8ec6a697146435286c2a6931a143715347887610e424a90f6a68b19e477984ef0c4e1b6a647c60f06ce0b146474fe3853e0e4a0ccc19b0332125c24c84e509ce10f47f186d8a6870c8c99e5341804615a4208933f87da0f0a99ec21503e54cee2e98788a67314147da53378c7e3d82996c141101d495e1b49256a5ff0df47a652838c924c8292bcf8b19b2495a8b0c19b0332123c97f507b8f46336483d50b9859a4582561c73515861e9c245843aa003035466c87a321720d7437086052001463e9418f80a22f12cc88b486d896a463a26dc10510d9100e26d8402a05316f481450ed8a3243b2695c5031a553c7625c8f1ca21712e488545db880e176a991c65507914c663e38f9986e23e62942c06915593e6666c92851f31012e04b804aa50b034c94252578332066c27384929ea303747a8838e9f3b33647c586d50dae139c92b4f999f1633641b884931f39347e1328d1e95973e642974945928a01ac56553138d3e1aea983d3130c85205625f8814a60b1c547e18cd90f964c123e6c7cd086d1cde7d58737260b14bc26c9072a30b12fc0a8836f0cea4612981c4cb1f65428603790a0a5af0dc470c50b98f46336406a819b0332125c85c52c182a2066a404c4bd101149e67e68151097a19ac93c9302a17b034c85e52b78bc610628b3c47122cd4a8e12a8e56a4f70b2c07f5209a56e1f1a8fbc5dd260d44f630086caa24705440b551219dba1aea88bc4ff08f5442634e86caa1b30b2c1668a9c930f03744c350af8f061f8283dc0d52003448424b843a9f1301ac0804e878b162c0a5d9c40101aa448a29ac7a30a692b0e39a8cd90f4e1f1c90448f1a21214c2474cfb71f352016336901c85df1a947c441958d4a4c8483d86da80bb065422e88e911e249ec0b9805d100a2b0c5d58bb30a1605041b8866b08d613140a8852305dd2b0e561880488ff050423f4cdb813a061a474c19500ba23a433183c916922d44561c8f124f6017482992d700ba49ec282832f263123c666d927b00ba3a1c4788ac3175523c6743927b1f9e1f24774850511d2336c35284c5032a23c48158141222d3a1e474927b00ba1a1489e8b5099b70174474930524f52b1630080c106b24002561c7ff164d23c602e8bab22de2c92402c19500ba11645a4419588ce49ec0ca805d16a23f3c3e3805d21b1065647884c502a249ec0b9805d158642bc5628b9f175605041dd918f100a1eac3da809d015a336437a8aef032a05a41688cda958b0174262817302a23f3c3e38cd9032a033c3e58fc30f921c945628e86a15f01745a8817302a23f3c3e38cd9032a033c3e58fc30f921c9447484c500ba3a1c829835d215d3a1e0a8816900c63a1a857c6630a321a9409b91bf1f612b0e478927b00ba2b0c5a8815102e63f3c3e387c919b21c940ca80cf169201dc5628e879d0e027409582d115de02b45a54ac582822d3a561c05d260a) (ReplayFast.packedGroup 6 0x271e4e383b31c0928ee8f1848d2189271e26590e6862b0c1418a81e693830d8c33a92091f9e05547f1499388ce020a258c8250f4e44ba041c4b101062bf44df8f951326270457d81551fe527064c98aef12962bec4e38af70cc6271c57b84c702aa145480287270eee4fec7d689c102d60ee41a187170d8a43e42128af2938f145482e8141223a18d438a87171f863e2c392877713820d0c9ab86c715fe1a747c249c1a062061c57f93211c3d26f60aa8a3a932711847b381b115de055419e8485123e270486c8a3b27ca0d8c4e444b195ea2b8a041cafd2816020c0d9938e81072bf457a899315de145404189bd20c64d3c2588ae5028246dc9eb408395de2bf457a940b13261454831934f099e271c5788b011392020c5844af195fa145457a8af0947701ac26192d502d9264e4c9940b27ba06d24c9c99308c628ea4c9cafd28162bd40d98993148e418628a8af19c1a418a4c9caef07ce264c28a9063099e2bc45214ff38cda41f49ff4b078702463c6f449c795d2271c0418b069c1b128c9714af595fa2bd457f86a50d0a383479f90fd20c2119c7f99408a0c32bf457a8aff0d4a3cfc1bb906095e328e4a0a8af0a7f704dc0a08f2b15ed4e3e0da938f27f90bc632782f096030e1c0da838708c64d3c4df8a3902e64fec3ee8b00a82b05cc3ee4af595fa503c2338af4a82711fc9de93078aee4c1aa08c32f1539503e1968aee95eb0e1c4df894b090a2bd419b8afa95eb19ac647845115e950360a08166a817119c22d80c91c3e345aa04cdcf1ade0ac414b8df10c4e3762a03c1b11dcd42b60aa866d24c642b487253f1a7e23adaa02c0a91d6e3b7c0c34f83a78e3e0aa01c0d321ad3f8e3e387d30ec21df47f1831ea8031e6c20c4f9588c22bc23ddcf950da918e632086390f754ffe19c8a9ca7fb06d41c389329fa7130c7e953fb86ca0c9294dc37b25354fe63db87ab21491e9606a83dd02a21e947ee4ed59daa3f72957c155255d3b062859014929f143c0548173129e3b029fbc19d01d5057e25a83bb07ba057a974c14100d621b49748420a7eb05cc35e53f39e5637e4023845b21554fc676f9066a7df088c90b4fa59f4a05a29f6c1550fe94cfe014933ea697198c9a553eb802a007c0b28d44887701ac1ee80d70202415c21d53c9a7923f72955c52924564aac27a9126a7d30b841d453e7864648aa9f2d1290c46133c33c86570d350c960b984b906494f8e25f904f82aa413a873ce050caa14642c590e6a38307d491585a70dc11a0e0fa922b0d063dca8b3c1a9034e12b427c91c09ddb07d491481f30ab2001477641818036007c0c091668013198c28c842b09124bc48a5800906214f8631a9356a7bf0e7404853dd836228e2996c50b26594516287914487e701ac1f953db8d920c0436153d782e6467a9a7d0611dcd3d9628c86a51ec94d3616280d707ba4d32957c06b1fba0b1406b92ae9b933f148c84dc1858a183c9a74cbf9fb60bfc995441f8086107a046c1c5011a013c37247878f0e0bf465f4d81864648a265fd3d71b651fce3e185ba8f0f1e1c12b8de48f0f4f5c2ee82451b4e1fcc1f38cbf1b8e36046858dc304c636fc1128787060636126c0d3d705fa369a3c3c0330f0d0f1601983c4997f4f5c6d382451e0608949ee47f3a7ae369c9ef822527ae369c2ee82450fe6372492593da8fe74f5c6d383031b0232fc9eb8da7048a3c0c6e383ed00524f7c2ee8d8527b61e1e7818dc70ae649246e68479078a1e1c3f982fd1b861ad4323863105ee37029efd3d727ba369a6c0d3d71b4e36049eecdbf04c60bf46e14d81a7ae369c122803b0bba089c6c093db85fa342a6c0c11b1b02030a921c12d24853cce0478f32a7af094c6e74d0ba7ae343c68582571a25339601d8ce4a7b300f48a549819302029c0558a10a7af4f5c6e582551bc14f5e13682591b8526064c080ad12594f569ea8d0b048e341a9eac25d0496369a9e9cd171bb2092c6e753d18ab6180a9e7c24501911fee09686310ff54f3638180b2a797055480253c9a0760e2a9e3c3691f394f1602d80e8a787446c27c910281070d8404153c180d603f2866c60f2199410e33c9042a173488c85c53bf8cd610d29cfd32f07250bc635382f0a2ab455490651b58a220d2c8da50f7857e4e7a21ac5310c1e1f1c3d18f8b21ee10d296fc34525bd4ef60a0847c883b146423790550caa38143618047083a452a9ddc1b900b94ee61b49052a76f0af41ca5209a4123f3a9dac63f216d4ece28984c70cba37e49cc8f28a76306cc77353af826e4c0a23fc50b08fd0fa63d784e707d14eb681d8166a757139c0c653a986920e52383c0a917661c1c8a8403f829200fa981c65d26054e9e01b807b001e03129d2c6b5082d0626285814103114e8e0d89076a20f143c0548edaa0df41bc8834d2b82e634aa879c40121e54346260863f21a14e86069931aa06b40d429950bd81fe14ba66fd14319be42f28a2c173015245128f3c0a723cd4e7e0538102a2870d948a1539d86ba450a9cdc06b02054b567e192d48e1f1c3c3bd53998b021a6a882c51b0c0244129cbc42724054cfe2b6933ea69b10049a68436a72b19ac36b53939d5e399c9c8c2ab1c893dc6284863f1ee118ce0a0806f0c651dfe3bf8fb4a71f0d54331932b1bf21b140a48587084a11841eb538d867a12127c8cf911f9d)))) (q (q (q (ReplayFast.packedGroup 6 0x22fc03388b910c23f3c3e387a30a0a025421a841591c6506c44f409581de12f446388610872050404a43ab8cda05543db430f9f5a0c3c24140a388f23412033c0ef097a22fc03383ab082a028c4634439828242da20ac8df0aba154c26488611f9e3d5c3e388a71f16351472e888111c50eae1d59113118d0eae25e80a3a84e42da033c0ef117e019c4639427012b231c75f87cb1f8603bc31f88df06aa12f48c888a70c6a028c7e5837502c6006c00a80951f2d028e1ba81630036005427884eb012b06ac0d680e880cf18d425e83b30992444c1e484871f5a218446f88bd026e13c427e8fcf08021f243e5879d0f723f0c44188a71f2e06b4420940510aa028a032c87d01de12f445f83b3076a01940338063012a3ed43e583ab0c6a105446384c907fe121c2d691f2882b22fc0778065075612f404a8fb50f963f0c3e38f8b0c7e237c4308fd7223a12644539091116a225447143ab81de12f404a8fb50f961ee429583b5210e3b0c87d88a70cd2058c78f88c720be218204ac50510c1019e43084bd07661414299877f0f9604dc0a087b91f86231c7a184c9173a43ea032c8b9116a10e46fa87cb1f861ee48448893097a0194843806680cb21842828df50f923ba425e890707da4ef446387cb1f861ee48448893076618d40328489026e4644033c32f114d019634585051bea1f2477484bd07da4ef4463806500ce16cc2d787cb1f863de43ce87c70f4620ac1d585190a2e237c45e83490c6e4be4200925b082a02542ef8087029e42ca21cc8611bea1f2c3dc83b320b61a348c488c70c6a04dc21c8488920f37d43e58fc30f721e547a1816721f60504463906f0873146428b88df117a100421c489f917e006c00a884101d2035ca0e9196912b183c1b386d688731f4c3be87c70f460d247c893a905460a8421c48839eb23b2c8c848818c1e43c241ac66b20061f9a080c3671ee103be08080ef10f91c4e44a806f108d1b4644a883481df03bc38988d68c3722e41dd88bc8ab301ec9fe40ef91ae0cc40774335836a3d9a077c8a7002a15640fd801b020203bc1b0838711ae1b442678525117e157406e837d048635cc6ba82ab1afe186c33c93ea8203040419a88ce87df1e1c6ea4335866a235c006801f099e41f4971814b1102133c83e88bf001a006c00a845b08c203141f788c710aa03a40a080d719e92206971883912ca20c49ee815508c23c74423485590c202a445e46d18202233a349caeb0eed0cd60808467119d040646b8ee102021b4445e8693117e003400a88e310aa22d41bc81ad1b06459c8eb8335067e44b4449846505c222e403f8cd090ab215423288b890ab12fc2808fb50fa61df456f86052252237c42a838f06ba360a42ac34910c11a4e45f88d71dc21b4445e87130c1e14042008cd50d261b5c1b188a720fa134456f88b88e270cec45a46938a02123424a86931f691b4643e88bf1dc2040423288bd117212ec90287c70f464bea080cee111ae22fc42087130202237c368887d11c619e480087c728191b46561869f1102183c280840119aa4b7436887c7091a3ed2080c8410a5a22fc1d983b508d213442e383ff00c6035c35781011102220c28084b310a63ed405487d30e2203f2080c3b31c0a1abc4838ebf10aa1f1c3e9886920f61c4430280fd0202029c15c9419113d241e9c78707120d21563838ebf0f8e1f4c83d87110c0a454408080ab0572506442a471391ae3b8438940a5814a02a41a181868e2722f4280852f0f963f0c38988df0766381446384b30a5a441c453907d09a211a2883d42723211c4ea1488bf1082140c45e88b5281a1f24392879d1ef221841d983490152441c833818709ce04dc35c863508f21c4c46354298a0622fc42088bd10c212fc29787c90e4a1e747749429118e132c83e88a7229e0cfc4495429880202a40a0847f08321ad40c34ac381ba183c1b88ac303313b8677088d6a84f05044304ee188be115c45c8ee110c150361d9846d284d3b8642085050a621f2c7e1806b1dc2503446354279d7e237c70288c6a84b037498d4ee18766132c28b8ee0a8470d24989516582a205cc8b254218692507e1af8f90a83b181485f50158a0a40520c0c5290301506e0d683b3221a3eec7d683070905505e054818883034dcc0c05113899214641d9941689ab135488954198bf618baa0bc6631f5950561d986631bf1502e7338e81049a3ab2a04c70f072544ae20083dd22554dde8e5830f1bf14d2629681b8a32f0dec9a441a982c606fc0d44eeb86f63cfc0b19376912b01ac0348894911b12cc77545ffa32e17fa441c3b3001a007c00d801511063814446449182a212429fec06b196d4fee166838a9bb719e46ed43ef801a007c00d801507de1a54418886910ca1c6e0aa84b91fba01ac1dd871b0f2e4c3a9eec45b10914ed628a84cf20c537ae6f58deca71f0ecc006801f0036005434a8e0510e94b8e1d9865d1bf1104e35a8412a1d3197424350e7897a4ed20c0c6a5030143160d88526a0fb19f46a2c52b02c63512823c37121d140166ec82071b793fce2e585750bce3c0472c40ff81fe3ed2662c4f119893f8e09080c88bdf17dc2f74b098ad60fb41e24b01899e1a6a57acea71b4606146af4af1833a4ae2572c27119c91e4625a904710d910de1ee83bb08024c3c3c8843682d705540b58fc52419) (ReplayFast.packedGroup 6 0x8341058c2317b635b42d083f917fe308404380f50af607643a0870301661b9c10fc5d320a107de615804d18b647540fb41d183fe07420fbc34f043e0d0c1308185069a07dc0fe82e91802300c10585a524422f62174c34f0a8a013462d82b9013a3c84380873f05d20a442a442e983fa07342cf835105d2169461b820d18a10d461888547186e0c8491541f7869a09841a78545009a316c1a88f210e021cfc73081f7186d0d460fb8c02843f0d342a48245069e15140268c5b0572027410f827d0baa07dc61b8c0318a6021c07a85d90e821c0c37c80b3081610446278351000e090a1a8c46f21560f5462883e707ee083473d8bde83ef1694766800f03f607da10fc2450baa073423984711876312c14885a50b3e15941748c790a8e161c1888c7f0e8231dc190842f161207d410f8be4869f013462d82fd0a821d2c1a78c4b23aa1d321a7c04d18b60d448ea834d853a304a0a2c18504c211bc09692430eba1d5c377876b028a0d341a78479070e1ad46188c93033a3c4c785845903690d462a0874b009a316c17e8305183247541a8474b842a4f9a1a8c1850056098427a84ed0eda39cc7668c57180609ec0ed808501ea1b2c62986b513720b041a8454185fa013462d91d50eda31d4130874b189a30646018389005606142a08f2098eb31d4603476d8baa073423984710ed931d614e8c4a98e70914739476d8b4a15940f28e728e9b0a74603474b85360a7460446eb8b4a07dc0078ecc8dcf30942088c208a9301347398c5a846f09741308c3a809b01341498295191a08dc62c4547a61207642bc8c9e8a8b00b40158c168a7f15bc2b58c46865315a42f4404d809a31ca11bc47308ea0ca2026c04d0a7e0d0c125808b046e0ae404e8185137e0a1c0ed89ad05860b049ad85418eda0d3229fc299184e14fc1498c188a7f14fc86242e988e611c48ac4239842e48820e8c2071881013602681d104720bf41498c4a84730a4c61b41d18496022c0e8802d047204b4174404d809a092c04582e9005604b411c8297180214fc14c8c448a7f169499487ee847314fc2a0823885d3092c0458c1f182e0c040168c290af2076439d82e92171013602682fd183d0136125808b038a00ac09685450eba1bac3a682390a8e0a54376804d267a0bf41918c748a8b04b4015824b0116071417682e70a92151411c874b0dce0854189804d03e543b617e8be4a18b0a5c5ff42e98e921d5c11c82970a8a0a4c17482ed062604b45ff912d18312c1604e84ed077213cc218846f17da2c145ed50b98532309a85bc0f101ea01f402b8bfe8a7b10bc3f687e50a7a16ea852c38916a91b3636682e6a0fb15bc10185990b75167e2cf907c960b11e42088b0483f70cbc0fd507d88e611c42be91569cf7013c07b80709c97086c90b4d51806e11c423a808f262d34fe1248d509a47348c7258d2f04ae34fa725c26d04b2392a691cd431ca6095473d4d199a320974132824b1c0d346668c8d23048e34e268cc24d04be346283dc25d04ca310a072c0150036039283cc19d073e044c0da4fef896a3fba82cd2570f8d40a698c8ebe9da71ee47e190889a833b4c1be4cff99fe3502686d3d51a19261e0698986a01b0f4c8a09398a00701ac678500188a201927cbc63f21493dde0678f889ee3023c085843f27893d0e016910a9e3f06b49034145805605121f2c4bd07c906562a5819499ab142466a468d806a1a3221cc4b308713b8626291908e2707f43894ecb8a22508a578c09715e13a6e0c993489cbb15dc83c415f8a0e057a72cc4c32221379e280914e9b7f0de48b34db989724ef26d2c54b250534a61a28d288bd715d42f54da384ba4d62446c50111192c0633c8b009b37042c9cb447f897211fa1e2c57707892436140890c9aff0a149124d7588aa01922a5c44700c9100e24b854a87630ec42014d7380ca40a26a2c4c321d9027e1d6809e99eb19ac9354cd5896e4032668c50d256d2bae060931c958714548e34a738a264aa2522c36925d5241e6b5925d1b7d22fe054850d0e4a3de4833818709ce04dc7ae489fa17214c243ec17323cd136698a839309b244d43bd4855806e44ea41ac56f006247640e9482b8d6a1fea346c57b148a075a345c5751d69186e6cd8e9a8bbf153c8c341a7a4ba069a2d9c5751cb1069e0d385af82fe08ea2accde71b960a9c6dc44d594ea29bc31f8a7281df0b2c1a2839081cf04e437340d5896e11ac28f83dd27f1019e2518f7280cb0354467806501de22fc033886081ab119c2308065032622fc00d801501ce22e442080d5001a00542ac4067897a4ce43e38cd922c901964308065119e019ca0a88c70282003400f814b0766368c22d84610c35019e07788610d1200342b0801f0aa6237c03388c70cce052c31f81411b49019e077887d00ca233c03388e310c213141d984c71bf2144c31a8835218a22d2033c8610766135446f917b00ce231a26ac8610a560edc2388515282a1a9479f88c709f6229c285814102e2447482e87170c6a1c9482c93568907035c6be44158c7e3faa04ac00d002a01ec00d80c511ce218c4228f7711c9019e8e583071bf1019643e806501de22fc03388b9012a1054453866d23f621041ee848326e6238c21a860f09ae1352241c8df0a0610d4a0d88e2882b025403388b901de21847e787c70f46120c33584148907)) (q (ReplayFast.packedGroup 6 0x316c54e827d028a08de2378cab194e15d42e5821f0bd2326420585811ad1077e0108c4881670974010804d18b641ec12281f7188a4cec1ec402185fa02cc0fb804d18b6129c254802103be091413b82ea83bf013462d802b00422a7413d80b303ee051615c862e80430cbc17e82e905d6076c0ef84ed03ee013462d81cd09ea11c423a8321012e1f6c010805705ee0c1419c86cb15de2bf41a6823707120d3c6458c2518da0514652423788de08dc78984571e150d3e35a829f18ad0d3663e8ca30d6a32a2190c1f7042a0c8462a829d181d0c8614f82a518050bae130826518f50ba605981f7009a316c25384a906a208542d542778b120d440f387c50b5507466128ca508f2324a059c2fd19060ba411781d10a8200ac05986e7030a326423789b507760ff44d740b3a47e0914117803b013a13b40e884f30a8210c401581f704ee06146138c25184230542b9821f005e1fac3f68f050e060f0c1f390b7128602cc086808717fd0ba604e84ed03a213cc2a08431005607dc11b826105d22f6c5f48bed030a104413b42e983a215041748c990822329a174c261013a13b40e884f30a8210c401581f704ee06146138c2505d230842b9821e85d3008c07c87ed0e060a7c0598c19010e08642d087ef17fd09de4d881db138508de63d8be5183e31f463b826501f2008c2b98411043e1fac3f68f050e060f1c0a080b883a3160c0268c5b06a209ec2e081e7000e05ba015c1f7009a316c25384a9005609dc10281d1046e0d4413d85ab247e2fca11bc27703fe31220e8c23704ee08140ff81f705720274279846f09da0ba460b81d1188a2f7462183f9086230fc2b98411043e1fac7828f19188e0c041488db118750ba61748343046e09dc10381c303ee0bdc18282eb184632746358c9f030a166c318834e85d7027427684f30a8210c427a83430d96329c0e182eb184e308460e8c290b36172c1d68573043e18c43f442eb830a0bac14f8ca885d7070c35a857110e6284c2088c9518d2166c2e586311e210ba613b8207038607dc17e8c1f18f631f463c82f7060a172c2cd854118ce31fc63b86310ae211e41d687bd085e0f1a11bc26104ca08dc83d82fd18f508de1648261048a09dc10281ff03fa013462d846f05d2151460b81d117ba08dc17a83011872311c1fc857d0ba611bc61f834d0ff211e4357896508be180a174d22d21d909de0158c58843f172c20885e8805707f40fb804d18b611bc174802b04ee0c841758d6d0b42087c83d8459041611cc91983f90626151c2ec853f0e82303c64a8703010e03d420880b28a8f324c17a83010af631b48588ca48a7f11bc1fc85750bb2172c3a187450bd210441fe9097185d11ce2c98bee88b307f46b68c4507b30a94600421f839a11cc238821e869b10443148c4285d70c8413b82e908b20d3412e907b18820bd41808c39188e14fc09686310a920bac3ae875f085e1bcc2a38c3f0b0e0f622a4c1fd0a91151e1e284790b6a19121ecc46f007a0fdc1ec434d84ee116419082e9005607f40fb834d041a0bd41808c6b0a8e327c096873b0eae0bac2a4c31324350d3622c81fd188a486c19182a318790c8613b82e9046e0d342d08549030a11640fe83212435152661d820d18f10c86189859f06420c8c61c85491879167e189820d06420c8c6358c890a930e24366445988b208341058bea88b32f741088c40869b09dc0fe81f7244207d422c83230699116622c82a31889116610582a317dd0d3661e820b17cd09de1a6823908b2013462d834d06a207f4182854917ca2fb45f8827704ca3c0c5828be88a931164182804d18b60d341a882e903fa084417e802b18f631fc63c82f71ada15046338c0718ee071c0968087009e0eb423c86e50f020f1a22cc04d18b60d3417481fd03ee11640e6935d0a922fbc3f78593854a2f622a4c47108ea00ec74f445986a207f41088305030a09840158459193e0bdc6b6854118e2304464b81c7025a021c0278f21075a3c3a22cc4ed09ea0d0c36580f9030a11646b68541030a11bc17b854918da31a435a92388a93061401581c7025a152423c85771056329a2a4c2611926302c35a8087009e3c844398f0e8a8311bc1fa8f0a88b311bc64d82f70d6a31ac72e892f1922117c7894351839a11cc23885d30b1215921a6c2e903fa07dc0268c5b08de164c2d0834d0422327417b830505fa31ac64f8c79038e18c41308185069e09ec78189c508f232421a7cc79193e13d427686cb1936172c35a85710bce21cc3f4434d8b420ba40fe81f7009a316c27a84ed069a2fbc5f590ed068609840c282f7060a2f8c5f881c70c620d3c13d8bed0d961ad44398ddc869f11bc78189c508f22fa21a6c54d03fa07dc0268c5b039a11c423a803b00b2079c010827b012e0d3465182a518190d360fe804d18b6153401d81e708e211d40e6805900421d1c04b827b04ee13d4276834d180e0c14191832d0d96304460486b521490d360fe804d18b6153401d81e708e211d40e6805900421d1c13b8085048a0ba40fb831305ee0c141a682a518f90d3607a935b0e021d641528c6f246a32a2174c1f7009a316c0e6847108ea309c174834f0b42308c1088bdb00760164010809706990d3e0268c5b05d207dc61381fd04722f6c1088c231ada0d361528bfe85d307f40e6847308e211bc2a28c1704ba) (ReplayFast.packedGroup 6 0x13203fcaf915c63c6c4df404d809a01fc02090b50672079a095c3391afd01fe0f9807f009a0b840908da880ff013408e829b001e01340f9807f053a35c40838da680ff04ac170800f009a0ce403f8d49053607cc663821108be250c2f982470bba027419682e108ce119422a861f02420ea41ae8418853704ac026833900fe07cc12481211b55091e1f39115048e092471083ed023a332a123ce0307da047466341f38256003c026833900fe07cc123825b0242370a0f9c12b05c2003c196804d067201fc6a4856f128617cc2ee809d08be03c414d811d03e6009c233846508aa187c090911507520d744da83ed0b5610624dace77049e393a20ccacd15922b1c55084010a02055420c879b0ec20c7c9aa86691ee62b3a2d5c0510b32474a14dc2e10406083c4da921b03e733841278cdc80ff0b8454e807f03e63a4c107811d19cd07ce106820b023a33ca03fc2e11c62385c108811d199d013619c832d025607cc00782e1235216ac54e8fdb0d4a013403f81ad073a0a6a026ca9d24360b8497b81ad073a013471745ab870e24cc19c8a9d1b6637b41068dd88537013414d8e8c8943128425185aa85571fe474092a31a8d07ce19c81f3060a187c36241f3a16a079c002832d03e60b8409590b503ce0114781838705562a74182876d126640146f642ab85c2003c3fc8e571a8e095473e82ab1c751fe63fc8e6704c234f214dc29b1c8e0a5471c429b85260a6c735415fa522057c9688e8082bf46541248e168257003c170862902be048408e85c9067204ac4a1cdff12862a2c12482631c0d2a2e70982571bf5250e6ff91ad04d249ca2e4c22d2495057e31486c508ca003c17087e902be0c14362917f0672172454e85a100fd057e1708629001e1fa436283870cc624ca007cab102be0b844a18a8b001e057c22f8fe29517003c1d1917f02be0e1c584893315621b146ba82e10ba211943278a8b0aae1722007c15f05c2003a584c51902be0d5451d4b058126090476c86c8801f0ce40074ab182be17b411e4a8b8d8a16340e685650b822a0e8c381e6928739cc31745c986721a5c2e4482b8a0e3fba0afc33902bd157e3548a8a82bf0cb41ab85fb05c2057c0d686c50e8e0c148d7855f0baa042c0ae415f839a19240af832d0f8b469c92a464986ae17ec36282e11aea192419c90b50c9e0c147cd87c52399057e1ab85fb0d8a18d41708a831562057c1828aeb235e024c766862f08ce119422a85ad179e2c144a1882a960b28347da87c90f963ba43dc914910e52ac62fd86c50d2e18bc2ea8a8b860a47320afca8306ae17ec3628635065a0b841828aeb235e024c766862f08ca11542d6815e95070d5c53dc5fb0cc61b124a1c94313d120ae5bd882b16f9057e58a8b11162e057c5894a3b8fae4d4c3644a2f95622ad45578adf1559193628c86a70c9a1b1a4dac9b51c6e091c71d49b584b6093c71a494388fe1eac66c91bd15162a0c0af8a7a90e72df423f89ea90572e0493c8a5e902739544098d5304963992409c261049234ea3fcc24b049235523f4cd230fd21fe41258d3e8ff31fa473182611a711fa61318265049a34ca11dc2a51be104ae97b8a9c80ff47846ec400fa49a08ec92e812b001e001c232807e8fb705046d68d87048e36123d0c7870f7a1e846ea47c58c5e119475947bd8f0e372a3d0c2471b5d0b261648cc08b2734642c940998476497404c81a28edb1464244476b848e097469e425184a2385a2c9c5930ed609ac79a476b9a36094c6974759a6223b7c90242519cae09446a3474d9d2e09ac6a3472f9a4e385c1258e088e570ae490a825f04ba3592033c06720ed1bce0358a2e8ddf18149e146e78a3644f2372ca9f06da2aea366c33901011a0606b90cc8b4715c42d1464586da438a2efca2d0bbe2a7c55a8ab7135a05cc39745df8676177a2f3cee908fd177e54f89ad156a2aac1a488148bb306bc7b3459f8c9215122c9cd191c26394c1288d428b0b142434f866b0c7e204c7f6458181521cac3d0868120cd15fe1c887730ef63e2c7d58a3a8afb0b141af927c8a9346dc587836b14ad151e2a385491c020964690454984d6094c69a45479ab238b41288e688a8b134433c909a8a831444861453f9bf23c8c79545279dc621b2279c3a31bb111d626187951f8643ba21fc057087e044404b44738ae600bc1e14097812e03a2238c56f041e3ad222cc10923b50fe63c38d131b9609446d743d98d92146c06243d39bb20e6474043c78d561ab47cd91dc87133a041a8cd7d069f0a74722434d830e1c948e84321876a01946ba80e50c32110a18cc1d323a10bae6e782a71b790ba6277852684fb01a44d642778666272a11bc0d3124507ee2c2862f0b0215fc7d641f78a0a14c20efc4f9035604540df41d5a25a39120e9c5110d3a13bc3928f7903163f9435c414588c606d2059c3d50bbe0f4a026c31915fd00ae07c80b8804300ac01085450166077c0e987430e8a07dc15c809d028a013414881d5153901360a2802b0042151405981df009a316c0e987410e06320c61581851e423bbc6094145809a316c0a2827d0fad05160a281f7005600842a280b303be074c3a1874503ab329c11b8575057211bc6508cab03aa172c10f83e71c86326420583d307aa437c2a6800503f608d20a2c02b0042151405981df03a61d0c3a281f7009a))) (q (q (ReplayFast.packedGroup 6 0x12e423b8833145e18d441b4a2fa0ba254a41bc45100ca133c0a5904305ea3682419c83717ce20ca0a5c2f92086002c00e814a858f0cc40a08a2f0a160cf41638345069229e403f854526a22ecc58e8b6102aa4672163c38717e23d349b091290cae2ffc9a8835d0c0a15141634a798cae29e2190c3b7064128be1c38331145e0d14552935127192a961a48a89163a117c0aa905d16da18d478e854516c128be1c38c091e9a4d84894865717fe4d441ae86050a8a0cf4163c48509722fa45178aa5058e0e2c3ba8ee90e0e2c4a552caa515422b7c5514a2f828246447e1877725ca28ba604c33d17e312e45f884b917d2478c8b987d302aa1df49d482c1153d2fa625c8be91631300e7bd91e2980335d44204bf1963a05048c88fc30eee40bc55c4be982822ad45f3d191207640ba5f2cfb9224d17ae78085ea97670d245c24b5b8ee640ba549c65726ad2a261a4896a94f30d244dacb8522ee2c724a2cfcf0f921c941bd8163069240540b8911b0ebf04540d5471d8c3a1b0a387c71d23211c1e2858b11077636e226bcb7d128a02ec26b81b90e0e26d452f44d78e0e251426b845101761d7c38786af0d4a1454230906121fa181422d8b6714f21dcc96f838f263e264a53cccd90f464bcc544912f14f11c3e387875f86ca297a387c4cd071e2fa43b944d79702118438740ef81de1dcc3ba8f8b0e4a43ac27384d7031915f616284c506be055433689bd072615f477c87730eee1d843dc8fc3063e49dc8c8904f03de15ac3af9242928b2df4383894516b62a4c8488b1706be2dec80d8f57057a18d47088af6952713345498965058a0e543bd8fab0a662dea549c4cd16f62b142998f910f8e1f4c3d1877d072a0a8415191cf15252d6e4a2845117664244233846112ca2dc458b88c516b52ece228846712ca0b145bf8b712752035c3bc870d08c22d6c035930c928b2f9c4a28b7b0a66406c3e382c517023e2c4b2866b112a2a4e22a8b70928b2f9c233846112ca0b145ad806b08b62d9ca048420918b035c26ec51f098a46ec1ee87150f4613741d547f39f9e1f2c7e187b90f8e3e2c3b0866b098a0db40aa8f5724c63b84875831b19ea18c42b581390d46100a3eec60f11891d7e3f9875e8f1f0d64965470f94be1e3c3ee8b5a81f701a41ca870f01f523167f890f0918343c48b68eca903f035c85f44cd86922dfa0a2c14509991e663ab92428e0f02ec5a746b386924042137c2ad04dd198678b879889230844835404d809a2d6a05dc0bb13cd0ec64a290d281770ec424885150cc20e1c38381b1099a2d6c05d86b28e0f0ec4248866116ce297c230800f0e0e11445b8470792ca1c1c19c8944892312441d881b108c219842338b5b0d672d9c4b280a900d6345c9d38cc289232dfc1d884510cc22d9c40f896501521e3c2878a5f16e21004248914517661acca00481f88ce0ec23c7c17314bd1c2687182a321e119fe549908d167916c67bc87252702139c8da43b186760ec22cbd04f22d24fb21d8cb7b07622dfc3308b670a020cb458b800f12ca453c5f843b193ce2dec5e7851d0cc22d9c286832d07621384273817502ee23044628b7d162e3f3c0aa8f570cda1f1c3e487cb103e1edc31e86371ef21ee47e1813f0306498c87286bb0b2e014c96943b18a3a14344608b7d162e3f3c0aa8f570cda1f1c3e487cb0c7a18dc39287b91f864e0493190e515ee0b5c1a9833915661c642d8821107623a0463286b10f1d198622d840b158a2dea327c0a71a2d176e9268d548b5f069c3c343c7878e19fa081c1870e12040a1cfce81073e3a8a254ce7326a6449a203cbe52235065617783592642193c33086a50a52152c2fc851b032a19fc7cd84a91fd2350420385db0b5e13ea5ffc65726412fce16b83570751182e7d18ee48b47182c2d14bf186722aca5f7c3670afd2fb61af81eb25da1dcc3bd87611f5640e47da4beb9a6209040af4be388860192584cb090a652b3e0699364958b279c5678b6717c62d3c5f68b7d0a661f4c3be8ac516fe4ea4162845f12c92b165be8beb169e2b141b3909117012b1629987d30efa406480d92df15660b145628af697d72d3c5f5853297db0cc45674beb8f8e2fa666c92f314bd2f9e1b38b8097cb13e479f40e7827e039a5f1c32d159d2f7e2829046959f2b3c5ef8b7f162e279ca108b4e97bf2dfc4f38b1722de297c7e787cb1f8612fc8138b8106720de458b88c315664f8c0f58965035a3bb46de4b09a2be1f1a567cb67159e2c244f34ac5958a25925eec363097e2a2a584cb17169e2f745c08b09264247c45be4bdd9f9e1f1c7c58f8509a61a748034bdb86be0c6a269c363097e0e3c2698f7c959f2d9c58b89e706aa2b3c8f8906c97b3029c0c34b09918636945c04acf8bf249845be40bb81762d3a566c4bf1f0a2b264138fab0a6d2b1e0538ab1857e351a545d0450726134e26b84d2936b017496d896491d349342e8484386ea0382416c84d105a0d24421477f90ba236c1a488b08c9346a41438a9c8be733b4714820f1d5110666aa8ead04b2399a14dc4bf0efd09763368e48848f091c14d825b04ba354a14dcdc51cfd091e7138e1504c234920f9c8e91865013656f8b70801f0b840268357001e17ec146812101770b840268357001e46842fd81c9051a02fc05d8cc5065a0ea4324810b1aea43241c2404d86aa) (ReplayFast.packedGroup 6 0x3f3c3e9877d06920cf4a0f901f155113de5c3848588be000c24286bc809b4d8489486051186167c02644858cde2d9c7a6837b070e2c5c352865726a20cf42a28485068a507c27b8bbc8cdf1a9428c86550cde415227bd12708aa18145e6912f067a1ea427b8ad68d7b117c00186bc8db30aa473346c78552391235ec6790d7a132c32e85450d36170c79484ef0c46449a35ec331162e1334a0f8b7a87970f2c243467d80062dea339cf1b163d19be17f86c68a4f000c2058527170e190e25f8fcf0f963f0c9d79191163d18ce1a48b1c8c0f2b145e84527958a2f4a21bc50b1795060e25a8436829704dc0c341338bf62b0c169928e800704cc001814b030605042ce8ab7065e149a2cec069275a408a293c003163504ce099814a8307000c4b48467030504ce7df81328307052c2ce83430692149c0018c09068a2bec46a88d106ce060c1b3800311a2235475f87c91dd21c943e384b30a42142c23b846b10e618d40c48db9013a0ee48828b6b081a1dc435186a1282619cc30692088b9f13c47e5459d8296149c2ce8ebf0f921c9425980030a160d9c9be82b9154a0b041ac8ab703b620cc04e91ae8b3b1674293814b1d7e1f4c3be80030b4701544b4459d8006149c0a58ebf0f8e3e2c2bbcb8906ce1a7c70c845516e9149e0018b828297052c0018b8a89ef1df481744e986922e3223eccd916b510c654a8fbf14a11016054849287e709ac68741839d7e1f1c7c5850b09ce060c36a86d30c121834337847c8107020c49f43c186be2c7a166c5ef051505a61ee90e1217e42ec20285a2814b11e4478408385822fba02ac3671f3d000e02a82cd08ce0cc40a580a502d2050423086af26a20cf45ff8083000602b427490d925d2040c0348aa082d31144267846108b62584589815516b20fcc5b240a58662050423086af08b62dbc05281690e4e4d4435e4169828205a2166c05508ce0cc4230814b0782116c16643c188b611840a0843106920f045b744938a4e061a166c141067a124c1a48133059a2cb43198aa68267148425c846b20ba055488e867506c62f9c38a87171f861edc1d685770ec23e2c774935523d204cc18d44938282124c16684e90152061c3938fc30f5e21b486a8aa089d32554319893c859b2ccc55182cd12ad124e7df911d06c6000c7e18ad313061ddc9fd4431977e2d1a1e0c0a50152061c39381699f861ebc88e886d165d02964ad8c1712fd01560a581690a160e1c0a0805508623dd475f86350f921f2c3928ee91f8636e488e83b90782029419b849326a21212249c1411d7e1f2439287d30efa0d140c380ad20462aba052cb130e0e029423289528783146c2fc902b0d8a13dc1a183c0886301542188141092618d43f844938cfa0cdc84e81410a162aec5b1806f02ce3f0c3e58530886345dc58f4055970e0cc402a43c199b610c202ac38726a20cf47648485163244741b18fc309262ad2001c4b902821484285846b20ba055488e867506c6305c5f387150e2e1bd424d83ad0aee0f043b08f8b0e4a0c6c9aa91e9031640fc31880550b3a05dc0ba86d9000642cc30386f089271ddc97241698296173c2748c190872142c75f87c91dd236e42bb872502821f2c7e18f790f8e3e2c25983490d3e3b2c80a8187082205dc017836726fa124c36a826502d2087c07c93cd0fd913a60a584e90c85173e2e784e9862613a47df89b489d32e341a484e898470b142bf4c21854a4f1a60ec38d1e9e2252349c141227e0e3c24c86928c870cc458c45cf86622c7a099c59d026516a61b1895289d3055460a917306c62e1a166c2cd183912be7df895280c312bc2d4806087d3142c1f441338c6212e4290850b08d6504c32186a30fee1b643ab85cf05da04cc2744bd9a5aa447235ecbff17b2020a1f4c6bd07d211fa60ec069275a4ea223ecebf0f923ba425987f1260e11f260cc33113692f2e7b1886c977f2f2c5df8c1782aa3c7260ac14109721c3a607c3dd0f4642ea606cfaf14c530261a48b8897ff0d141a48992954b0af457d494586be2c6a0a5caa5029625145ff834918112516552894508a2052c1bd8163080e3cfc94d81af09f2181423081ab019e25a45af8b75058a302e85f90571f112ffe5c48fff06ba2ffc4a2814b08ee0d0c9ab8a630c6a4bcc7b48872981330243918cd925e6298a604c1410a16062c195c17314c50be60b1837b0d0a0be41954bffa65a298a552c94502962a9458d8141097246447e1877706be0e2c162896908c611740a084b923221c5c5b58b5f17e33ba44364aa582960d0c1a48b1b17124f8482e4a798d0a0dec0b186dd09f2446c55281aa928b2fc40a58477179e0e1c285814114f242445c18fb50f921c945c48349031605c488d8945037d29e60a58a7916352fc60a58a6322ea2e0a5f4c1bf080d2f9e2858fd71eda36e2552c113037d2a4e17a832a94f345dc5c14a2f9b12377c23c8de2906f1fe474048338282061a34bcdb51ba6082466042c78be62a720a5c2c70662050425c845b08a2119c419814b068a0d240419351163a2ddc5b682c52322035c8248ec682970cf426792ab0282052c31a8301060a1a5c183905d1b1e36346ce8203153d052e1c384cf08ce0504228806508b611dc580814b27ca18a46d0883705fa0d6c00c800b039a0314316828a906720cc1a18a93154920ce233833d0282)) (q (ReplayFast.packedGroup 6 0x452a2cfc0130aee42445c54577808e116c02384670aee04dc99545778b3e004c2bb89688b3f011c1a18a7b17fd15de023845108c2155600982c50aaa2ee45e0806b2095155616280131b82183c06b8c0b17691506307881e899b10cc06b888e82cb05943e3447d9afa0df614b8e66808f011c23e43378d3a40aa023c013099a150400184d7008e0df41b38fcf0fa61c443e38f8b066e058c1c38fa90aaa1a7427c8e1916ea11345af8455037e25a40d182c51eed15560098343068a402c2fd8afa8a83004c60484cd008e3f3c3e387d31f161df41be85a3002615da19bc4cd066e011a266c47d099a011c7e78013212230243e9877d203e0cbc55b44cd808e000c00984d7099a3e4446b8013068630244698f64899b004c4a244af876a0edc5f14485802625a223ec0471f9e1f1c66c92f30026298a1d8d36726210cde009833716350df60098b8a866f004c4e08b8a81f70d642f8900a808f2e0c009c003008e004c1988337070e4d3c9da80fb02e6389459d86750eca0cf456c4337870e4d3c9da84cd06620e1c9a7837d067a0cda1bec387099e376c83143378cfe2cf423e8ada81f7293c7df8a9080bf08947404013808e004c198838703720e1c97f8b06803b415409b8f1a80270cc40238013000603ec02f86cf003a4ee45d9401d866e007202fc0fb06920e1c0dd805f06fa12141d88bd4890b1974265834902a20e0c1c386790aaa15149f584310b7a1414242882d233a24021bec1730692259430380a919bd017e54d805f152103ee1be84af27721b3c07d44af86fa1b3c00e85410d9e00748c78cd286fb0df425792ef0aaa2f545a192cd131614444a78727101d155632e84cb07060e1c33c854527d610c42de8485109622a447f81511daa3b12257c17312ca12bc9f88ac4895f3d5459c437d870e06ec2aa859f00be24ec52a86bd06fa3c6a02fc65d099611bc1c183870cf215149f58431067a16f4040805f095e12122cfc65d09960e1c00e8887111619e421885bd09091556527941f151d10c626586590b861a6a0b2cc2124ad004e1988012809b19742659303222a121a009c04d008e004c0b28431076234ac2cf4431802610c419bc349066d15062698a5288633e44009918e86fb04dc9818a8682cb011c0268013003a03ec1a487f117a903ee07d8e251eaa2d0a00ec431152d004e1c38d750cf214a4265846f0cba0cc434d85bd0b861214009801d02ca35cc30c837d1b0512be0e4933310f112167dc92e087634ee48298361168d0cde52989c1153503ee7aa8b40809b011c00183310099020e1a48540809b2c5c5bd850514be2b2c762404780061214026808301f6195422d84610a7e155482a8e05008e1954a0a84cf066e42ac34d867b197e0bfc74343379c0a415432a842505fe1b1207dc96508b62d9c054846126a20cf406483b08107121402680fb095e19cc198845b08c211444b58b8d010619747958df9067a04dc1dc8336895f013407d84850662114422d8673095e19bc1a48fbf162616a458a466f88a219ba257c673066212ba339c65d27e62c02337c45b06922dbc5bc85a9815219743cf44af895e25b207dc003090a259402684cd08b62d9c054845116e2035c162833d01f62aca19bc155066e370487c8ad50ec61fd219bcbb715a60bce261859681072ccc6e08b36809b1214001804d01060bcc19b9055026e38141dc83310b523c6c7e787c90f961e547e190f916264c8c588928d1a8916a678d8952866f0bcc4b28ac51d6e1f4c38889c1162e0b142108069066e2aca179cb7b20aa232c3784083809a1214337808313820cc458e834905e5020e2d4833712d62a2404145a9951219cc4ac85a919a519ce54484d28cdf21cc02642f386ce308a026c48500060bcc026867d066219bc33990548cfb19bc5c3404d97023d341bd8b170cfa2b14463804c8cfb3d341ae8965058a26f432b85451779190e75b940527e2149c3e4813709ce0ee47bc8b9d0d71149e0548eb727e21f24272879d1d750bce242867d05e61edc293896d09d21af419886431669149e242867d05e61edc4b684e90d7a149a339c1370ce5149e189852716dd1ede33e82f3170d1c9e9d78bc685e712143938387037e2fa417989530cf2132c32e869b058a18b46ec42f3870e06fc28287b70cf2132c32e833d0d360b145f68dd91122224c17947b79512507a393c4850e4e0e1c5f48b188e4f1c9c5d98155058a0d7c1c587770cba3f0c2a28fdd16b91c9e24289668cfb000c33e87b7099a507a35ec0a909963adca0287c9026e1c943ce906709ca3aec1dc90e88a6b14d48e7448588ce000c24286bd0e4e0d0c46188d113820cc445189c691a3230c9a88ec891870d245d98fcf0fa61df44e08b1d066e408c55c47279f521c9a40dc4f102e24132393c6bd10e6415409b87268fcf1f9c9bd881a90e70cc45c28fbf16311c9e1b38f2d0e4d1fc65a08349067a2b749f6904120451af635e87b786622c5a393cf7f071e1264246903c8e0f183c2588e188d7b0d8c33a81551f7e2dec5ee8f1b097e3f3c7c88b7f026e1f1c3e58343068a1d847e18af70cae0c6c9aa816d05ca081418881db156513de0d78ee6890b119c00184850d7a13da378c2ff138d1af65c38b8120aa04dc198867289ef121427b833109d20f047c8459f9f9e1f4c3be859f168e420c19e8ae08b3f) (ReplayFast.packedGroup 6 0x171433492768d271c9c1e0458b878214861af85c30f963f0c00190e500c613143dc906b0b5a055433687c70ec2004c1c3867d063e0ae40f4926906810f0601c8b1900722ecc01c80030782076c0aa866d1fb20d7c3b987770ec21ee47e1831f24ee43940f485ad00c6100e1698234878305543368fd906be1dcc3b08763063d0406001869307820d0c1a491b303b604042e187c71f16100c5a3889506ce2cdc33e82c508aa2562201c0030b861f2c3dc8ec30c6a1f1c3b08f1b02aa04dc1af8fe7062104060018349236607f401c824517aa2d041b38155029e0b4c08084030ee6200438a818b24ee439441185ad00c63f248cc44038ec23e2c18f829f27290406262904502023bec70b86a10ade3c9492086468783100c7c883c106ce2c7a0eaceaf03aa35f21e0cf9109a60f02201c03900061b8c01c800323162e1c29083671f7e40c47be92530b16244448987730eee137c35186a102721d841d587b9080615ac93b46e3968640445a0469380261a4a2e2d2750b8a159437147f186ce299a3f3c35f057a28da3ddc4b70f762d745f888028b2300e45d941e183c217142c847bb96ba3d6c55a47b7807229820f6c8c1000504c641f883b0262254a0c8c5950d4607b2077c345048a000c01c836712ce0644077479f857a30723bdc345276d1d8e0f58ab48e4f170c3e9877d0e4e0d2458e908315711c9e2e187d30efa3f641e88a9e8e43254c5448fd88e171a7479f46bd80722be2359c039170d19fe16282c1128d07b614f86a10261056e0f6815a87a30b0433f415b82b60c7a0a4c1490a2e0f4204fc5b505823bea01cc09f08ce00e400984d708b6050424c86351c222ffc0648e1f1aaa167617f8d04886f050421b44998a16126400141018cda3be204fc59d02021acc04f8367000619ac2298b77112a20a4197877d20322ae2359c59d0202027c01c801309ae053c001866b08a6117c59b8b3309621184596414f829e000a349c3870681167635981010d262a2404f80390026135c0a0859c8d27027c1b3803900261a4c26b46b38202027c01c801309ae1acc001857d16391ace0018959029f447438a8fc31f161ddc0c54101813e0d2400180390026040426b409f88ce1af44b582c5013e05cc1b28ff52285027e359814f0d7a299416280030e42058c342837b039e027c1a18bff11be11441e38b770a9e17dc0f280d7239a1184169870b16c1027e46c809e8e432c74378c35f17b112660a084988d7b19cc35944e98cda1af20a7c4e9029d12667b7849922311af6819868e829f1acc3398917058a027e00181410a1612dc83283950932053c0a987750eee44643928ee91f86416c32081870cde059c1f6809e8d6700e400984d681f72c0c07d458b871e3bdc76140398072131c289845b08c2198c9958fad1e520bfc2c544f38ad2489a1d0c3a109e519fe81a80028cfb406c0014471804e11c2239c41108e519ee0828854821b04345784673a2f6000a337c50b1b71196602d93428c0f15bc6d145f1817627da2e1c5330005004e34480128acb1854309861900ca1592201c495080516a626290ac8b3f1314441431585fa0c521d5c4c5075515de1b38b8687bf072c77640838a2221f201ccee701060f7c01c857714c900e61ef8003010606bc2cf8b1d12d61314335803909ee0b1477c86351e5604dc2cec59d065e2ae22cfc083035e000c2be896a87bf020c01c8b8c861b477c18683c883173e1426f866b06c61b5c1c981550a42131480c88950c1a0a7c9aa87670ec23ce4390880121ca014c93b8ec307d615ac1ef40838072000c1a480832022062c5334083835e167c04193a90b470b144b6408386921dd43bb87b91f8625b445f8b6f010618d479583c9026e47145b140838006020c87d81371fba477c5b1418b86ca062a2cfc6b30005123e39291e6831705cc00183490a220e3c7a987750eee123c24c87250f72062c3474577800613140b990f506d218d49c4919e89ef0d9c5c6403980721184228845b00060e1c9a7858109ee15dc2cf8b61269a2dda2cfcbc3118a2eda2bbcb33166e4d3459644f78072119c4b5403988ce118422d8387269e160427b80390afa000a01cc513098e15dc09b803914e62c4c054928d196515de1a48b1301524a34162810289ef0e1c9a7858100060d242338513098e254c1af838f27961dda0a5c32f1459011e9798a648007011c001801316f9011e0098047029613dc58d894508c20b144de8b5e80ab035c02a44b18c1e12c444a44f78aee004c4b484f7008d15de0238387269d155617f83011e55121682b93c0831718d49c4818a8297004c0a5800316f901563078367058a015460e87bb0ee6125427192c48297052c22d8046829715dc0098c09090a15542bb8047002616045eb814b179116060b1868506f63cfc94d84f91dea06aa0a5c04708ce004c4b480a9058a011c81b906709ce052c99a44858026160460684848b03119c02345558aee004c6048554829714440a5455580262dac2bb804708ce0d9c0098555026e472c79583b90c6a16043f3898c8b03143c02a85810ef515562bb804708ce0d9c023801308c211442aa8985131a25ec34f870682971c947bc814b1eb915de009800309ae011c2638013070e15dc2cf85a3171641d47a045a38b3e15dc0238013070e2e2c3318df92656052428a934b028a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf465348a6a831f142c7fe87b50f5e1cb440b818f09ce4b221e0cb4f16a618fc5aa438f800624dc0548a6a87071e1c6f043499bc20fcc6d543458aa24f421a0c39f1bc90be61b8873928490a6e00180a7015a25c20f9cf4921b507b60018b4883bf000c5a6415b852e35f20a5c14b128201bc4b7414b80d601a455e413f81522d2a09ac2c31d1904c68ea8eae82030ae41d080fb874e3792077c1410809037e34f8b8a8143000c5a7405f8c1e035c937404780062d5201cc00316a5004e5a8800380264bbc0098003070e00e40c981b9008e017c1a2805d02a249fc4a6405fa026004e02f804701be028407d86a500261a14077911f1f2103ee07785c30fa61df40238d29072a0af407780470026017c0a58afc8143017c02380a101bf0d1451c40a181de170c3e9877d00be011c7c880fb0729004e02f80470202004c2e187c70f961d847e1813502620d1451b80a101bd04c600985c30fa61df402f8047026104d600985c30fa61df402f80471a5204c67c887e7072902861af8a368027040402f80470006131401c8013070e2904442888914a20d1415e866d02aa0d7c7ec870f0de213a43b98775026e135c31a87610e4a056c18d80a1152a14647068fb0814304fc09c83450a22490c3ae86ed014205dc0c6410180be011c0778f811f220d1451b89c1148d03be02f87b681bf1a9400184c5002619b40aa911d23220c6c26b813705ca1464905934b0cc610ac3b68fd10bf20ecc1eb800b03e5017e02f85c30fa61df43bd80df0b861f4c3be87cb1f86011c0778ae32122011c2e187cb1f861f4c3be80ef15c634a41e8941081df011c44e889b00263f6488e83431a523d9426b40df8b861f4c3be877b0b861f4c3be804715fe2704811941115c5017e06f80ef00be040402f909101dd040602380391d92000c15e83950eee3f0c3dc87751ef2004c5c285110ce616c426b83c116d20f241978b5d21122ad202fc0391632011c01c8ec90006037c15e83950eee1ee43b98761098a004c1c3866d02aa0d7c60a870f210e41ac18d81370c6a15ac172863100be1abc32387990fed017e1ad831100be0d02077c0df0006011c01c8ec90aee2e1c335879f01de11545b940fb857a0d9c52340df808e1af204fc66d02aa2f6a03ac48109921a1c07d404781be170c3e38cd925e6011c098809f00ea040419782c11459040606f809f0fe219f206fc0df06ca037c00183870072027c0dc805d02a205cc03a8ff7065e19fa06fc7b7013f011c2fd807502c60d6404f8101093e037c09a81df06ba1d7c0d241df8006170c3e587b90cd649dc262915b0f923ba43e38f8b0a0a004c33e90eb272a1a7435185952016135c23281410cde0b0414d83ad07da22dc31c41358006027c2e187cb0f72037c3359277008e0d642fd8101093e1f2439287c71f16141403a81630072004c1c381bf034a0d7433e90eb0572139c34e900b09ae05040c4829b013a03e4108878f127d037e02383590bf6027c0018101093e141403a909102c6037c1978abb0e3211945b140df80720e1c0df85a3034a0d7433e409f808e01d484880390aee000c26286b301be126404f846516b9037e01c88cd1192000c335804706b217ec3578245098a004c1c381bf12ce0b1464783931df63be45b987730c6a3e2c87593950d3a1a846ee900b0dce375426b8b6905a6050422687ba808f077c09a85c30f8e336406f804683bf04d403a80df0297000c01c838703720f341a483d10295037e0ef8075070e00e406f41df826a077c2e187c71f16000c0f6866b09ee19f444a82c516ee11544b541ed971a077e09a81df069201d41e8832f1575077e00185c30fa61df49d482b90f961ee43e48f790f8e3e2c33581ed0b5a49da0e7c37b02c63cfc0ef840681bf1a1494d837b02c63cfc53c84070c32073c27c81bf00ca0f1c0d5810703ca037c95f42e782c60dec3428a92826b00e409a800317662e148088b86826b004c01c8591026a135c3398b84826b00e45c2800300720e1c09a81b9079a298209ac2e706ba144423780750d0a000c01c8383070e064c0b188cb119e4c9c9d487750eee1c947bc87b91f860f041978ab521122d7426483e31036018488d81ab05f206fc06f813485cf144401c8075071e1dcc3ba8cd91ef246f41e08a61000600e403a8313048a0e1c1bd8a79080618f49938e7505fe365c09f82e689330cbc55a42e79cea0bd417e8e711c1e48c41734403a64e3a2a1e0c6350cca194435c869d14c2440c4658564829f076c2014101802618d4331843909ad01d603a810102631a941ac80131c223f6c31a849909ad040600184c50202170c3e387cb0ec23e2c3dc8521163e19ac1b3920907ca2254875915b0cfa183414f8609162a1a842b582c508aa04c2080c07500722c641ac80030072004c1af8b870afa053c4b384d70bf60b64805869d0d5241148e682c103b62ad203ac58b0c660f042e187d30efa000c1ca82b91f220d742c587cb1f861ee43e48f790e4a1f1c3d185050202131416282a305421a4c0ed91b7163a229c451872100e601d45758b13239e2c5430c80e31af501d6009867309ae076c001807505fe0c042e284ef0d3a13e43568fb10d7612942ee81ab1a3e0a2c08381a48b8b47bc0a6d1bf103501d611a82f506023edc2e2407380c601d4039816d01c2053440345c58b5a) (ReplayFast.packedGroup 6 0xd4609286271d5e0b1c7548ead0ad202241f380af011e355478a87e10f0611cc753858f00920d44122839f844a079a1a8c089058e04943138eaf015e3aa4756856907ce3c543ef8749024a0d4454e82131bca391483c86f086a304940478d551d5a09c48c68e66811304940478d5501123ab2163c62d024902be0478d55024a3ab40448125011e355475683e7015e10cc7534221a3aa0d4210fc29d1af9049610f8221024a33b2110c21f01e2023c6aa8ead1d0209941cf82c707ce179475383f51d52084411086ff1af90b1e0478d551d5a0b1c33f439f9aaa008c7568e8104ca38a41058e1b05531d0438186e31afa088608a8de4843f08846768e81011e355475682a90522150c75387bb043d0aa61108ced011e35547568e8104ca08dc296891f138603d420887391afa3a9c234840923e908860478d551d5a3a04132802301f224a448f84110ebe0a3475383e707ea3aa42b482110b561bfc722844d1afa046602d8096811f023c091808f1d5a08dc06482811c52046435e82a88233032414082731cce0ae42968ced0fea04646be82ad1bca0e7c0df4119819209141408e290b661d0c3e1857524061fc4753408f811e04640478e0b1afa00dc3598e80811f3a0411082fb0082399c3db808e89d313a4740408f811e0312110c78f19da3ab47408e2904be082c2d987430f861d0437c802701920a2404980c50086088475786231d524dbc83e8e7b1c8a3dc46be422199da097c10585b30e861f0c2ba829f054a39146be82211d524dbc78a4221844235b2403c2931c8909fe7408037023a09fc94b80c71cce023e047815a84ff09fc3f348019c5215bc676804f1d02082c0138ea726de39ec91d86fb02be1f0c78a87819dfa3aba363c56f04161e020ebce290ade33b4740820b004e187c75785871d4e4dbc78a87e10fca1cf437c81d71cf609140af933b1af91af63168ea90406426472242a9806e046c94e8e6704a615d43168ea905520f9c1fb8ea70c4e075c75787430f863c52154c03702364a7473382a909b601f46be80590d8d0aa601b811b253a399c10d82d31c8a031c15486bc8fef00dc08e92368feb18b42f947f18c5a189c7548eaf07da3c5237fc0230dc61bfc73d40af99da008c1f38e2904d61fc474080f9041616cc3a0870300031be4057800100e11fc6714826b07ce0fd475485f30c4e388c75747e79cce187c27447bb87ce1ce42b9847304ca179421783c301ea1fb40458d7d0f76399a141c589050633923f1c473085e1fb427986271d5d1f06303820d0f031d0c3e18780878700bc8d583c28f770ff421f8ea909e63aba3c6c2110fc61e0678a861f1d5d185e1498e45052e168410c86118fde35f22f2c02f04ca10442398f07017115ee6aa8e8101f200bc7148d310416075c91d874100024802219ce2919da00bc208847304d61a343c585f304021c1472286e31e5e35f211cc11100f90766714857b005e076210fcead0ae63a04132802f046e14b423484331afa3c843828745043e3abc30b8239069d10ce01d805723ea08bc03e4125824a3792207c2171fbd0b1e01180f904ca15cc20880b90e021c147828745267e087c754817b8c463aba097ce611c51045e10882991cce174c1f6856d1e2a1f843f2873d0df2181c97a8e291afa09ec3c4408999da08dc296862d0c4e3aa47578089086611a407882d905be045c6be8087025e3a9c78682c6825f15a42088e5a8113172c75485950ad233b411b8c81190a17947538f0d1c5217cc13585b31c863fcc711873b0e821d0c280840f1bee12ec1f587c10f861f1c3e586110b723e2c335869f258e1e343b8812f011205ea2f2c5cb0b2a15a4011841107da4d0447e8781085e36dc3e087ed0fca18442f285b70cd6140c31b8e2a8b0f161c88a47b7852e35f43cfc1071bc91e661528eae823304646f2478f824237923bdc1291bc91dce2748e66821b04343b1c2a31d451d7e04e8ead0522104433f42c79c5209ac163473988221c9e1fb8ea68e43399c1578ea28e1f247403589ae8de73abc21f8d7c8de30acc75146e3810e03cc05746bd811e35f233fcf0d1d4d18e683c8de489072e7c5d583bb172908de11b89e90cfe120c7408de5036218e40ce8ea30cd218f494d91d5052a399a31cc4831d0235f4230892301ee03d431c44839bca06c4241819d1d4619a431e86272535120e6f281b11afa1b8c24182e3010233b435e8ced01ae03cc6aa828108a218b42f989b28dc735f4225892301ae2792241c2d309051af6493806f12391ace062809306f91a4e14f8e448cff06bc6f2467d93be27bc1b189ca8ce7035c4fa463d8c7a277a334c9df0ca30d9c4f74647a6de3aa231ec35f139518e667693a71aa918ce3eb8eac8baf175c68f4237846e265c4f4845113be27940a883651ea1182614c8e668b8b257c037893e8b8701a437945a38b46034c06e89728b4724dc06b8a6c846f37944f481b3046d120e0648e1f1aa908de22882370905164648e89b30f4a26ba2c5c0d301ba24aa241c99f123603ac241457d933a266c1dd89a08aef41e46be4559856235f22a8c3bb13c108de07582371af90756149829705320752290c9fb0c7e17c227bc339135913a614c8eae893f1e1c2ac4499814e02b44c1440399f6344423c8d1486130c2c18492f087e72d4c02e8a5687c7000c28785111741)) (q (ReplayFast.packedGroup 6 0x38a40158f2f1afa021c0798f42806b3abc015803500b3399c9c98f2f0ab100d60158273006a00f672282b5025d00d6015802f9e5e08746be924506460adc751402b806a00ac7408001085200bc01d858900b209143fc81e7042e391401e80b880fb0ad46be4059806a00bc015803b000210a46aa84251d4e3a04205803d1d5e188c754856d00b2399c04583c307ce103c722829d1afa044487f4059805600bc01e8eaf006a162401d8e8104f610fc0f38d7d042e0d3a01ec035005e1624015803b1d020a64733827b024900be01a8001085235542128ea71a6200bc380873f03b100be01e8eaf006a00042148d311aaa1094753802f00563a042058f21016e35f4045843f1ccd00f601a8001085234c46aa84251d4e00bc0158e81081607643a087031e4202dc6be808b011100d67408035005600f4757840f0162391201ecead000200ac01a803d00f235540e08e8104ca3aa420584f30fda1c0c349803b0002102c02c8217010a01f46be80f1010e02d20e0c02b1d021eec393407980f23a042078e450526399c0bdc2791df901e67408eaf0d26047401d8059042e01e201ece81005600d4117803b00020ff401e8e45043e021602b8238807b0ff402c845f00f900d67568e811c52097c000840b006a3554148802d007a39140bd8ea9041a181c72187410b9617343818eaf1cce02dc0428efe807b00b4740825f0aea00ac000840b03fe1a2c3a087430e061d14149803c82f74fbc015403d9e42489c3798e66806b3ab47408e2904be15d40158001081600dc213811d1d4e00d401e8ea9041a1a2c346874307ce1d1427985e91d5e1734733843f1afa0a74722805900f500f671480351d5a3a0412f8575007a39140ff868b0e861d149138eaf01630434047c43f043d00f602c82230fed00ae7408ced005600f4058808e822f0a7c05cceaf199a087a058c2450002102c21284291d4e35543fc802901f202e47578ccd1afa021c05887011e0a4cfc30e8ea8817300042148d55084a3a9c08b8ea90d26168410c935d02dd023e01e8ced1d020004205842508523a9c6aa802901f202e43808f05267e18a47544049853e05ea01ec02b19da3a04000840b1d5a00f46aa802304ca03e405c87050e8a023c0248e66811f09942e6861706523aa2024c40b04ca0124757822123aa35f4150874b1d450126913829f09e615cc2b88e451d523a9c75885a1043201241fa93750cba44c201ecead00563a0401e8245011e502a097d25d1af9023e00084270f023a9c2b98ced0002102c0478ea9042204b69b7933f215e3c52047d24b04321a4a01ecead005633b474080010816109c7538573011e00f4754821126de14f499f403d9d023ab401e8eaf249608647228efd021b0a4c733408f8002109c7538573005633b420582791cce17340478ea90f0a4cfa047c02b00023a04676817b007b109c75385730816489c3f58f05053e4cfc7228ea90b42086492582791cce0a5c308402b99da3a04000840b1c52009c105802b0852355469880f901721c0439f8e60805733b47408e290416009c000840b1d5a097c34587410e0600f40158d54807b00f4676408d900e399a01ec00108163a047568e290aea097c013820b0d161d0c3a28741085e109c753933f1d52188c2f485cb1d5d000601e862b0002023401d803d0b123a04047861f03ce0434757408f811a00f40478e80824b079c086c2170d2502be142811d019102367148e81000200f413f8d55011a0f9c1fe8ea90ade1f02046ce29000200f413f8d55005a34c474093d91d4e07643a0861f0e063abc7908d7d05320226733810d1bc90006000862b00790006046846519da3a0400080891aaa03e401e80af123e1f5c3fc40af807a023e13d87e6811b33b474080891aaa00f40008f0d1d4e0234754861f022e3aba046c62900790226740800105f6399c01e8285008243740ad400199da022404683e701e23a04714820b004e00f40478d551a6215ec75383f51d5215bc303878d0e821c04000408f9d0238a41058027021635f473d86f70df61cf43e186291d5215bc2388f15048a1e040af408d807a02240468d311aaa33b47408e290416009c154812e811b03c46768e811c52082c2c3810b1d4e35f402786291d524dbc4008245247502266768e811c5200f40448d551a6203e448f808f07ce15ec75383e707ea0232047c2371252140401e85dd124e12ec7da87c90c5217ec3ce8f791d5224bc1f692f8811333b401e80c9048a02241f38e291d0218a4046cea90d8e11c2044c03d0c52075c754403d824a023c6aa8ead0112049c3168ea90ad200f471482270a863a9c017841110ce02041f384730fc610bc12282590fca3394733858d1e123ac43628e45142616642f085b70c6e36da01ec237024a02243168ea9011e3554756826b007a0f9c39c83f70fc63a9a01ec62d1d52049c3138eaf007a07f4040403d8b2a172c13581c10ad2018c70d8e231c864db439d874309763a9c3a287c3240a00f486087d90b721f2c75887950c6e0fc41d787be811304943bd80af011e35546768023024a3ab404483e7058e35f4079882f1252104475383f51d520d440fe8f03048a09c418182f70dc6399c6d08e9d0dfa04b404643518ad203cc011891d042616ac72242c7815e33b409286271d5e0b1c75483510412391432c8f090e41) (ReplayFast.packedGroup 6 0x1e63048e80809701e4740404980963abc024807c809701f4025804480fb3a046be80798f32187c000405182a212fc86b404b866644b2024ce8100023bbc30440458092012c0008e51008a399a025c0491c8a3a0400082931dde399a024ce45071235f400082750db100d66c083a8805f067c27d402b810a3172014cd011a9e11e46a94023a11e3dca000c00100460854011802b0dd6008c000802b1d5e00a46be87ef0aae347a014cf09054a3a02000c001067200d2000ce291d5a00bc740825f005600040018aef0522024c766802f0002000c7148ead1d02097c577829100463abc15182a51d4635f40148de4806b00bc740802b00461bac75782a3054a3a8c6c08d7c805f38a401782dd004608747548ead005607f4000800305be0b4c01a803715dd00be011802b0dd603ec017403784d63552017c02b1c5200bc7568eaf0b960004001803715de09cc16c8d55128202a47214037848a09ac17181231aa900be0118e2900563abc00080031d5a321c641802f0be6488490d8f3d0b4e0c9c3ea80611aaa09ac57782d907f60202014c107005100ae0118e67006e00ac16e84e900920ccc8968d7c806f399c0008003004600ac01b821328162bbc024828d1afa3dc4274403780563ab47338001000638a41298aef05a60a22015ce67004600ac74080371cf2056a01bc02b0ee63a02015ce67004600dc73c8d7d27ce00aa01bce671d5e379415782b10aee3a8a014c05b033a4ab2013c19d0095008e72280231d0200a4011808d1d01008e01382dd004500d62b48efd01923bc4757840b008600dc01a40459c8a0ae41538340804f00040018e451d5a011474080271aaa099457780290519009e01380451d02391414e8d7d020a01f2013c027008a3a047228023046a014413c8116808b008c11280451aaa00040018ead004638a413582d315dd01160138ead0046011408d80371de202d2022cea91c8a15a40fe82df05a603242058627008a3aba024c37d1d01009e000800300923a0475680271aaa09940118aef045a0a42013c0491d02391414e8d7d004e01443cf802c80a3043474040279d5a3914740829d1afa00040018e2904be2bbc14491d5004d01261188022805b024c13c918280530a7414f81311af9008e01680231c89009e14f8eae80473a0475680230d120124754862f0b3215a4103829d0b7235f43ef87c30dd21d54013843f0219009e74082070b3200040018ced004e07c418981d51cce05ec6668d55048a03e416740239d023ab40248ea90c5e081c011802900f235541328a9d011e0a32014ce81040e3ab4714825f153a023c14440239d02012475482071d5a15a42cc8ced004e008c078846508be3c34753936f0051008e0248ea90b323a04103802719da01447568569190232140008003016e355407c802304ca25244a385ab059e141425e83eb0ea63ed422087c7075642a205bc0411d020a746be80b72275009e6768ead0ad23a0400080031c52097c0138471153a1d443a1829101ee1f0c6be85bb1b364dba024c0491d0102de13c810c805300a42d5407180a201c2016c0b90002000c0168d55016e0b641708aef015a117c55f40b98002000c0168d551d5a02e405b82d905c22bbc12c924f1ccd02e67228e290402080c6768ea90c4a3abc15a8d7d021e02de6f283a7037d01f60df8de4805b02d40168e451d5e02dc084807c816f00b47578ead012609cc06491830186102c7148043006e15d46768201006a18b475440b58c4e4e4a058d3530dbd025e4dc81eb13b5022e06985c2811316444c84087848a08f2038c02300e102160108bf680b3141c035879280af06740de403d98fe31dc23c8c1e80570ab475140018056189c000403b84e21754541402d8baa1f52000c02b0c563abc015800108163ab42e5802d048a00ec01e8e67038a09641298d551c52243495d822719ca3aa47588f030ace165475383ad00ad00f6122803d19ca3c242a78e450f1201f202bc30305ee021c6d0403d9d5a38a413580851aa900ee01682451d5e3ab42e5802b0002102c676803b007a399c0e282591aaa243475485690b2a015c753936f006a00a46db81fd24923ac417b86311d39015e7818213272100f60158f090079011601a807d00863cca01dcead005a38a41298e6704d609142ed403599da04b4753402d9d5e3ab40158001081600d475484f30fd63c14016804519da00ec9c98ae50b1a163c7588ea71e320c0c6d0403b8076089c7848e6705624a846be4045805a3abc000840b09e61fb438187eb1e0a00ac99f8ea7008a391415a93931afa09c492e40458056000420582131e123c0c73382811aaa022c01180b6805b3abc000840b09e61fb438187eb0e7e00ac714847119da011473382b11afa00b46aa8057272100b60168f2680af086c02b8459088a136a022c001081613cc3f5873f1c5211c4676802b008a39141018e1b056a35546be82730cf50116714847119da00ac10d8f3d0faa35540169308806b3ab401a802b1d5e000420580590452160c2e58f0904e239140f38f030386166c0228ea71b420eb42b9830505ee3ac4043ce9d1e3218c48bc40359d5e00ac02c800100563abc756803519da392c722807d0466043c02b8097088a0202042c11b006e3bc201aceaf006a355404380851c89021e01582b5056635f431c8ea2810b))) (q (q (ReplayFast.packedGroup 6 0x2c40fd86ad0c06164a033c61f1ce6164a02dc05903260e8c0da405988ce016402d9077093a00c435283590a4a1454033853b0946116c064808e81e7032470f8d46811f1abc1ac899300621a9428a92b50c4e0514361405b80b6016401881c50cf23bcc27786230db5016e02c8ee7011e116c228846100b626844d389a5133e266c2be84b71f2e43443d587b10f461e5c92d930f01e6119c48d405b88ce00c48e1840708c21144773808f00b627ec4fe89cd0be214844fa89f101ab055433680d480b700c48e1835b080e11842288ee702f6023c02d892d13b2288450c871b140901660ec8031023214543528059038a44a432b871c80b304641aa81b506aa023c018909100b224944e6815502e901661a1845b0062023c1aa86af06b2264c84886a508a2118431e80ed00b224b44b289211256045c262866d08d6055428f83dd057a0e2c3be849a81db131c33180ec80b30b2c055805902aa4f241c58a010ef2035c38681f080b327644ea89d3139e131402c4119823200c40e2845100ca217409841198232265c01891c313bd05d68e1845108c227d44f88fdd0e2a1e8c895411993da0e1c1ad899713d6016e2aa808f08c2016c4e5866d13ce154466a405b8062114403282e71e7e4a6c77581cb0b4a016c08c87ef0d56476c0ed82d305990516185859282633d7c18082f51f6d04360b984368167303c3cd405582e607ca018c055067600c202ac05500062d5c01881751ece080c090814502620154001845b06860cc41ac85550702043457780b3040e02b46ab83d102e64c443918cd920e5081e1038b66840704c4018833502e9051609881750a2a0512098c03102ea0154230800308b60d0c1ac855515de1764198829b0262000c1018b4e8263000c4b88b67171e2c84035813082eb116c02a800302ea2e8c1a184670aaa25dc5d78141080a11845cc420780062c84535836f265907fe00181fe82eb081c02a803108c21554233800302ea25945928b9305e60cf4560417588b60f8c18081410006116c1a1833d0102052c17f82f505fa32ec65c8cbd0c6215e40ba413f88fe1ed4396814100060d0c09f818682eb42140b381750e2e0bb43928757030e1cec14d922e840f0cc4018405588ce0152059d2e71e2602cc2a3408d896a023202ac05513dd01b625a806d011907c6055927a816b055405a405593be0494228805513c902d62618661261d0116034870e806b1a7c4f64031816a0d5405a803103e200d4231804506860d4c9d880bb16be2bec0a0886d0f5e205c0cf84e7236a2e220f8c45b008a2daa018c045006225a205ac035007201161a18035008a0d64357899306aa00c422d81f1040202d423180ad040705040018493169108060018b4a83e30d54092419f877605043378ee3241d02d62aa84d6808b119c018896d006201141a18585006225aa022c55512c900d64f5803108b60d0c022803506aa27b44918463276227bc1c385f10c7e12dc0428f4b102220647c587b308f64b1c2be4035808a4d3c01a40458062011477381af036202d2022c45b033e021401a838706a617c40d8803108b60d0c022846303e227bc31f8f4b10321ecc7cb89e083e3161450a404588b6032448f921d1a2d00d60cf86af0062116c1a181f1006a01144f7845308c619ac2c28a030962285a01ac035124907c60f889f2833f067c1aa89ec833f00c423380b5816a2492018c031033e00c4103845b040203c41a980c916d602a468b82030062081c22d820106a62dac1c3893301be06c419588ea840f08044f54203840200c41aa8b88840300c41aa8201040e02a426b803108b603c41a980c90405080601880bb0416081c01880f108b60d4c51580c9139218fc100420b806202ec10380310a0e03c422d834306a60324105869f0c7e1ae440c87b31f2e3e54100c45b01560802105c0f10192264c05584610416281a103c03106aa023c22d8b6708b60d0c0138b6c8403178c6b38d65253e1b02047c45b13c500c60188b53011e0d6401882010aaa081c024420b80d60eec65990df1abd081e57780ab08b603c406489df040705042ce408f80622d5c100803116aa4b3c3358451011d080601881ff88b62d2a018c10503fe0d0c22d80b70d5e0d644c980ab059603c40648003072a1dd43bb830105fe0bd417e879d1ace34146a58d270af2397401887fb0a0e3b6c100818f00d611d2100c003089627920ffc34302f6000c80889ee81db03b429f41f18006284c5088a150b0a2d9a0ecc1af132d075e50d8003174d075653a8003134d07161808b008383000c587419f87463b9a0cec5550091063e00189e0808b01144fd413182aa04c20bdc00313d90216284808482b724e45488a7f150a2a3425b80ab011901164ff869f0be201144088f8b0cd2431a09fc13f12b904c625c81411f4a061a097c4c7279504b653780031341049605a895c822f25bc0018926822301bc3c8410d948a0432087c15102e6142c0a08fa71fad04368e48a4a821319b484a4105800627aa07dc003132d02e600189ee816f000c4f140b58006248a047d0f316990236283879280ab0d0c02a40858a1a2d9a03ec003139501e60a0818e809716c4590404989ae17c2022c509259100d60018931125e16144b240278c7e0fa2000c0010c560124022804b1afa00d473c8eaf1d02045403c80270ec5) (ReplayFast.packedGroup 6 0x5dc0bdc65d09961a6a0bbc9df02eb2c3c8bb8b4e829b04e434c82f5060222c445a904282933f3c21c87c9175a16c4562413980a62d4a08ccae3137e423451c4061806227a2029c0610062014c00189e880c31a2402a805300622d42029c06100a605ea030c68900aa2d54029d3010fa61df402983431fb2000c4e5901f1e75014e344805513be1a2402a805326021f1c66c8689006206e452b83f322022572029c68900aa277c34480550a520d0c0138b4f00a62c3c0b182e70d0a0cbc23785031556018438c84c91691014e344805502322bbc7e787cb1f861ee43e387610686009c5a788af11661474189866d1eae498c87281551dc218d42d68063004a04e40ad895d02ea076c168823503d2042418e835d24861d740a484e102ee0eac02986ec8293076c16882351f9e1f247bc87250a060d0c0a6814923ee34720bac3132125056e7e787cb1f863b8409b87b923762d2426491df0b3e0ee42938b4a829b140c1a1814d0356129425683190db905361a184f902990526392818d013a076c1688235051605248f781d3094a175c0d5414989f205fc40d8ecd2531051674d83cc81ff140405580fe814b01ac0528fd2827f140c3c3808e82634c043e4879d0a06178c0559139011d0466122805506b5043e0c993ba80b31444980848f0f91015602a805901fb0d4c4df40b18c6a18fc0a480ba80b301544f6805513d6016402a80fd0162265c1bc81ad026102c61a9834326021f2c3e98711132e0de408780bb016204641d2910d080e3eec9e589ca8233248c15f83531cae3a3407982ad061a3e244f0410fa6021f247bc850322c64b2438589ca821b01ac83740fd806201544f4405980aa27b402a803113d227ac98087c719b21d8419689cb06d604249bf829d258101561a9805515fa01641a180fd01da3f3c3e5810d15f503f6170835302a203b425f905321ae0d7407e410d804e02ec51c81ad020744342038fbb27962b8a07ec0b1021d03b61a980ec811f4484980405580b203f402a813f011e040c1bc8a648207015404782e106a602c4086830105fe040c532408f872e0d0c08c88db011d04fe02c80fd035a299402c80fd0686015422f811982e612fc3ac8b6c821b0c0417f82fd027d03f602c80fd023204341cb88d305c235d41e38339065a153455b81f516360aec834410d868606b4531845f16d6178c086413f8f42343405d83db0fb5046608c839702630b846ec835301620bf4945411985c24c043e485b106a60e640d680b10232117c52d411982a24d94829810f85420ab472b40fd80b200c407e8b830062178c056834300f202ec0868a61035a44347dd91e4821b02b40b993110e461ca466c874f237a436c150826e820744347dd8fb081fb016401880ef88be2da2047cd7506a602c41e38339065a15342fa81f5093d01661a9805908160324047894b0152345c1d283991a8e356c05882951a7903b60188af8811f01640478b8912d202b4018834317063adc3e487250f3a419c2728cd0811f0164047896b0062259c98085b10f91023e056840b06a6032468b83a5156101661a9805915fa023c57d8343004e02ec1cb8353088e019444d80ec811f0d4c02c8af280b713241e5405980b6258402c896912d60d0c01380bb061a0e5c04740ed8a2e0f1c33283cf05fe1222047c505088e019441e896b12be0f1c2fa80270e3202ec49f8665079e078202dc05b011e0e8c076810301dd03b628280a70686040c07681f700d61f243e587d30e4a1e547e18711031a061c07e84e702e6050406780bb1b7e145c532906f1ec103b65b093010f921c940418a5906f203b2081c0a706860c345628141069903be5af81f700d61f4c38890f681db14140538079260202ec3e485170e4a479c0c3817109ce04dc7b086351f66122425283b3079e111c0d59387078d023e1a980c90c9e0d4c06483a5158d016e018805b1706023c0188b85014e00c41a1807901760c345ae88cf119603b41cb83c681db145c2238665079e2dcc7d687a51f762982047c031170600c45c280310732029c1a1807901760c3428b8b5d00d6233c46583c70cca0f3c24482bf026e040a02dc03116d10166018896680ab2e14018c05b0062155405d403180aa016c1a980312386016422d834315e63e540868a3880b70164001805b1162051202dc05900060674233805900060154577835908ee0164001845b078204fa02ac0ed00b2023c05d8343021e03b419d805501da016404780bb0062470c08c8343065611840cf8a7c80ab03b402c808f01760d5408c803108b60d0c230850f08a2050402d8173021a3fe402a80dd1775023e0768355011e00c202dd1c308a2119c23b8689015a01e402d40ed80b20914018800301da0d6c9f28b5281db1a2408c824500b2000c018845b06860d6c352846101da119c024895d000603bc5a44119823200c4228806508b62dac45d8130823304640ad81c502ea02ea0e2c15b00620464357808f848a116c77384c70a260c247f183a50732023a0bac0312386016422d83430c7e4fd452d415b82321abc122835a828b00c42288065026304c40e241198232116c1aa8b6c823307fc02c4067a2521abc4c991530c4e072403341178c0a10ea02dc93914fe2a64035815a80b3119c228805b00b2064c2c5888e816339cc058405b88ce016a047c0670dbe)) (q (ReplayFast.packedGroup 6 0x5fc7e787cb0f8e3e2c3b090e30dca3b4c9f688811622113458a41f1892243920bfc17f1715076658d93e3156d06ae55d93e3163d06863e987110f963f0c034908b21a9023e281808e833b15a478a40af885202ba0cac3f51e1904b605d812c831b00748054187803a42d20bbc031158505c600e8fda82d300741884165885a161a0adc03126ad05366648194801300740044133806204ca0a2c5010a6904c606b87dc821b14448f340278c6a198c013407588de0bc403a40eda3fa02ea02ac34b1bc9009e21c80ba803b00c400e89e90062007401383550025007600e8003004e21741ac89bf00aa0d541a184bf01da18f40ca82bd13c614049be40ed803a000c013885d06b226fc02a86a506860bc487e8565057a482c0864055804e00740018359137e0af400e800301da01544f540ed803a000c1a1833101da27ba02ac34300a90436001924713cd03b626989ca80ab000c3288391265e27ba00ec02706aa00744ef4053a4b60ad456f401d803a1414013835506b22bbc1a1805314ae04940b980a724323f3a029c01d0a0a009c1aa835915de0d0c52b817300a60ec45a5405388160074013835514ae14140188343037201541f9401d8a56009c1aa835915de0d0c4588fcf0f921f2c3928fc3003a2d4c0298b570d4a424458781951dc23d5c88e8b4b026e18d45a793110eda11bc28c934b25e205c420f87d70c560762029c02706aa00745a98fcf0f921c94282835915de00c41a1866b00a606fc09280a7031a061c0868171026e05041ae8b4f034a198c28c84a51f61014e0138355003a2d4c3358fcf0f921c943e388af116614141ac8aef06861fcc587816308be2d2c0569311021a05c4273835d26be014c0d5401d804e0d541988b0f003a05d2029c0e31699009e0138031170a03b40138053171904363e387c91f161c949d586d281db03b4001802713d903b601380ed16aa009c19d89ed01df237446c8b890fe62c72076c027065a2d5201fc14113d9009e01f802700a600c45c34061898a4af201fc061007e009c1a9803115f200c44b382bf074100fe1a9802700622be4013803113d200fc34f802700620cb45c18b1906da431c4108f79236a03ba030c02700c10296437800311e901e6593800313ad00fe013803f01da018202cc9a9000629da013c079004e014c53380a51716016407ec3870289016603c8053014a2e2c98087c902ee016457f896d13de16c422f8b6e814b01e4029833b01722d5a03cc02700f2000c4cb834306d215fc28181650a5d01e60138079014a295c5ef89de814b0d4c09880fc80f3009c03c8503014a295c086895c814b140c05289971246043698c852e814b091434f8343067607cc05d84bf1f9e05343e487cb0b621e547e18bdf126a296c1868517021a296203cc027014a01e44cb938513d5029603c8027006202940ad81b907e5056e1a9813197be28e2052c0271f9e1f242d8845f17be296a03cc03f00f203f44ef4079804e0cec5ef8a56807f091419d835a804f014c01f802712da02e402cc053068605dc5ab8aff13de029c19d8b8b00f24c04098805901761f2c5b784e70f2a3f0c28b830d1ec204345b14027807e014c05c803f00a6238447185030a3a0d0c0bb8b5715fe27bc0528b8b2602009c0d087c70f921f2c05d808f1ef216c43dc8fc309be1adc5b780b1061a06745b185a9163d0296029833b16ad00fe01f800300a60d0c3288cd2807f05a401f8b530cd6029434f8503068607c440e835d26023d843e487cb0e4a1e547e189df0c6a2574018834302b606fc58784eb02c6069440d84c9021a2d220f8c169007e2d4c4ef8fcf0f8e3e2c22a8881169900fe1a98169014a1a7c2818343007e07c44f589bf12464c047b0808f0bc61f2c4f187951f860c3428b810d13c107c601f835302d20cb42818343097e3f3c3e387c91f163de4989817f21c643c40f8836d15c507c6302835d0bba3f3c3e587b903a60e9431785ad24c6254c05382bf056e42f20bfd027163500fe0b480a50d3e140c6ba817f13d619ac25e803f13960db48c9403f90ba06b41ba8ce9033a13ac4f2803f086a27820bfc35305c206b428183431f9e1f1c3e48f8b1ef24c4c0d08afb21c643c438482af056e241a0b4c33b097e0cc40f840a582fe05a4052834306a602ec0f9c4b30d3e3afc0a687c90c7e1c944f58afb0cbe20ca0bfc1690d3e0d0c0bf8b5307823d820bfc35301761a7c2818343266e2bec75f81a102fd07c68138b0e82d307c419d80a5806206fc2818343116622bc5a789df06b6257421c81411f9e091431d94050f8e1f243e58b4b0f461c947bc8fc31d824c4c0b8844708ae2d345a480a523fe05a20f8c33b13be0cec2818343169e05047e787c90e4a3ba47bc81870cde4c4c208845f1695078612281d90fae1cac3a6921483b309443b5872e834309141a181ad05c202643c381d3034239cc1e9823b1add074e12285ae8133091404c41c594e2000c4d140618062004c030419fa4ce2c7204cc0990f0d06760d6884282ff3b74989417786a62d5a02ac1730a5e1f243928ec1226e04dc9818ac480a70154001806100a60154001834313da140c25f8fb50fa61df480f833d1359014e02a800300a627aa09ccd991d1e11e474a405582720cec02a414d8a06300a09cc13900a60cc45a9413980622d440a681390cf2) (ReplayFast.packedGroup 6 0x24619d800914c6414c1968e1c807f038c0478027001202ec259808f0a0a00fc7da87cb0f720134196809101be03c4296880d019204360db8d1681bf007466485f914aa466c3624091801200fc19686cf01e214b41c291a7036e37a2026c0bb0966141401f8fb50f8e3364047833b00120cac086813501be02448d2804c81bf0cec06f410d817600fc047833b06ee043209ac009065612cc2828fb50f8e33649d080de821b12cc2828fb50f8e037c7cc8b8a820f2ba475e8b0c81bf00245314091a73a024206dc0f3078d023e071808e81b31f2c7e187c90e4a1f1c66c81730282054486d938b0311023e05d84b3001214147da87c91dd20cec0a08a6500123ff4531404da29a2d1201fc33b009a02ec083803f12d23afc3e48ee920a63fec1ae809112d500fe196800f01763afc3e58fc3011e2e2401f9122811f3afc3e48ee90f8e33640b98fd51ff62c6a026c0bb0676041c0b984b30a0a3afc3e387c919b23ba406f896912da20fc41d8371284a4c6c06c81971ed63e744b180db02ae1a8c350860d088e11344b0895f011e013206fc4b3001e037c5c6832d033d037e75f87c91dd204347fd80de821b3afc3e48ee90f8e05cc23585050a3a1dc47fd87c91dd21c940b981890cde103422f8b6a820f002419691771491040e7ea8b1c81cf3f544a940e3a2ea02ea026d0b3009a0ef204cc3391459023e1df8641222d01d62828642809b04f40a140479986376407c8d168073057c5828d30805f000c5554009805e00240018039008e2c3c5a984bf1f9e05543368f570f8e1f2c78d86350ec21ee47e1813724c643942d6806300960b9418e901703d2053c555404ba5b205a2023c04b0012011c001808f1f9e1f2439287c71f1600e45a9852d02c600bc2958b570bf601340df807512b9023e00186350cc610e45a7407580062d5c5a9801d0b9e06941ae90eb09ce1a74373818d1696505c5a7404d8bf6000c7e787cb05b2023c45888b5003a063403a86a916924734769804c811f19ac7e7850500062d3c0a0813516920cbc0838aaa808f012c023404d83b62aaa025c0090a5a073a023c0390012000c5a98b551f9e1f1c7c5802f003a14b45ab90e321e2220438482b7169a011c0df895d1bca37640d082d31555011e16c80e31af100e601793510012000c7e787cb1f860cc45aa80390cba2c3c0aa84bf067a409c5558b570a8a05b40378b488073000c0ba402f81ce000c004802f0d4a42440b88174805f00240018aef00960134237807f1f9e1f24392852b0a5a040c28b804708be00e40df810d011e04fc0e9809926a6026c017410d89ce0434092410380062d5400185b11695013600183c10291012e073800300120074295804b0cae1a9484881750a8a173c20e404b803a00240018aef01ce12a47e787cb1f861f2425f86790a5a01fc6f281bf0662040c050865d09960cf40bd84310a8a2d2422f804b1e52055478d84ef02da04dc893806f090e01343128f030c91040e001847702e9012e001804b1651039e07380090006040c45788b316ae2d4c3f9832f161d04d621a90cb169a111c5a541039f9e040c0738003001214ac28288af116622d44588b5716a62aac3f98719161e2d240b182f1020e135c237848109921a1c581871f0319041e3e58fc30006050486a846512b9040e073800300122bbc00e852d00fe37940df810305be3a0409a8d55249a041c23e41359d0202741328633106d040e7e787c71f1614140018b5716aa2d4c55588810e322d342268b4881cf000c0048fcf0f8e1d8419e833115562c3c9f68b5680ff000c1a58b5480b71a940b840098672002403f805b26e6003c708832d0c6a198c05d814108fe1ed437a911d155243544ad405b80fe002402d80e706ba0dd41bc8ae1168e07ac282833b17ae042489a876681cf0b5c0798103065a04d40a980e715c2226444b83c682a722ac45683c7168d04d64c7884f109a0f1a081c01d03562e32079c01d0a9e0794077c5f7239901fe004807f004f009c70840ed95722c742cb896a80ff01fc02d833b097e14147e787cb0f723f0c5c4866b157225ac161871921aa01a4081868f16c200fc0768b6c80ff0cb400780ee8013016c196800900fe2bf454e9373001e2bb44a880e7897e3f3c7e2904e80ff0024196805b003a141403f9373001e25b455d914f163d01fe5c681ab15722c744b582bb014e039c09a4009865a016c079852d15fa007401386c50012460405d40098bf200743268009026e01fa079c153001e007401386c50fae17e406487f91c3e03cc1d38d1682a70cb4077c33b00b603ba09acb6108ae379c5b641039d6e488c21040e783ee488c9cd40d1a1ca498c0f882091c81016e00e817f03560de419683390676064c2968fcf0f963f0c0ec917b017600041a5805b074e0b5c081405b9f9e1f2c7e187b9097e1b3c0f9805b153e034409a405b9f9e1f2c7e18f571e364f8c8fd8635026e22444498aad00b60f1a068c7cb1f86000c54f88a1114a0dcc161926521aa06843b7815301a2039a0f9c953107a210449f894b24c643941e381f103ca083c70b41d983b225a20d5c379035a4fa20bfc32d06720cec0bf839b074e0b5c1ef8de9034e0baa0bfc4bf02fe3f3c3e58fc30f721f1c3b081f315762c7c0d581eb24c643940f8896d021216b403181ad06ba0f7c34b41f3897e)))) (q (q (q (ReplayFast.packedGroup 6 0x2b9c4df800315de29040b9866d0eca4ffa0f1c9bf03c600245848a3883c726fc00485330f8e3e2c0018aef007e076451b81dd00b64a1c57641dd800601bc5774111937e2bec0ec8ae30222264c0ee9171100507764c98fc7022107664df8003281d066696b8ecf0331074e25f93471f0d04c64df800915f104460e9811103b22bbc9d8894a8223044409881dd238628e20eec1d915dd04c60888131148e501c0ee413183c604444c9845b147a11440988a3e83c7264ca03902d15dd07765778003139104460ec8aef065a07645778513137e2b8c1b5811083b3000c4df41d381762bbc00189c4839f502c12482631cdd072e6eb81cb1c66095c70441cb849e09a473741b7805e26b20d2cb9f0006283a082c10516a50686001800916a1067e0cf826904ce344a0cfcd0704da36ba0cbc24919fa11e469b418984c209546c884791c9d05fe1f782490f7905ee0bd825b04d237520bdcda904c636ba0b3c26d1d2d05762e88f371285054e474894282933c0c18741479b6637bc1358d1682872cc40718ad0827b3ba4392818910d619ba09ad027149904be5a38a9b06d6414c54d40d182a2034208cc0d301ae267a088c159228e0c94399812f017503be6568c9908f230aa05fc54f03ba03ba013c339004d02660aa8110804f009c2338027001e02640378ab5013201bc5c280bf013201bc196833b17062e1c0648b18817f02640378ab5013201bc5c28099067601bc5c18027003a04640d6832d013201bc16a88cb119e2c6478f866d201e001400381e3017e02ec0a382870e8e342208cc09900de0cb419d8b8316324dac530410380de2e12076c149136d036e00e80da813327b44f489ad065a0cec0bf833b13d60cb44e5801d10c2217401382d5013206b41bc80e101b7001c0f180bf254902664cb80992601009e19c802701da0cb454f40278672009c06d8515027a00c407692c315760cec55b84c5023202ec263932b274604dc081411982aa417c31a8e10820728b41b793d681b70c4c09e802701da2ae406d8abb02aa0cec55b8fe10176131c28993cb10461b9486340db867603b4013813d238628b40ac889311222adc7f080bb1dce0e741d380da804f03b40818027156a0ccc58c40278232009c0374119820609dc08c410381da040c09e813500dd04f619c8118826b0d5c189803f0012146496181b7070a2fca08cc0ed1359040e19c8ab481db03b41ab810305ae17ec0bb855f1c21040e19d832d01da0d5c0fe810305ae17ec7088635060a198c8d791a101762f3c01f80931d9a18bc2d68119026a11fc7748803027a417459f413d8cd61a4209ad05d168504669b986a527be1a0c1ec928102b9040e19689e91246272c25f8fbd27c503b60fe81530206050c1d38ee701760464196813d23862e3425c80ec8233040c0a98143074e3b9c05d832d067604d48e18197028201a408c816702aa1c54851876127da2e2a0a1c33b065a05ec0a181fd17122e3426280ec82f70cb40a18153032e05ec1ce92b082f700c41d481b102f62c6c58f87ad149105ee8d181fd02f5065e4a9896d019225a20a1c32d028504f64b58a65163a05cc1b5813c8287054c08180f3028505d600c800b0392073420d80c50bfa0a220a1d1c308a203ac1908143126a21ec52e82c3078e035c1ce8d6a8287470c1908173028605d41ce8ee7064a02ea0bac3c7114604f441e414382e60d741e388d326d2228a09ed0a70e663f0c827848d0ec904d608c87ff22ba298a08cd17b1635040e19d82d702a6040c19681fd023205d41ce846108b63b9c16186cd017604d40a1813c82eb0b0c0ba410382a6114403291c301e607f4491885d132e01a41e3839d020505d601883a91d1a05d40d891a682ff27ac4f689ef0192272a0bac1fd13ba055c0ba415385ae0cb40a9417b858605d60f5817482a7054c0bf839d02f637620bfc15302fe2c640fe81eb032e05ec0ba419786da2e1a0bfc1fd23822c640f58e4102f70b0c4b341759c7a1d1c91592291c9a3a241588d7682d3055c4e5415382a601bc0b48dba82a7054c03781698586248a0a9c06f02a6272c746815786da27ba0a9c06f03fa03cc8e08e4103d6216442b83c6829328a451380e313ad050e3a3922b2452395c74c82b11af104fe25b841482070b0c0698cc1020635aa09ecce726e2385a09ac303060a3c4c30d4119925e248449680c91261040e9bc92b881cf28ac4d3918513b5038e9f6836d22fa4492068c1730d3e1f3c59f918b20fd03269f6836d1f92208c8634099a0422012048c9bb132246144d5406f80de0cec5c4800914ca14cc3e38cd9012101be004806f0676298c282832d14924c043e58fc30a5a055419c85df0e32499452c8465126901be04c833b00de0cb40648151097e00242968fcf01c6414c3e387c90f960d7466c85b10f723f0c19c85df24ca300408c82d701e60f1c0e580d1114503267e787c719b24234589409980120cb43e2905280df01bc19d80c901322e240a88ace819314b4004806f0676026419680e30a661f2c7e1815124ca0322071d16f16350266004806f0676298c04c845714b102667e787cb1f8600248dd809881bf12fc0a8940281330cb4524409182e60cb4081406f81220cb403781730a661f1c66c845f01cd01be29987cb1f8600fc004832d14923d148728a5900de0262064c3390bbd) (ReplayFast.packedGroup 6 0x132060c0c1009903460f7883481932bd468284791acd024605d806780ce032413082631aba358c23c8d02800f009c1818f03060a1db400e804d01a2001c02086c502de02ec01483a7145e100c12a8dc71b0a11e46e64029902602446ca80290496364c23c8e5e81a3009c18a40c9827209b467f40918312065c67f40679b2a00a41328d9f1d4a11e4755405582f637846d5825f1ba100d60648035065a119c048866b00ce01540688a5101da46e405d8339146205547a2929481a3019c07680910d12119c06840ed88ce27a202ac467065a015419c80ec80ab0ce4013804d00ce0d2c02a801d08ce009c0268e8105762ad202ac1ad003a119c013804d05b60cb402a80ec80cf119c5c2400d801a019a09ac00d0ced008e0068022825f00345f24073801a01ca073c00d0bdd0386006871e816300348214097801a2c0a037c00d0ca501860068fb8806b00341968061001206b425e80c9012200d4224806f13b6215c4e980e10c1e02c47f5406f80c206b40648091006a0cb419c83df001212f4335806f1f1a03241b68090811f431c8be810880df009c02689b9012e0db415d82e11c7900d60048035065a272c1ae866b0da6208c7e493ed09ed0186064809100c2023c322832d00de2652047c0c927060242030c32d0122039c29987cb0f72141404784bd0cd61a3c31a83c900c229fc38c83391465018604785330f961ee425e866b0d1e18d41e48fc3230a0544596806106722a9a048c09108ce2f545158009065a04ba048c09108ce2e1a048c32d012227bc0478fcf00121f2c52a87b91e8a498c54085b5067228d2048c5030a5e1f2c7e18193065a01bc4ee8ee122c604dc05d91df14121c6419c80908193119c0648bc700de2852064c46701922f14509800902d903260648467065a0ce40a140c9830204d4064899c826b060419684c5001204d20c0c32d230a01bc4e840c9865a00244e880c9067226c20b6cbc514262a141969009166502660a0809882a7009c8b5413d804e054c026411594d6000c4ce40d998be3f0460d40a39ace028c6af4037806e38a4693826d1c6500de06c80371d59036613480d881cb36cc1278dce81b3099c6b240c7833e0d22062c0311f41030e2fd804c814b000c42e40958c560442032c0c5022100fe0e681c9083646a402640258512250c026401f804a4cc200dc0270fad005625f815106c24c140b6400d80ca115400e800d0aba006c121400d803e005453d800d0036152c062804d007e015e31582aa807f003400d854b018a154c088839f0275007e06388b50a96007c013804d0aba154c3018ea1007e245443789090bc602b46b2403f802a0ecc01893770385007e196806f10b20194226845510ca47ec418401580ca114401f805700ca0254052801f002a23e447b88ed11ce18fc446844d11c9005600f88bd000601942268015014a22e444688c6803f102c0528057007e02542b085530cce030c063886311f223b4004801f1be6439c00e81bb02423ac40c28d66818f000c43040c380ae21c400188f6803f029404a803f00ae000c56288f90c7e23da00ac03f00ae003400f801b002a21d4438863f0d2902960528095804e01342a9803f00ca00342ae801f003600546ba8447018e180c92881c6807f015c800811500060254487803f11ed025608a80032002039406c8095014a21fc47d85330f8e3e646ba81d8812b03940078027001a157400d80c30129045680080e501b2015c006801f0036005443b88710d2a214c4378115065a47b442c4115a05220c402b887110c601747c18605022a12ba072d00110c2002446740d990c203640c0803f0a2a233a06cc0031169025611f8065076e0ed407240579aea015a03dc13d0e61015e19d80572002029202bc33b097e036402b807b108a478c3e38f8b24be0cc441c407b867601ec0f181eb067601ec2968065037a111c04a407b80ae03640f584bf23c61f1c7c587d30e221a7c16283670daa181425780cf1f1222e202bc33b00ae23ec001887680af14b4006801503d601ec19d80650ac2158c2a984470aca12bc6c180571082025400181dc81b3019406c81f110a24d8442741f181b214b42a5800d002a07ac03d8065076607c470293611216400c48241f1801a00540f5807b067615842b185531232240c2b292b3095e015c6c140d980ca111c06c800303e211dc9c741f1801a00540f5807b076607c4423884912ca0eec6788713067a1b420f8c0d9000607c443441f3a6a201320f8c0d90006003400a801f00361a54006801503d601ec1d981f100d60eec67841f181b2000c43281eb889a019206cc0d9067621fc0f1c00910c5036625f833b0766078c42288f91c0a152c47688e7240a036443141e3897e0da439b8fcd104e1b5430284af019e416429b41dda56621920ecc831000621120e7c2691c2d039607281cf0885071e0e382dd03ce070c1d283f8839f187c31381c7803a04ea0bfc17f0705070e2ae801b047e044209dc7e9051a0132098c1cf2816395c12b8e9682230a3c2ff804c809f070c0e38316804b013c09d80250ec20554376875d053a0c7c18b867105d9041e25984ff1f6a1f4c3be87c70ec20d8c0aa93550726081484f404d937e000c577833b137e000c57781d9022204c45858009009a141452181dd00b612fc0834131822204c40ec811103c6)) (q (ReplayFast.packedGroup 6 0x19e407886270dc20cc419e93f7008a02049558ceb043632d2015c45b0cf24eca010c02108de115c789402186060c1401e80330042022c62d8c63003a31fc12481d902860724253849d005600f401980210116316c63181c91aa2015a01ec02108ae129c24e890d03860ffc08d93ce80670084045801d08ae0f9c01e80d91836317c1e280330f161bec033814b279e35fc07881fd00ee042c5f092131809019e013801d18ba13d423784ed03b21b2c63086b5015900f6010801d011200f403381211859019e237896501160afc62d801d0392129c24e81d902860a5c0338c071aa20ffa044c0210116316c12480888117115c17d4089804207240ec81c7028602246a88c5b052e304a044c4a7093a00ae03383fe8043007422b84a7093a02241ff808b019203340108629018d0086015846f0042306c0c289e6819b2ff40108c628193127425380890c5a0ffa063c46f09da02ec27a86cb17f6031c056ca2300062eb2045c49d094e02241ff808b0c5a0362045c2b90159022604582830112032406c80ad815a00845fe40c988de279a044c08b0506115c00d801d08de022405680a08057007401540ad81b20084056408b803a115c27a846f09da1b2c04580270192000c04480cd018e2eb45d080ad09ea13b400e86cb08de000c5d6802101b202a40938974818f11bc06386b5007a2d9a066cbfb18f6061461240c988ae007427a84ed0d9611bc0778b671446329c063c0c70822325c35a8c76818f2fdc35a8bfc811713d427686cb0116032401e81d1018e09b45fe40c988de2d9c51185f10bc60d1c63d408b89ea13b4365846f0112031c05d808b16cd031e01e81d104da02b65fa847917f1022e2378003015a2eb41a58bf6811330a45fe818518fd019e31185bf12f1015e14b8c108037006c013801d00ce015a043c0270672067a034c12b02bd019e1208027279e0b840958029803a057a012d3cf004d005e37086df09460ba2008c03703de072a002c467002200140438ee70176031c19c846108b6009c01893cf002e08b40128451005218fc12381e3102500a607593cf125e24e44be8499130e33e2012c017004e0ce40188515000e00e200bc0c7002e00c431586c4802f116c01393cf000a021c77380bb018e00c4491896b0c7e0d2c90f8d528023021c2338689018e116c01393cf00520e6c0d380310c56342a002c451010e01a40788689018e116c01393cf00520e6c0d391b123863b9c05d8031000a058c0b0862b01d200946a680171e26019a002c08700d203c434480c708b6009c9e780290736069c8d891c31dce02ec23080311e8e03a4002801107aa18ac6a6832d00cf03240b4402988b600c40148067046d01a6228808708c203c419c808108b6009c9e7808900d2022c08c80a7195d022e07880eb196d022607880eb010202240538caf011633da063c0871dce116c1828689004e00c4066929f027200940a980c6804b009c088802505c24f3a09cc15d2525033622d80270062119c9e780cd012b025409c4067804e0e1c018809700923c4c19c80070606019c2e9858902dd025e01384c70a260ce40a4402988b600c409c813b0b120c1401484610a7d00a609c8027070e012478983030051021e34483a7010e00c40d9845b004e4f3c0f282aa810f00c40d9845b004e4f3c09d808718e618ba043c3870366116c01393cf006205b40ca93770092160c09d803f0a72021c04b929f00ce005c3fe41eb84ae3592066c515004e00c40f8409b813607ac06687fc834f069c01341fb812607ea11cc429279d08de01381e50279059e74081671a8d03960728de483a7183c0e9407b82e601ec8de40978aae025a119c363151508c625f8dc908d9083e6f28def04d236ca04bc55b012d066e200836501ba083c0cd9161092e1f32117d3011f1e420206dc18901b502c626580b0809b06040264087810e009a116d2e71e2644cc0b640f587761e6c3d58413105502ce1dd80f501f203dc0598eda84470d9c3404139855604e2062c45b0062195c0f980c50d8a4f3c315803e84432d9c50b912f1405066606e860f033103862338124818b133c01880c50d8a16f435380e0812f038404b86c881eb060c07a808c82db17440b6421f80d62e4210dc2b519ad086606b8b4c8297316c0a5824904ae31820a5cc5d049a31ea022c0f10296000c0224217940e000c5cb40c9814e032210acd171bde09946ec4211964e00244e6420f99b21f1c39a87a7240a122c85d41358bda04d2058c65d016108161af8b50837706ec5a8407f80fe0812009c01313d1083600e81f084170ce40034207800600245d8420593be0d1c4f64203848a45aa0aec245068905261228148817f09140ae404d817e01320bac1750099036e06d804c804f009c026404b809601320ffc245221d03ce079804c8073091401c400d848a00320fdc2450eb507de122923c829f053c0264133826601320fac2450b9107c61228a3a834f09140d341ef848a4932073c0e7009907ae122935282ef05dc02641e7a58601320f2c2450fad078e122924e83bb0914781409b848a026a0edc2451db10766142804c838f09e402641c3850201320ddc2451d9106b60ed804c833f09140f34197848a0b8a0c4c2d900990606169804c82df091430140cb848a032a0b6c2910099050e0f2804c82730a1c02640ed8c02) (ReplayFast.packedGroup 6 0x49b412e87c70f96279c2d687610f723f0c084859f03d21282026c0010d5e04f40a181490efe000c1a38503019e279429887c70fa61e8c3be806d009a248c0c4845f01e6278c030925b22060a9484089ca819f0004357877f00060d1c0268455124501360018503023e272c8cb9103019e018444f804d01cd052600186050c3201b6281813d13ca0f7429887c70f463cc485f89e301ae01b20a1c003027a050c0a5833d01ce052428183312142272a0a6c0011eee06a20a1c1430292052e0008104829300040058012828700040828003027a21744f68331029a016c19e89cb141a4284073414180020dfa09ec18f027901ee0a085230a2246f4407807b0e621ac42f3413d80022d2208fc2c5045d03e600081be81cf00040db4047800203c40df804681cb032c07c806680df151430a861300dd031e0008b4114a22c9c1e68b3e815b00044f980090349022608f80ac806707a40a740278002004a012ce8519c60fb4741401b823607940494005837600060008467000900460738006800b00441d38005004e00940f040118022001401381e503de051a008c005004e039401440078036001c00880c6800f001c953401b8196001c74b400586760004019802708b600144c0801b279e0e9c0384033811200940008027006641c2012c00108b6009204ac1e5023501c60388d46803b007404a413b803a496209cc01d0c8d00e600e8038826300740f3403f803a00fa05fc01d017d013600e804c825700741c1411b803a0aaa08cc01d05dd044600e8ea6820f00743654103803a3aba080c01d196103d600e8d0e81df00746704091803a3aa2034c01d1af900be00e8ea28023097c03b400f803a3792003c263039d000600e8069004e000409881ef01210006000800f002201a401380f5012e001c077802e800300740004097803a025c20c40f580220226013833903c5004600e80690022009a034c0f500d2003c0804069804e079400e802700d20aaa007c00f0112040a07ac20b004e006c0f280c081df0074013851b03e2082c06040e5874e007407240e9800600245d240c1803a03046968429003a072c060c45b003a03a407681110182009c20586af037e37946e78d8b1b6637bc2f581f881d3007407683070d89039e00e8bea81c33a441248e6c81b318f40018009040a0842066c01d19d9032e00e8e808193007472240c7803a38a2062c5f9018611949e740bb803a05fa05ac34b040d02ce00e8130815b00741074099803a072a02ac01d00a900de00e8036812f025c737826d1a79025e12a81ea81270074048c07102cd022e11581f68113009c1a5800e810b035c0e94035801217c200bc7690dea005c4f18501001e277c4f78675062619f442d885f011204140428034811319d425e83e51012483484382330ad61f1c7c586d303221b5a042c00f13be02144f3833d020e26b2042d055026e484200bc00f13de19d4189867d002e279c2598ebf02fa1f1c4f68f8b0da61a74992406d88be248a00bc517001e277c4f783130cfa005c4f584bd265e40c48718809068627b48438acd0bf218d48844017801e27bc33a83130cfa005c01ac81d13d9005e00789df0caa0cdc566400f867627ac01a801713d20cb44e5800f097a248c305899726e627b42818088801f003c19d8035002e27a400e89ed0356140c19d89eb065a272c33689970a5e1f1c19c8761203a26b201ac06d006a278c04289e91246140419689cb0113453c27b408580da27a44f584bd13de0cb44e58675001e27b40ab8f8c806b01b44f489eb065a272c0458035017613fc044863522a900d604589eb081600d449186630109022e4f789eb065a272c25e89ed02d205f201ac00f006901b622d806d000a27aa036c45113ca119c013921d13c6248c23089e101163b9c19f80bb00da26b2045c1b10f4a265a044c5f9010f00743624085865a272c1e491fb13c101c6038826504c201de00e8eac80e335941318067803a3552032c3710331011614d8044808301040ff4045924a02ac4f9403d89a21a6c1f0806e80630fb43f087e50f061be499f80ab00e1005e00b802700ca025c181845b1e260c1401980310122019422d8033008a153c0128031036600f40134065806600c409e801787360e9c313801680af024c06540458082021a01ec20302fd00ce22d801a805f0b6c9e7402b82464f3a00cc7a7087900362e2806b2509002e005833b01c1002e22d845108c200ac00580030032003404289e513ce27844f1840122561e8c07a400d8016000c1c38461005603c422d8451001a281c0eb898906620cf44ed8045016900660058003070e19e423084cf08b600ac80680f108a200c4017800d140e075c5098a231312141c0598018801b116c3528177279e0032017c4610056116c042800b00060e1c33c84cf201a114401889e513ce27844f180b30776006673b80332689002e22d84610056002c8e1845106620cf4022803d003202840e0802f013207b201ec20113e500664fa86730be2060c4f8400b80321abc078833b099e002c89384ef20c5002e30a8613007a188c22d803100162c0201ec6130c2a116c33c84cf006218743108dfd02de2c040ba864b01cd006600c8461005603c422880c5067607545d689fd174e085c0a08e58803303c48e180c516a9002e182806f0032002c0e680648067))) (q (q (ReplayFast.packedGroup 6 0x36c09681151c7e050a01dc51b0055001628a803f021a145401d8009000a019a01dc03b007e01b415c80230a2a146428d85f101d203cc75f84b30fa61c440268045089a069407f404d80da4a2406e40458046146c28a803f01e614642f88ebf0f921e74022813c807f013401dc0710076146428d81e10c523c4c2c48d611abe119409e83ed011632ca01dcab100d9008e28d802300da4f3c1658d470c56146c01193cf006e008c112815e8047008c28d801f002200ec17d86bf016500ee00f85190a3600440438f13018a04f409080af005f18a401d4023803e00fc01780230d7e024a017c51509fa1464001800d029600bc02b8fb50f8e1e8c28a800d0296007c00185190a3613f42328455027a01a40278a250442183c50b4069800628549df8a0a809f432c44681370c6a013a011c0870c3e008a02bc515004d013615c804c809f146428d81e11e26028a021c9ed0006026a020c541027900f625f835f265e2b240c5400d8cae021c06185f9007a4f3c043862b007a021c061803f067a01ac006403d810e030c00f8011007a046c0398086807b0cf46bf400d8102057c03680e701f200341644013807a004a01dcdeb198500c64ca800301a900be25e84b7143d00860c7834b01b9007e094862b0312007c0a380890311007e091862b05be06240f19070801f007c0078021005e048c09c93ce805f007c018815f043a00ba018c01f0246003e027801f0c560084007801f0c4e01dc02080cd02f2044c088809100ce032408180310339003e04b8041003e160c114815f0076032408182b5001e01a2020c01f04263c240af8041025204aa010c021003e010c0af8041044a00da010c021279e010e020801f00420b7c0ee80ab0086015c04c40ab803e0b7c0ee804f806e0106315801f8156032c00f8165085a1194020401f8202032c027801e8203032c11c80aa8197040403682bf0195040622f80ab01cb004417d80b28157024c0558465035204f40088f0d009d02ae03680e5015503be28d81db020d02ae077810103260b2c05380ab00ee03a40d4c4250c5204e207bc4570279010603680cb019a004407b804100d104e622b81390279064e0778265020105e604880cd04120322089c3e702720084786402f805e0322007c113001d00be3128103056a01a40079079056600ba027c6290271007e232813c802b0d848a68ebf09b21cdc118801502f21f1c3b38cd9009e007a097c1430006267a037c193019e14b4087403d8b8e151433c84d1255601bc32d803d0aae04ba0a4c33d029502d650e80030291000600080b481b3000406c41a78002077a0d2c0010ce506860008210833f000410f4115800204520ccc0010389065e00081a080ff000403f404b8002012a03cc00100f106560008200832300040e0405980020162050c0010141043e000810e831f00040ea418780020e3a0c2c0010b45060e000863c82ff0004334417d80020f420bac00109a905be000854882db00049a74169800249c20b3c00120c5058e00088f282c30004477415f8002065a0aec0010371056e00081b482af00040de415380022caa0a7c001174505360008b9a829300045d44143800229b209dc001164504d60008bae824b00045d5411f800222ca08cc001161d045e0008b4a820b000445840f3800227e2074c00113e50376000899881b7000453840d58002292a067c00114ad02fe0008b56813700045aa408d8fa208d4073407383ca030a036c00102490086212807300da108c0108001186a026c04b4073806e01b622f806d005a10b4059806d044a0772036c42d008602fc21680431de20262010c46f00423c2a035c5c709a2195c09d81870b7a04d2012c001015a009409e4045800202b41dd888d0c6a021c2ee80c3008a105a032c00103be279200cc06509ce0374032942505f2138c39a84950031017606b84852255014e2308012809b013409491ea809b37640918d168093000402e40358002277a012c483077600d2009c0010092000c012813d13da013409280030026279484892af1395004e000805308a2004a029c2c5000637d43e9877d210242444e5404d8092000c98580010092050c001813d004a27b423380131d721f1c3b087a300020464848863d13c6272c029810880930004012813d009a25745aa89df0012004c00581af08a642440ad81051dce11745a68b0f0c6a012406a8b4a809b013409e4061800203a44fa404d8002277c004806b00250096000813d004a0134092801300c201ae000806b13be002c082845b08a22d2c5a680a9011a01242c08b0f04321372030c001004a004c0268125027a018400182c508a2279408b929a80c30004001804d024a04f44e5863d058a26f2026c001004a119c009402580020024296813d004a277c09281431bea01343e982c506f61c440a64025800200244ef800308aa27940a1813d0982478c3e9877d0f8e1e8c001802500c20f7492d8f31054a0adc1c6406188be278a026c0010006272c08f8124804b000402681430292000c2968061004a248c08f89cb037e4f0a012c00100061534357877f068e140c09e84c101b6062422f845513c60f5c4f2806d1d6e1f1c3e587190f463f0c073925b0b8201cc15282b700490186001813d02860524026854d068e140c1ae837b139619b408f892301b6117c4f183d71d6e) (ReplayFast.packedGroup 6 0xd40298023007e0f3400e8042801b02844f34009800200d4160802102fe4e7a002c0010069000e0018027000a279c0048021002e2b34021869d02e10026013800d000600144f384bf00b6010c8f187d30efa4d8a002c155004e003400480050626000c75f909f00c609f40c081ad067a052c0c18044801b00340218003001e279c00d8019004e458c00a801702960044011400d804e000c00789e709663afc00687cb02961ee48cd8030801f003c013800d00b6052c01e8020801f0024002801b0626009c021801708da08c4007801f0f8e04dc0318761004a00440a592fd0c6a012c172809e804b006c013802302ba03f40a5833d0162039c17b92f6802f008492f88290006005a004c04700720c4c0138155097e134c00d80210022016c0a580430cda11b4118800f00124bf43e387cb026e018c31a87610f723f0c025906b05ca16b401240478046205401340398006279c01c8f93004d00e61898038808b1f1c3e587610f720424867926280130024031800e808303c407c403f81e2056a01dc46700d9007e00f806c80230cc4008403981b205ba018c031010d0016002807e806f00140f94033800a03b2018c005018500be226813c805b02dc08b402980fa0462011c0fb019d008605c80be803702940824019823e000c42f400f88da12fc8fc4009868e003a000c003000200240674001803200040a5810f00da037c013801988a20062004c00900360192000c3310001006e22881968033069c004c0190012006c0cb81568037006c00c819680370024266806c80130064013801b00060024067401b8002000c198806f0295006600d8461027a119c00c806c803b145400281308037116c0ca401981520172003c69d0d3e010c00281768003001c00e8053003a114422d800108ce01b4001814f016a02a406b840100321ea438893c100250066870801388c204f2008c33d00250006003800300220064030800108aa01b2000c003000e00640d0836d01e203e401086af0a221a7c89288211ef2008c053800100361aec07a81fb0f0d008e07180e7067a038c07381ad06da44944118fc30f72052c04791bb1dc2498c0688db28043006407880f90006001c0d0836d0cea0554004816302c2010c002800d0186052c01184c50e2a1bd42cb87611f16202c073810906361b5c3479263030218c414f8ddd1ba9006600886cf0006116c228813b029a0db4233846100da05040cf80a919de4e9c6ad401180060464307867506da1b5c41188250f721e9c0088043000a030c00c800d029600847ac401988ce1184020806c80230db430786750dae208c7e493ed01ce004400c833d0a26131c9e5814a8033001c1b6860f0cea1b5c41287a70006006409e912f0a8202b422f806c8033001c1b686750006115c056805f005100461b6860f0cea1b5c4118fc927da039c19e814b027e135a003c011000e002c267845b08a205b40b38515008600640188059022a04bc8d186750d3e1c1c02f802b827a00a6232806c8033000c01481530276183c00c402980060dac3e7814f00f604d2008c14b002200a4015810f00da034c016805100f100b60a5810f00da034c0ac908d26ca1ccc7e18023804646ec09e402b80520044002814b0062066406180211ead00a600180cf00221454002814b000605cc01481770262054434e87c502d23b440a94029802200140a5908d0e663f2440280e7035a04ca008c01102b6000c014845101d606146b740298022056c036802901a600ac02880c680570044036802901a605cc021814b0cda05641b5908d26d21cc439980e70e4a1ee47e484c51dae020c931831f00c606040d685ad03d20232014c06d008614440a58003006206647e78f5702d647ec3e4863502ea04dc09e879d079213240c38115090e01d41dc93a48023010c288814b08ce043c0188199097e05540b5866d1f9e3d5c09b87c70f9618d43b087b91f86498c87285ad00c6004402582e5004b405c18e803301cd008e0018ee1223a04dc2158124804318d4043401d832e001a00dc34b001d001e0c8800706d6414c0134011800a000c010800e800f000c0674005800e00740028038800f001c008802d003a006a008c01d0236001c00e82390165001e0038121004600740498011003a02ca008c005004a02f40084025803a0392003c01d005202ec0148025000e007417d8054800f00ac00e8029004a001c05e830501dd00ae014801d017500a6012811d004a11940b2802f0279009600e8215003a07949e94023812a007600f815f044a007c002820d01824f3c00e401183b64f6a002c005013a004401b85150046009409480f8804b00140118025001e09b40088dee804b049c113815e80470014008809d01250046002809d004a0044011858901150096002809d0a32146c78980238c560782008c005001e098401186290021008e3158e90802300140078261013a14543158ce71d260fb409e8465008e01b2002c023000a004428d93cf0a2a146427881210056047408581a3007609041ed800f01c200a401281f5095500ee28d803b05f602ea01dc17b001d004628d8005279e008c01d812100560474072851b007e0bec008403f801e146c28c9133279e0384014817d1afe01240a4403b800a00ec28d93cf0046145428c801105f602cc22785dd1afe048419e814b0092)) (q (ReplayFast.packedGroup 2 0x8425f8037008640948f14007800a001c00080030052009c00587190662052a005c001004e140c28084ff008600b400686a500660632003c001000a000c014802701ee00ac017802d0082019406b80850336051401086ef00450006002845100ca004c1ee803b000200840038222800300ec000800b0296) (ReplayFast.packedGroup 1 0x1c000800500060cbc01440078002009c0738007001600240a5400b8002009c00280e7000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28925 : (runProg 6 (evenMask 217) (s28925,get4 s28925 0) p28925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h64 h76 h78 h87 h90 h92 h93 h104 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s28925 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z992,(R Z5158 u78 78),Z992,Z992⟩,⟨(R u45 Z1892 45),Z6110,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2780,Z7415,Z2780,Z2780⟩⟩,⟨⟨(R Z192 u76 76),Z4224,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1133,Z5284,Z1133,Z1133⟩,⟨Z2202,(R (R Z6597 u64 64) u128 128),Z2202,Z2202⟩,⟨(R u107 Z3041 107),(R (R Z7659 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4614,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u92 (R u90 Z1346 90) 92),Z5475,(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨(R u45 Z2331 45),Z6908,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3375⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4880,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1621 u93 93),(R (R Z5742 u29 29) u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2551 113),(R Z7173 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 Z1024 92),(R Z5180 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1979,Z6206,Z1979,Z1979⟩,⟨(R u120 Z2870 120),Z7454,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z255,(R (R Z4469 u29 29) u93 93),Z255,Z255⟩,⟨(R u23 Z1156 23),Z5354,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u107 Z2228 107),(R (R Z6686 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3117 45),Z7772,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4756 u78 78),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u92 Z1388 92),Z5664,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6938,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3447⟩,⟨⟨Z767,(R Z5067 u78 78),Z767,Z767⟩,⟨(R u92 Z1662 92),Z5766,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2605 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4008 u29 29) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1093 u93 93),Z5217,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2041,Z6330,Z2041,Z2041⟩,⟨Z2960,(R (R Z7511 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨Z289,(R (R Z4529 u29 29) u93 93),Z289,Z289⟩,⟨(R u23 Z1206 23),Z5376,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u43 Z2250 43),(R Z6767 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3202⟩,⟨⟨(R u12 Z472 12),Z4789,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u92 (R Z1464 u76 76) 92),Z5700,(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨(R u49 Z2492 49),Z6975,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5093 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,Z5820,Z1749,Z1749⟩,⟨(R u120 Z2661 120),(R Z7321 u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4148 u29 29) u78 78) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1109,(R (R Z5263 u29 29) u93 93),Z1109,Z1109⟩,⟨(R u120 (R u104 Z2092 104) 120),Z6478,(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,⟨(R u90 Z2990 90),Z7600,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z331,(R (R Z4550 u29 29) u93 93),Z331,Z331⟩,⟨(R u120 Z1247 120),Z5417,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u45 Z2308 45),Z6820,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u107 Z556 107),(R (R Z4851 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1578,(R (R Z5723 u29 29) u93 93),Z1578,Z1578⟩,⟨(R u113 Z2518 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3572⟩,⟨⟨(R u90 Z924 90),(R (R (R Z5139 u29 29) u78 78) u93 93),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u107 Z1818 107),Z5982,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2743,(R Z7366 u16 16),Z2743,Z2743⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,(R Z5164 u78 78),Z999,Z999⟩,⟨Z1939,Z6138,Z1939,Z1939⟩,⟨(R u23 Z2802 23),(R (R Z7422 u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u1 Z199 1),Z4235,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1143,Z5292,Z1143,Z1143⟩,⟨Z2206,Z6610,Z2206,Z2206⟩,⟨Z3052,Z7664,Z3052,Z3052⟩⟩,⟨⟨Z382,Z4632,Z382,Z382⟩,⟨(R u90 Z1350 90),Z5498,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u45 Z2335 45),(R Z6918 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3393⟩,⟨⟨(R Z693 u16 16),Z4892,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1627,(R (R Z5750 u29 29) u93 93),Z1627,Z1627⟩,⟨(R u113 Z2555 113),(R Z7179 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1028,(R Z5186 u78 78),Z1028,Z1028⟩,⟨(R u104 Z1985 104),Z6226,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R (R Z7460 u64 64) u128 128),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z262,Z4494,Z262,Z262⟩,⟨(R u23 Z1160 23),Z5362,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2233 107),Z6702,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3139 109),(R (R Z7790 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u104 Z399 104),(R Z4760 u78 78),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1397,Z5670,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6946,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3455⟩,⟨⟨Z775,(R Z5072 u78 78),Z775,Z775⟩,⟨(R Z1675 u128 128),Z5773,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2617 113),(R Z7295 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4020,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1097,(R (R Z5247 u29 29) u93 93),Z1097,Z1097⟩,⟨(R u104 Z2079 104),(R (R Z6346 u64 64) u128 128),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2973,Z7567,Z2973,Z2973⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4533 u29 29) u93 93),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1213,Z5383,Z1213,Z1213⟩,⟨(R u107 Z2270 107),Z6781,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u90 Z505 90),Z4796,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1535,(R (R Z5708 u29 29) u93 93),Z1535,Z1535⟩,⟨(R u49 Z2502 49),Z6983,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3517⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5101 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1768,Z5836,Z1768,Z1768⟩,⟨Z2678,(R Z7327 u16 16),Z2678,Z2678⟩,Z3759⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4160 u78 78),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1113,Z5268,Z1113,Z1113⟩,⟨(R u104 Z2097 104),Z6506,(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨Z2999,Z7608,Z2999,Z2999⟩⟩,⟨⟨(R Z349 u87 87),Z4565,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1276 u26 26) u29 29),Z5451,(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u45 Z2312 45),Z6834,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3322⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4856 u29 29) u93 93),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1582,(R (R Z5727 u29 29) u93 93),Z1582,Z1582⟩,⟨(R u49 Z2523 49),(R Z7054 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3579⟩,⟨⟨Z936,(R (R (R Z5143 u29 29) u78 78) u93 93),Z936,Z936⟩,⟨Z1841,Z6002,Z1841,Z1841⟩,⟨(R Z2757 u56 56),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1008,(R Z5169 u78 78),Z1008,Z1008⟩,⟨Z1962,Z6162,Z1962,Z1962⟩,⟨(R Z2808 u56 56),Z7429,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4270 u29 29) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1147,Z5301,Z1147,Z1147⟩,⟨(R u43 Z2216 43),Z6634,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3076 u28 28),(R (R Z7672 u64 64) u128 128),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u104 Z386 104),Z4701,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1358 90),(R (R Z5654 u29 29) u93 93),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 Z2339 45),(R Z6925 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3399⟩,⟨⟨(R Z697 u16 16),(R Z5057 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5754,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2574,Z7215,Z2574,Z2574⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3980 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 Z1033 92),Z5203,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1994,(R Z6278 u16 16),Z1994,Z1994⟩,⟨(R u49 Z2902 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z269,(R (R Z4514 u29 29) u93 93),Z269,Z269⟩,⟨(R u23 Z1164 23),(R (R Z5366 u29 29) u93 93),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2242,Z6722,Z2242,Z2242⟩,⟨Z3165,(R (R Z7796 u64 64) u128 128),Z3165,Z3165⟩⟩,⟨⟨(R u1 Z420 1),(R Z4767 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u92 (R u90 Z1443 90) 92),Z5682,(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6960,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3462⟩,⟨⟨Z813,(R Z5080 u78 78),Z813,Z813⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5781,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2637,(R Z7305 u16 16),Z2637,Z2637⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4048,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,Z5253,Z1101,Z1101⟩,⟨(R u120 (R u104 Z2083 104) 120),Z6382,(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,⟨(R u90 Z2982 90),Z7573,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u23 Z303 23),(R (R Z4541 u29 29) u93 93),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1239,Z5392,Z1239,Z1239⟩,⟨(R u107 Z2276 107),Z6793,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4812,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R Z1545 u26 26),(R (R Z5712 u29 29) u93 93),(R Z1545 u26 26),(R Z1545 u26 26)⟩,⟨(R u113 Z2508 113),Z7005,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3546⟩,⟨⟨Z883,(R Z5130 u78 78),Z883,Z883⟩,⟨Z1775,Z5855,Z1775,Z1775⟩,⟨(R u113 Z2708 113),(R Z7334 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3763⟩⟩,⟨⟨⟨Z164,(R Z4180 u78 78),Z164,Z164⟩,⟨Z1122,Z5272,Z1122,Z1122⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6526,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3015 43),Z7635,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z353,Z4570,Z353,Z353⟩,⟨(R u90 Z1284 90),(R (R Z5455 u29 29) u93 93),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 Z2317 109),(R (R Z6868 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3327⟩,⟨⟨Z618,Z4860,Z618,Z618⟩,⟨(R u23 Z1592 23),(R (R Z5732 u29 29) u93 93),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2527 49),Z7069,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3613⟩,⟨⟨Z960,(R Z5148 u78 78),Z960,Z960⟩,⟨(R Z1859 u40 40),Z6022,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2769,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2769,Z2769⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1019,(R Z5175 u78 78),Z1019,Z1019⟩,⟨(R Z1967 u40 40),Z6178,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u120 Z2821 120),Z7435,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u65 Z237 65),Z4308,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1152 23),Z5310,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u43 Z2224 43),(R (R Z6650 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u92 Z3098 92),(R (R Z7686 u64 64) u128 128),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z390,Z4732,Z390,Z390⟩,⟨(R Z1382 u28 28),(R (R Z5658 u29 29) u93 93),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2361 109),Z6933,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3434⟩,⟨⟨(R Z748 u16 16),(R Z5063 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1654,Z5760,Z1654,Z1654⟩,⟨(R u49 Z2579 49),Z7234,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4004,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1067 u29 29),(R (R Z5211 u29 29) u93 93),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R Z2020 u40 40),Z6306,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2949,(R (R Z7500 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z273,(R (R Z4520 u29 29) u93 93),Z273,Z273⟩,⟨Z1201,(R (R Z5371 u29 29) u93 93),Z1201,Z1201⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6749,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u12 Z460 12),Z4782,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u92 (R u90 Z1450 90) 92),Z5693,(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R u104 Z2476 104),Z6967,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3467⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z5086 u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1731,Z5799,Z1731,Z1731⟩,⟨(R Z2650 u56 56),(R Z7316 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4144 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1105,(R (R Z5259 u29 29) u93 93),Z1105,Z1105⟩,⟨(R u104 Z2088 104),(R (R Z6398 u64 64) u128 128),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2986,Z7579,Z2986,Z2986⟩⟩,⟨⟨(R u23 Z314 23),(R (R Z4545 u29 29) u93 93),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u120 Z1243 120),Z5406,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u45 Z2301 45),Z6798,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3237⟩,⟨⟨(R u43 Z531 43),Z4847,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1563 90),(R (R Z5717 u29 29) u93 93),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u113 Z2513 113),Z7012,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3557⟩,⟨⟨(R Z908 u26 26),(R Z5135 u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1781,Z5958,Z1781,Z1781⟩,⟨(R u113 Z2726 113),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3771⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4190,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1127,Z5279,Z1127,Z1127⟩,⟨Z2175,Z6582,Z2175,Z2175⟩,⟨(R u107 Z3031 107),Z7655,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z365,Z4584,Z365,Z365⟩,⟨(R u92 (R u90 Z1336 90) 92),(R (R Z5459 u29 29) u93 93),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u109 Z2327 109),Z6894,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3357⟩,⟨⟨(R u45 Z633 45),Z4870,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1608,(R (R Z5737 u29 29) u93 93),Z1608,Z1608⟩,⟨(R u49 Z2531 49),(R (R Z7117 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3617⟩,⟨⟨Z986,(R Z5152 u78 78),Z986,Z986⟩,⟨Z1879,Z6074,Z1879,Z1879⟩,⟨(R u120 Z2774 120),Z7406,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z993,(R Z5159 u78 78),Z993,Z993⟩,⟨(R u45 Z1898 45),Z6114,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2785,Z7416,Z2785,Z2785⟩⟩,⟨⟨(R Z193 u76 76),Z4232,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1134,Z5287,Z1134,Z1134⟩,⟨Z2203,(R (R Z6598 u64 64) u128 128),Z2203,Z2203⟩,⟨(R u107 Z3042 107),Z7660,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4616,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u92 (R u90 Z1347 90) 92),Z5478,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u45 Z2332 45),Z6913,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3378⟩,⟨⟨Z677,Z4881,Z677,Z677⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5744 u29 29) u93 93),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2552 113),(R Z7174 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R Z5181 u78 78),Z1025,Z1025⟩,⟨(R u104 Z1980 104),Z6214,(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z7456,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z256,(R (R Z4470 u29 29) u93 93),Z256,Z256⟩,⟨(R u23 Z1157 23),Z5355,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u107 Z2229 107),Z6690,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3119 45),(R (R Z7775 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u104 Z395 104),(R (R (R Z4757 u29 29) u78 78) u93 93),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u92 Z1391 92),Z5665,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6942,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3451⟩,⟨⟨Z772,(R Z5068 u78 78),Z772,Z772⟩,⟨(R u92 Z1663 92),Z5767,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u113 Z2613 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4010,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5219,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2048,Z6334,Z2048,Z2048⟩,⟨(R Z2968 u26 26),Z7517,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4530 u29 29) u93 93),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1207 23),Z5377,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R Z3205 u128 128)⟩,⟨⟨Z477,Z4791,Z477,Z477⟩,⟨Z1519,Z5701,Z1519,Z1519⟩,⟨(R u49 Z2495 49),Z6978,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5094 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,Z5821,Z1754,Z1754⟩,⟨(R u120 Z2665 120),(R Z7323 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3737⟩⟩,⟨⟨⟨Z141,(R Z4152 u78 78),Z141,Z141⟩,⟨Z1110,(R (R Z5265 u29 29) u93 93),Z1110,Z1110⟩,⟨(R u104 Z2093 104),Z6486,(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R u90 Z2991 90),Z7601,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z335,(R (R Z4552 u29 29) u93 93),Z335,Z335⟩,⟨(R Z1248 u87 87),(R (R Z5443 u29 29) u93 93),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u45 Z2309 45),Z6821,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3263⟩,⟨⟨(R u107 Z557 107),(R (R Z4852 u29 29) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1579,(R (R Z5724 u29 29) u93 93),Z1579,Z1579⟩,⟨(R u113 Z2520 113),Z7032,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3574⟩,⟨⟨(R u90 Z926 90),(R (R (R Z5140 u29 29) u78 78) u93 93),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u107 Z1819 107),Z5986,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2754,(R Z7368 u16 16),Z2754,Z2754⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1001,(R Z5165 u78 78),Z1001,Z1001⟩,⟨Z1943,Z6142,Z1943,Z1943⟩,⟨Z2804,Z7423,Z2804,Z2804⟩⟩,⟨⟨(R u1 Z200 1),Z4236,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1144,Z5293,Z1144,Z1144⟩,⟨(R u43 Z2212 43),Z6614,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3054,Z7665,Z3054,Z3054⟩⟩,⟨⟨(R u104 Z383 104),Z4648,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u90 Z1351 90),Z5500,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u45 Z2336 45),(R Z6919 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3394⟩,⟨⟨(R Z694 u16 16),Z4897,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R Z5751 u29 29) u93 93),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2556 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3930 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 Z1029 92),(R Z5192 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1986,(R (R Z6230 u64 64) u128 128),Z1986,Z1986⟩,⟨(R u120 (R u104 Z2882 104) 120),Z7463,(R u120 (R u104 Z2882 104) 120),(R u120 (R u104 Z2882 104) 120)⟩⟩,⟨⟨Z263,Z4506,Z263,Z263⟩,⟨(R u23 Z1161 23),(R (R Z5363 u29 29) u93 93),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2239 107),(R (R Z6706 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3143 109),Z7792,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z400,(R Z4761 u78 78),Z400,Z400⟩,⟨Z1412,Z5671,Z1412,Z1412⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6950,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3456⟩,⟨⟨Z776,(R Z5076 u78 78),Z776,Z776⟩,⟨Z1678,Z5774,Z1678,Z1678⟩,⟨Z2626,(R Z7298 u16 16),Z2626,Z2626⟩,Z3707⟩⟩,⟨⟨⟨Z87,Z4030,Z87,Z87⟩,⟨Z1098,Z5248,Z1098,Z1098⟩,⟨(R u104 Z2080 104),Z6366,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u90 Z2976 90),Z7569,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4534 u29 29) u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1215,Z5384,Z1215,Z1215⟩,⟨(R u107 Z2271 107),Z6784,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3209⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4802 u29 29) u93 93),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1539,(R (R Z5709 u29 29) u93 93),Z1539,Z1539⟩,⟨(R u49 Z2505 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3521⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5127 u29 29) u78 78) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1771,Z5837,Z1771,Z1771⟩,⟨(R u49 Z2682 49),(R Z7328 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4166 u78 78),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1114,Z5269,Z1114,Z1114⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6514,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3005 43),(R (R Z7611 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z350 u87 87),Z4567,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1278 u26 26),Z5452,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 Z2313 109),Z6853,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3324⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4857 u29 29) u93 93),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u23 Z1589 23),(R (R Z5729 u29 29) u93 93),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2524 49),(R Z7056 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3598⟩,⟨⟨(R u23 Z941 23),(R (R (R Z5145 u29 29) u78 78) u93 93),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1847,Z6010,Z1847,Z1847⟩,⟨Z2759,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2759,Z2759⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1016,(R Z5170 u78 78),Z1016,Z1016⟩,⟨(R Z1964 u40 40),(R (R Z6166 u64 64) u128 128),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u120 Z2815 120),Z7430,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4272 u29 29) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1149 23),Z5302,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u43 Z2221 43),Z6638,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7681 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z387,Z4703,Z387,Z387⟩,⟨Z1360,(R (R Z5655 u29 29) u93 93),Z1360,Z1360⟩,⟨(R u109 Z2356 109),(R Z6928 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3418⟩,⟨⟨Z724,(R Z5058 u78 78),Z724,Z724⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5755,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2575,Z7218,Z2575,Z2575⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3986,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1034,Z5206,Z1034,Z1034⟩,⟨Z1996,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1996,Z1996⟩,⟨Z2942,(R (R Z7485 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z270,(R (R Z4515 u29 29) u93 93),Z270,Z270⟩,⟨(R u23 Z1166 23),(R (R Z5367 u29 29) u93 93),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2243 43),(R (R Z6730 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3167,(R (R Z7811 u64 64) u128 128),Z3167,Z3167⟩⟩,⟨⟨(R u1 Z423 1),Z4769,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u92 Z1444 92),Z5685,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6962,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3463⟩,⟨⟨Z823,(R Z5081 u78 78),Z823,Z823⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5782,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2642,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2642,Z2642⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4124 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1102,Z5256,Z1102,Z1102⟩,⟨(R u104 Z2084 104),Z6386,(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2983,Z7574,Z2983,Z2983⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4542 u29 29) u93 93),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u120 Z1240 120),Z5395,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R Z2294 u76 76),Z6794,(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R (R Z4838 u29 29) u93 93),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u90 Z1556 90),(R (R Z5714 u29 29) u93 93),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u113 Z2509 113),Z7007,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3547⟩,⟨⟨(R Z904 u26 26),(R Z5131 u78 78),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1778,Z5856,Z1778,Z1778⟩,⟨(R u113 Z2714 113),(R Z7338 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3764⟩⟩,⟨⟨⟨Z173,(R Z4183 u78 78),Z173,Z173⟩,⟨Z1124,Z5274,Z1124,Z1124⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6530 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3016 43),Z7639,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z354,Z4571,Z354,Z354⟩,⟨(R Z1306 u93 93),(R (R Z5456 u29 29) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u109 Z2322 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3328⟩,⟨⟨(R u45 Z622 45),Z4861,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1595 u29 29),(R (R Z5733 u29 29) u93 93),(R Z1595 u29 29),(R Z1595 u29 29)⟩,⟨(R u49 Z2528 49),Z7087,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3614⟩,⟨⟨(R Z983 u87 87),(R Z5149 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1862 u40 40),(R (R Z6026 u64 64) u128 128),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u120 Z2771 120),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1021,(R Z5176 u78 78),Z1021,Z1021⟩,⟨(R Z1969 u40 40),Z6186,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R Z2839 u87 87),Z7436,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4326 u29 29) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1153 23),Z5312,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u43 Z2225 43),Z6674,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3099 u128 128),(R (R Z7687 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z391,(R Z4751 u78 78),Z391,Z391⟩,⟨(R Z1383 u28 28),(R (R Z5660 u29 29) u93 93),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2363 109),Z6934,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3436⟩,⟨⟨(R Z749 u16 16),(R Z5064 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u92 Z1656 92),Z5761,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u49 Z2588 49),(R (R Z7237 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4005 u29 29) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z5213,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R Z2021 u40 40),Z6314,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2952,Z7503,Z2952,Z2952⟩⟩,⟨⟨Z276,(R (R Z4522 u29 29) u93 93),Z276,Z276⟩,⟨(R u23 Z1202 23),(R (R Z5372 u29 29) u93 93),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u43 Z2247 43),Z6753,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u12 Z463 12),Z4783,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u92 (R u90 Z1452 90) 92),Z5696,(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨(R Z2484 u128 128),Z6969,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3488⟩,⟨⟨(R Z827 u78 78),(R Z5087 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1742,Z5800,Z1742,Z1742⟩,⟨(R Z2651 u56 56),(R Z7317 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4145 u29 29) u78 78) u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1106,(R (R Z5260 u29 29) u93 93),Z1106,Z1106⟩,⟨(R u120 (R u104 Z2089 104) 120),(R (R Z6446 u64 64) u128 128),(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,⟨(R u90 Z2987 90),Z7584,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u23 Z317 23),(R (R Z4546 u29 29) u93 93),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1244,Z5407,Z1244,Z1244⟩,⟨(R u45 Z2303 45),Z6801,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u43 Z532 43),Z4848,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R Z5719 u29 29) u93 93),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u113 Z2515 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3559⟩,⟨⟨(R u90 Z920 90),(R Z5136 u78 78),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1782,Z5962,Z1782,Z1782⟩,⟨Z2731,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2731,Z2731⟩,Z3773⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4210 u29 29) u93 93),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1128,Z5280,Z1128,Z1128⟩,⟨Z2176,Z6586,Z2176,Z2176⟩,⟨(R u107 Z3033 107),Z7656,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z374 u16 16),Z4588,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R (R Z5461 u29 29) u93 93),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u109 Z2328 109),(R Z6901 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3359⟩,⟨⟨(R Z639 u29 29),Z4873,(R Z639 u29 29),(R Z639 u29 29)⟩,⟨Z1617,(R (R Z5738 u29 29) u93 93),Z1617,Z1617⟩,⟨(R u49 Z2532 49),Z7142,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3618⟩,⟨⟨(R Z988 u87 87),(R Z5154 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u104 Z1881 104),Z6086,(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R u120 Z2775 120),Z7411,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z995,(R Z5162 u78 78),Z995,Z995⟩,⟨(R u45 Z1904 45),Z6122,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2787,Z7418,Z2787,Z2787⟩⟩,⟨⟨Z194,Z4233,Z194,Z194⟩,⟨Z1140,Z5290,Z1140,Z1140⟩,⟨Z2204,(R (R Z6599 u64 64) u128 128),Z2204,Z2204⟩,⟨(R u107 Z3044 107),Z7662,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z380,Z4620,Z380,Z380⟩,⟨(R u92 (R u90 Z1348 90) 92),Z5482,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u45 Z2333 45),(R (R Z6916 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3380⟩,⟨⟨Z688,Z4886,Z688,Z688⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5745 u29 29) u93 93),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2553 113),(R Z7175 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 Z1026 92),(R Z5182 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u104 Z1981 104),Z6218,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u120 Z2873 120),Z7457,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z258,(R (R Z4471 u29 29) u93 93),Z258,Z258⟩,⟨(R u23 Z1158 23),Z5356,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u107 Z2230 107),Z6694,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3134 109),Z7778,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4758 u78 78),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u92 Z1392 92),Z5666,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6944,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3452⟩,⟨⟨Z773,(R Z5070 u78 78),Z773,Z773⟩,⟨Z1665,Z5769,Z1665,Z1665⟩,⟨(R u113 Z2614 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4012,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z5220,Z1095,Z1095⟩,⟨(R u104 Z2076 104),Z6338,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2970 u26 26),(R (R Z7538 u64 64) u128 128),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4531 u29 29) u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1209 23),Z5381,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6779,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z484 u26 26),Z4793,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1533,Z5706,Z1533,Z1533⟩,⟨(R u49 Z2499 49),Z6980,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5096 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,Z5830,Z1755,Z1755⟩,⟨(R u120 Z2667 120),(R Z7324 u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4156 u78 78),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1111,(R (R Z5266 u29 29) u93 93),Z1111,Z1111⟩,⟨(R u120 (R u104 Z2094 104) 120),(R (R Z6489 u64 64) u128 128),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,⟨(R u90 Z2992 90),Z7603,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z347 u87 87),Z4556,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1254,Z5448,Z1254,Z1254⟩,⟨(R u45 Z2310 45),Z6824,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3317⟩,⟨⟨(R Z559 u76 76),(R (R Z4853 u29 29) u93 93),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u23 Z1580 23),(R (R Z5725 u29 29) u93 93),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2521 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3575⟩,⟨⟨(R u90 Z927 90),(R (R (R Z5141 u29 29) u78 78) u93 93),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1833,Z5994,Z1833,Z1833⟩,⟨(R Z2755 u56 56),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1002,(R Z5166 u78 78),Z1002,Z1002⟩,⟨Z1950,Z6154,Z1950,Z1950⟩,⟨(R u23 Z2805 23),Z7425,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u1 Z206 1),Z4246,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1145,Z5296,Z1145,Z1145⟩,⟨(R u43 Z2213 43),(R (R Z6626 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7666 u64 64) u128 128),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z384,Z4692,Z384,Z384⟩,⟨(R u90 Z1352 90),Z5507,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u45 Z2337 45),(R Z6920 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3395⟩,⟨⟨(R Z695 u16 16),Z4901,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z5752 u29 29) u93 93),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2557 113),Z7193,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3978 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1030 92),(R (R Z5197 u29 29) u93 93),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1988,(R Z6258 u16 16),Z1988,Z1988⟩,⟨(R u120 (R u104 Z2885 104) 120),Z7464,(R u120 (R u104 Z2885 104) 120),(R u120 (R u104 Z2885 104) 120)⟩⟩,⟨⟨Z267,Z4508,Z267,Z267⟩,⟨(R u23 Z1162 23),(R (R Z5364 u29 29) u93 93),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u107 Z2240 107),(R (R Z6710 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3145 109),(R (R Z7793 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4765 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1440 90) 92),Z5678,(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨Z2435,Z6955,Z2435,Z2435⟩,Z3458⟩,⟨⟨Z811,(R (R (R Z5077 u29 29) u78 78) u93 93),Z811,Z811⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5777,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2628,(R Z7300 u16 16),Z2628,Z2628⟩,Z3708⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,⟨Z1099,Z5250,Z1099,Z1099⟩,⟨(R u120 (R u104 Z2081 104) 120),Z6370,(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨Z2978,Z7570,Z2978,Z2978⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4535 u29 29) u93 93),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1218,Z5385,Z1218,Z1218⟩,⟨(R u107 Z2273 107),Z6788,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3210 u128 128)⟩,⟨⟨Z512,Z4808,Z512,Z512⟩,⟨(R (R Z1540 u26 26) u29 29),(R (R Z5710 u29 29) u93 93),(R (R Z1540 u26 26) u29 29),(R (R Z1540 u26 26) u29 29)⟩,⟨(R u113 Z2506 113),Z7001,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3522⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5128 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1772,Z5838,Z1772,Z1772⟩,⟨(R u49 Z2688 49),(R Z7330 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3761⟩⟩,⟨⟨⟨Z160,(R Z4168 u78 78),Z160,Z160⟩,⟨Z1115,Z5270,Z1115,Z1115⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6518,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u43 Z3009 43),(R (R Z7617 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z351 u87 87),Z4568,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R Z1279 u26 26) u29 29),Z5453,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u109 Z2314 109),(R (R Z6855 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3325⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z4858 u29 29) u93 93),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u23 Z1590 23),(R (R Z5730 u29 29) u93 93),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2525 49),(R Z7065 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3603⟩,⟨⟨(R u23 Z953 23),(R (R (R Z5146 u29 29) u78 78) u93 93),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1853,Z6014,Z1853,Z1853⟩,⟨(R u120 Z2762 120),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 Z1017 92),(R Z5171 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R Z1965 u40 40),(R Z6170 u16 16),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u120 Z2818 120),Z7432,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4280,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1150 23),Z5305,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u43 Z2222 43),Z6642,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7683,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u104 Z388 104),Z4704,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1371,(R (R Z5656 u29 29) u93 93),Z1371,Z1371⟩,⟨(R u109 Z2358 109),(R Z6930 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3432⟩,⟨⟨(R Z746 u16 16),(R Z5061 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5756,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2576 49),Z7229,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3988,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,Z5207,Z1038,Z1038⟩,⟨(R Z2017 u40 40),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2946,Z7489,Z2946,Z2946⟩⟩,⟨⟨Z271,(R (R Z4516 u29 29) u93 93),Z271,Z271⟩,⟨(R u23 Z1167 23),(R (R Z5368 u29 29) u93 93),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2244 43),Z6739,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3176⟩,⟨⟨Z455,(R (R Z4773 u29 29) u93 93),Z455,Z455⟩,⟨(R u92 Z1446 92),Z5686,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6963,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3464⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R Z5082 u78 78),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5793,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2648,(R Z7308 u16 16),Z2648,Z2648⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4132 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1103,Z5257,Z1103,Z1103⟩,⟨(R u120 (R u104 Z2085 104) 120),Z6390,(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,⟨Z2984,Z7576,Z2984,Z2984⟩⟩,⟨⟨Z309,(R (R Z4543 u29 29) u93 93),Z309,Z309⟩,⟨Z1241,Z5401,Z1241,Z1241⟩,⟨(R u45 Z2299 45),Z6795,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4840,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u90 Z1558 90),(R (R Z5715 u29 29) u93 93),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u113 Z2510 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3551⟩,⟨⟨(R Z905 u26 26),(R Z5132 u78 78),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1779,Z5868,Z1779,Z1779⟩,⟨(R u113 Z2720 113),(R Z7339 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3765⟩⟩,⟨⟨⟨Z179,(R Z4184 u78 78),Z179,Z179⟩,⟨Z1125,Z5275,Z1125,Z1125⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6570,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3018 43),Z7652,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z356,Z4572,Z356,Z356⟩,⟨(R u92 (R u90 Z1334 90) 92),(R (R Z5457 u29 29) u93 93),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨(R u109 Z2323 109),Z6884,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3339⟩,⟨⟨(R u45 Z625 45),Z4866,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1604,(R (R Z5735 u29 29) u93 93),Z1604,Z1604⟩,⟨(R u49 Z2529 49),Z7099,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3615⟩,⟨⟨(R Z984 u87 87),(R Z5150 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u104 Z1875 104),Z6034,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u120 Z2772 120),Z7399,(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1022,(R Z5177 u78 78),Z1022,Z1022⟩,⟨Z1975,Z6190,Z1975,Z1975⟩,⟨(R u120 Z2867 120),Z7440,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z247,(R (R Z4328 u29 29) u93 93),Z247,Z247⟩,⟨(R u23 Z1154 23),(R (R Z5316 u29 29) u93 93),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u107 Z2226 107),Z6678,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3105,(R (R Z7704 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u104 Z392 104),(R Z4752 u78 78),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1384 u28 28),(R (R Z5661 u29 29) u93 93),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6935,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3437⟩,⟨⟨Z758,(R Z5065 u78 78),Z758,Z758⟩,⟨(R u92 Z1657 92),Z5762,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u49 Z2591 49),Z7260,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4006 u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z5214,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2022,Z6318,Z2022,Z2022⟩,⟨Z2957,Z7504,Z2957,Z2957⟩⟩,⟨⟨Z277,(R (R Z4524 u29 29) u93 93),Z277,Z277⟩,⟨(R u23 Z1203 23),Z5373,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u43 Z2248 43),Z6762,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3184 u64 64)⟩,⟨⟨Z466,Z4787,Z466,Z466⟩,⟨(R u92 (R u90 Z1454 90) 92),Z5697,(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨(R u49 Z2490 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3489⟩,⟨⟨(R Z828 u76 76),(R Z5090 u78 78),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1746,Z5802,Z1746,Z1746⟩,⟨(R u120 Z2659 120),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4146 u29 29) u78 78) u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,(R (R Z5261 u29 29) u93 93),Z1107,Z1107⟩,⟨(R u104 Z2090 104),Z6458,(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨(R u90 Z2988 90),Z7597,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4547 u29 29) u93 93),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u120 Z1245 120),Z5410,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u45 Z2306 45),Z6806,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u107 Z551 107),(R (R Z4849 u29 29) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1572,(R (R Z5720 u29 29) u93 93),Z1572,Z1572⟩,⟨(R u113 Z2516 113),Z7018,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3560⟩,⟨⟨Z922,(R Z5137 u78 78),Z922,Z922⟩,⟨(R u43 Z1789 43),Z5970,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2734,(R Z7362 u16 16),Z2734,Z2734⟩,Z3774⟩⟩,⟨⟨⟨Z190,(R (R Z4212 u29 29) u93 93),Z190,Z190⟩,⟨Z1130,Z5282,Z1130,Z1130⟩,⟨Z2177,Z6590,Z2177,Z2177⟩,⟨(R u107 Z3035 107),Z7657,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4589,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u92 (R u90 Z1344 90) 92),(R (R Z5462 u29 29) u93 93),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨Z2329,Z6904,Z2329,Z2329⟩,Z3372⟩,⟨⟨(R u109 Z657 109),Z4874,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5740 u29 29) u93 93),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2549 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩,⟨⟨Z989,(R Z5155 u78 78),Z989,Z989⟩,⟨(R u104 Z1882 104),Z6094,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u120 Z2776 120),Z7412,(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z996,(R Z5163 u78 78),Z996,Z996⟩,⟨(R u109 Z1924 109),Z6134,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2801,Z7419,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z195 1),Z4234,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1142,Z5291,Z1142,Z1142⟩,⟨Z2205,(R (R Z6600 u64 64) u128 128),Z2205,Z2205⟩,⟨(R u107 Z3045 107),Z7663,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z381,Z4628,Z381,Z381⟩,⟨(R u92 (R u90 Z1349 90) 92),Z5496,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u45 Z2334 45),(R Z6917 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3392⟩,⟨⟨(R Z692 u16 16),Z4887,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1625,(R (R Z5746 u29 29) u93 93),Z1625,Z1625⟩,⟨(R u113 Z2554 113),(R Z7176 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1027,(R Z5185 u78 78),Z1027,Z1027⟩,⟨(R u104 Z1982 104),Z6222,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u120 (R u104 Z2876 104) 120),Z7459,(R u120 (R u104 Z2876 104) 120),(R u120 (R u104 Z2876 104) 120)⟩⟩,⟨⟨Z261,(R (R Z4472 u29 29) u93 93),Z261,Z261⟩,⟨(R u23 Z1159 23),Z5361,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u107 Z2232 107),(R (R Z6698 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3137 109),(R (R Z7781 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u104 Z398 104),(R Z4759 u78 78),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u92 Z1394 92),Z5667,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6945 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3454⟩,⟨⟨Z774,(R Z5071 u78 78),Z774,Z774⟩,⟨(R u92 Z1668 92),Z5772,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u113 Z2616 113),(R Z7294 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4016,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1096,Z5221,Z1096,Z1096⟩,⟨(R u120 (R u104 Z2078 104) 120),Z6342,(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨(R Z2971 u26 26),(R (R Z7545 u64 64) u128 128),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z296,(R (R Z4532 u29 29) u93 93),Z296,Z296⟩,⟨Z1212,Z5382,Z1212,Z1212⟩,⟨(R u107 Z2269 107),Z6780,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u90 Z495 90),Z4794,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1534,Z5707,Z1534,Z1534⟩,⟨(R u49 Z2500 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3501⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5099 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,Z5831,Z1756,Z1756⟩,⟨(R u120 Z2671 120),(R Z7325 u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4157 u78 78),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1112,(R (R Z5267 u29 29) u93 93),Z1112,Z1112⟩,⟨(R u120 (R u104 Z2095 104) 120),Z6498,(R u120 (R u104 Z2095 104) 120),(R u120 (R u104 Z2095 104) 120)⟩,⟨Z2993,(R (R Z7604 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z348,Z4560,Z348,Z348⟩,⟨(R (R Z1275 u26 26) u29 29),Z5449,(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u45 Z2311 45),(R (R Z6828 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3321⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4854 u29 29) u93 93),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u23 Z1581 23),(R (R Z5726 u29 29) u93 93),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨Z2522,(R (R Z7036 u64 64) u128 128),Z2522,Z2522⟩,Z3578⟩,⟨⟨Z932,(R (R (R Z5142 u29 29) u78 78) u93 93),Z932,Z932⟩,⟨Z1837,Z5998,Z1837,Z1837⟩,⟨(R Z2756 u56 56),(R Z7373 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,(R Z5167 u78 78),Z1005,Z1005⟩,⟨Z1953,Z6158,Z1953,Z1953⟩,⟨(R u23 Z2807 23),Z7426,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u65 Z221 65),Z4248,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,Z5298,Z1146,Z1146⟩,⟨(R u43 Z2214 43),(R (R Z6628 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7669,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z385,Z4700,Z385,Z385⟩,⟨(R u90 Z1353 90),(R (R Z5653 u29 29) u93 93),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2338 45),(R Z6923 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3397⟩,⟨⟨Z696,Z4903,Z696,Z696⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5753,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2558 113),Z7206,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3979 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,Z5199,Z1031,Z1031⟩,⟨Z1989,(R Z6266 u16 16),Z1989,Z1989⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R Z7467 u64 64) u128 128),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z268,(R (R Z4513 u29 29) u93 93),Z268,Z268⟩,⟨(R u23 Z1163 23),(R (R Z5365 u29 29) u93 93),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u107 Z2241 107),(R Z6715 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3158,(R (R Z7795 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z417 1),(R Z4766 u78 78),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u92 (R u90 Z1441 90) 92),Z5679,(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6959,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3460⟩,⟨⟨Z812,(R Z5079 u78 78),Z812,Z812⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5778,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2636,(R Z7303 u16 16),Z2636,Z2636⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4044,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1100,Z5252,Z1100,Z1100⟩,⟨(R u104 Z2082 104),Z6374,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u90 Z2979 90),Z7571,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z300,(R (R Z4536 u29 29) u93 93),Z300,Z300⟩,⟨(R Z1227 u56 56),Z5389,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u107 Z2274 107),(R (R Z6792 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3211⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4811,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R (R Z1544 u26 26) u29 29),(R (R Z5711 u29 29) u93 93),(R (R Z1544 u26 26) u29 29),(R (R Z1544 u26 26) u29 29)⟩,⟨(R u113 Z2507 113),Z7002,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3531⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5129 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1774,Z5854,Z1774,Z1774⟩,⟨(R u49 Z2693 49),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4172 u78 78),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1119,Z5271,Z1119,Z1119⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6522,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3011 43),(R (R Z7629 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z352 u87 87),Z4569,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1283 90),(R (R Z5454 u29 29) u93 93),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 Z2316 109),(R (R Z6862 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3326⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4859,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1591,(R (R Z5731 u29 29) u93 93),Z1591,Z1591⟩,⟨(R u49 Z2526 49),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3609⟩,⟨⟨(R u23 Z954 23),(R (R (R Z5147 u29 29) u78 78) u93 93),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R Z1858 u40 40),Z6018,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u120 Z2764 120),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,(R Z5172 u78 78),Z1018,Z1018⟩,⟨(R Z1966 u40 40),Z6174,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u120 Z2819 120),(R (R Z7433 u64 64) u128 128),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4306,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1151 23),Z5306,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u43 Z2223 43),Z6646,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u92 Z3093 92),(R (R Z7684 u64 64) u128 128),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u104 Z389 104),Z4729,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R Z1381 u28 28),(R (R Z5657 u29 29) u93 93),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2360 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3433⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5062 u29 29) u78 78) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1652 92),Z5759,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u49 Z2578 49),Z7230,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4002,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,Z5210,Z1042,Z1042⟩,⟨(R Z2018 u40 40),Z6294,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2947,Z7492,Z2947,Z2947⟩⟩,⟨⟨Z272,(R (R Z4517 u29 29) u93 93),Z272,Z272⟩,⟨(R u23 Z1168 23),(R (R Z5370 u29 29) u93 93),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2245 43),(R (R Z6747 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3180 u64 64)⟩,⟨⟨Z459,Z4774,Z459,Z459⟩,⟨(R u92 Z1448 92),Z5691,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6964,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3465⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z5083 u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5794,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2649 u56 56),(R Z7311 u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4142 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1104,(R (R Z5258 u29 29) u93 93),Z1104,Z1104⟩,⟨(R u120 (R u104 Z2087 104) 120),Z6394,(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨(R u90 Z2985 90),(R (R Z7577 u64 64) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4544 u29 29) u93 93),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u120 Z1242 120),Z5403,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u45 Z2300 45),Z6797,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u43 Z525 43),Z4841,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1560,(R (R Z5716 u29 29) u93 93),Z1560,Z1560⟩,⟨(R u113 Z2511 113),Z7009,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3553⟩,⟨⟨Z906,(R Z5133 u78 78),Z906,Z906⟩,⟨Z1780,Z5872,Z1780,Z1780⟩,⟨(R u113 Z2725 113),(R Z7340 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3767⟩⟩,⟨⟨⟨Z186,(R Z4188 u78 78),Z186,Z186⟩,⟨Z1126,Z5276,Z1126,Z1126⟩,⟨Z2155,Z6574,Z2155,Z2155⟩,⟨(R u107 Z3028 107),Z7653,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z359,Z4580,Z359,Z359⟩,⟨(R u92 (R u90 Z1335 90) 92),(R (R Z5458 u29 29) u93 93),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u109 Z2325 109),(R Z6885 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3352⟩,⟨⟨(R u45 Z627 45),Z4867,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1605,(R (R Z5736 u29 29) u93 93),Z1605,Z1605⟩,⟨(R u49 Z2530 49),Z7110,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3616⟩,⟨⟨(R Z985 u87 87),(R Z5151 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u104 Z1876 104),Z6066,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u120 Z2773 120),Z7400,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1023 92),(R Z5178 u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1976,Z6198,Z1976,Z1976⟩,⟨(R u120 (R u104 Z2869 104) 120),Z7453,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z249,Z4340,Z249,Z249⟩,⟨(R u23 Z1155 23),(R (R Z5352 u29 29) u93 93),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u107 Z2227 107),Z6682,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3108 45),Z7771,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z393,(R Z4753 u78 78),Z393,Z393⟩,⟨(R Z1385 u28 28),(R (R Z5662 u29 29) u93 93),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6937,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3439⟩,⟨⟨Z762,(R Z5066 u78 78),Z762,Z762⟩,⟨Z1659,Z5763,Z1659,Z1659⟩,⟨(R u113 Z2602 113),Z7261,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4007 u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1091 u87 87),Z5215,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u104 Z2032 104),Z6322,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2958,Z7507,Z2958,Z2958⟩⟩,⟨⟨Z285,(R (R Z4528 u29 29) u93 93),Z285,Z285⟩,⟨(R u23 Z1204 23),Z5374,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6766 u16 16),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3201⟩,⟨⟨(R u12 Z470 12),(R (R Z4788 u29 29) u93 93),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u92 Z1457 92),Z5699,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u49 Z2491 49),Z6973,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3491⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R (R Z5091 u29 29) u78 78) u93 93),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1748,Z5816,Z1748,Z1748⟩,⟨(R u120 Z2660 120),(R Z7320 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4147 u29 29) u78 78) u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,(R (R Z5262 u29 29) u93 93),Z1108,Z1108⟩,⟨(R u120 (R u104 Z2091 104) 120),Z6466,(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,⟨Z2989,Z7598,Z2989,Z2989⟩⟩,⟨⟨Z328,(R (R Z4548 u29 29) u93 93),Z328,Z328⟩,⟨(R u120 Z1246 120),Z5411,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u45 Z2307 45),Z6810,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u107 Z554 107),(R (R Z4850 u29 29) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u23 Z1577 23),(R (R Z5722 u29 29) u93 93),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2517 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3561⟩,⟨⟨(R u90 Z923 90),(R (R (R Z5138 u29 29) u78 78) u93 93),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1807,Z5974,Z1807,Z1807⟩,⟨Z2742,(R Z7363 u16 16),Z2742,Z2742⟩,Z3793⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4216,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1131,Z5283,Z1131,Z1131⟩,⟨Z2178,Z6594,Z2178,Z2178⟩,⟨(R u107 Z3037 107),Z7658,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4602,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u92 (R u90 Z1345 90) 92),(R (R Z5463 u29 29) u93 93),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R u45 Z2330 45),Z6905,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3373⟩,⟨⟨(R u109 Z659 109),Z4875,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5741 u29 29) u93 93),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2550 113),Z7149,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩,⟨⟨Z990,(R Z5156 u78 78),Z990,Z990⟩,⟨Z1887,Z6102,Z1887,Z1887⟩,⟨Z2778,Z7414,Z2778,Z2778⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28925 ok28925)
