import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s37722 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139105067245805) (lf 1153051258388316202) (lf 57349)) (node (lf 88859811120685952419553314) (lf 1597492) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140200551833759) (lf 11677417518) (lf 140200551833759) (lf 140200551833759)) (node (lf 876647) (lf 8560036922513145774088) (lf 876647) (lf 876647))) (node (node (lf 110510650499207) (lf 3293453) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403964941) (lf 9664659472) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455598217) (lf 1144019866924613690) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 801734195516096524) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1140973581) (lf 3490121) (lf 1140973581) (lf 1140973581)) (node (lf 7583670313) (lf 927828389891833886) (lf 7583670313) (lf 7583670313)) (node (lf 8781650092016033906830) (lf 116009886015530) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298226494919463764140) (lf 8707601874500905631764) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14563877013) (lf 3219847) (lf 14563877013) (lf 14563877013)) (node (lf 105565331456152) (lf 8855301938875533361192) (lf 105565331456152) (lf 105565331456152)) (node (lf 1777863) (lf 140751649783858) (lf 1777863) (lf 1777863)) (node (lf 16443662515) (lf 8560136017098110894116) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1335435) (lf 9445872513899808129212) (lf 1153035865762168882) (lf 1335435)) (node (lf 57727112241189) (lf 14228414548) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 9372080992216517935150) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 8707709954294892953608) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 3473695) (lf 1138699) (lf 1138699)) (node (lf 1062952877763674276) (lf 95667712540696) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772262603) (lf 116561118134336) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 936852081955274764) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13959831694) (lf 3473749) (lf 13959831694) (lf 13959831694)) (node (lf 63225878454323) (lf 86869472133150) (lf 63225878454323) (lf 63225878454323)) (node (lf 114912858316945) (lf 122608163454988) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735783) (lf 8707664924895688933396) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 4228112399) (lf 89619861766160) (lf 4228112399) (lf 4228112399)) (node (lf 33539064504365) (lf 9372026945722454507560) (lf 33539064504365) (lf 33539064504365)) (node (lf 5973385241) (lf 140751649882174) (lf 5973385241) (lf 5973385241)) (node (lf 139104664461525) (lf 1153052357497307172) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10000343173) (lf 140204578824383) (lf 1153035866433257532) (lf 10000343173)) (node (lf 128104447385737) (lf 83572547584016) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377182341) (lf 1080973869248479284) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241477) (lf 9003083039456151584776) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017446539126980612) (lf 3178801) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 954846691940007960) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939107644646129676) (lf 131954818023496) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943787) (lf 140751447654412) (lf 16040943787) (lf 16040943787))) (node (node (lf 5704425477) (lf 3260771) (lf 5704425477) (lf 5704425477)) (node (lf 64325524299813) (lf 138549069316126) (lf 64325524299813) (lf 64325524299813)) (node (lf 1745107) (lf 950350791846445092) (lf 1745107) (lf 1745107)) (node (lf 9372026984762097385646) (lf 1153025968144105492) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 532505) (lf 864783498371137576) (lf 532505) (lf 532505)) (node (lf 138551351550124) (lf 1144008871808237612) (lf 138551351550124) (lf 138551351550124)) (node (lf 1827037) (lf 140753462091886) (lf 1827037) (lf 1827037)) (node (lf 17114783927) (lf 8707709970787567370278) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 8707800059272789360708) (lf 11208351879)) (node (lf 129204361715851) (lf 9664102416) (lf 129204361715851) (lf 129204361715851)) (node (lf 8486430125394151096454) (lf 12214288438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 140747420631052) (lf 16040927463) (lf 16040927463))) (node (node (lf 113811198713999) (lf 3359035) (lf 113811198713999) (lf 113811198713999)) (node (lf 1071961176664260774) (lf 9371702681051725103134) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100948774286038799349235726) (lf 139651802185806) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639757) (lf 7010609502809062080526) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10268893331) (lf 3375473) (lf 10268893331) (lf 10268893331)) (node (lf 12282388631) (lf 900812289283096616) (lf 12282388631) (lf 12282388631)) (node (lf 9002984002601856041108) (lf 140751649685542) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074449) (lf 1153012775078117412) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88255274378863047984037892) (lf 94568939716652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705591) (lf 8855355984270085161004) (lf 69823216705591) (lf 69823216705591)) (node (lf 761941) (lf 1152999579059339272) (lf 761941) (lf 761941)) (node (lf 16980599027) (lf 7010609518202224869418) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 155659) (lf 141304224719069) (lf 7231970451485188653106) (lf 155659)) (node (lf 100616656707719) (lf 12214362166) (lf 100616656707719) (lf 100616656707719)) (node (lf 1144019871287656606) (lf 8855301942174068244526) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892581) (lf 7674611221371986198536) (lf 1892581) (lf 1892581))) (node (node (lf 92918464454789) (lf 3424537) (lf 92918464454789) (lf 92918464454789)) (node (lf 4094009357) (lf 9298239956233342550032) (lf 4094009357) (lf 4094009357)) (node (lf 128107132035209) (lf 13825065018) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487591464) (lf 1044928579017981964) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5435957263) (lf 3457357) (lf 5435957263) (lf 5435957263)) (node (lf 7583834153) (lf 819741997492781086) (lf 7583834153) (lf 7583834153)) (node (lf 44535523155985) (lf 950352988990685192) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856897103) (lf 6567788569145960087572) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 253979) (lf 3441021) (lf 253979) (lf 253979)) (node (lf 33539064487979) (lf 109962437656616) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023635) (lf 1062952873400885308) (lf 2023635) (lf 2023635)) (node (lf 2007157) (lf 8707718976887310499876) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7158066364012550996100) (lf 14093884496544902529118) (lf 1153055656971763762) (lf 7158066364012550996100)) (node (lf 2751766537) (lf 16107724912) (lf 2751766537) (lf 2751766537)) (node (lf 1613893) (lf 1144014369366392884) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1153025967338799112) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885804043) (lf 3227941) (lf 2885804043) (lf 2885804043)) (node (lf 129754989961380) (lf 819738703118647320) (lf 129754989961380) (lf 129754989961380)) (node (lf 15772246155) (lf 12885884992) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 1098981670956531724) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 3424599) (lf 10134659219) (lf 10134659219)) (node (lf 133602945163411) (lf 7822284265248361283614) (lf 133602945163411) (lf 133602945163411)) (node (lf 132505178579145) (lf 17181696012) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735727) (lf 7231970434992514236436) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 105014032031887) (lf 756694357796782104) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860077) (lf 7527055302971760164908) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564368585) (lf 140752455336016) (lf 14564368585) (lf 14564368585)) (node (lf 134706416615636) (lf 8560054953404329705510) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13221666949) (lf 9445881521099197104318) (lf 9003074060844199149628) (lf 13221666949)) (node (lf 32438747504683) (lf 6420223621556246741008) (lf 32438747504683) (lf 32438747504683)) (node (lf 8412670170696942895236) (lf 13690830900) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 801718802353078284) (lf 15906676901) (lf 15906676901))) (node (node (lf 81604190059559036492267526) (lf 3326257) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61026049777679) (lf 138548666662936) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960662733) (lf 113263388508236) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 1099008059235991564) (lf 1941613) (lf 1941613))) (node (node (lf 83572884127876) (lf 3211625) (lf 83572884127876) (lf 83572884127876)) (node (lf 11363716799950764785684) (lf 7527046293573482151976) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1744981) (lf 950362886474530852) (lf 1744981) (lf 1744981)) (node (lf 7584211053) (lf 8781695095570539806740) (lf 7584211053) (lf 7584211053))) (node (node (lf 352291) (lf 107213926858796) (lf 352291) (lf 352291)) (node (lf 35738356244535) (lf 927836086473277484) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810587) (lf 747672307484426248) (lf 1810587) (lf 1810587)) (node (lf 1693419988264583272) (lf 1153025969352065062) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 7305658333200028598407) (lf 3293443) (lf 1153049061915164752) (lf 7305658333200028598407)) (node (lf 1053936882281627786) (lf 105562780467216) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729259970569) (lf 105565330604086) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 846766893925957644) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911367) (lf 3522875) (lf 96217938911367) (lf 96217938911367)) (node (lf 3154485289) (lf 94568603549726) (lf 3154485289) (lf 3154485289)) (node (lf 131405666967755) (lf 14228062292) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057823917) (lf 8781496933888400261134) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671546515) (lf 3482023) (lf 10671546515) (lf 10671546515)) (node (lf 16577454263) (lf 92367030222888) (lf 16577454263) (lf 16577454263)) (node (lf 729159) (lf 950363986388828202) (lf 729159) (lf 729159)) (node (lf 141303419347153) (lf 8707628904894762926116) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 125905692598437) (lf 95662008336430) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638307647519) (lf 11543707692) (lf 34638307647519) (lf 34638307647519)) (node (lf 14832804045) (lf 9002677715489687502856) (lf 14832804045) (lf 14832804045)) (node (lf 1144052860663513322) (lf 8781496949281563050026) (lf 1144052860663513322) (lf 1144052860663513322))))) (node (node (node (node (lf 1204357) (lf 141304224522429) (lf 8781496953679609561138) (lf 1204357)) (node (lf 6715398561535624495238) (lf 12885426211) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362592317) (lf 113261375242286) (lf 4362592317) (lf 4362592317)) (node (lf 1876131) (lf 7231925392399170682888) (lf 1876131) (lf 1876131))) (node (node (lf 110511187435657) (lf 3391773) (lf 110511187435657) (lf 110511187435657)) (node (lf 59927477723173) (lf 7379409281792660979736) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560226109437932765320) (lf 16912449594) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608430249) (lf 140748897206284) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5435957261) (lf 3408207) (lf 5435957261) (lf 5435957261)) (node (lf 11216124835161132335144) (lf 100066161770526) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 62127843418185) (lf 140751649439752) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438324303) (lf 1153012774004375572) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671579275) (lf 3383707) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124558541550665754) (lf 113260972589096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826967) (lf 140750105501756) (lf 1826967) (lf 1826967)) (node (lf 68727597867109) (lf 1153029267752779812) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 2483101701) (lf 115457101795695841518534718) (lf 9002866895261339729980) (lf 2483101701)) (node (lf 11342766245) (lf 1597560) (lf 11342766245) (lf 11342766245)) (node (lf 97926681115941660810297348) (lf 8053538868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 8707800026287440527368) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476885643) (lf 3211559) (lf 11476885643) (lf 11476885643)) (node (lf 3154468879) (lf 109961363914776) (lf 3154468879) (lf 3154468879)) (node (lf 59928820162629) (lf 9372026958916594040896) (lf 59928820162629) (lf 59928820162629)) (node (lf 8255266859) (lf 1071961172301299724) (lf 8255266859) (lf 8255266859))) (node (node (lf 12013756563) (lf 3391835) (lf 12013756563) (lf 12013756563)) (node (lf 133052920774802) (lf 109961766567966) (lf 133052920774802) (lf 133052920774802)) (node (lf 1080978823360118984) (lf 950352989795991572) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 140203773452495) (lf 8781496937186935144468) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 999903581552459918) (lf 10201096216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575917) (lf 94561892728876) (lf 4362575917) (lf 4362575917)) (node (lf 761931) (lf 140753059340392) (lf 761931) (lf 761931)) (node (lf 8121147507) (lf 7010564480006927826982) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 1006706695) (lf 141304359002305) (lf 9003056047545201262654) (lf 1006706695)) (node (lf 58827831894059) (lf 7527046280379342618640) (lf 58827831894059) (lf 58827831894059)) (node (lf 4899528711) (lf 16107044916) (lf 4899528711) (lf 4899528711)) (node (lf 9003074085041038983332) (lf 140747017928716) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 87420906365067) (lf 3424565) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015105904783) (lf 756691602306826270) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062970472298815690) (lf 13691191372) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68726792233005) (lf 9002677718788222386190) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 116558232961156) (lf 3178861) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638307680279) (lf 783718698031890472) (lf 34638307680279) (lf 34638307680279)) (node (lf 102762974726248130400632852) (lf 1044957720103157796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194665) (lf 9003074038853966594068) (lf 7584194665) (lf 7584194665))) (node (node (lf 1466531) (lf 900814494413422636) (lf 1466531) (lf 1466531)) (node (lf 35738356211759) (lf 7527136367765052981292) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056403) (lf 936823494652559368) (lf 2056403) (lf 2056403)) (node (lf 1693419988130267224) (lf 1153051258119880742) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 40134926016521) (lf 3178761) (lf 1153051262549065832) (lf 40134926016521)) (node (lf 4094009387) (lf 8855337954478412857360) (lf 4094009387) (lf 4094009387)) (node (lf 99135754527523827993837576) (lf 113261912113206) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15503777959) (lf 1098968476816801804) (lf 15503777959) (lf 15503777959))) (node (node (lf 6420178585566483398790) (lf 3195205) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362461225) (lf 783713200473751582) (lf 4362461225) (lf 4362461225)) (node (lf 131405532717255) (lf 9298239993616737894484) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127590605) (lf 8781713106670514438158) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12282159239) (lf 3252619) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 819747499211669544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974931) (lf 1062965521945559082) (lf 974931) (lf 974931)) (node (lf 1153054011731837136) (lf 7010564478907416199204) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1026915284316102818) (lf 13087653934) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691372719) (lf 819750793317351470) (lf 106115691372719) (lf 106115691372719)) (node (lf 778319) (lf 7674584199774221926408) (lf 778319) (lf 778319)) (node (lf 14020088513050675347516) (lf 9002866885365735079978) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1204359) (lf 139104127525053) (lf 8707718984583891894322) (lf 1204359)) (node (lf 8486322024707295297670) (lf 13423370312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17248559295) (lf 11677925422) (lf 17248559295) (lf 17248559295)) (node (lf 1892515) (lf 7010609499510527197192) (lf 1892515) (lf 1892515))) (node (node (lf 7379454313395251101828) (lf 3522845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739125925) (lf 7822176175558769311768) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 900825486644019264) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 1098976173398310924) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114908697059465) (lf 3293521) (lf 114908697059465) (lf 114908697059465)) (node (lf 11216124835160998084624) (lf 9371765731446508404766) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 12396716465226540187664) (lf 122606552645644) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 110620845065368920025317422) (lf 8707628896098669903892) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 499725) (lf 3506559) (lf 499725) (lf 499725)) (node (lf 35738222026805) (lf 131952670539816) (lf 35738222026805) (lf 35738222026805)) (node (lf 9076798002143725928598) (lf 1044957721847988286) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528305913909) (lf 9003056033251550101540) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 4630618117) (lf 141304358953151) (lf 8707746011679214305340) (lf 4630618117)) (node (lf 15637749927) (lf 17047249022) (lf 15637749927) (lf 15637749927)) (node (lf 125908377215173) (lf 1080969471201902644) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 9003056017858387312648) (lf 7852564517) (lf 7852564517))) (node (node (lf 3020038157) (lf 3162411) (lf 3020038157) (lf 3020038157)) (node (lf 7449468967) (lf 9298077831044803428376) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939109294114947140) (lf 8855355999663247949896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 1062957271447273484) (lf 15906726091) (lf 15906726091))) (node (node (lf 3556974613) (lf 3514795) (lf 3556974613) (lf 3556974613)) (node (lf 29140480991253) (lf 113260301500446) (lf 29140480991253) (lf 29140480991253)) (node (lf 1080978823225868432) (lf 1098994317488193556) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9372026984762366017742) (lf 8560145015501272629268) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 253969) (lf 89620801290270) (lf 253969) (lf 253969)) (node (lf 8389107765) (lf 954857684640104492) (lf 8389107765) (lf 8389107765)) (node (lf 1007699) (lf 140753327775852) (lf 1007699) (lf 1007699)) (node (lf 8523800631) (lf 1153019372282200102) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4765048839) (lf 1157564759124345024) (lf 9003083069142965534782) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 783705503892357136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13490512007) (lf 131949449314356) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 801722100888010764) (lf 7047274567) (lf 7047274567))) (node (node (lf 96216999387271) (lf 3408183) (lf 96216999387271) (lf 96216999387271)) (node (lf 131404458746023) (lf 7379454321087469649950) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028331806795) (lf 116562057658446) (lf 61028331806795) (lf 61028331806795)) (node (lf 110016824881924623630434348) (lf 6936741461720796839950) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 3691192343) (lf 3342701) (lf 3691192343) (lf 3691192343)) (node (lf 11437512780695877238806) (lf 8855220874082240544808) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 134704470204565) (lf 140752454975524) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 6567788577942053109796) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 55528894308389) (lf 954857689941966892) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823350956079) (lf 109962706092076) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056347) (lf 6272532570977943535624) (lf 2056347) (lf 2056347)) (node (lf 8523833403) (lf 7010564482205951082538) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 79791760605869320014209030) (lf 3326217) (lf 1153055660864077932) (lf 79791760605869320014209030)) (node (lf 24741897609229) (lf 113259361976336) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 138550679928886) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500755017) (lf 936839987327189004) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7600842271574581174406) (lf 3375433) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 7583834159) (lf 9371729702649489375262) (lf 7583834159) (lf 7583834159)) (node (lf 8781650092566125297862) (lf 16912449656) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007368016167116) (lf 6567779561946705330196) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10330573011789929414664) (lf 3449251) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953395353) (lf 11274764328) (lf 12953395353) (lf 12953395353)) (node (lf 974871) (lf 140752455024682) (lf 974871) (lf 974871)) (node (lf 7852679219) (lf 1153019372147982372) (lf 7852679219) (lf 7852679219))) (node (node (lf 1368103) (lf 13086703668) (lf 1368103) (lf 1368103)) (node (lf 140200686117039) (lf 819750793585803310) (lf 140200686117039) (lf 140200686117039)) (node (lf 2089183) (lf 6272640657369000624136) (lf 2089183) (lf 2089183)) (node (lf 14020088509751603462204) (lf 1153035865225297962) (lf 14020088509751603462204) (lf 14020088509751603462204)))))) (node (node (node (node (node (lf 90117) (lf 139105067245757) (lf 9003083058147849257002) (lf 90117)) (node (lf 88859811084653856798556166) (lf 131948912074804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551768223) (lf 95665565155374) (lf 140200551768223) (lf 140200551768223)) (node (lf 942187) (lf 1153012773199069192) (lf 942187) (lf 942187))) (node (node (lf 110511187370119) (lf 3326221) (lf 110511187370119) (lf 110511187370119)) (node (lf 4094009381) (lf 138548129792016) (lf 4094009381) (lf 4094009381)) (node (lf 128107668906181) (lf 13422362682) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500509225) (lf 846770192460890124) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1140973577) (lf 3375437) (lf 1140973577) (lf 1140973577)) (node (lf 7583834157) (lf 10603626526) (lf 7583834157) (lf 7583834157)) (node (lf 1712209) (lf 950349690455752712) (lf 1712209) (lf 1712209)) (node (lf 9298240007367613317292) (lf 8781388850795878055956) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14563877001) (lf 3375485) (lf 14563877001) (lf 14563877001)) (node (lf 12886278296) (lf 864783495485456424) (lf 12886278296) (lf 12886278296)) (node (lf 2023641) (lf 140752455090226) (lf 2023641) (lf 2023641)) (node (lf 16577880243) (lf 8707709969688055742500) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597579) (lf 9335178535360133824700) (lf 1153049059901898802) (lf 1597579)) (node (lf 2751782921) (lf 14227767363) (lf 2751782921) (lf 2751782921)) (node (lf 1614019) (lf 100059450884148) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1153024867827154952) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 3490079) (lf 1006739467) (lf 1006739467)) (node (lf 129753983303844) (lf 10200973336) (lf 129753983303844) (lf 129753983303844)) (node (lf 13758980235) (lf 954868682172563520) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110232232) (lf 1044938474622779404) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 114358941237384) (lf 3490133) (lf 114358941237384) (lf 114358941237384)) (node (lf 32439284424723) (lf 1144001175226892318) (lf 32439284424723) (lf 32439284424723)) (node (lf 132505178595529) (lf 129756532932620) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192058063) (lf 9002812830075578630164) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 86441664369572064459407374) (lf 107212047810576) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094124085) (lf 783720896652492844) (lf 4094124085) (lf 4094124085)) (node (lf 8120901705) (lf 140752455188542) (lf 8120901705) (lf 8120901705)) (node (lf 1135041812513980628) (lf 1153055656032239652) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 11074084997) (lf 140204310388927) (lf 8707908141265799938108) (lf 11074084997)) (node (lf 15637749897) (lf 8855121781696298680336) (lf 15637749897) (lf 15637749897)) (node (lf 8412670172896167502018) (lf 109959216431156) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 1153055654153191432) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3211569) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 9371900836136794882072) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114897932) (lf 13422755912) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250155) (lf 1062977062656868364) (lf 16846250155) (lf 16846250155))) (node (node (lf 5704687637) (lf 3309923) (lf 5704687637) (lf 5704687637)) (node (lf 64325524299797) (lf 139648580960286) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728707) (lf 1004393987374891044) (lf 1728707) (lf 1728707)) (node (lf 9372022478413690945710) (lf 8707745989688981749780) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 532497) (lf 11275624488) (lf 532497) (lf 532497)) (node (lf 16913006781) (lf 100067101294636) (lf 16913006781) (lf 16913006781)) (node (lf 1810643) (lf 140753864646772) (lf 1810643) (lf 1810643)) (node (lf 16577781943) (lf 9002857875967457067046) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355835527) (lf 3195139) (lf 1153035866970128452) (lf 13355835527)) (node (lf 783720904639398026) (lf 1080943082922737680) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1646665) (lf 1080963973643714614) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 747687700647411724) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911371) (lf 3391803) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071952929991475342) (lf 774706000816341022) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364644900102929465358) (lf 1135020364117508174) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 7674692289463813898254) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671562903) (lf 3408241) (lf 10671562903) (lf 10671562903)) (node (lf 16577388723) (lf 954855485616848936) (lf 16577388723) (lf 16577388723)) (node (lf 9003002017000365523092) (lf 140752454991910) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363537) (lf 6567806592340562624548) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 88255274414891845003001860) (lf 107213927415852) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638576082975) (lf 113261241024556) (lf 34638576082975) (lf 34638576082975)) (node (lf 8389369933) (lf 7231790284410349322248) (lf 8389369933) (lf 8389369933)) (node (lf 16980599019) (lf 7231970447087142141994) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224719037) (lf 7674692309255023198258) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 13087719478) (lf 127005875314855) (lf 127005875314855)) (node (lf 1144019871287591070) (lf 9371810776238875213870) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1925349) (lf 8707628889501600137224) (lf 1925349) (lf 1925349))) (node (node (lf 110510650499205) (lf 3490073) (lf 110510650499205) (lf 110510650499205)) (node (lf 7315365933) (lf 6198817661073102192664) (lf 7315365933) (lf 7315365933)) (node (lf 128107668906121) (lf 14227767354) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205353373736) (lf 1062942977795899404) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1140957193) (lf 3490125) (lf 1140957193) (lf 1140957193)) (node (lf 7583637521) (lf 7084369466302363254814) (lf 7583637521) (lf 7583637521)) (node (lf 62127843434569) (lf 1044951121154342920) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574799) (lf 6936723450620822208532) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 483355) (lf 3506557) (lf 483355) (lf 483355)) (node (lf 34638576115755) (lf 7822338313941447966760) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728663) (lf 1062965523153518652) (lf 1728663) (lf 1728663)) (node (lf 68727597867123) (lf 9002866882067200196644) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 1089541) (lf 14093884496544902398014) (lf 8560145037491505184828) (lf 1089541)) (node (lf 7046766629) (lf 983075) (lf 7046766629) (lf 7046766629)) (node (lf 46734412161093) (lf 105557411708980) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 7674728314962298044424) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403045515) (lf 3309861) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 954846689523875864) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 138551351017536) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742795) (lf 140750105313292) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403094675) (lf 3473751) (lf 10403094675) (lf 10403094675)) (node (lf 100067571941522) (lf 105563719991326) (lf 100067571941522) (lf 100067571941522)) (node (lf 114912724066449) (lf 950352989393338382) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507191861423) (lf 7674692292762348781588) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 105014031999119) (lf 89620398637080) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107771) (lf 95669054717996) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 1062977069569114216) (lf 14564368537) (lf 14564368537)) (node (lf 1135041812513980628) (lf 8707628905994274553894) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13221798021) (lf 9445881518900173848766) (lf 1153051259596275772) (lf 13221798021)) (node (lf 32438613270539) (lf 7084306408210998558736) (lf 32438613270539) (lf 32438613270539)) (node (lf 8412670172895966150788) (lf 13825065012) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 846754799297871884) (lf 16443547845) (lf 16443547845))) (node (node (lf 81605370723237347941498886) (lf 3195187) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105904807) (lf 139648178307096) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854109071898132676) (lf 8855365009061525962828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930637) (lf 140753326931980) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 954846693886673028) (lf 3228009) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11363716799950764670996) (lf 94569274638376) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 64327135043605) (lf 1004406082002976804) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211049) (lf 9003056024455457079316) (lf 7584211049) (lf 7584211049))) (node (node (lf 1351843) (lf 819749701120606252) (lf 1351843) (lf 1351843)) (node (lf 35738356244527) (lf 11543199788) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827019) (lf 765686706262343688) (lf 1827019) (lf 1827019)) (node (lf 1693419988264583256) (lf 8560226090190170095654) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1122313) (lf 3350935) (lf 1153051260938453072) (lf 1122313)) (node (lf 1053937981793255562) (lf 8855301925681393827856) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 57729796874249) (lf 9371810780636921724982) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 855774093314916364) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124955783) (lf 3350935) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362461229) (lf 9371720695450234617886) (lf 4362461229) (lf 4362461229)) (node (lf 131405666967751) (lf 138552693194836) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091597) (lf 1153024868229808142) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12282159251) (lf 3506545) (lf 12282159251) (lf 12282159251)) (node (lf 12282290327) (lf 1134999473396023336) (lf 12282290327) (lf 12282290327)) (node (lf 974937) (lf 950367284923760682) (lf 974937) (lf 974937)) (node (lf 141303419314385) (lf 9002776810074652622884) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 125905424130181) (lf 107214061076526) (lf 125905424130181) (lf 125905424130181)) (node (lf 69823216672815) (lf 138550008840236) (lf 69823216672815) (lf 69823216672815)) (node (lf 16980353237) (lf 1153002877594271752) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 9002857878166480322602) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335429) (lf 139104664527069) (lf 9002857882564526833714) (lf 1335429)) (node (lf 8486322024707362447522) (lf 12886237248) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 532543) (lf 9298086850338686091310) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 7674647250169005228040) (lf 1925351) (lf 1925351))) (node (node (lf 110512261177481) (lf 3440925) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926403915789) (lf 7822131139562495524888) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 17046683706) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388489) (lf 846774590507466764) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 139273) (lf 3440975) (lf 139273) (lf 139273)) (node (lf 11216124825265393434640) (lf 8855256897381701435422) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 44535388905489) (lf 140752454746120) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826438291535) (lf 6567806583544469602324) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 86871821664394) (lf 3408255) (lf 86871821664394) (lf 86871821664394)) (node (lf 94905178124558541550600218) (lf 8855364989270316662824) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 140751649865788) (lf 2023623) (lf 2023623)) (node (lf 68727597867093) (lf 8560226089090658467876) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 4630585349) (lf 141304358985975) (lf 1153025970828460092) (lf 4630585349)) (node (lf 92919941079177) (lf 16912769148) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115943859833552900) (lf 900825483422728244) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 8781587002582412951560) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3227943) (lf 13624500363) (lf 13624500363)) (node (lf 7449468971) (lf 7822338305145354944536) (lf 7449468971) (lf 7449468971)) (node (lf 44535388872717) (lf 1135012667536113728) (lf 44535388872717) (lf 44535388872717)) (node (lf 7181262891) (lf 1098982770468175884) (lf 7181262891) (lf 7181262891))) (node (node (lf 7748434236364146507923) (lf 3440987) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661834789) (lf 8855337962174994251806) (lf 33538661834789) (lf 33538661834789)) (node (lf 941365585509941392) (lf 950367283447365652) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140203773452463) (lf 9002857866071852417044) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 999903581552427150) (lf 13087473688) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8389140541) (lf 864785690750517292) (lf 8389140541) (lf 8389140541)) (node (lf 1007709) (lf 140753059438696) (lf 1007709) (lf 1007709)) (node (lf 8523817079) (lf 8560090982201348735014) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 2617319431) (lf 141304358904001) (lf 1153049060707205182) (lf 2617319431)) (node (lf 90067113590792198824411146) (lf 94567664025616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6912860231) (lf 983092) (lf 6912860231) (lf 6912860231)) (node (lf 1892455) (lf 738671705165299724) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387275) (lf 3506485) (lf 96216999387275) (lf 96216999387275)) (node (lf 131404458746027) (lf 6715371534432717832222) (lf 131404458746027) (lf 131404458746027)) (node (lf 1062970472097464516) (lf 138552156323916) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110016824881924623630630988) (lf 6272631653468280750094) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 116558434312324) (lf 3195245) (lf 116558434312324) (lf 116558434312324)) (node (lf 11437260579116744491030) (lf 7084333443002902364200) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 134704738771141) (lf 1062972118612672548) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584194641) (lf 1153051256911921172) (lf 7584194641) (lf 7584194641))) (node (node (lf 1351717) (lf 918828887084204067) (lf 1351717) (lf 1351717)) (node (lf 35738356211743) (lf 105564659515436) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728667) (lf 1044909887320064008) (lf 1728667) (lf 1728667)) (node (lf 2056315) (lf 1153052357631524902) (lf 2056315) (lf 2056315)))) (node (node (node (lf 40134926082057) (lf 3211529) (lf 1153052362060709992) (lf 40134926082057)) (node (lf 3020251149) (lf 7600977371862391160848) (lf 3020251149) (lf 3020251149)) (node (lf 99135754527527676485877768) (lf 116560447045686) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9076870068535266164902) (lf 140748494503948) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600770206283894702214) (lf 3227973) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3154452497) (lf 7084333437505344225310) (lf 3154452497) (lf 3154452497)) (node (lf 113813078204559) (lf 16107110512) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127590573) (lf 1153052356020912142) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6715326495144419672198) (lf 3375481) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953510057) (lf 9371765736944066543656) (lf 12953510057) (lf 12953510057)) (node (lf 679959) (lf 1071972721200316458) (lf 679959) (lf 679959)) (node (lf 1153054011731804368) (lf 8560090981101837107236) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 8412490009117514285188) (lf 100066497314868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691372703) (lf 95661404356654) (lf 106115691372703) (lf 106115691372703)) (node (lf 1040479) (lf 8560027915313891016712) (lf 1040479) (lf 1040479)) (node (lf 14020088513050675216444) (lf 1153025969620500522) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1335431) (lf 9445872513900345131228) (lf 8781505960878864318514) (lf 1335431)) (node (lf 1384489) (lf 13691805772) (lf 1384489) (lf 1384489)) (node (lf 17248559293) (lf 138550143057966) (lf 17248559293) (lf 17248559293)) (node (lf 1990891) (lf 7231970428395444469768) (lf 1990891) (lf 1990891))) (node (node (lf 7379454317793297612932) (lf 3359007) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304812884139) (lf 92369177608216) (lf 130304812884139) (lf 130304812884139)) (node (lf 5302231115) (lf 112163071557696) (lf 5302231115) (lf 5302231115)) (node (lf 1080992019110461640) (lf 140749434142732) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731948680) (lf 3375445) (lf 9731948680) (lf 9731948680)) (node (lf 1466419) (lf 864777994169171998) (lf 1466419) (lf 1466419)) (node (lf 12396716465226405969936) (lf 116009885581324) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 140203907735787) (lf 9002776801278559600660) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 4093812749) (lf 3539327) (lf 4093812749) (lf 4093812749)) (node (lf 35738222026797) (lf 11275272232) (lf 35738222026797) (lf 35738222026797)) (node (lf 1777753) (lf 1062953972912513086) (lf 1777753) (lf 1777753)) (node (lf 68727329169461) (lf 1153049058962374692) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2483200005) (lf 141304358887615) (lf 1153029269363392572) (lf 2483200005)) (node (lf 128104447402121) (lf 6715299469142098378768) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111478853765) (lf 105561169854516) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 1153049057083326472) (lf 6778560549) (lf 6778560549))) (node (node (lf 5167521805) (lf 3195179) (lf 5167521805) (lf 5167521805)) (node (lf 4228243471) (lf 113259898847256) (lf 4228243471) (lf 4228243471)) (node (lf 100344237589254090412032012) (lf 113263120072776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 140750642249740) (lf 15906726059) (lf 15906726059))) (node (node (lf 5704458261) (lf 3162467) (lf 5704458261) (lf 5704458261)) (node (lf 64324987412517) (lf 116558836432926) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 1098959680724262932) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017710) (lf 8707718968091217477652) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 532511) (lf 878307491057238046) (lf 532511) (lf 532511)) (node (lf 8389107757) (lf 11543150636) (lf 8389107757) (lf 8389107757)) (node (lf 1007691) (lf 140753327874156) (lf 1007691) (lf 1007691)) (node (lf 17114783987) (lf 7010609516003201613862) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 9597689991) (lf 141304291885248) (lf 1153052359242137662) (lf 9597689991)) (node (lf 96218878664843) (lf 7084333429808762830864) (lf 96218878664843) (lf 96218878664843)) (node (lf 15503843527) (lf 1135039055815114804) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 846758097832804364) (lf 7047274535) (lf 7047274535))) (node (node (lf 113809185431687) (lf 3424567) (lf 113809185431687) (lf 113809185431687)) (node (lf 131403384938639) (lf 92369580261406) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806735) (lf 131955220676686) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824868412175078228012) (lf 1153014972625010702) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3691175955) (lf 3162479) (lf 3691175955) (lf 3691175955)) (node (lf 11437512784544503480342) (lf 9371729708147047514152) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002018649834406084) (lf 950352991003951142) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363565) (lf 7674593222366639472676) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 55528894341157) (lf 954870334929666092) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823350956063) (lf 8855337969871575646252) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 6936615357632695353352) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8255332411) (lf 8707664936990316838954) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 79791760605869320014209028) (lf 3178765) (lf 1153055660998295662) (lf 79791760605869320014209028)) (node (lf 59926403964965) (lf 8855364976076177129488) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035271) (lf 139650191573046) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642341) (lf 1044926379994693644) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7600842271574514024582) (lf 3408201) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7583686673) (lf 819741997224329246) (lf 7583686673) (lf 7583686673)) (node (lf 8191291231262545068174) (lf 17046683768) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167084) (lf 6936714443421567451156) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10268893333) (lf 3473785) (lf 10268893333) (lf 10268893333)) (node (lf 12886393000) (lf 1144006672785031208) (lf 12886393000) (lf 12886393000)) (node (lf 103367511432038938879508502) (lf 846774592051052594) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 111830139851395719213236274) (lf 7010609514903689986084) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 30239724216359) (lf 426019) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200686117023) (lf 100067235512366) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826975) (lf 6936723444023752441864) (lf 1826975) (lf 1826975)) (node (lf 141304224768245) (lf 8707908131370195288106) (lf 141304224768245) (lf 141304224768245)))))) (node (node (node (node (node (lf 90119) (lf 139105067180221) (lf 1153055656434892842) (lf 90119)) (node (lf 100617059377319) (lf 12214255651) (lf 100617059377319) (lf 100617059377319)) (node (lf 864796144030826654) (lf 1144009971319914542) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 876611) (lf 6936741458422261956616) (lf 876611) (lf 876611))) (node (node (lf 110512261111943) (lf 3162383) (lf 110512261111943) (lf 110512261111943)) (node (lf 3020201997) (lf 139647641436176) (lf 3020201997) (lf 3020201997)) (node (lf 128106595131529) (lf 1080973869248479290) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820840) (lf 855777391849848844) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 44531361898505) (lf 3391821) (lf 44531361898505) (lf 44531361898505)) (node (lf 7583670289) (lf 1080950779504132126) (lf 7583670289) (lf 7583670289)) (node (lf 44535523156041) (lf 1004392885984198664) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 9002749779680795328532) (lf 1957999) (lf 1957999))) (node (node (lf 972861642219094152) (lf 3391869) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638710399027) (lf 9371810772940340330536) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777815) (lf 1004407183125233724) (lf 1777815) (lf 1777815)) (node (lf 16846315699) (lf 9002857874867945439268) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1335443) (lf 9445872510601273245884) (lf 1153051258925187122) (lf 1335443)) (node (lf 7046766631) (lf 14228676692) (lf 7046766631) (lf 7046766631)) (node (lf 1630403) (lf 12214255668) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 7674701293364533772296) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885787659) (lf 3178789) (lf 2885787659) (lf 2885787659)) (node (lf 129754989961386) (lf 7822239225953552613400) (lf 129754989961386) (lf 129754989961386)) (node (lf 15772278987) (lf 9298113881832055013440) (lf 15772278987) (lf 15772278987)) (node (lf 1080992018976014504) (lf 1062952873400696844) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 13959831688) (lf 3539285) (lf 13959831688) (lf 13959831688)) (node (lf 63225878470707) (lf 7379562407478526738462) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912858284177) (lf 134154579509260) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192058031) (lf 1153019371074240532) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87421577519247) (lf 10939924496) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860085) (lf 6715398563727063498796) (lf 68723570860085) (lf 68723570860085)) (node (lf 5973286937) (lf 1098994320709419076) (lf 5973286937) (lf 5973286937)) (node (lf 138554908754148) (lf 6567806593440074252326) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 13221568645) (lf 9445881521099734106334) (lf 1153049060572987452) (lf 13221568645)) (node (lf 1044928033423917192) (lf 9371630615761105649680) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7822338331541218279556) (lf 1135017065582231604) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 666610811518697484) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863553039) (lf 3244337) (lf 43433863553039) (lf 43433863553039)) (node (lf 61027123585067) (lf 131951596797976) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912724082885) (lf 138551887888456) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772246187) (lf 140753058463756) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235091) (lf 3342691) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 1080950780041494558) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990867) (lf 950352990869733412) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 1153029266679037972) (lf 1974385) (lf 1974385))) (node (node (lf 303139) (lf 13087604776) (lf 303139) (lf 303139)) (node (lf 16912982188) (lf 9371765739143089799212) (lf 16912982188) (lf 16912982188)) (node (lf 1810635) (lf 140753864745076) (lf 1810635) (lf 1810635)) (node (lf 1144050111280365750) (lf 1153024869840420902) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 1153049061109858372) (lf 11208417415)) (node (lf 1053937981860438178) (lf 100065222246416) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 57729796874309) (lf 100063611666486) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 765702099425329164) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955787) (lf 3440955) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071961176664260750) (lf 774706001218994206) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100949364644900102929432590) (lf 9372081009808703979598) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307900154029) (lf 8560136005003482988558) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10268893319) (lf 3441009) (lf 10268893319) (lf 10268893319)) (node (lf 12819292327) (lf 11274715176) (lf 12819292327) (lf 12819292327)) (node (lf 729171) (lf 950357389318963242) (lf 729171) (lf 729171)) (node (lf 141303419347177) (lf 6936741473815424745508) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88255274414894044026257412) (lf 1135014320024813612) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69823216705583) (lf 116559775957036) (lf 69823216705583) (lf 69823216705583)) (node (lf 761933) (lf 7674512142180183867400) (lf 761933) (lf 761933)) (node (lf 17114816755) (lf 8560136020396645777450) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1106053) (lf 141304224653533) (lf 8560136024794692288562) (lf 1106053)) (node (lf 100617059360903) (lf 1335354) (lf 100617059360903) (lf 100617059360903)) (node (lf 1144019320927797406) (lf 109962840309806) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1990885) (lf 8781415865796572561416) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370117) (lf 3522841) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315234829) (lf 6715326495137909162008) (lf 7315234829) (lf 7315234829)) (node (lf 8560262142083443769540) (lf 16107044922) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404873) (lf 1071950177184858124) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44531361882121) (lf 3539277) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583834129) (lf 7527091324072197799966) (lf 7583834129) (lf 7583834129)) (node (lf 44535523123217) (lf 1044957718224109576) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826572574767) (lf 8560036929110215540756) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3959676955) (lf 3539325) (lf 3959676955) (lf 3959676955)) (node (lf 94902964506261946789871642) (lf 112161460944936) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827015) (lf 1062972120223285308) (lf 1827015) (lf 1827015)) (node (lf 66528306159669) (lf 1153025969217847332) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 872488965) (lf 14093884496544365527102) (lf 8707718990081450033212) (lf 872488965)) (node (lf 57727112224777) (lf 1335416) (lf 57727112224777) (lf 57727112224777)) (node (lf 55531042054213) (lf 475188) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258181) (lf 1153029265873731592) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3326245) (lf 11476787339) (lf 11476787339)) (node (lf 3154468903) (lf 10201022488) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 139650862661696) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 882809985133166604) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013707411) (lf 3490135) (lf 12013707411) (lf 12013707411)) (node (lf 133053122240674) (lf 8855301933377975222302) (lf 133053122240674) (lf 133053122240674)) (node (lf 132505178579089) (lf 846754800841752590) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773485263) (lf 8560136008302017871892) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 999886538786652302) (lf 10200834072) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575925) (lf 8855220876281263800364) (lf 4362575925) (lf 4362575925)) (node (lf 14564270233) (lf 1062977070374420584) (lf 14564270233) (lf 14564270233)) (node (lf 138554908639444) (lf 1153014974235623462) (lf 138554908639444) (lf 138554908639444)))) (node (node (node (lf 882795696851320965) (lf 9408965512754617893054) (lf 1153052359107919932) (lf 882795696851320965)) (node (lf 58827831877675) (lf 92368640737296) (lf 58827831877675) (lf 58827831877675)) (node (lf 1630279) (lf 14227767348) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 855761998686830604) (lf 16443547813) (lf 16443547813))) (node (node (lf 81605370723245044590043146) (lf 3375413) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 96218744414351) (lf 9298239960631389061144) (lf 96218744414351) (lf 96218744414351)) (node (lf 990906280989769924) (lf 116561923440716) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68727060930605) (lf 140753461166092) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 116558434312338) (lf 3309929) (lf 116558434312338) (lf 116558434312338)) (node (lf 1499191) (lf 774711502937882664) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 1004407181514620964) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211025) (lf 1153049057888632852) (lf 7584211025) (lf 7584211025))) (node (node (lf 1368227) (lf 94568939208748) (lf 1368227) (lf 1368227)) (node (lf 35738356244511) (lf 94566053527596) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056415) (lf 846751500762972168) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466164312) (lf 9003056034351061729318) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 40134925950983) (lf 3514795) (lf 1153052360450097232) (lf 40134925950983)) (node (lf 1417261) (lf 7527172381168909221904) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 109963377180726) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 1044925280483049484) (lf 16040911015) (lf 16040911015))) (node (node (lf 113811198697607) (lf 3547567) (lf 113811198697607) (lf 113811198697607)) (node (lf 3154485265) (lf 783713200071098398) (lf 3154485265) (lf 3154485265)) (node (lf 114912858267791) (lf 139652204838996) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091565) (lf 1153029266276384782) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671546503) (lf 3359091) (lf 10671546503) (lf 10671546503)) (node (lf 16577388711) (lf 819747495050919976) (lf 16577388711) (lf 16577388711)) (node (lf 729111) (lf 950373881993625642) (lf 729111) (lf 729111)) (node (lf 1153054011731837160) (lf 1153014974101405732) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 125905692565637) (lf 954858789453594670) (lf 125905692565637) (lf 125905692565637)) (node (lf 69823216672799) (lf 139649520484396) (lf 69823216672799) (lf 69823216672799)) (node (lf 16980353229) (lf 6125057697579801018376) (lf 16980353229) (lf 16980353229)) (node (lf 68727329366077) (lf 1153024870108856362) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1597573) (lf 139104664527037) (lf 1153024870645727282) (lf 1597573)) (node (lf 8486285992611741450374) (lf 12885450816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 532541) (lf 116559910174766) (lf 532541) (lf 532541)) (node (lf 1990887) (lf 8707664918298619166728) (lf 1990887) (lf 1990887))) (node (node (lf 110512261243017) (lf 3473693) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477723149) (lf 86871619387416) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560262142083443769480) (lf 7822320312737077985344) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388457) (lf 855781789896425484) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5435957257) (lf 3457359) (lf 5435957257) (lf 5435957257)) (node (lf 11216124835161132335120) (lf 819742001653530654) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 62127843418129) (lf 116008409006092) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826438094895) (lf 6936741465019331723284) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 172045) (lf 3441023) (lf 172045) (lf 172045)) (node (lf 94905178115550791936065562) (lf 9371873823335123632168) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1630359) (lf 140750105600060) (lf 1630359) (lf 1630359)) (node (lf 68727597867061) (lf 8707800041680603316260) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 1409392645) (lf 141304358985967) (lf 7674728343549600366652) (lf 1409392645)) (node (lf 128104447402149) (lf 16913031292) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111747322053) (lf 954868679756480564) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 9002947931467330224136) (lf 7315693605) (lf 7315693605))) (node (node (lf 909820593553129611) (lf 3309863) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 4228243495) (lf 112160387203096) (lf 4228243495) (lf 4228243495)) (node (lf 59928820162573) (lf 7600977402648716738632) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 140750239547404) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 3490139) (lf 1220629) (lf 1220629)) (node (lf 33538661834773) (lf 900806794946347038) (lf 33538661834773) (lf 33538661834773)) (node (lf 1080978823360118928) (lf 1062965520469164052) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 131407143362735) (lf 1153024868632461332) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 8191210140077751713934) (lf 756694358199435294) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 900814488306352172) (lf 4094074925) (lf 4094074925)) (node (lf 761883) (lf 1099008065611399276) (lf 761883) (lf 761883)) (node (lf 8121147495) (lf 8707664934791293583398) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 4764803079) (lf 141304224686273) (lf 9003074061943710777406) (lf 4764803079)) (node (lf 90068884532267570048622626) (lf 783705503489703952) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13893181639) (lf 16912449588) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 747678904554258444) (lf 7449944167) (lf 7449944167))) (node (node (lf 113809185431691) (lf 3522869) (lf 113809185431691) (lf 113809185431691)) (node (lf 131403384971407) (lf 756691602709479454) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472298815684) (lf 139651667968076) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 110016824881924623630630956) (lf 6936723447322287325198) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1237015) (lf 3244397) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 7600842277067709333544) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311307415701) (lf 1098994318561935396) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584161873) (lf 1153052356423565332) (lf 7584161873) (lf 7584161873))) (node (node (lf 29140078370853) (lf 918828892922937388) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823350956087) (lf 7527172396562072010796) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056395) (lf 1062924286097981448) (lf 2056395) (lf 2056395)) (node (lf 8523849851) (lf 1153055656166457382) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 79790579942186610048679940) (lf 3227913) (lf 1153055660595642472) (lf 79790579942186610048679940)) (node (lf 7315234859) (lf 112159850332176) (lf 7315234859) (lf 7315234859)) (node (lf 114912455614661) (lf 131953610063926) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 765703198936973324) (lf 1908841) (lf 1908841))) (node (node (lf 7600842263877932630150) (lf 3293509) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583686697) (lf 95668115193886) (lf 7583686697) (lf 7583686697)) (node (lf 131405532717199) (lf 138554572243056) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307497500845) (lf 6125057704176870785044) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1253401) (lf 3408249) (lf 1253401) (lf 1253401)) (node (lf 12953510041) (lf 864783491727310888) (lf 12953510041) (lf 12953510041)) (node (lf 974919) (lf 1098994318964588586) (lf 974919) (lf 974919)) (node (lf 1153054011597586640) (lf 8707664933691781955620) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1026913085091496068) (lf 107214597963828) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 140200686117047) (lf 11677368366) (lf 140200686117047) (lf 140200686117047)) (node (lf 778271) (lf 8707601867903835865096) (lf 778271) (lf 778271)) (node (lf 14020088513050138345532) (lf 8707746001783609655338) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1597575) (lf 9445872513900345131196) (lf 1153025970157371442) (lf 1597575)) (node (lf 2751782949) (lf 13826023502) (lf 2751782949) (lf 2751782949)) (node (lf 140750441922748) (lf 139649654702126) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925315) (lf 7674692286165279014920) (lf 1925315) (lf 1925315))) (node (node (lf 7379454317793767399558) (lf 3408159) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130304812884133) (lf 7527046284777389129752) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302214667) (lf 8855355995265201438784) (lf 5302214667) (lf 5302214667)) (node (lf 1080992019110461608) (lf 855787287454646284) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 114358941237384) (lf 3391829) (lf 114358941237384) (lf 114358941237384)) (node (lf 32439284441139) (lf 954849988058759198) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858317001) (lf 116010422517772) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192090831) (lf 6936777493816350752788) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10478164998019837231116) (lf 1597475) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 4362575931) (lf 138549740404776) (lf 4362575931) (lf 4362575931)) (node (lf 5973385289) (lf 1098994320306765886) (lf 5973385289) (lf 5973385289)) (node (lf 112434676543674628493180980) (lf 9003074047650059616292) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 4630683653) (lf 140204578889967) (lf 8560226102284798001212) (lf 4630683653)) (node (lf 11342749833) (lf 684626312090026000) (lf 11342749833) (lf 11342749833)) (node (lf 125908377247941) (lf 1135012667535654964) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 9003074032256896827400) (lf 15906709733) (lf 15906709733))) (node (node (lf 5167489029) (lf 3244331) (lf 5167489029) (lf 5167489029)) (node (lf 7449600047) (lf 116558433779736) (lf 7449600047) (lf 7449600047)) (node (lf 100344827885064449117683724) (lf 8855365006862502707272) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846282987) (lf 1044949469739221004) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801155093) (lf 3195235) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412501) (lf 131951999451166) (lf 64324987412501) (lf 64324987412501)) (node (lf 696403) (lf 140751649538068) (lf 696403) (lf 696403)) (node (lf 8855513644349823500462) (lf 8781505944386189901844) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2080579601) (lf 10940039198) (lf 2080579601) (lf 2080579601)) (node (lf 139101174472877) (lf 1080958476085526572) (lf 139101174472877) (lf 139101174472877)) (node (lf 1007643) (lf 140753461166163) (lf 1007643) (lf 1007643)) (node (lf 16577880247) (lf 7674692302657953431590) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208302727) (lf 141304291786944) (lf 1153055657777070142) (lf 11208302727)) (node (lf 129204361732267) (lf 95667175669776) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893165191) (lf 138546787582004) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 855765297221763084) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938927759) (lf 3506487) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458745999) (lf 8855193846986918133790) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197523471) (lf 13825409102) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016824881924623227781164) (lf 6936777490517815869454) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 3691241495) (lf 3211631) (lf 3691241495) (lf 3691241495)) (node (lf 12819292339) (lf 819747494782468136) (lf 12819292339) (lf 12819292339)) (node (lf 8117540287063797563540) (lf 1044957720237375526) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 8560036937906308562980) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88253503491431971867082756) (lf 11544059948) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638576148527) (lf 900814491527741484) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 7010402333927667777544) (lf 6241820749) (lf 6241820749)) (node (lf 8255266875) (lf 9002812842170206535722) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 84122371432583) (lf 3195149) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538124898317) (lf 116557896908816) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912455614601) (lf 12885426234) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642313) (lf 1062940778772611084) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1187857) (lf 3424585) (lf 1187857) (lf 1187857)) (node (lf 4362444841) (lf 86865311334430) (lf 4362444841) (lf 4362444841)) (node (lf 8781650092566125297806) (lf 139654889193596) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855504637150434525356) (lf 7231862348601457147924) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268893321) (lf 3506553) (lf 10268893321) (lf 10268893321)) (node (lf 12886392984) (lf 7527136365566029725736) (lf 12886392984) (lf 12886392984)) (node (lf 1777875) (lf 950367285460631602) (lf 1777875) (lf 1777875)) (node (lf 16577896691) (lf 7231970443788607258660) (lf 16577896691) (lf 16577896691))) (node (node (lf 56628540203047) (lf 1335348) (lf 56628540203047) (lf 56628540203047)) (node (lf 105015642808479) (lf 819750797746552878) (lf 105015642808479) (lf 105015642808479)) (node (lf 843877) (lf 7010510420318724866056) (lf 843877) (lf 843877)) (node (lf 141304224768237) (lf 1153049059365027882) (lf 141304224768237) (lf 141304224768237)))))) (node (node (node (node (node (lf 548871) (lf 141304224719085) (lf 7010609522600271380530) (lf 548871)) (node (lf 96218610196615) (lf 12215148598) (lf 96218610196615) (lf 96218610196615)) (node (lf 1144019871287656622) (lf 105564793733166) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 106994141370981130044981282) (lf 7010528434717234380808) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84122371432581) (lf 3293455) (lf 84122371432581) (lf 84122371432581)) (node (lf 7315234853) (lf 1080943083460100112) (lf 7315234853) (lf 7315234853)) (node (lf 128107668971721) (lf 13690830906) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807456308923179341512744) (lf 882798990016725004) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 139279) (lf 3440973) (lf 139279) (lf 139279)) (node (lf 4362412049) (lf 86869472083998) (lf 4362412049) (lf 4362412049)) (node (lf 62127843434573) (lf 1004393985495842824) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856929871) (lf 1153011674492731412) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (node (lf 34638710399019) (lf 7822320299542938452008) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728711) (lf 1044951124644003900) (lf 1728711) (lf 1728711)) (node (lf 9224480056519836713138) (lf 1153024869706203172) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1597587) (lf 2089087) (lf 1153052358436831282) (lf 1597587)) (node (lf 57727112241161) (lf 16107462768) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663171) (lf 1080963973643681844) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 8781505937789120135176) (lf 1876069) (lf 1876069))) (node (node (lf 5033271307) (lf 3195173) (lf 5033271307) (lf 5033271307)) (node (lf 1062952877763674276) (lf 100065759117336) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13893197963) (lf 131954281152576) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 1071960072789655564) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3359063) (lf 1204243) (lf 1204243)) (node (lf 92487031319405306755432466) (lf 7527136360068471586846) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 132505178595473) (lf 17181597708) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735759) (lf 7010609506107596963860) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 105014032031895) (lf 13087408144) (lf 105014032031895) (lf 105014032031895)) (node (lf 4094124077) (lf 783720897055146028) (lf 4094124077) (lf 4094124077)) (node (lf 8120901657) (lf 140752455237700) (lf 8120901657) (lf 8120901657)) (node (lf 138554908754132) (lf 7010528451209908797478) (lf 138554908754132) (lf 138554908754132)))) (node (node (node (lf 11074183301) (lf 9445881521099733975230) (lf 8781713131959281877052) (lf 11074183301)) (node (lf 1400875) (lf 86871082516496) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 954875276826345524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 738668406630367244) (lf 15906676933) (lf 15906676933))) (node (node (lf 43433863667727) (lf 3309873) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770711055) (lf 10201530392) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323589) (lf 139651399532616) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 1071986461069115404) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108257235077) (lf 3178857) (lf 117108257235077) (lf 117108257235077)) (node (lf 11363464594523139899412) (lf 9298239963929923944478) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1728659) (lf 950357388916310052) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 8707800032884510294036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 319523) (lf 94568939159596) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 900814488306401324) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 639585914816921608) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466164312) (lf 8560145025396877279270) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 1153051260133146692) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 9664151568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 1144014369366425654) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 801730896981164044) (lf 15638257831) (lf 15638257831))) (node (node (lf 113811198697611) (lf 3506491) (lf 113811198697611) (lf 113811198697611)) (node (lf 1071961176664227982) (lf 7822194193255813709854) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644899552838074382) (lf 131955623329876) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091621) (lf 8707709957593427836942) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12282175639) (lf 3457393) (lf 12282175639) (lf 12282175639)) (node (lf 12819292311) (lf 1080956277062271016) (lf 12819292311) (lf 12819292311)) (node (lf 778329) (lf 950362886877184042) (lf 778329) (lf 778329)) (node (lf 132507057856721) (lf 7010528450110397169700) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 95119098552453) (lf 95668450787374) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823216705567) (lf 131952938975276) (lf 69823216705567) (lf 69823216705567)) (node (lf 1024093) (lf 8707529810309797806088) (lf 1024093) (lf 1024093)) (node (lf 17114816747) (lf 8707709972986590625834) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1138821) (lf 141304224653501) (lf 8707709977384637136946) (lf 1138821)) (node (lf 127005875364007) (lf 1597498) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 112161863598126) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 6936777487219280986120) (lf 1876163) (lf 1876163))) (node (node (lf 92919001391241) (lf 3375389) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538124849165) (lf 711652307900809240) (lf 33538124849165) (lf 33538124849165)) (node (lf 7969930299079227113608) (lf 983098) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404841) (lf 1098971775351734284) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 139277) (lf 3359055) (lf 139277) (lf 139277)) (node (lf 11215908652483279650832) (lf 7600878300367170224158) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 62127843434513) (lf 1098994316682887176) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856700463) (lf 9002758786880050085908) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10671579283) (lf 3359103) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550665770) (lf 8855355982071061905448) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023647) (lf 1098994320172548156) (lf 2023647) (lf 2023647)) (node (lf 64329148440629) (lf 7674728330355460833316) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 1409359877) (lf 14093884494345342271550) (lf 8781505966376422457404) (lf 1409359877)) (node (lf 7046766601) (lf 983107) (lf 7046766601) (lf 7046766601)) (node (lf 97926681079912863791333380) (lf 131948912001076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 8560226073697495678984) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3162407) (lf 13624270987) (lf 13624270987)) (node (lf 4228243499) (lf 105563317338136) (lf 4228243499) (lf 4228243499)) (node (lf 59928551710733) (lf 1080969471739166784) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960491) (lf 1062953972912341004) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013723795) (lf 3359067) (lf 12013723795) (lf 12013723795)) (node (lf 1089971177395601554) (lf 9371810767442782191646) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178546321) (lf 950349691261059092) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203773485231) (lf 8707709960891962720276) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 999903581552459926) (lf 10939990040) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723839311925) (lf 819749693805723692) (lf 68723839311925) (lf 68723839311925)) (node (lf 119311240331416) (lf 1099005866588143720) (lf 119311240331416) (lf 119311240331416)) (node (lf 2023543) (lf 6936777503711955402790) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1105927) (lf 141304359002353) (lf 1153055657642852412) (lf 1105927)) (node (lf 32438747488267) (lf 8855193839290336739344) (lf 32438747488267) (lf 32438747488267)) (node (lf 5302198343) (lf 1080980466318344244) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 936826793187459084) (lf 15369543845) (lf 15369543845))) (node (node (lf 81605370723245044590043142) (lf 3391797) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131403384971431) (lf 6420223629252828135454) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062963875027697860) (lf 131955086458956) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129722466349) (lf 140753863868428) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 954846693886673028) (lf 3342697) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307680295) (lf 6715398561528040243240) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762089264516544363790356) (lf 1044951123033391140) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695761) (lf 8781713109969049321492) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1400995) (lf 107213926907948) (lf 1400995) (lf 1400995)) (node (lf 69823350956091) (lf 1144008871808286764) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728715) (lf 855758700151930888) (lf 1728715) (lf 1728715)) (node (lf 1693419988264484952) (lf 1153049059096592422) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 22541666230281) (lf 3547567) (lf 1153055658985029712) (lf 22541666230281)) (node (lf 3020251173) (lf 7600959357463881646096) (lf 3020251173) (lf 3020251173)) (node (lf 99135164195684672269221896) (lf 112162400469046) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 1062939679260966924) (lf 16577781927) (lf 16577781927))) (node (node (lf 113811198828687) (lf 3178821) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583686701) (lf 6715398556030482104350) (lf 7583686701) (lf 7583686701)) (node (lf 131405666967695) (lf 1080980466855444564) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057627309) (lf 1153035863346249742) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12282224791) (lf 3277173) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841255) (lf 100066832859176) (lf 105015642841255) (lf 105015642841255)) (node (lf 680007) (lf 1044951123436044330) (lf 680007) (lf 680007)) (node (lf 1085498367919587536) (lf 6936777502612443775012) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 774711505958748292) (lf 11678277678) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216607263) (lf 1080958476622889004) (lf 69823216607263) (lf 69823216607263)) (node (lf 138553297895628) (lf 7231862342004387381256) (lf 138553297895628) (lf 138553297895628)) (node (lf 14020088513050675347548) (lf 8707718980185845383210) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1138823) (lf 139104664395965) (lf 8560145031993947045938) (lf 1138823)) (node (lf 8486322021408760414342) (lf 13087801408) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575613) (lf 131953073193006) (lf 12953575613) (lf 12953575613)) (node (lf 1892547) (lf 1153019370268934152) (lf 1892547) (lf 1892547))) (node (node (lf 6198790635083801870468) (lf 3490077) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 103915460059301) (lf 756688303771942936) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262142083443753096) (lf 109964048269376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 1062947375842476044) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 663569) (lf 3490127) (lf 663569) (lf 663569)) (node (lf 11216124835161132302352) (lf 9297978755151535980574) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 62127843385361) (lf 116009482878988) (lf 62127843385361) (lf 62127843385361)) (node (lf 110621361578709332567834670) (lf 7010528441314304147476) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 499733) (lf 3473791) (lf 499733) (lf 499733)) (node (lf 1548349) (lf 116559507521576) (lf 1548349) (lf 1548349)) (node (lf 2023575) (lf 140752455172156) (lf 2023575) (lf 2023575)) (node (lf 66528306044981) (lf 1153035864822644772) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 2483134469) (lf 141304358985919) (lf 8560172059089269456956) (lf 2483134469)) (node (lf 11342766217) (lf 17046986878) (lf 11342766217) (lf 11342766217)) (node (lf 112713432342661) (lf 12885426228) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 1153035862943596552) (lf 7852564549) (lf 7852564549))) (node (node (lf 5167489035) (lf 3326247) (lf 5167489035) (lf 5167489035)) (node (lf 3154436111) (lf 8855355973274968883224) (lf 3154436111) (lf 3154436111)) (node (lf 59928551661581) (lf 112163608428616) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 936856480001851404) (lf 16846266603) (lf 16846266603))) (node (node (lf 5704425491) (lf 3318163) (lf 5704425491) (lf 5704425491)) (node (lf 64325524299827) (lf 112160789856286) (lf 64325524299827) (lf 64325524299827)) (node (lf 1080978823360086160) (lf 1098959680724164628) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 140203773255855) (lf 7674701299961603538964) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 253977) (lf 774708756708950046) (lf 253977) (lf 253977)) (node (lf 68723570810925) (lf 918828887084269612) (lf 68723570810925) (lf 68723570810925)) (node (lf 680011) (lf 140753326932051) (lf 680011) (lf 680011)) (node (lf 8121147447) (lf 9002812839971183280166) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2617368583) (lf 141304291885296) (lf 1153051259730493502) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 6715398548333900709904) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503794375) (lf 17046683700) (lf 15503794375) (lf 15503794375)) (node (lf 7986815079) (lf 765693303332175884) (lf 7986815079) (lf 7986815079))) (node (node (lf 87420906365063) (lf 3359031) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015105872015) (lf 7084306415907579953182) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 1135019264605880396) (lf 1695823) (lf 1695823)) (node (lf 110016382146554406048989228) (lf 6567806580245934718990) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1677910023) (lf 3309933) (lf 1677910023) (lf 1677910023)) (node (lf 11437512784544503578646) (lf 95668786282536) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134704738771093) (lf 140751649669156) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488510992464) (lf 1153055654958497812) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 29139809902597) (lf 918828887084392492) (lf 29139809902597) (lf 29139809902597)) (node (lf 35738356146207) (lf 7822320301741961707564) (lf 35738356146207) (lf 35738356146207)) (node (lf 1663131) (lf 140746615259144) (lf 1663131) (lf 1663131)) (node (lf 8389615675) (lf 6936777505910978658346) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 79791760605864921497911300) (lf 3293449) (lf 1153052362329145452) (lf 79791760605864921497911300)) (node (lf 33538124898341) (lf 8855355968876922372112) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147973) (lf 12214796342) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642343) (lf 846767993437601804) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842271574581174410) (lf 3342661) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 4362461201) (lf 783713204634501150) (lf 4362461201) (lf 4362461201)) (node (lf 131405532684431) (lf 139654083887216) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127393965) (lf 6272631656766815633428) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1677893641) (lf 3424633) (lf 1677893641) (lf 1677893641)) (node (lf 12282306713) (lf 900812289283145768) (lf 12282306713) (lf 12282306713)) (node (lf 581655) (lf 140751649718314) (lf 581655) (lf 581655)) (node (lf 1990771) (lf 9002812838871671652388) (lf 1990771) (lf 1990771))) (node (node (lf 1026915284114751620) (lf 10939220020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691307167) (lf 1080959575597154350) (lf 106115691307167) (lf 106115691307167)) (node (lf 1827023) (lf 1153011673687425032) (lf 1827023) (lf 1827023)) (node (lf 114852565098911132447113276) (lf 1153029268155433002) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1204363) (lf 9445872513900345000124) (lf 1153029268692303922) (lf 1204363)) (node (lf 22542605918217) (lf 14227767331) (lf 22542605918217) (lf 22542605918217)) (node (lf 1597507) (lf 1135002771931463726) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 8560136001704948105224) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793767399556) (lf 3440927) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 103365704237220) (lf 94568200896536) (lf 103365704237220) (lf 103365704237220)) (node (lf 13893214411) (lf 113262583201856) (lf 13893214411) (lf 13893214411)) (node (lf 8855486620552901755048) (lf 882808885621522444) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114358941237384) (lf 3424597) (lf 114358941237384) (lf 114358941237384)) (node (lf 63225610018867) (lf 10603675678) (lf 63225610018867) (lf 63225610018867)) (node (lf 132505178595533) (lf 116011093688332) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192090799) (lf 7010564470111323176980) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302559) (lf 774708755769425936) (lf 1302559) (lf 1302559)) (node (lf 68723839311931) (lf 139649252048936) (lf 68723839311931) (lf 68723839311931)) (node (lf 8120901717) (lf 1099000917376532542) (lf 8120901717) (lf 8120901717)) (node (lf 139104664576213) (lf 1153051257985663012) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630814725) (lf 140204578889919) (lf 8707800054874742849596) (lf 4630814725)) (node (lf 15637749925) (lf 7526956208386795044880) (lf 15637749925) (lf 15637749925)) (node (lf 117111747289221) (lf 13422362676) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 1153051256106614792) (lf 16443580645) (lf 16443580645))) (node (node (lf 5167751181) (lf 3326251) (lf 5167751181) (lf 5167751181)) (node (lf 7449468943) (lf 8855392002071987912728) (lf 7449468943) (lf 7449468943)) (node (lf 100344827939109294114947084) (lf 116561655005256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 1062963868517138444) (lf 16040943819) (lf 16040943819))) (node (node (lf 3556941829) (lf 3228003) (lf 3556941829) (lf 3556941829)) (node (lf 33538661720085) (lf 10604183582) (lf 33538661720085) (lf 33538661720085)) (node (lf 942163) (lf 140752454844436) (lf 942163) (lf 942163)) (node (lf 9372026984762365821102) (lf 9002866873271107174420) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 204817) (lf 13087522846) (lf 204817) (lf 204817)) (node (lf 12886450348) (lf 94566053478444) (lf 12886450348) (lf 12886450348)) (node (lf 104576584825608356753915930) (lf 140753461993582) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783975) (lf 8560136018197622521894) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13355786375) (lf 141304157569216) (lf 8560226106682844512324) (lf 13355786375)) (node (lf 129204227498123) (lf 79168729939984) (lf 129204227498123) (lf 129204227498123)) (node (lf 15503777927) (lf 864791188308705334) (lf 15503777927) (lf 15503777927)) (node (lf 6912794663) (lf 1062930883167813644) (lf 6912794663) (lf 6912794663))) (node (node (lf 113810124972175) (lf 3522871) (lf 113810124972175) (lf 113810124972175)) (node (lf 855780147877691534) (lf 756691606870229022) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929465414) (lf 138552290541646) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091627) (lf 1153019370671587342) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3691175943) (lf 3285391) (lf 3691175943) (lf 3691175943)) (node (lf 12282388647) (lf 864783491727261736) (lf 12282388647) (lf 12282388647)) (node (lf 9003002018649834406036) (lf 140748629106726) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363561) (lf 9002758795676143108132) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 88255274414894044227608610) (lf 13087637548) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 34638576148511) (lf 112161729380396) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369941) (lf 7674485120582419595272) (lf 8389369941) (lf 8389369941)) (node (lf 17114833147) (lf 1153019372550635562) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 92918464454791) (lf 3244301) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477723179) (lf 131951059927056) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035269) (lf 1080969471201902650) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 140748628738060) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9346855575561) (lf 3457353) (lf 9346855575561) (lf 9346855575561)) (node (lf 3020234769) (lf 918821190502875166) (lf 3020234769) (lf 3020234769)) (node (lf 8781650092566125265038) (lf 1135039055815180400) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368015970476) (lf 8560027921910960783380) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10268876937) (lf 3187075) (lf 10268876937) (lf 10268876937)) (node (lf 12215189656) (lf 105564391079976) (lf 12215189656) (lf 12215189656)) (node (lf 1827033) (lf 1062965522482430002) (lf 1827033) (lf 1827033)) (node (lf 16846332147) (lf 7674692301558441803812) (lf 16846332147) (lf 16846332147))) (node (node (lf 88858040197222780681601030) (lf 548916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551833775) (lf 864786790262194222) (lf 140200551833775) (lf 140200551833775)) (node (lf 876645) (lf 7674593206973476683784) (lf 876645) (lf 876645)) (node (lf 141304224768189) (lf 9003074050948594499626) (lf 141304224768189) (lf 141304224768189)))))))
set_option maxRecDepth 524288 in
private def p37722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ae243dc23f1c5e38c43a886291c3a08c46ff865b04360d3c71286b910c222bc49d86070d4e21ec10180571bbd21ee0e580ad05a209aa35cc8c10d711de6870823f1c5e08c46ff865b21f229dc709821b1c12435c86a831f117621944588203000e1de4718862921c51de61188dff047e38bc32d821b21f207ac70490d5117621944588203000e001400088bd10ce24fc45c886114ee384c86b831f03ce07a4870829d1c3a374419a83371bca38d43bc8e2b218a156437b87ac8ef321ec31686070d4e1abc71987791c1a043c0604e0d895a436c37c47798eb638da0f5d0e1047e38bc1188dff0cb643e453b8e130436072c3bc800f002200ac02581eb008e37447158de5084218b419a833d1c3a38d47068e0921b2434c65e831f117a12b425b88671c6224fc40a86070d4e1c02706ce0d13ab38ac6e88e31099e12dc4ea4779a1c208fc71782311bfe196c87c8a771c26072c0fb86270c92193c3268e311c5638d4210877921c6275c70450ef918a0804459c8671165275e0e581f70c9e38ac3248e311ba2133c25b89d70e05438e87786ad117e2516303886b1289438687190e11c11438e87e826d0396438c6e850fd84da072c00781f721f73744324828d1c6143e687a823115b943de25684b7218a38aa87ac2ab039608c46ff90f385720adc7198ddf0d8202b413550f1884a018c27b866b08c143be3568254a1cf0d7471246b9882a0c4235bc6b70d72176a1b7ce0915ba0abc1b78e24a1af435c7044a7794ee379409680470396439c19550ed862243ae457897f1181439e1bb814894ef29dc70490e7052e43a670e819b1ba1439e0e590e70c161834198801f04d1439e0e581f7001e0044198861b04d143966e8800f0396438e1468e0d1c6129de53b90e184e6374286fc64903ed29de86c834d21be08fc717824704622b746ff821b21c219243278a771c6238ac25b8dd0a1c3438471a862b0cb60d0c70e81cb03ee0044015804b065e3744715861b084232f425684b71c621c044078e36a1c3072c326878103ee004419750df848e086c13681e9046208fc6ff8add1c5e196c86f8e310d5a18a43a88255117221844a389510d0a42843f587951c6a1e043d250df853a38741a18e3521bb1e043d290db900e38da86cc24721af086c118823f1bfe2b74717865b040222c443288bb21ab3744869c0a504e6094a868c8b1219f260445d4a6f839629ba866c4230096193c223507990762172713c4230096193c2244e0d8d7609a26fec97f1171232e4588981119537c62f484ca89ab005c13344cf89aa17142674ccb92ae220649b888097a325c44794ba98396012c32781f2915325c445449d5976e275419c8df103ee07c411f823113a638ba5a4c6c5016609a253dc7810661275e056867513aa07dc305864904ce38c416a87510ede2f824e9ca7b1bfe19d41128b49175238945db865b0556274c4ea89d7002200ac02581eb008e37443818e2b1bca18b465e8e0905aa38cc3a58be10ede1dcc35d8701101e215470e841117a132f60528cb910c222bc45c820104a60d3418e832b1c2532e64778cb5828610ca5d4c2250cb619d415589d3175238246e88703014a0b7471986af0e96095c5f088bb0ee6219420c88b117a20804207834d13aa0dec1188dff0cb629ec65a8a6f1c2532d65d48e0905562edc4e989d513ae0c7418f8a7703ee012c6e887031c56029416e862d04a638cc45e86af10ce24fc3034ba985a21c0a53dcdff13aa2ea456e82b70572377c71980ad0d82099a53bc6270c9238c4356875104aa29c636b88b912fe2542537c32b065a004430681f68e0737446ef811f0202294237fc6ff0c161c0a44dc1c900ae0b0410140f99322226a07bc0f7002e03e2536ca6f14ee29b4288850514f529be65a8a6d14e2141c5374cb5996a32e42848cbc996b14542878cb494ef145c289850d199529ce6fe907494db29cc53b850b14d9381e7038eff06863e02703c341068a3cb25eec0530cb6080a5a6cb4d0d022f726fed0790e8e41ea6fccdf905660abc7134df99c1a0af47034ddd9bba37e415a8e069bbb0ab41578dfc9bb302cc2ed4b45968a381c1588ddc968b0aec1578dd8966b189439186fc966715fc2be80ab015e176a56cc0ad0d7609aa352c6a515b22cd433f8b3295bf25ec47fc96911fd2b766ff82ad1c111a963528adf0cfa2b72352c6810d062d12351c6a50c121a8a6f9c225043a37ca865c5f72161120e16790c888ef120c23b8598a1931b0439e50c7a13e06d424bc1910051124624b85810921431621185590c96112a861c83910b9430635f86bd0bb51a2e4c3891c8d131a2c2fe8688a17f064405a50bd923e25e444950bb98ea1b2c63c50b9893612ea85bc4a70a0142d62fc8599107e176a436c86d122d42ce2fb8455093e147427d50b188aa13fa857c49f099542b61bc8adea1571e1419847418d8209aa39fc7410c261cfa854c8a312722662853c7c30c4942960c583a30721428e0588268a1431ab436a509f82d2063c0da509d85b6086284dc63f0d35426637090978de2189284ac39d07622f2a849c6e30de61892848c3c9211f0c741ab508d863a0e641a4508b8b4e1f2a844c185011e0dea843c1af031e0522842c5f119b9385671987491c61379e6f383391c29420e30f860b2103011c0fb507f825a0cba83ec1c503c1) (ReplayFast.packedGroup 6 0x9640fb4a0383d608fc7178e330e9608c46ff8a5f0ef2001c14b82991c3a38c45fb876f1ba2280c70983851c4a0b446ef811f0202298a501c00703d608fc717874b14061aa431482311bfe071c87081cb185e0e7c208893b1c4a1ddc1ae832c985f07ac11f8e2f0c52438410d8007039630e431b83730fda0cb43c08e3494bf07ac52f823f1c5e38cc3a5800718ba0a643b78c2e94bf32e452f4cbd8c921bea52fcddf000e374408f810114bd32e60e580ad05aa1d0252ac125021e29525fbc1eb047e38bc7188751046237fc0038e330ede0ae45fb4cb59ba2001c6ef811f02020adc52a4c5da1c2001c5d84c45881e0df25b5c97112a92d7e0e581f694ef43ac18b488d8396420212cc00f04d107ae0e58cb503d6011c6f2825921d121be437888c94e3072c32481f492771aa432a893a904b072c412493b8daa181c4a8897f1275209632181f483d7096470e81eb1c6a001c0e58be103ea190c3248e2f092238c43f688250eea29c45b58c450d063172538c2591c3a001c42a841516be30ec3418c32904b38c43a8800718822d9c3418c58903b20742e3882493ab199c34e444b8846112a4b7c0670b31257e4af896e8c6f1b54188836f90f6254a12cc1eb1c6a001c5f08e2b0c6e096432186491c5e38c43a88dd1099e12dc5db82971c120dbc1ccc6ad0392029425b839884b307ac71a8be11c5618dc21081cb03e207d414b829d0056011c704836f1ba238c46f281c9014a1ab425b854b04ae10cc45c897f11dd07ae0e5864d04b207ac70e829703e124f6030821490f7260446147798556072c87947038422084c00b861304d507ae32681cb03ea07ac6e846318c9a0f060e581f084b319340e581f11c12096471886ad0c9a1de41b781c917c2374471580a5096e18cc1ccca7104ad0dbe7048add05620dbc0308dde84b319340e5825903e90dbe70481cb05562b7415982150cda38ca12ccdd1053a38740f5c04703363792003c1cb10f6001c1cc83c104da09640fa801106de38d40f58a7b05320a747098e09071238721b7c399039609640fa80471bca37440158011078209b45f08e2b084221ec31b833d0686384c70e832b052e0a741b78e091c6229dc05284b704ae37f465c42599ba20f0413683990c92096470486431c5e38c43a8864d1c6a29dc0f686270c122f84715842110f6072c01c80a5096e1b5c4a8895510c2219c45c88f304ae10cc1558add0a92152c10a8de5003205421e0c399039607c43248e310c621c0a1ccc399043621ec00381cb046208fc6ff8e2f0cb624f432681f7002200ac025804714f637447158de51c26108431683351c3a27547048add071609cc7128cbd082e12dc1e088151c6127560e5864d03ee004453d8e13008e37946e8804b001e09a435d8e31051a275249ec23f1c5e0e6443d8007039638d449e8e131c2a387486983431c12420c6f2493d847e38bc31582311bfe196c1cc821b10f6001c0e58321063a0cf46f2804703ee19243278e311c5610848418e0915ba1ab410086071162260449e5083a106011c0e5826921fa275a70ac39914de0e641b983be8733086c43d8007039609b41cc8e091c2a384c118823f1bfe2b74717865b21a6387414e8dd11c62029435686290ea2256412b834d11720cb44308781128e254471a86850f2a4282869c3871c4a0d74196832b0f0204b471a83431bc938561cc8e0904da21ec003831d0712387414e8dd11c62029435689599c12086c118823f1bfe2b74717865b0402434412b439983ce09b410d887b000e0a6414b8e311c3a37441d283991c260cd487a8337063a379471a8231047e43dc6ff8e2f0cb608043148751116e1b74435c86b12b10e6643d80070732086c0e590d3025a37941a18e350f0208c411f832d1bfe38bc1a6835d1c29434e43d80070732086c0e5832b069a08c411f835d1bfe38bc70ace250cb61d4415a90ef062138364bf88ae90f7071c6ff8231039238240e5887b04b2192414c81f090f7072470481cb04da43940f7425983d61c0c43d8e34800f072c0038259196b09b487d81f08c630a346e84259800e072c12c864903e207d414e80471c3a37941a183351c6a43747094259800e2f847158421039638c40f58e350c6229dc381887b1c1232d40fa802b008e37446f280a5096e32e46fe8258996b001c0f58e350e0621ec7048a771c6218c45f08e2b0c8638bc3a88dd1014a12dc538825897c3072c025864f03e9274e3188421007212dc219879b0db51c0e0f58e351c62072c5d481f103de38ac3048643001a011c7178dd1099e37943a884b717c21c0c19e89d30ede384c1af909c94ef07ac71a8e3103961a9c35486ad1c66382443d8ba903de38ac00782671ba2133c16a84b70e0521ee0e582971c3a0cdc1a18e131bca011c09681f50c1a0cc20f5ce31039619340f881f5002200ac02580471ba238ac6f2877903d61ab470482971c3a0cd453d8e128ef338c43a287511c2a38bc35cc6610d3907ae7188633096e108436b895510ce23cc65a4007a1f229dc709821b046208fc6ff8e2f0cb643840f581e70ef20a5c14c8e1d1c620cd419b86290ea2379471a887b0d72001c2108605040638ac45790c510c212b44a886d690f7180c18f8201115e2184460895106220ebc36a46b9847e38bc71887511c3a08c46ff865b043621ec10088af10c2)) (q (ReplayFast.packedGroup 6 0x38cc5d1818f005143ce2ec881ea1df0d047bc50e986ae439e4bc88da911325e444450e58bf20fec42385d9035d438e3f387e50c4943862a287e50f0d437e06f84faa1bb15042f4855ea1b715042af50d9886a156a86bc63d0df5435624c84d2a1a715042ad49518d6a1d644a850c5825a0caa04fc5f908061ca4425409d813a003404f41278cc218f409350838e5e1ccc3124e37869a0f7c71b50818fae0e7c3f94e37865a0e9418e90069c6b1c6c39086249c6717ec1f98e3182de06ba717c19101a206b246fc8ed11bd38ae35d82669c4b26444c74e158bda1bac4104e138be61ee41f6882a9c13083c1b84dff87ba40726f2c9871309377e4c48dd10aa1247e48f87f312f2262248ec31d069123ee48e898711f537464bc891e997317cc3ea8bb3105632d64c28c5d930e264a61cc6611089228e49c88a29123261c4484bb38faa1fca5d1c191035d078601f81e095bb17a421a855c94ab01dc457c8af12fe21c2338c6710cde16624f4c6c10e75275e3e088468143073433880a0919707341bd836d0b3219c446543318c36187c0988330911724e4445495d8c9615643d649598cce07aa4a8c63d0df9252e187887b90f6229a4a3c815127f1914380493b8162176a26ac66d0d82135410c48f58c961e92160c0a90582095a465c067042922ee21084b7086522e6207837a90fb37f44524867926e23d2432c63d0dfa184c34e486388ae1252430c6630c4918163a3893a8c07116401443278842152c21842598472275212ac12d04a7074419841df838a18e41a081de83ef16a42cc41eb8c7a1a72093c7590d3d02860338216809f0124862400783d608c4003403592e2252a004c6b50df5001e0508e1d082a028470e81eb0436438412c8e091bfe2b7411f8e2f0cb600d4433886111820c3c188874b1c66001c6e882530202013c6ef82dd1c49001e0f590e10012001c5d9837314dd0286870800703ee049c0508bb283ef07ac10d90e104b238246ff8add047e38bc32d803510ce21844a88947053a38c46e887510c520e6434386d71c56118c25690cc824f0024093835d14dd049e2098e24806b096470481cb0d4e1ab43578e311c66192401a81f7008e37446f2819b1c3a38dc407875b0df5028620d8e36806b096470486af1c661ab47188605001237fc0f5823f1c5e196c56e81c904360a7470e8dd1014a094c0278e2505ba377c02b889b116225644328127025a218c01a404f83d6079c0048dff047e38bc32d80a104b22b7470481c90436072c1c390d521ae066c45d834d1bca2194096907f11621884101804f0051094e6e8825915ba001c52a40099bfe384c0f5821b04b238240e48add047e38bc32d8009117621944588201069e389444d8ddf1172218446090e104a6095416e8e330e960c4c0878dd084ab07ac12c8add1c1207246ff821b047e38bc32d8e13001222ec43288b1040600140038c3884a7096456e89d71bfe07ac10d82591c12072456e823f1c5e196c00488bb10ca22c4100834f1c4a226c6ef88b910c2230487082dd1c661d2c188840f082a0efc70e40099bfe07ac11f8e2f0cb6096456e8e0921c2086c003887d00120e241c58e1d1c4a105c1df4009839209541298603000a002410188cb064d21f612c8e0913d202946e84867839222bc45c8203000a095a3bbc98110f900d600580351bc91c5e2f6881e8143028438b8e1310ce007c007825915ba37fc70481c903d6086c0e5823f1c5e07dc32d860d04020d3419740a190ce0284007825915ba38240e490e103961dda38bc8670142003c12c8add1c12072487081cb0e2e1dde45888651176095c35690df1c611c5e050893f0eee096456e8dff1c12072487081eb0436080444d834d069e377c71280e3047e0b747178e330e961abc12b88b91176218443288c112ba1c5a433cdff03d62e8c12c8add0142219c70989e9117621944ae88b11172218446087771bfe38240e490e103d6086c100889b069a0d3c6ef8e2501c608fc16e8e2f1c661d2c35787178e2e0c44413840f0811280e4c8897293d3096470481c921c2435412b83890d5a387414e8e3090cf24fc4338e1d03d6007c12c8add1bfe38240e4821b039632d44acc2591c1207240e588b110ca22ec70a493f9bfe2e8c0f5486783d6028400f82591c120724870829d1c621ab4433834d12b1219e0e5832a8eef028400f825915ba37fc70481c921c207ac00381cb140627a411f8e2f0cb6317465c8e1d053a38c4356862904ae256445e834d10ce0cbc49f87770c0d32e662e801f04b22b7470481c9039632e470ad0d5070e439c1954cb998ba37fc0f5823f1c5e196c12c8add003e38240e4821b039622ec43288b1196b08041a6832a98bb280c050825915ba38240038e13187330e470e838917e530e60f5823f1c5e096456e8e090392438410d829d1ba238c435687510c52095c45c88611182254418980bb0dad30be1fa873a9747196c11f8e2e9407096456e89d7a1c2001c5d1477982020c3a12cd0e103d6086c0e58231047e37fc71781c70cb61de412c86c113ae0a5c70e8dd1140609ac16982d51c4a377c20880570202080c5fbc8af12fe297e460830e9407275c0f582311bfe096c0568cb493af096436081eb047e38bc87081cb04d2003c4eb425983d608fc7178e330e96438400381cb14062ef43b786490d76) (q (ReplayFast.packedGroup 6 0x1f7c42250d5a32e2112863c49b09bd427686990878092111a6f9c49f09f52f7638683eb105d2cd64bb877293230104022855c930f05c402f85989303011c2b0497f82d600a24bcc5f121a9156e2a0855a92ef1ad459a4971a2c645a24b6c16f21e925a60b790f692b717ec86349538bf6421a4a7c7b922a50e661408398928717dc87d41e18c760782381c1cf0e050b060e382c0917718cc45d44d5839e135249cc2231be523b61138bdc83ff071c0ff442f839a4272101c1c7040508060e3820084af072412b4421884210ba218c421086110ce210843283cb07140f244e18be213822a8c53d0aa1153629e854c905717cc41541a38bea068a416c5f3105920a62f98828906317cc41844e78be2139a272c5f109c9137e2f884de89c717c427141e3838a078a0eec1c503b923a647688e891ab23b446a4931927224c2496c9391259225e49c8896920324e4480487592e221d2478c98111e1229e4c088a6928326044a9490992d22422494c979125124de4bc897691a325e4468492b930e24aa482c9871209233e4c388ce8ef726443bd492f932224ba470c99111c123ae475894e91ef23ac47b4919926e2462443c937110d21de49b8876926b25fc4ad488592fe22123bdc96d0ef5181e4a086069267250c30345bf926616fa498c9350b7d24be49785be925724c42df457b925615ea494c9290af524b6496857aa357007c12950d98b5217a486c51a982c606ba417c5f3105d422e3db908aa28717ac8a14c398bf230e28bbc5ad22ed42c629190b0a29b1f7c8a64ba38bf62e8a862c1d1218924f60e6893c95b3073c56c4a7b83a229ea241c66d090542de2fb90b6a15707448554741839e1d020fac1cb03e9110e21184428893108c22447878a8a1e1a851c1cf214504ce2a3813283e7072c0f941ef839607ba10bc1cd042d08660e6821884c7073c1314215839a0852109c1cd042508460e682108ac715042b1455d8a8215722b0c5410ac112ae21384aa888b108c22244478846111a27dc5f709f51186212846084d7073c1354265839e0992134c1cf04d1099e0e7826689fb17dc27e44f98bee13e227fc5f709fd14062fb8500909b17e442648458bf22112424c5f910910cbe0e8832e86570744195432d83a20cb283fc1d120fd06ce2fd81b2835b17ec0d641af8bf606ba423c5f9108d212e2fc884aa24f0fd489350e18f7643825a4c1cf1691427e2fd909ea34f05840c241b58bf606d28d2c4570b31468e22a8525092946866ef8028836317ec0d8519fa21e1f2a8cec4011c61466e30a869ca33305641ad51438a821e848a14c398f7e30e28cbc7a10f3e38d28cac6df2215464e33186a09c5f17dc22a85989bbf17ec7174b6b8f36377a479cb6b11e5242e49c890a9bbf14f42f383b91bbd4646491898a9bbf1fcc0a18dde91f723ec236518fa23e1f328c6c0d101ae00a2891c5a70bce448a8c5c491091e18fc332869ca313024424751878f6e1f2a8c2c7b30faa179c1dc8795225a1fca8c1c9750f8d07c60e581f0a2cb2f4c8b28b4b06122f9a8c0c5a30d061f3a8bfc7e30fc218928bec5c90bb2208a47ec97911f945ee373917a913323b444c516597a645948a0517b8dbe18928b2cbd322ca070c52991798a5e45628bbc16301220612858c72b216145d60dd8ae8a2e71f7c201914ca2cb45cc42787df17a606ec8b28ae8a2e72f645a58bd317962fa45f686830b4645c63d987d9079e263e3e78973132217cc4c7882a98bb1f642f983e10f7220aa471cc5d11c545be3ec83e1214945b62fd80dd035a063c0c8911d023545ae0b185fb01ba048c0d6807d010e063c24b50d58eae137c36490d4a2d317e439388451092164c3e0840501c243ea86fc5fb08aa149486f51678f6e1f3a8b2c37b13af17ec20089d6a2c717ec39380df108a164c87d50b18bf603bc858454f8a7a153a2adc55b21b210e437e4bdb8cfe1a0c5ed5161889e11ca8afc97712f22592487c90f132225cc3e74869a1ce0d6a005c00b126e21a22afc5410bd6157a8aec0910a5e048a8adc18502ce0dea8acc0910249455e2ca8184924724e449151559322243a715c1cf1c55454e1f5913ea29b17e48a651518ada15ac1ad514f8a7a167c0a187990bc2154286cc54121b12b762a08adca29b213c394884892cf25a44b3514b8bda1bac40d51498bb6206c87c86eb0955451e2f6881aa28b19fc3e751438872156a8a0c1c1153d245e2f6882091b717cc46e88db127225e448b899509c616ec418513f83f60d6a896c7cb130b44b44c2513d8b4e179c29e813b0f26154489dd11f0f95448e29e813b224544e633e8472a26f127c2ed5135828a00a2899c72910bd44c615a8ed4a25f1e7c312512d930e25d2895c7d70f2a44a61d287f2a24f1f04881c5f910a2440a892c53d22471e4c2a851218186046a718c5c90b8238c288fc68b12e94476043807d0051446e3d98cb8a2330d5c88bc391222b2364889c98711c5384e3ea8e1291af264446b51118e5e442a501ca0311ad443e7128972a21b113c493c991124e15ea885c7bb0f7e18922afc5ab0abd44264cb891592d22452883c6eb220b14b426851038fbe211a880c7950f95423e3db908ea14b0c7485250ff8b4619f43e750fd8fc2207a87dc52709fd43e636f87e3103507c632181f0a1ef17ec1f990f500b606ca87ac5fb07e6) (ReplayFast.packedGroup 6 0x44546474aab951a0de45634a938dee134a547c79b1e652a36941837906e64a74546841908362a3c55e929d0f3217840a1913b0f6e2a9a547c139151e1e642f0913b0f6e4a1c42887a7246e31e2547cc8b02720e8c79392f9167631cc95e83dd1e3a3054195816925d12a361bc83731a6e2a3454783fb167604e43cc914f124a235458f83a306920c745884a8f86e60de469b8a8d02724a745478ac318e52a3e3cc85e1250e44ea546ca8d15561e648a78143154e249455688d525bd2a361fd8a93151a2a3c982c799229e050c1d1831d20414bfe343807725f721dc4a64d3786e60de49418d3702861e642f0929d25fe050c3cc928725f534de69b8c7315562b0e645815924e233b2555caa515862aac78fd16f11c6317269bcd3722061eec1968abd2206165c09c8b3b18e6322c95e8f1f07ba34ee97c92e9182934de3d385f9157a04e459d8c7319d6322c95e92dd0f2a179c0c592790fae3c8c69d8d371a7223442df832d065612643c29303831e176a980c49b09c54bfe89d8f570f5e440c3d352fd837e299297dd29d0bc244ea97cc1bf14f94bde3768820a5eb050c79952f38baa2122978c13902862b028dec16d23794bbe06e81b0a22b1ee418e9114a5db0c741ef9117258d4b4e3ef92d2a5d70fac79e52e987ee4b9e06e81b2a5cb160c2c290e4a46b48d43e752e385522b6414f52e1883a0fe439e52df863a0e8c1a452dd8b92171c1fd91fb25b70fec42352d987ee06ca886c5f122194b5e394876ca5ab167c8c7d18f0aa14b4e40f841722054b463eb86cb0fe94b3e3a887cea58f057496352cd8c361bf2965c4ab0bb54966063925903454b263cd8f3ea58f0f7c84749319262262a962c3dd04923fca961c26304d20b54960c7e7109941be2a89021a4f60d227cbd06f20420cec7cb52bf85aa098a95ecc8b063a31ca95dc6d10fe94ae61248f67050a3a1295bc49b12614ad61ee82491fb14ace34c852f09214ac66299279191d44b63ca912ca55f1e543c98c4ca55b1bb415452aba55609bc14282831d054aae9558e6505123d92955c27304e239a2954c6150f514a9e02392a58c9a2d7a951c3e907ba0fac59152a18092112a94fd10f0f9d4a762cf85a715794a6e33286630b314a661d0891ca52f19343d4525f8c7e497a93ec31d14c907260e4826f03c143be93e929721de405294bc33706763e1a93ecfa324fa413a46fc8df12494a562fd85f908194a4e0ac908ea50b4a1454052918b3e4a3e3cc85dd22754a362cf85dd0f321edc89d528b8856153a944d1911765467e3ca87d5233e20aa943c7b30f6e31ea942cac7037a2cfa941c37902994a062938124a4ff35646cb83331b0549f619990289337237c4cd527b9246234a93cc3a5123949de2c281aea4eb443c62e512da25a44aa874c7b718ba0f8418e90e9132949ce0ac9271863a0f843dc9115a2de44541ab50cfa19e230a89ec7b7227949be20d84171e8149b622a8523092949ae394884aa15f1bac85752698e4e46c2933c7291091054e2f686eb099505360a98011029949963c987ca8973167425c52638e1a20ba930c0ad0051497e31e881ca4bb03bc280525b8faa2daa65ec6bb1979496645084e4a4af1f641f2882aa4ab24dc8455253884e176a928c72709f1493e2cb81b4a3df0f948f7524d8f661f2a34bc6910d2e1892925c6b50c4944a63eb9128a4930b6c39e524791ee22b2398c7310e5a1892922d0db21a6206c0a392438c8e111a920c7b70f9948fe0a188faa47b064407281aca47711842cc52398fae24ba91bc3b91e6548d6496897ca46718543d2498d872223a6474898ca4631f7c2f585ab21b6465c4228597232a0614917c2430ed948b625184d2a457377c914c02901ae046a913c77f0f49489637586e7088d488e22a84f8a4430b5486451958dce465290fc49b125d48762c185970309486e375852d0ee9486622790c681c7038c0748028885f018421752178d06459a857c51f215d46e63dc91b8a39714bc8e552158c9e112a909c4290925484622a8534a41f10a42a7520d8d6a1bf2905c42924131e2486952078b261402902c401035d480e48a8997105d44ee89d8550a4031c1441447efa3221fba8ffc5f302b21ee44968999105147f626f9109105147ee2cb81aea3f3177c09e879b0aa147de2ea84d28417082c3e18672a3eb1f04200884ca3e71f548f5c7b323d547c600c81489143245445051ef8e1a20b28f6c5790f9547ae3858828a3d3011426751e7a1321284265471d8c4a129438e84f8a3cb264c6f29162a3c7169c8c249498d5218a434386d7128225228f0c7d523bf1ecc41451dd803e05228edc86d131547663ec91d78f6620aa27ad0c109ea12aa8eac45509f5474e25184cca3a3113c27051cf8b0a06d28e6c6450df5472e049812492ff05c44bf51c9900a176a8e3c9370f9d47160d885970bb22132490d10909bd12e6215854f0972242449051c391ae423a8e0c4e5221220b247dc5dd085623ec2a7496b89be1d5c436896aa37f448427051bd82d200a28ddc7b323731f5441551b78bae14028dac407036546ce3258446a363127c27c47ad8e1e13923d3c7ad0c1a1e9a43dd07d10f60c628d7c169026524ce860873c8017002c49951ad8f82211a8b4c641088d458e2f387d707561fca8a9c6c104d143ee025864f16bd43de3ef8846a1eb)))) (q (q (ReplayFast.packedGroup 6 0x37c08d41ab86f22a8c1b98c2518a61edc2d381bf14c246341e38419036e2c0c1fb83fb185a2fd462b87d90356046c09082430126140c61f835718922224625852718a23cdc33e929e91131c54227849b124220c21abcc570a5a1484628873f18961c2c33e907283570f1c0ac8a0113fa030c06b80df01a206ac0d48c4b00521c544188995132e2224873891506ae0c6c099813502f201ac09285032572139424d844f189214ac61f52b98a06138c270870f089e31442978c3ea31b0de45518a0113fa06dc5818453a46e114a6eec7df232a435246dc63d048921b610382de88a746347a44055882e0de455181b7160648dc0df8a6108360e5c1b98c2502b2314c3db8a0113fa44f402a88dd17ea21b495c80c301ae037c0688453189600a404481250a064c4c0d785850b2e4c5462b871511b60d6c0fc8ddd02ee0ab478b5315a5ba4b6c881855d21b61f9422087a4a627140c625886d140227f42e481870bb230b49898c5710924b6c2c187bb0aba10ec220843f1c6a14c2989c1590e2a1f6446d883106b6264c88982ad07254ae608d80891e91114e06884529e9348dc0d981b102da125a46ed23725d203740b681b102360644044802880ab48dc5308aa3026a0524007802b0082011c08d81250186037c06e8c4b17ea0154229886d87ba30b2229c24701ba0e5c13183bd18aa30b47a4826b0fae062c36183931092444c62b899318b901566168503072e27fc4fd818b07ba4ae45dd83bd0546315436485e71fe61f5c02a4251a216212a02ac24f04a20f740ac87b70b4e0acc156835b11b223748898de5111621b41c887f702f2139419183250f220154229800aa41f034c06c802880ff022403f8028a27b237c9078c53189a0dcc612886f227a3152988c7d70fe54c3e8719111908e4444424530b82163b02983c60d06594bae0498122a4df1a1c47588aca41f237c1bc8aa290df237c1bc886f15453d2606e80d10e813c9e121812490df237c1bc8c53253a31342f0813b1e4e21540db8b0310de264c712868b241e49ba437cf2710aa237c6268373184a056462987b70a7a0de494e886f24de3d248b98c570be6249c984844d07ee4a6406e8c3f0362113c2eb8c4b0e561402937c13b0bc2246c2a8854f037e1e245309299187e10ac62485ed0dd6452c29685d509953d2646f8bf51e4e31342f08373184a056462987b70a7a0de494e926f18ae17cc7a483eb124e312c2268c2d03161f64497883109321c1427c852726114a0e0568740a4df3c9c42a88df189a04ec1b98c2525060fec61683dd1e8121be42a8c4d027617840ac8a0113fa10a42a7892510de05e40df806b14c2046c06e80df17ea312c7a48c570fbe0fec96d88491e721efc3dd871b0c9618927a4c71507d620c43ec8c2c9e4f237c626813b0bc20dcc612837918a64a749838f270852153c48d8e25036e2c0c7a483fb07ee3cdc5fa4f49940227f479c8c5718ba30b279cc8510fbe4b7c96d88490d6a191c8854f3798a21edc5ee8c569e4f237c7938c49189a04ec2f08c5306e630943db8379253a06fc0db8a61160649bc79b8c3f0856153c34589750f9d3cde0498f3707ee4ba406e8597261a048c88182390d22149417382df0d821ce279bc09311be31441b98c2525062fd479c823f1e6e16142ca8597091e1494625870f1e92440c9754f3798a230b41ee930b0246037c62585070e1e3d2479b530b9bbe314450089fd0a4a312c3878f49246e06cc06b804d00513d2620b841926153ce65fa8c51092214946258c2d0e1e0f747a48f3907f61cfa937c8df18a20dcc6128c53250619d433e8c3f012612442928c4b261a4ba46168bf507ba1c3c937930b08322144975530d8b0a165424952eb98ae2fd439f92eaa6173d5420e83fb07ee1cfa983c8df189a04ec2f08373184a314c3db8379253a1e2489d4f2791be3144626813b0bc20dcc6128c530f6e0de494e92831e4e1e2496a81bf0cea19f45308c3f01264b3e29584909e4f314409d93070832106c4288c57259e1bdc5dd8f2718594c260df8a609e4f0f841d38f26a59f1edc6168c5d07c2265479d8937259d4c1e2f68c2d260e207440d926f0fbe0f8462b5307940227f437b86e10de22eec1d38f3524de20141ef83e11606315c88592daa5e3132c2ea914aa5bf1f7c42892dd1035036e22e80db09f54ace1438f66a563186c3d4529981264aca93dc7b7225948de0c78169035d47e619b835696430c7459051af8a5e04928b7c18f235d2b0e0c683a50fae4bb2555c3df02ba4b1c0c68a8d91ba228c0d147cb8f9626143fc48df86e62aac1bc8a8d036e2af45538aad229e237c9634aab86f22a34547c1b7158d2a36941837906e62a349788aab151e0e5c20d8417167e31dc67485e10b4247e41de8be9191e0c7491b878922de0d1c93d8ac307c233ea93dc3bd22061f7c96e88490b2e1eec40d86b5035e0cb4851826f1e2545be0c58a2d1462233446988e1112e45bc0ce8cfb017e440c3ef92dd109233443df87bb1036425e35a9096a46f154493d9298a3f333a42d08cf90f3647e449288d5256134de06e8ad8951f2a3459f923706e64a0c546837925e22aac69b841d151e0e8c6474a8f99d23c9c96f8cfb10a21e9c5478cf8a5bf0f8464752bd837e2a0291bc373151a31da88ac5ed0dee208269bc3c707f631dc561ccfb02b2) (ReplayFast.packedGroup 6 0x3fcc1bf89db04de27d25d7c34f1f5a0e2c1578bf296432fd41248c2c960f1b041324ae794c22b8e0dc8b0293f3447409249f59f1a0d3c7b049eb83560c744f989eb2206160c1cb87bf0b12165c42887df1092449c2fc8a0d141e27d41bc913d155a17ac37885a7037e04e40db871b21821ad45338b1f030e206c0d984530f1210bc4c89327024a091433a909b248214ac4ba8c8711224cea4fac1ab063a27d24fbca6703722c7a4facb7913e621444fa82e9180127d65bc87df10921ca41808c8c8de317ac3ef910b0f421bc440d49f3877a2f2c0d583bd224e2f0c18e8bba93d7449c43781aa93432c1c5908b1490df314c647831d18ed06ae881912710a24c5c1de83970b12165c3ef88490bf206ac1238b490d8209a4851800f1746176c2f58819102e21bc0f789a113c73de4143902493432fa44d08ae3175e2ec44f0c3df203926864d08bcb178627260c692c707be4cf24d1c9a304ea09bc7ba49b7803e05424d1cfdb050e3d8a0d5c1ab22061efc2cb858310a21f7c4249127134626dc0e68213042e1cbc0068019003a0174885837f030a05442f59332936f268c0d5912710a24c5c1de9103136e276c4f08f631fb63e9414389c893c3440c1de89db224e214498b89e11f6a3dd413789c893c30ef44ed88511ef209ec5a5821d1f71276e2cb858303de010c4e8c0470309272610e8b4a936f268c893837e934706ac8818583224e214498b83bd0fbe21241bc913d0bd6206c4db8fd91fb6268c7d282b51391268e118842f1ec63b5c14382bb134526de42891270fbe212498b91030356165c89e85eb10361e841bc89d10556276c0e6842f264206cc00c80170b1217e44db81932181276e15782ad1f61274642891270fbe21241de93172206160c0d5913d0bd6206c1bc89c9a67e268a4dbc58326822764885801d2671268e3d085eb0b0627745d5872f268227648858149266d237e52e81bf154106ae8938851262e06ac7ef46f18b061bc20d5c819102a21443ef88490d6a440c2c181ab06f244f4378d31521a6191c4ec41aba24e214498b83bd22061efc3dd87df10924b7c0d580210046425c8ca899f11bd06ae1de92df224e206442887df10921ad498b91030b1217e4378899f11be1c9c37384ab13b2176c0c981ab13c5267e139826f1ccd237e1de88510fbe212435a86fd0c7a4b7c89393171696267c46f8bbf177a19fc81148df902a20648818583077a21443ef88490d6a1bf432390d3224e4c5c46f8be913422f2c1ef8bc293432b9c3cc9028933f3dc411590168de30ef440c881510a21f7c42486b5224e4c5c88187bf0f7616242fc914b0de227644cf81930bb6109c24f90970e7a073474d82df04e6030c4e389cd136e278455589ca933f1f7c42888492206165c3df83bd102a452c35a86f113b2449c98b87bb03664d144d19097133e4d0c4e889a0933f27444cf49a3903220541de858310a2108c8698e9b13464d0c4ed49a3939202e44d149d9804a009c88548df90a210741de886f25be1f7c42486b52206165c5d1826913b2237c4f3ce81050a3d8a4f1c851083a0ef43ef88490d6a440c2cb8ba304d2449c37e87291fbe278c9a189d893c7278c88589f313ee271c95a89e693c727d44fc89c9256a27aa4ecd23710a2107440a83bd13b64d1c00989d9269227824edc01513b6278c9a4c1510f32050c791534790a221bc20e83bd1696440c3d7919517d22f945f387990bc2050c33f92d4a68b4ba406f873c9e731e6496a49d1821e3a6a0d5d103246e160c8938851262e206440a83bd0fbe212435a859303564c54869817f028e0de4211864716963ce44e884470dfa1d643ae849493a3131c86c812513a2267c0388e16a687091c40c83bd0b064cfc46fc27311bd4b7e32483c091bf237c3dd83bd04ea09bc9a192df252e3dd29a1d3430c92399a9a1c3c11ccd4d06009801522154cfe9a08e8104de09d4733933f1d2d4d06139828d050a3f6c7b1933f8c924c9c5af533d91b2444c1c6533b8bca02fc0ce442f8cda10ba99cc14900524cde211855ca66b17ac37393338f42206a936c69924d94cc61fd8452a65f03ac0728028a65b1dd4277876ca65707340e58244a653011c2b152778b9249dc2b05327808e012c2ae53258c22004c31181490f4a436a991c60b0e794c8610c87bf0cda213298fc7270a4e1dca98ec435253137768cb8ddd0ee116de4108ddd103d137e2db84de8b7716ec26f531b926e43fa98cc6450f494c56869931521b54c5e19687850f06211a096d0db21a604b498ac04902914c4e297869909294ae68bf92269e6f1154277849495bb14dc1ab85349243427c49081b512b6175c22e84fa924316540b684fb121f129c01448dd8bae06d21abc5a915b906ae2f592d30b06436a02acc5306e630943db83791546169c50089fd035606fc5308089036e2c0c46e8bf500aa312408d81250186037c281852d0a56312c6288c3f089e1c3c33e890f09c9015689e89fd140206ac1bc8aa300aa06fc53081b7160623745fa808918a6169c1b98c250236049406180df06ae312c2d4852f0876126c95c8913122a24dc4cb8f3707f6459c84586750f124c3486985c9035d23761fb88dc86af30fc25681590f6e169c2818357189614c42f8844f0936046c06184e1122624a42dc892118ae463642983fb083924861f5888886af)) (q (ReplayFast.packedGroup 6 0x37b404789c5072e0ef480b8a31140228947ce89dea02f108c2f585ab02fe15726f6d3ad06f237b27aed017145137b69df93ad002a185c307801d138a37b40fa8e010d4224e41ba82169c0314bc9d94ded938a4eb400a86170c1e007434e8375042e07d449ccded12723d741148e00a783108c21285ad09254efe0dc89a6a77b06dc4df53bb837e269a0a9c52d02a50a460e9827d052209da9dcc89903394ede99c82a0a76b17e42a1842527631f049d841538846109c0a953b38846109404885ad091d49462938427084a49429d8c1670b314ebe0e089b2a75b06dc4d94f099df2087478453ab8356283c1fc89f107f626fc9d58aab14014eae21384250186031c9d4c50114391fe606a84a709f51fbe2ef87ef0aa10e3e2ac8448871b0e3c2de838c8fe31fc42d987f8a57f02b495f52758b4e49d48b34d5395d206dc54f4d4b9a960a0c1458d529b0b35341418d84a74f1c9438f8624a74b131c86653a3801a003c07d534f87c62baa476c057269d071e0e388eca74316442bf81849b1b073c134861d0051352e6c682871a954e7e0dd8b42a73b070454a51758bf645d29cdc3652733199c1095389974234865a58d19a71234841418d18a7130a141448d4aa70b08ac1428b4a9af334a41398d78a6ab190c1208d51808607ca682c23b1a093436139935497ab12dc5ea4bff97fe34341148d5097ff08ac5ff4d43968206dc5644d07836e2aba594c667042d2c96594842b16492cbe9c48b2e98bf0f9c62f43998c660e62682c66700ba085a609c6ad04ad2ffe1178d0495e31c2c60943d78bf217ec1eb8af1270a2ffa640c66d04252c6e030821095e32c6c1ebc3d715e12c6e2fc85fb17fe2c6c1f78c80980b301410e82231a09301668382291a852be635486d695e317e42fd8af9180a0f6c5784af98bf217ec1e683cf15f14e5e02e8214a72b01741084d5da19e0c525d0cba11a8608ac6ae4ba1844a08746a84b958b9a170497b4b558bee17e45aa8b5b0bee17e45aa870f17292d56386870b16a92e4e2fb85f917422d6438a8b92a72703fc028807495a72b4c57083e916e52b4e1f783eb15a51ac635886b312621fda9c8c4ad0a614e3e0228446a71b06ec9c5c1c3148d2e162fd81bb15b52c261ed83d5079e2c225bac5f90bf62dd42fc85fb27162b5c1f38b84a71717e42fd83cd079e2b82605c3ed07c22c6a5ffc5f90bf62ffc57983e718154dc60299370a7130f7c6405387848e0a8a9c2c3e307ca2cba9c1c66d04290f5e2fc85fb07b20f5c1e58b22a70317e442e5369859e4da29bfc6af04ad4df63a586550d0d4dee16b80faa6f3015c1649370a6ef0f841f38ad2a6eb2d445ad83e7159d2dd65ba8ad507b62dea9b9c6610bee17e435a87590e714dc632e8202a6df1abc15980a925914db63728624a6d7196c10153698bee17e4360866d0e854d9e03b887511894d96343936391d622da9afd36126bd06f656d8a9b037a29329b0c1b715354d7e2fd8adaa6a702a415892c9a6a60c3a801c66d12793fc61f283ef15c915e60a192c886ab0d5482c82b31fe10d5615782bd20050d4e1aa857906a5099e05682cd04cd4d76137935b806241f2937c65524dd4d560529354a4df18bc9379358a4931ad4336875d09de49229acc03720f94d5e24090cca6ab1abc159831326a7433c12b535180ae196c9a7c2b7062643ac101534d8bfa180436b48f791ee21e29a5c0a5055a095a977c3f725dd4d2638a882c996f141c2858cb681cb039485f5347890a19040228448a68b04ac05580288c0b18a430253438a4e1dba8f7c7d923dd4d060309320a67f05bc1f981b28f9b1edc34187cca67b16ac043814703094ce61548264a66f01143208485088d4cce35d864905321bf295ac67f0cfa2e22881c29925bd2a3e5478b3e9daf17ac2f6844a9cdb191c325881c96cf2d9c33e8b609bdb08ac112822f1bd92fbe5f78f81050a3a8a5f7c289050639b25edc7270a661dd25a6cb4b17b62d345f7428f8082026a140c1a115e909f613e82811d0609ec734428185023b5a13ecea51f0609e47f3427784ee09f41478f6884ef3a2c13b8e6ea12f1d640f55017946219f450c5005803600748854fd99fb23e241458f7a9fb30a0c143902c9f6b28a450c850b14393e9616782129f3b075446ac79911a93d9692f869c9daf0a4c7b24eb5a27a0dfa0d5c1ab10a2107274dc05506fd27d65df831d179927ce1468fee93b70b3c58348d5a29e050c49288d506951cbe7b582751f391bc6738828d1f3906ae378872f13e606ac88183bd10a21f7c4248589224e17e41bf89db13ea1b041348bbd001e007c2f58819102e05446128bf90672318e19d8f5697f339cc1468f9e93eb440c1de86f1224e21441bf89db0e5e27cc0d58c2513d61f7c42489f516da07547b682af06022fe43948c628de31bc402a4e81a5fa2a9a378c72f13e606ac88183bd0b1221443ef8849224e17e41bc913d0bd61bc45de89f518c12ef65a486c1175f428c2ed49f593d60e2c7b6833b050e401440a90008de317ac2c181cb264e2d7c305860f0de127ae7f982731d691cbe4f5805513d627cc0d59103077a21443ef88490f7e165c8938baf0e5e27d41a78c2d07be0e2c5818ba3036609a42178fac93eb27d47e48217059e00347f981ef04de3e324fac1f906fe276c4fa82851d692ebe1098b07175e) (q (ReplayFast.packedGroup 6 0x436aa58c52f0ee9484e2269212a95b15b4a5847d18cfa168c49b87d10aea43faa30c5a328c1317e1f68c5e990b126ca564b7796ee19fc64254c982ca512aa63c37716c949b604a926ca98b52f49578c54a34b1f0c8d244438c8e110aa61c84f12e153063db87caa97f40747a083391f1952f6957879919d530e661c869aa97724e45a554b9840a0912a5bc67f0f9152d636284aaa96723f423645738ae624aaa58c93723d952be38294a8a95b14242704cf18cfa1dea62dc3610b31313e6788c4f18b5180e2128602a90745fca4154ab8c8e18f4246520b92fe514c71747d1926e23f43e8920b08d952a63e083ff1099529e3e083ff24d552960f382a2a94715bc49554a18f822112a4fc97f0f82512aa4ec6990edd247e09e891ea93709bc7c35499838e014c52a5497a92e0be41818baaa92f305c1758be6a92b525460b830916ad525617882f91731524e3c987f2a9231ec4005548f96ae0bac5a5548d8f7e21329ffc7df109e4ffc9ec5133908e44cc426548b8f42436aa44c5751236455427350cb8a4a432aa43c7df109e4bda8a6c3ff2299521628380c727e1228628380c7034622849f854839042207c3cf9092a903024c24a44e38342138a8afc7c922be1d5aa3fc49b22aa24bca3ec56f218d0f361e68c7d07b6324a1e6c3cd07ce32b2a07c727281d51ee31187a4a8f30494277811aa8ef0f8c60354758c161ba413582a2a8e71ba432682a2a46718249195471931a44a2a37c60f0c421e92678cc4f0f3233c2a36c21908b619b4280543d8c1250f2a35c6170c421f149f754698c1e185c34d5467a5361a6a80bc617084a18742139016a5431824950546581c214c289dc59f2275518e5618c72a8c319f4a2e521580964852a2fc6bb04d539b67368442a8bb1ecc3ec83e7131d3d9661c8f64a8b7011c0fa545989121a8aa2bc2d115b151560239420a8a71f0c3de9092a8a34a6c0f5544f8422084c032867081db03b4034544d816609aaa25c45903ed4b3630692cca8932d242ed45b18d7609a2261c1cb039e0a7a25ec4bd0b62130aa23d44707ce0f7c63d544799260fb4630540b90a2502aa22d10f21fd510e3a2867f16cd45a623f9168a88308341b851258b3e44923f7c7ef18e54fe62ed90c127f150fe31f92330d3950f630986f88eff1dfc3f4543b8c16186c3d25439a8524c62a1bc3f5235950d6530830b16c950ce52082fb154150c63e0884aa85f15fc2ed542d840a0b7aa15c6450c8e158aa14c60d0c361be285bc5f5216d509e5618b78a84b116424a54238d760992a10c64916bd507e38282e6a83b0384865541b8102048aa0ccdd10b7d505e0708120a82b2624468834aa8271b441db87f0a82319340fa519f8f66467a92ad2551311503e29384fca81b3fb41418f6ca8171f7c410540988ae07daa03c5f708aa07daa02c8530839500e05682e68977241425d4bdb97b61db2a00c3e723b14ffe8ca8820a423124c9088490a7fb083c33947f988aa1fe29fdc64d0f494fe639b84aa989f1e4c3ca8c4ea563182c95853f787f206aa9fac2490725156e41185a90ab5319e4c88184964726143e44b1987a60f346334b0996122c6459153f3875e1e543f953f18e1e4c02652c25306e130f63ca86cb0fe11a56347869521c530d661e87950f2630d261ecc3d0f3232921c3c3871fde40641c4902c870f0e1c7f383851fb50e1e1c58387201d4fbe21285430b31469e2d58145234d4fb611f847f00994fae06c820d27854fa62be858b03091cbe397828704de3ffa9f3c28d04e63fd29f2c60b0c261a829f1c16500d14f8696f83c10c9a206a9efc42b0d0641929eece2920a608b47c649f384e627ca9edcb4905ca1cac38f84aaa2af16048ab53c388b201a29e0c09127864f0258cc3cd16314f663ef8729109e21129ebc5ad030a02541bd407b8a2a141c53c40799326444c1c8400180f2000403d47c98f9215ac3e853d58f664f4e3859239905e442498050b7831a48e23f7c59f0fdd039e07390b6a7a305940418184a3ab14948ea53cf8f661f6438591fca79b1f043dd832ea79705bc1fe81b2a5d714bc975528b8bba4a2a9a8c619039a073c30f873905c12c661e483cf16314bb6112935093930c744e452d18bc64b42969c18d25d94b0e42892d29a0f02b496148fb8b3a23ea605c5a724812e4e0dd8d0687ab0f546054b5596aa2e4a9a5c27326952f763dc8bdc82d305a40d6535d84524d72902d29d19d11dee2d391668a7f14fc3bd438f8c960e3a84bc661212d3e963368fa481cb129c07241e182de48120e2c1c503c122ee01c88ba89ab0b3c26a53c98f06186c30a873d0f0a21328a1c5a92285243e3ec83cf23ad13fe27f84fd08ba243a9e3c7bf0f76438c71a884883ef15040fb44f58bb602bc27a53c580be11e423053b38846109430b860f0b524eca9e1c6170c1e1a84700869c923f1e6c48f8550a767123424780930d394eb629593b2a757108c310860f0b564ea63d290d28fdf1e4c3f750178e7614027cec5d9104137b62138425275a4efc6f680911f3a214442a8f5d145228c450c8a390312168c3d98375141605748b383ed12e603e471281a3105e030c382870b27513e763108617275a3e741ba8ded02fa150c0c18425277e023c4e2860f01221a8400a81f5003a085c5d085990f8a10744218a312756282a7ced3ad277e) (ReplayFast.packedGroup 6 0xddc5c950a782ce16ac21e85990f7a429a904c3a718f9480e907811aa1ab54ac4c943cd83760f3486a8c3718d232848ecc7990b3e45368c3912192ea1a2c8a750d5a59e0f345c981bb186e482465343cd9726097c0dd92690b560f34a878091275a14ac86c84352316284c34843cd84be0f34a87931d06f50f360dd8b9304be49a42f6852d0dd6059c99e85ab2a1e024421a91a7091e132c2518a130c05097e0dd8c9b079a097c0dd8c3718d232843db9120879b0f3412f8b93037630dc6508799229e1a2c4ba94d721530ddc5bf425fa1520f342d1825f037630dc6538c690cfa1edc71787cea153097c0dd8c3718d2057486a90a9195943560dd926904be31a41e685a308c62e4c61b85ab0bd61f7c42792450f12461c717c97311ae4b1c63e425f8376097c64d49c188b6166212fc25f17260f342d1837703762dfc656868328ba31f23e8c3b52675097e93485eb1726059c2d583cd08c6168c99e8377037615042fc87df0f824ed45098b7f0b3227042268e2f194e14443e88913251e0c0464f8bd308ba116c86a897b11fe11cc236806b0852469c86980290f3e1e8425390930c4a1cc412f86c6a1ab2dfc2d5830117a6284c231854129ae1e2486990db17c2111c0a286470052129c2ed80b1054538be3ef85ab0bd638ba4e0c7df0b5617ac231867d0d0627045c08e2f909e435492243cd837638bc64d8cad186e1ecc8a681bb1c5e32b461b83cd18d20574854d0e918f9138e3859203218d0f365c981bb192e49a48a185411c5e32b42d680911936059c1bb84e30ada15a41e68ca7290a327c283849b279e31f21e6cb93037606248ae80c3079a476485481a289c72e4c0dd8c9702ce0ddc5bf9269228615047178cad0f6616b40488c9b259e329c33f87cf12e645547129485193e141c385849b09c620baa42c5f723464a6c34e52cf972606eca834e2f837638bc64b514d994244862cf95409c5f06ec5c98e2f18d2024461b8c7d22422aaa717cb930b5a02440dd8c371936059c0c28135229a329c717920999421e649674e2f83762e4c1bb8b7f0b5a059c3e092690fbe17e42a085eb03ee38bc2268c9f251e244c49b9159296e11d4904528f8a0e521486394af180d45363e081bb186e326c93487df1726067c427914d2a7e2114a618c0719421c1464f80c70b3e4a3c8a7849b291155060a1928eaa7f469c2d585eb0a82213c3ef85f90f824ed4422884729861c6c1ae953d0042064c965553d8fbe213c99a919721c238d28ecccad079a476463e4f4d9d8a06547a6553b8fb2263aa9cc3e9114154de1d38bd2aa6b19fc8b34a8d951a44faa99c7df109e3852a98c13b0aa154be00980250291530e3ef94c2a78f1f7c4279335278d479e04995088d2317b4295809321b210d43cf84910d22479c34b552da1b6158c2d490cca78f4f1c423552ba2260e4a6eec7df109e3772a94c6470895549e2158a1a871f01241c7514b8f6e43fa6eec52d1bba452aa92d0eb03fd548e2ae91b321b5263e3d9898eaa4317b437b94deaa3f011c0f7551d81a6046aa8dc11b024a149407d55198b5a051ca6d551783a207341b8551582360494061850309c1544e37683be96330f6c58c5511909e1ca4375852d0ee151061119370a7d71e243cc90d915794f0e0b89440841308249e14081810205c49f554d98f3e5362a84c52b024953c623694d395be43fa934c1bb195606ec9348c370b3e2dac3eb8c7ca59f0ddc5bf911f186d49a60dd8b93194254240dd85f50bd249a496785e729a6325c2d18c3718d2329c3ca83b902ba1edc8c3867d0f9625d43648de50fe616e491a844f29be327aa69d509259e49a442f81bb06ee1a8c61b8ca7256a0ee4a6952cf8a564b3a934d509037617d429694f1259e179c64b85a3186e31a43ca83b9230a05743db9187195a25cc4ba8de50fe616e4493844d089e49a464f52cf86ae051c96754f1aa1214b40dd816706ee4cf42f392cf2a1e53c461b8b7f29ae25d46f2912918f953c63ca8c36a8f71bbc15452cfa1b24b3ca78863f28f5543e0dd8c96a9e316ac2f48357086a02440a2848f0c06128ca78550daa1a52da88fd14f223e52daa86c9751bca30f2237c44f0a0a11baa84c1b703762abc64d8c3707721e54a848ca7187a262449b94b716fe0ddca865509837630dca84950d98d22b0c63e550b80c2085aa84c795037606dc557837716fe54244ba8de522c631f2a84c79529ae541e8bc8c96aa0b469c014513f82ba0fa489f55038c8e191486955018f2a461aa7fc5a70f6e48d2a7ec847108a1ca420254fb8b26160c34c94809be714846f954f981860482a7bc08f02491eb622787aca9eb0edca6e54f387521fd248fc5df123d53c62958435099953be33e8c6ca9db030c8ae54eb8a5e123a90bc5a3242d53a60c6815d01f2235c47081a306b60e4c06181f9048e0b8aa73c52d024942063c99080a9cb14b42674ccb8182332c36b54e38cf2002a899c7c107fe44caa70c43d0ac5537e24f852109a149962cf9264a9bb1b343f854db88762644993804ca433141490c54d9a10652a2892c5df2249535e34187c8a59f10d404892cea9ab168c33e844f0a7a48d2a67c7a7299d534e1e19044a9a31a8c81554cf8786413a913c7a70baa171c913843d0c8a132aa66c729295151063e09440a3db15b48f654cb91a20d2247ac55d11ea))))) (q (q (q (ReplayFast.packedGroup 6 0x45e408d81250a061494ace837906ea2c3c9078c0f072e105c20d832b08a62bb458d8aef215a2c544d08af703f63ee2577c37506f22bbc5fe8c6516e20f8cac94aef81220494292811b018645e4a84815d15fd2bb62d691a706f2303c20d8417072e0dd40618541151a2bbc5768af502aa2b6c58b8017015a084460f941117c207d458290d30c12182c2c985c70e7a21349519592983f51441514b178c0600a458280611272301494d8b16981f116c0568603160a0aa435d86f9087250f40f58492960b2f840fa864309252a365a38a8d183e05740c48b04951b303c61387b702ba06245464c278772309a607cc1f02ba06241dc8c4b17ea54e46244b47968e307c3db8189151a303c582cc1b07d22c12546cc1717320fa45464c0f981e2d5c5c695391721303e3db8ce31892303c3ca913f140652da671cc3d19af0bd45fa4c3d8f2a543260fcc7917f631c46128c6f18ea2dbc3ca870f0d9619fc8af4b4782ba2fec63a82f516dd2c5e0f5869d0c16190c1518b13815a09aa587c0910b5a10ec99e81470ac250fc9864b0d98a22aac6464b0599ea337c4508cd2960330045fa8ac318352bfe57f8bfd18ca0f8c5804aff95fe300c60f8afd87be2bf257fc3e915fe338c66b8cff0312228257fcc8f15fb1f5c0c69585113a444c437839095db2bbc57a8aed160a2c345a34aed96822c345768aff15fa24446f292d0961b1edc58f87d703160c7457dc3dd22312bbe5868b0f15f62c4c5778b171632476c61e4b0183122fec6388c6f114231d2576caff15da2c1458c8b00ab3b024408d91a7228617aca8c920f077a0de40fa92e2a8a33014a288938a91f523c17882fd175523de3168469000223dc210559b94e20a940f755998b3e3132ac6c3fb03563154acc858306ea058c1fd81af0ba6209c2fd83ab184a566c15583dd00aa513cac68fc908363eeaaccc3fb03563154ace8c5306ea5664612559d82c60fec0d785d9109a174c2e48ba3246e17ec2d58c670b3243c44fe8602ab37058c0d785c9246e315c50089fd17ea06ac0718c5518a6319caccd2af0f6e3134acbd1632b2b262449b9264ab273f241128223043a414c7148f8d2b23010c412558f878a1072ac6cc2517ea07ec5b2558b80aa2d92a21c0ad04c547262a3854102a1310640c91c896cf510c5b38683188141a63a6874b20d1562626382a498cf16ac0a38c668f031e04196558782c6377c0d68123031e4472ac2c18d02ba0f7c0d155838fbe213c4eb512f8bd64cd4897881aab03014401680ff00ed1d3e314865b08d61d3c34355718c5a071c21088f11161515eab882a928ae0a7aab8c04714e207d4152860b015a0b44135554baae2552aa01c265280609a2a6dc5a929b555fe3618268aafb0dcc10a557b89f213f422e80f0aaf30a5c0f7557784564d62abac0a3018155ce02b82b7040555c61438283050a3a92aa5d5710516552aab8ce6f05123e0aab7c671247555b63618264aad74e9c3b655698bd61f7c40d556782560522ab2c5410a8a1eaaab1c40f04bd55863db913e9d373a6c1be555f8f822132aaec59503594426417910909cd556e0b181b2aaaf0d94aab5559805a18a425b84690841555e16b82310421555664b8517194d554e0a183b51cb54fc62b58cb89d6b3ad41be4b198a0e4fc2584cb1916111f362d187cca4cf0fe493354fb8a5e53ea945c59d25154f462d693d082d3063c0b4544d8d8a51328e3c5a3238d45269299148a463213c91846b18d5a1ac2992c025264949162f5924491131414444523f8b3a48fa903d207109555463b984c70ed9553e25086c6a40311342ba92010a011d963b58765099d5536377852909a1123622b848c88b70a94538829e81cf116c073554b851a39a2aa4c79b29e9551e95394551045538695294e116bd5516213842309a5550e3ea87f49c9f042c72755418a8e1514197514d8e6e4532933c85324cd54fe36687f4aa1f1e5c00555078cd21f123fcc5250ff11a4e349868d0c4953ce36884bea95f128c05a54898dde1344250944d0549494e2a19252a1bb1f0486e843d0b0a545c871548591524d62967c7df109e211439387210bf215042d591970b32006c230528f8cfa1d5a934c6eb0a52132a8d8c5450f51453607091378a42448624f84fca23f1bdc41151078f32461a853c7d70d9a53ca7cdc5290edd3d362fb913688e710fc2ae407180e211ca2e5c49f0a3a488a238c7c107ea212a1e6c821103e1b9c3d4425fa4d206ec5c9825f079a172c035808f186e05fc5bf868308e23284398c799214d11c65bf86831426285c23185ed0b5643742ae87890f3e1e842148471089a113c64f8521093e46c43988adf10ba1a8c7a64adf8bda441a238c5a30f922b7c2384ddd83aa3e6a2e5c3cd0b4606ec61b8ddd19421e642e5914d18d1172e94785caa14f453c3458e2f92ea1f222e5c1bb186e377465087990b96329c88f8b7e9bbb0f345c981bb0b96329c61b8ddd06ee31a43db8e2f21fd37760dd8b93142e284c2e58ca70b56469c5bf915b028e0bd49018c068b9706ec5c98c37079a168c2e58ca10f3237748c394d7215231a26eec1bb1942448461b45cb84be06ec61b8a13142e49a42e58c6902ba3774656927118f9172e12f8b930376284c50b92690dd614b42f68167267a469c2a0811d09a2133c2e584a3094200a403190a6a51f) (ReplayFast.packedGroup 6 0x24542b784e680cf019c10a498d8fae26343f950198fae0c741d294709f870b743b943a1874227227b2d24f10993c2e4c895229df305bc0d74e5587ca54ea720d55f0f82400c1b84e3d873a54da71dc83b05ba1cfa71cc2cd0cce24f205ac4a90d8e176405a44498c82112271bc26d0df937a62c2836b01410cfe37784ce8143028410b80650b310cd644180c0833306640dd81b914d106669c58b2a832f06641a18195032e087473b4199866a394c0cc8efa866b0cd40cc821d1e150cd610e8e5484ff0cd413f833f06820ccc7914343832a065c73443359bd20cd47c2833d1edd0cd619a83431eed37a677c8efb066e3c1219fc27f1e3a0cec799427f868a0cfc19c901284ef09f413b829504fe39926cfc74915f136760c1848b0139078e31c83450076078a45fc8b7117e080c002825699c717640da4c278c821a82041c5ad0c0600a4041848e983f0fec0d54b7181be149cac34b4782322c5e0c781ac961b059406b81ac960b02442d685e9086a0d5c2959519091e05148e9860295fb105c1be4aef9482070c5574a8d94c2070c61b4a738fbe13d442249d186ba0caa4d0ca6724fa2982450c8a113423c1c19a8f7893430cfc1998f2491433e1c79a833920292276711846920751fbe31f87a48fd3006400f80f48cdf1d2c3a890768bdf003c671458f801a00640a893d089c7141c27141ed874640520f5d3b9124901361bc93c106ea2dc4048811b018607ac1de858f0cde0244a8489a106ea45e408d80c3024a14940f58b7106f24f041de858f0bde16b423d81ed009a107440382a928224a5c5f0864d008e185458b8184809b02441bc837522f2046c0f587e92a12268406181250a4a2dc49e083bd0b1e17bca2b840d009a0b4415247e9877a16b43ef81ab10a23d941fc94571636455c3f445ef984a2c0c6258c4918a23134616815d0bea2bf424d853d0bba06341ef889d114224ac5fa87d927ee315a23dc32b218a04bc0c241ed96e20de49e081eb077a163c04881250a4a140c08d80c322f20dd44d0950908f617bc026813528ae06ac3f7944703da27446388c6f18ea4f5463d49d182ba2aac58689d119251fbe5888b3f166e2cec5a187b9252101360f583bd0122046c1ba83790b5a4f4402682111c760b345f0829e809b02442d6818502c205548ab93d106f20dd408d85ef16e24f040f583bd0b1e04948bc89a12a121fa423f87ef053e013493047ef824a1494281811b0186074c5389333001e546c17083c707f21fbc5468a7313a22c346794a7398ee31845398c72951b33b467d8c9314e70e8c46a49d18f7249c464393d319111fbe5888b3f163e43a45a147e989262f8449c45ef8b5a425c217893917c229c498689d088f70ef40618c0f103a0a9420c847b05aa1cfa23dc5ef16222cf458f8b4307c211ea2c7c091023645dc0b192e90b1d17bea2381ed168e11ee23d85ef0e9240bc19b90588bdf40b419b905488f7406c3a4901883db3374679886f19f61c2c80d41eb81220494292811b018645e41bc93c106ea2dc44d095090b5a1e9c23d917727a2455c0c293e9243a17bc2c88161065619bc3f78be1160a07b471d930d001e2c5c33a819303d6546c30986150cc212ac2ed87e907f2212c20d8a73167e33e463b8c531c6e323a539d4c50f9225cc07c8a7315de2bf45468b47961a31d257ecc252b0a30b2546ca8d04463f0c19a8fb6951b39043a48e3c94e73c3c1118de88fdf1fbc49c821704220b34a1e82a28fdf11fc0f5804d24c20a8a337cadb1b3e2e6a23dc091023645e41bc93c106ea2dc44d095090b5a04d40bd847b01ae4ba4068866f0b1e105c20d84532352011c2e987ef183e2e5c5b78b8d17364a345b247ef8f4e0a6c13587410c16184c34e893917322e6ca628a728b1f0344a2b8453008e0a7ca2f82a888f7024408d80c306ea11ec67c8c5307722bf223dc58f012245e41bc950915de26840488125298a45e408d837928ae107442b81350f4e149428180c306ea54242d68a8d1b3e03643378c27008e2d1c22d859308f60b5442687d30fde2c3433f8e3904463f32613c93903d60aa25a3c047160919be10b92a11c75163e04881250a4a140c08d80c322f20dd41bc9509072e2bf48948b4706f20dd4048811b0186049409a9179072e2bf4a8491291b3e2684a62841b082e17bc0bd87a70a4a16b406c80d3025619bc2c780472af2054458282e10a8e163423d84f50fa61fbc586867f184d19be05082170cde19b46ce458f8186367c2c78938825704ac0c94d9f96de2d945558b788b1f53142f787a70cea11ec0f582a304ba0b542558d9d0b12163c2ed87d321761fba6cec84b288e36746cf8598a2532cdc5818b3d15b630f45a041eba87a07aa85dd4c515ee44a464592d318991fbe63c8c6f21761fba57ecb3f19f231dc57e8c8ea253167c2a8918f1ba21edc4c48c79184a44a463050ad8f364bd271dc0a1042e199c2494ce3815a116a613cfcf044638ea607c3bd10a220725b8c9a1012254242d686110c32004c012837908962c5c0a88184962f02442d68595261a53ac34e49a1a2f202444d083790396073430c861113861a7449c49a193420de49e04b15941e282c5188a3514022b0c4df4b0f87720eac6164aff98aa0e8c6484af78bca179c6694aef966e2cf45818b4115b62bb61dc8c3c934302448d395090b5a)) (q (ReplayFast.packedGroup 6 0x36821a8c9cd069a0f1c5d383512b462f3c49688531abd2d364e6834d06a60f1c5d392372b462f3c19588531f7123665a681fb07ba2f0418e88d897832ed42d18e551782214c1fd958d2b4923661a988d9222641da4facbcd07ba062c4fa4b4d8d062f621c4cb4b02c64ba4aec8bab03f61fac6ef8263069a576c5a69177218a3e9c7dc8fad078a3f141c483b917613e9e0b192e91756377c131841908362f2c7d38fb0969b1a8c5a68fa91f9e10641578fc6abb7058c974834d272b2c6c9ca811aabb3058c9748beb183e2fb45d38bcb177601e60c587d9074601e2aebc1ad0bae437aaeac997122a48628efc67d131d16ee227850b0e1616ec8ef55d38272178489d538b82864e2aae8c3e520b54e2e2f0938aab9f175c265555b880205bc0d785d92265528e20180dd2ab547f63ea87b30a0e126c8f9870b294647f2ae6c0bb0339572e38593cf23bd24c649892d0ab93260c96853cfa79e528ea518992ab8f167c3c994c0ab8b1e543e554eb8f7220ba237c46f00d653aaae1d327254957063d4881aaadf25bcab74ead88563ab2981c547260556fe3cc9020a15f17b485755b78bbe56daadec3f1272d253e0ac894eab77233c46c52cd91ae42425d3c3eb07c22e9a38bc7e10e2e4b32810d14f0746050c81055b98e361b1a5a2c073168956de2ce8550ab6b14ac2684fa783f60f747d383891f753ec60fd8fb0ab670b6464055b186ca3202222c049088956be2639242ab5b05fc0278492ab570fec933809f0bb247ea4facbcd0fae2efc4fa83a5222f445c1a955a9830205ec2cc55a7842632043df90f4ab4b06cc0d885970bb24b6aad1c2131636084430b800d1e9156862d585fb02c64b64633946b01c53ec61ee8fb0ab3f23948738352a4a7008c013819324a556762919222ab0f1edc79c5579837229f2a9bc6150d413ce60a18f3892a74b7c318881c887716a486990db0876254aa63c1bf14a53ce62f08f388b6f17ac3ef85b6a8e318f43ac86faa6cb16ac86943278cb611a401986332ae2071c3679364807b00f419353f58bd24ca2369c8f30da5491e0229242947f02e405f8a3e956712dc2a58ab28a7f038c4ad431f8f6e1e3418f853e866b251419a439b87364fd20e2c63b0862491c0e25387aa6e315c616938707ca2fd4a388aa32a364c229c3d47115464e1c9845471a8e20dd461b5387aa362fd49c38c512a6e315c61691ef132e24540b79471186e0fcc0d980c31c661f644fe8a0124fa114ca638c4b187e2c64a1e8c48a98f030c06f8c4b0a16113c8e05471a70e3144a38830916c951c61bb9578a70f4e1c1f98c3728e255e2a2fd45f251551c69c383f3151a0ff45fa83c7185a54dc62b87d913fa280462987b328e2561c8ae852d0a4e30fc6248889189551c69c383f3186e51c4a63538782de06cc9c380dd14c22a340df953b86ea2a8a9c3c16f035e17640c38e31036654dc62b8c2d13fa28045fa953b186e0dd455181bf14c2114c06f8c4b18a60f943ec87b327f2264c889868b1bca42ec5dd92f718aa179c8919163189a1e2499483ab0fea0e4c3649386a653012c99452f790aa0ef497b553baa6e315c61683e502de06bc2eb81871c6206cc3ec85f313fa2804207839d03822a34551845301be319c6258c4d18a614f42f092f5121e31544c9892b09362b7c624553782de10040f081b30bb2275ca9b8c5110a630dc0e09471298e2a8aa9bc16f080206cca9d953701be07842ec92370e8a54fc720805506ee30dcabcc1c1154554fe9e48252aa7710040b781b3185a037453081c32a7554de200816f0366298461695372a7730dcac69539837e2a8aa9bc1c314c154c60f085d923e9546e06e93caaa1b46f42cc54eb889e126ca8a54ad811e046a286c44f0a1a13928e0c715238152363ec882ca8e30bc41838bf501ba29821e9c3d307be31fa95dc5e707764aea2a7c13b0a9d517e48d91552431515e06e84531322046a979c5e12a61481e9799206a8a317ac2ed52d982c64b625a3c1631bbe2d1c88e543f8d7e12aaa1ec5d70b9214ac21b84cca7f30f9438a87d910612b56277873e87df0fbc1f183e515c10fbe56a83ef16f5226e326945a858338346fe889b0c020b02342c20326c61a129eac7b3105d4f4e1098c8129194f0631e86f8a77317a421a84caa763100c077884d0baa1764280859503694e2e3d9913aa5eb177c3c9911aa547214ca5352a1a5560a7c5e951c381c60b4491b513b8f3244ea5d7cb490d762eba00dc01b004203d267fc54504a533be0b181ac99671f5c3ca83af063a1edc65185b527e644b44c1856d2385328e3db8391223252b44724c3b8f36406261ac5f92761294625b8a5088fb30d46598ca30f3630ea02fc47d00be1182627cc4f19fe31643cd8ceea523059c0b18404a51b17e441a93f88cc755b4583884488ef198c23b86a2a4fb037c99f51918f26458c8c89124a4e306440d6525995ea493e0db8aa0a3b717e41fa87c10b321744423506180fa02440be923a965308e459448cba89e0dac4654f958c6a0a4c9ac4f8fa0c23e543198f8ea0c318ec31a9060a3a7179c1dd953ea31f01040a8515f889e496289fc3f70839238e1f283a911c6495a894c7d907c201e618e807918b942ee0c583a727e936866d0944f1f910ea63eb83a927e941de3eb83ab03160e4282cc9d720ab17640f0501b9256) (q (ReplayFast.packedGroup 6 0x1b2c8d48d9b07be26fa65ac291146a0eac2f387d702a6062c0a58a29143a17c465a8a250f1a286c283947f2b9132d61488a350fae167c5b58a0093cb28d42f891f323fa264c50d8de50f1a1fcc2dfc79314490a460a9814b145202dc50e84230b7e28e414887d923d628944ca85ab0bd624dc8698a010f123c7ca5b8a0b06ee27122dfca29143a18740118617003a214460f93f7137e1cf44f880fb0e1e031c7794291829628a450e8a390fb247ac4c9868b13c9054e0a58a29016e28744d9829102a628e43ec87b323d626542df8fb7144a574c50045bf926e169c7ae87ce8523287405b814b052226cc51a87d70756564451285e9277628d42118427099a179c281852b1eba28642d38423084e134c36487f513162624480893722c21dec0398a0b06e62712148c9b303161874514860f1436126c28385e5052228e40a98a350df20eac365839f1b6e106c6c442918be21f64ae54153983e4ef20a5c0b7143a17c414889b3031606dc0df89bf134e052c50d849b0bca054c60f8a390fb21ecc973919d144a14f42df8dd113cb453c50041538bca126c0c589b30be228d43eb8153144a14f4a0c912282a728d44d981b7137e4ea451c91e31401052e0c58423084e187401181530a5a0cfc51a826913be27943eb85e7029617a49d693a9099628e436491bb196a1fd20a5ca350bce26cc00a8621004e183c0a58a250f461e4c891813b124a3c6c44c827303394ea621186210c1e4ea29d6c4230c42183c9738a392753214c96e92e527514b9e1f083e51416546c4f8519d9bda3edc2c28a1925d222244f849e587560e9c4f2505f983e4efa7dbc5a91bdb17ac2118015004e05242ae48f982c64ba2148c0b7052228747db88f9137e37b458a48f986ea058c97489f1141623e44298c1f07f64b749d595a5144a4c14ac648f994160f743db81630bf6380450c8423147251ac3ec93f9111216ac4c98a1b144a444c0a9833f11f242ec5f54fb786ea02da148c291016e3edc0b185fb002a185c307801d06f20dd40fa946b042e16b40c186a120bd3ede011801d10a63eda840c3fb2351417e49c89c49f6f0fecad580f52b493ed695594ba9b7b08fca2d4797ab2a420205bc0b7142e1e5c9d78e011f6d1e5e50b80b70f2e28c450e8a2903163ed451293b30a56286c24d85e51b7a4ebc0dd82f9137e528c4f84dbd9452285c5188a1d0be2187430b8739147221743ec890f0e16264c6de892a9f6b062c2f8853d0bc23ed451c87d9121e07044c989b312564eb424d8a1a9f6b3ed42d693ae9f6b07044d993b514164c145004df1838629f2498c5ad186902de51889311f6a17ac211905f0b56434c3c4855d026a285c05b94691eba28046f880bd0f92282c8b8c975119e423282fd3af142d3ed605b8a29016e45c45188fb50a6251a42118a190cfa417ca938a24a2e324c42f68a17016e51a47ae8a291be217e43ef9253038607044d389b302c60be44f8840325cd37c630e86171452287451c873910ba1c2c8394931816e217c5188a35140251a43ca946f1eba41d2482c15929fd0e7e3eb85f1093624c205bc0b714310e6e7f68275209502de50b8423146202dc50d879702a614b451a87d7073e062c19f89df1be2260c470890513e20f2c1cd49058a5a054c51a839f1be218740118423067e09a44824df18bce1f5c211842722c61fd43c986c91be22892482c9831c4a243c51c81bb0e5226fc20180dd05c90cfe296833e8f2f3edc50b478d8bd24eaa05bca1d142e3edc51885a3016e271434181bb137e1e3490c87050f2e45c451c4797aa620dea3c6ca310d0614142d1844f1226245449b88fd132e459c8b0846d121e282c039842b14724674ac189b32756289205ec543084a16ac61a40b7946206ec4df85050936113c1ce818b038226cc0478163016e02f4488899309c2243c0618a390366100caec89f0817b224448295da816f07044d98163011e17ec24d85a3133a113c20f8195017a02dc08d951501ba244448989f122261a2c49b90e707964a2c51285ab06ee4fbc5008a0b0f5e461c852908f0f9e1e343cb87dd02be056ca7155db8bca14140ce90b9026a10ac0c285ab14495766282849b089e486415f84e0ab7714a437793b8ab2f1e4cacb5591827646429dfc7df24a5460e3f98de523054c1e0b781b2a3cb10044eb816f19c53e766f689be85234efc4df4277852209da7b3cf9d1ece09cc735515387564b427e7c5d910353ede0e189a69eef3edc10e8f769f8f0904ac84fb18ba217342cc4fa98b82170c94d4fa7811604927cec28504de3a127a2c6bb04cd36862e48f9c9abf30741e58c92979b4c9c4124bc98bd643e486984230c492f1e2f590d297831f0442e403d8c5611a401e49f5a0763d140cd8eba924f08f4a0848f9a3761e4c8f2457b97f627d460e446f889e14f421589270af623e448a846e974f263c1128fc480f30fcc1fb83fb078e30745fd8c0100f22fd25a6d30703e927d6550927317e9273eadd8346939b17ec06e92ef25d224b42e981910b0a165c05086130cda09a4172492d81ba4bbc16f82e70322454a1a8c351069a0dfa46cc0df21be175c0d843898086026a1a8c38922f257645a5816325d22eac0fd89f50f6e0e241a685fb11b2273c4e68bb1178e2dc490b85a3179225cc4be85f1089e235c5a68351233e2f3c42983fb25ca) (ReplayFast.packedGroup 6 0x55927a3cfd520ea089c72140f1803a008c0784f3d9e7a3aec83184b520cd3d0e2fb858709e6176a79ecf3d20d612cc7654f3d896212dc7604f3b880a52842054f218032007c0784f118c7e1ea2357c8b312a9095e35782c326e2434412b410d805a043403b48618f7a2182784cf0905ee0c3460b4f0994ba0be453f4aef95de2abc0df8a6895df0704577443188d210c26f4c5971bd13c06019957091ef00cc47b4efd805a4e4a779c2970a65052e2f3814a9d8f14ac7d34ebd8fce56e275bc8532b5507161fd95a4807f00fc0e2454f8b42153a331c7c10cc53abe142957695bb09d456e4cbd853232f274ac2d92b6139e635a94709cd70d741964e638b424bca6cec2431b39397611c939a8fdf1df43f7420982e2082272cc3ff2785393680b806c924f010c4934e49816652d2708d25100d9099e166893d0c26099a6fac3df29d137be21190dc9bcf0ddc0a6455b8bd6156a6f1c5f128fd366e12193ec9b1316ac92245e38bd253822eec5e329e512e62ee84b898c7167c8834c5f8bda49a25dec09326250826042820887b70f6c62f496f808e0522032d295043201944b7423b8cce08ecade8d0496bb058c99e845285b70b6c8014add856202a46094a6d826229ea528c331218118de0df8a8288e729fc0df8ac483cb54e453041db9ee20a1474a41a586720cf47d140e98bd211ca01dc03b03b6086c299803b082e28ec13182690d821aec15580e90056106c0d281db14a218dc7e8840f0c6a0a1c0f28e7f1fa6229c08787491b35294620d821d1e0e06547394a45948a08741128f92948b3f2c1158f5a925b0374a2146379cc63bd2074c1cf246e28ec6c68263003a03a47a441a58076076c10d85331692073c2fd86370a82105c51d82632afe09a4496861d0d820b9c1e291c30bd6176ca6d93e5034a24e4633809c947b1aec4a34637807618dc0ed821b0a66106c51e8a45147e0ce46c44a459e123ddc1a28f78947f318c7834a3d8076105c51d92b104d128ee0e7800f004602b47a44637839e18dc131826907ee186c353d23704a518de00b800f003e008c4b6832a8a670f040f7860b001e09a221bd44304c606440d841db80762d2420b9237086e4afca2180ad01de03a406e82ab2afe09a46c686130c361a9c35d8b5d03b60f12219c1bf14e9076e91b8253083606ac3f5802b0bf6103c02a837906e644f43e285490a8217ac2ed881b29b6069423085990aa618dc3a2876d0ee208fc1218533095a076c2198f9f1ea60ce481244338db210cc4aa8e2d1f2222a4369c63526b5076e0ed84330da60a1c77e811302ee28ea369cde31bde0ce470844338c661b4c21941db83b6379c6fa41db822628ec18b8177118a3c047a18bd103b610ca51dca3d148a3c7c51d4637a9b6426c56e84cb14da18dc021800714a22ef47a38ebf02ee28fa5dec28d1d7a39e41938eb694a3418c9858ec114a241aa31bcf8f177a41b483590690c6d39169f2876c96bb00ec21b80ad04d21aec30d860b082e48dca2180e91b1a55fc5ae816323521724633841b2b820f125decec1051a41aa046c5ad011a06125aec03b086e510c06e81e2886f105c01d85fb036217242e985d903222ef41a7c2e704c5078e52681bf153507762688537086e134a01dc1cf03ba3ac40f18e4500760d3c3a0800f0046105c7a4434f852e09b420782ab07ee4f2c96c9237069e086c1bf434f865606547358e671de6391a01dce4503c60774136841700763ac42079237036206cc0c8816f0e820cac1558195069e0874083830f118a22a4459907d0bfa55ca1a7ce4d1c9208741a7833900aa2d72722ceaf03c5366e461831483c7077414d829704da3b1c20b8eb1246e06c40d9819102de1d0419582ab081e366c10e81e31cba39647228ef3869e041c02b9525061d078e10e810f006e0c3c46288a920fa3e542fe81e29d630b5494141dd83ba3ac4763c41b1e213ac60ee8eae9cc706547314eaf832a106c73f4a1d882e48da0eec29b052e09b40ee82b50572105c75881951e79077620780791b12077450e8ec7032a3d3a50ec21d081e2874087894b1f29287620d8ecc83bb087491b865d1d5e07740f187491f2a287472e834d069e0cac72c41e3843a3cec72f810f26b20c3c31c88c51ea222cc53d8201069e3c820eec21d0076078c0ee907d067218d40ca8e9714f63b22757c65d114a229c70688c304020c3c188834d021e1d241958e97069e3aba6dbc0dd05cd36266c48d9b88363c1a6c4c195196b106c7394a1d862243ac1004a1997264e7459549e58c1a466a4cec73727612406201873701de481c9d888331ec91e3639b8163080603bc9d881b50b2646da384c7df109e21222dfc5bf1469127649c849c8e0f097c0cc406d80da283a2ddc913132a16ea26cd46f0292158a24ed54b169510b62118015004e0524a378560883f1c541ec882e85231d743ad81011d81054e340916082970eccaa1406d80da28c209bc5f920bd02de3ec91ea80db052c05b8a1d0be228a40c58153052228d43eb85e70756279451c8cb50e121c1c38789f107f21e34512853d0b3e1e4c8c89163026e05044c1898b131224bc4808923126e127426c854d00da461c505406d8b3e267420f8543084a30d41bb85ad138a3d7450c91610f8e10b403694908f1b28d4514861d0c1e02f43c693ab1416286c37c85c9073e)))) (q (q (ReplayFast.packedGroup 6 0x20dc41f8403209e40541bd87a724664fec4d0808f048a16ac0324a4394c60ebc3ef840f07861f943e985c70bce06ec5b1879527e6262c4c4892311a224dc8a787c914322c7c5218b3b16c20ddc09a8adb04560d2a5b1c1bb167d290e1d787e5065a290c5884b618b5623d2594c1af02c60df2567c42f1f892ace42088352065298e0dd8a630fbe2d0246dc64911b52a1e1bb88ca94c7298c3ef8c9094c71f942ec81e1065a1f7c1d6840f0786298c18e8c7894c717640f087df18f21f9c3ef87d30792429480388e51082100c873901106a6306c161c2c905863b745898fd694870f2418e9007106e40524abc16f01ba06d24a6cfbb043a08941118f7b20563f1c70c49198a8e33fa47bcff1269e2f3a456c2d1288521f65ad83ed159d219e1668ad88cb319646c547ed8336363a34fc10111d91a260f9800f0b6119660cd8d348a871d2435484b70dad14ee29d822b0452342a29dcd03045e353a28dc7ed1b5d053e10e814e8a3308941104449802e1d0220ac87d18250cce27787631c750b5e1b282d71635096633682d90431055e1199396829f08946a7413d85664dfa01ec1571a8a00f47e381571a8a00f402185cf0a8a15042a385c31ade04f46b58d1b124e35d45d8823d1a6229c42a58d7109a612dc5c58c47044a0cf46ad8d6506be0cba09ec54102ae3514713803d0902485412c85cf0b86134414e90fa807b09640ab8d450b9e15142a085c31a1204f40ba814f1ade00f4117829d1a3635c40858751066635ac90a8e2709a214a42959297150e298c53e87991ae90cce25b88f6829f055c6a282591a12173c2a085c30c860ccc11f83851aea07c45f0945b001a346c14e8d6b09a634c46b884b70a962e2c6238223067a356c6b2835f165104f60ab8d4504b2173c2a085c3027a190c199823f1aea07c45f0945b1a360a746b584d31a6235c425b854b156604e4623413d82ae351412c8d091ade08bc68d810b007a09b414e8d710c521d4409e8d6b08d2556425b886712ae25349a68686827b055c6a285cf0a82151c2e192151c4e012c268814f0a5214ac6988a4314c604f453e403d9ade055c6a282591a12161c2be90fb1ad6124c23484151e9e51546ba803d1a6110566b58d1b0b9e170c6b884d3051a2f5201ecd0902ae351487d8d6b08d208bc2a0854b007a2e1c5eb88ef227a08c47068c951ab60bac0e3425984b2346a1c2c23f104909660ab8d4504b23424021823d2b3509660ab8d4504b2356c1188385008e116ca8f43859ace066c69842599ace15142a382531aca055c6a2854104b20cdc94b8d7484b3088c0358d6702ae35142a085870afa09641c2913d082a485471390fb2b12125220acd6f00d6161c2be8d6b092611a420a8c32870b35bc03581571a8a161c2be8be11ad6124c2348b6084b3055c6a285410c86096411f833328b635ac5b183851ae909660ab8d45039615142a18541242a389c87d8be10d2e1b9415242218cb655ca0ffc0452a51077e31782210cb61a1a0abc157176234c40ca8d1a82af342401881df04da08a46f388a5115a229c70688eb118607fc6b6811502ae35cc3a684e70626356c15582bd1ad239746b7862f08d64df20abcd0903fe35b401882291bce22b447588ab123221dc680853b04b2055c6b742599a1207fc6b68115006208a46f388ab10ee150433082591f4e07340098d5b00a601dc2318467089235aa12cc1df03a60a8a0ffcd09006208a46f388a7118622ac43b88a51c1a096423186591ade1a2428c8d2b00a2040c03a81ff0a36356a0ffc17503be09b415b81ff061e0d3462245199a12096432c8d6f0d121d843308463006208a46f388ab10ee077c0e9854109de195c29b8d5b01fa014c1518075038214647d3913d14251a2668482590cb235bc23180310452379c4528e0d1ae6139c6ad82390cce146434f87491ae1096668480310452379c455887703be074c7c88d2b1a360a8c085807700a6356c3448d6f0c7a1d9c12c469f9ade342401882291bce22947068d7309ce356c6bb82390ed62e62344c1df04da074c68d82a3249235cc3a5926e8cb3077c0e98f010545195e11c82da8a371d8411c86a28a3318f43b3869e89cf0ae4a204157822a08a4018862f0eaa11ac7c886870d12146403b80010a36195432c86570b4e126c0ab89291226139a780c54108c611a46b584c70885379e0ef826d20fa18e43178d75066635ba5d8c5410a8e463a458c4691e0110462a285410f510cce2a285411e21077e2a081df066635d46bb880b0f4d0cce19982851a350e162a58d3086670ccc5a58bbb0a820cec1a28d651a62379caa0433383be35dc20d8bd3045608741148d6f1ab634246828365082635a20efc1df1ade08ac6b382830a822d2c89e841517a5077e6b382831aee15142a083331ab608745a58243227a34245e98031082235a41c28d730572510445888a720fa077c31387a91ae90e163af90788667359c1418239169608a46848d0506ca0d7c6b48d6506660e145d84fa78a8a150c31e924a9f271ad439e4f9180a2040c03b4f4f902a3d3a163c057058e07fa7c7c57d285d3dde2f484d09ee322d444380ca9ed309c47524f6584da09d44468e569eb7372c13a8dd49ea339d413a8e7c9cdf39bc142828d04e63da2737ce651cde09bc7454e6584ea0a1c732489ba19a226c8694f4f8c8a) (q (ReplayFast.packedGroup 6 0x1a5461f8b650f9a37d44b941d7814e0b0c62985d921022c0c41b83e90baa2fd41ba8c25037229840eb9585113e439cab0958a83af030c063940f1895029e16185c70bb242041f481550fca1f7c053813502862d841ba8d4e814f20dc16183e902aa029c2ec9081167e075c0ecc3751621075e3ca85d9210226f44df87d3260a2cec93c85ab119a238485283dd19fe2bd2053c83705861764840815507d20eac3ef85d50fa6029c1a692d307be06e485288e71146561406181d70b562c545168a81281e33fc66e80c71831075e1f48155014e1f941a6832d0fa60eac96982c30bb242043ef87a71a9e1e6c6ad40a785860dd4161883710a605541f483ab0fa631dc3ca80a703b20c8463981d706950c863ca83ab0316179c29e914f0372246c4928dd114ca42dc44c8989033a1fdc36484af0eea14b463741d78b8e1f7c2ec9081162a1f945b081d71acd07661d585e7119a23448aa89890fee06e43648a6522f21dd43b68c6d0a4e14b43828c71243231ba0ebc21b0b56281c2e885f903a633fca27817f1271029e63b8795140a282450387df0bb2420458a83ab0fa619d434a8b6f104a075c0ea81d9014e359463940a78f2a0eac0c585e70a7a453c8108f390372246c4928dd106421ed485b8899131206743fb80a70d5612bc19a4d658fca1f7c2e885c70bf216ac5b08bb121c605ec94d48258b8e1f7c3f285d921022c545038695104a31dc42987e711aa31cc2d58bb122161e9471a8f85082e212a412cc7703a64fec41288d5265231ca591cb2322c535161d5818b063a0f7c1c894cb11c920de0aa83e9058620dc6a285c70bb242043f287df0fa60dd41968d6516c204d41d5818b1ad221bc63b8b3f07be06e41c88a8111ce228cac280c31ad705fc08d4d698bce1e54895898911a224dca5b8d6924f22c426b4cac31acf0de45b74d658f4e353c3cd81432322356e1d5818b10de31dc59f901307be06e41e28391150201344728cc31ba256da6a7cce928c62cea6a2c5d921020dd46984837858617648408b03106e06e45304837858617648408b0307d220dc1ef8d5a906f0b0c6a285d921022c0c41a883702aa0fa41d5818b0bce1f4c6a78d5b86ea30926a7cc5318a21edc6a78bbb214e260c47083a91bea2fd26a7cc5318a2013461f867d00aa106ca684d45906e05541f482c30bb242041d587df06ea2c0c61283df18a640cc1e281b914c2013402a8b670d46414a41bc15507d20b0c41b83f918a2176484083ab0fce1f7c58181b914c23514629804d187e19f402a84170d4641126a2c3c5177609945908fec9a6333cc63a8ac31679346e2328f2c9343078474d42c385860ebc2ec89a1069a0df24d0ca1903c231a241fc00f23b90b0e4d085c70fbe1f945b082550b56346c1e1815507d20ebc69583ab0fce17642e885f902c607848d48841107e100c0328c69180e0c7480882c31f5d26863ef83c302aa0fa41d583af0bb211f43d389a11a570664654825f165526864d091a89a370ebc61b4b0d82c62c348d047f3863a31a21f4c3af18fa1fcc1f48c8c9a1706dc58f43e982aa30b41f48175036e2c7c6818d0987f6214c3f287e70fbe17642e381e125de4b9491b81c5083a3ad498a8b13078a51cc3d24d03837e299a1f4cc8f155a1e541dc85e70bb217543e985c721022c7c2fa818907d2322c29e8143229e246c4928dd1125e22644c481b9033a1fdc53384af0d92441464343e98bb2420458f8189141e28342d5837518c205740dc8a6719fe30041f48d030346227c87395611a01340e2ea80c3018e503c6444cff90a61f9c2e383f90e52257412840f1884a01b470880f10e4e14023f9c3af18fa30b40aa85e70fa60ee467f8c8f0f2a1fcc4c48937296e34061bc8b7899ff0ee42f385d90fa6323c3ca87f3131224dc64a8aad211631840f08b1e992b06dc5564c4794065582619c31d1bfd16d61d285a702b20c743db83dd225a16d488c48bf928a22fa609c1751d352f56122837e956707845474a638bb2171c0d792370b0a4c524aed50317a905562ec815514c642044ae4a6382aa1f7c1d78a63156632aa5eac76d1763190431f90d2970f1ba43b6415582aa2e1c3ef8b8b836e2d020aac1550bb207841be415594c62e1c3ef85d90fa60fec6488cf90746062c5c592ef03c206bc60d8c7902aa0f7418e87b722312e2e3ef8636970f1f7c5644ab38fbe1f4c1ba8c91168233e463c83a325a525761d787df195520f641e87e50fbe17542e385f911ea2acca81843912ba134a21cc6090ba2171c98a90d3003204a421c923a9567171c3ef9325085a20f43f287a521c64c5433581291f61298e3ef8c54875f1f7c1d78c550bb22f545c38a63106e46a2531c7df081e0f0c1d783b31716298c5c38bf5185a309420183c92065298e5ea8b8b075e0ecc3ef840f0786298c2ec91a902c62ec455982ab0fce176441b904d035a2c4c1598fec97ab2e2c6224bb187960f446114b8b8bb207845c3c3af14c706ec58140658ce20192342c0570cb60adc3424a4396de0c745bc49a1906e413a1d7c7df081e0f0c531841314861f942ec81e1065a0ebc3f387d3134231148d48841080630646478c7710de429480882c32b3d26862f387d30f2a4fcc4c489370f9219d40e081c30f2a17640f083af081e26845568cb3154d26863f285d903c20cb43ef85d12352) (ReplayFast.packedGroup 6 0x2acc3ca87f71316248c13e412d858605b4855812f06e61f9412a87df26321b243e081b100da0f8c04f80a702aa0fa41d585e70fce1f4c2e885c70bf21fd44c5892304fa04b4a1585630b02189423b93fc84fb1ed4161809f014e0fa40aa85d915661e548a7857903bb06dc34941b18bb206c40f087df0fca4c64161816d07f2029c5318eb4836316d42ec816d05860fe441b90550bb205b4161806d07c60fe405385c7035e48dc0d8858501c6077420d8eb5264e0aa20eec16d0bb20b0c1fc81b100da0f8c91b80e310661f9482a832d0b6a4bbc04f80a702aa0fa41d587df0baa171c1e28d0705c20e1c1bf823108e609f436581dd08662a7241bd1fb109516d6161816d07f220d420e85b51d6205b43f283e300da420c3ef83c5106e0b0c0b683f9014e1f943ef8a6327f619141514837814e17640f08eb48b6b05b42ec82c307f206c22bcc5e7157e2b048958989126e52dc89e8a9888e31f943f3908304a10f8e4fe80a7135e05541f482c3014e54bc0b683f9039e18440e887e50fbe04e43d284710f2a28b20b6c0a702da05343da82c307d205542da83e3036e15e45528ac3158115e60a1857923222aa22bcc1430f361f4c6a243e3836e0fd43ef8aa1157a0f8c3d385788b6b029c2ec85b5106e078454a48378f6a16d40b6815507d20eac2ec883703c22cea41bc7d30b42247a2dac0a71d6a05b6053816d0b6a2a542da87b5013e029c161815507d2179c41b8ac5158e1e548958989126e52dc1b98a9a906f16d43da80a702aa0fa45538ac3158d16d60aa83e905861ed42da81b702da027c412c3730d2516d60b687b507d205543e981b716222bd42da8b3e82db0b0c1fd80a70fca1f7c82a85d90b8e06bc91b8a630b0a05b491987a527f618fc47a8219029226445ea47b58f6a029c2ec89a08f6b029c34ac69516051ba61ee8af4837b11cc0de84d925091a4e59f8b3d15b613663ca84af8cfe2c8a190c1b71679031e1a88bc2813f029c16187e50fbe17642e38853018e0fec04f905525ca06bc0d8859702da212c3938d0901ea20fc47a8eb4813f0b0c05392a3013e3ad20f1c1cd039e0b8204fc2c310a6031c04f85830bb2240403680a70fbe171c9928cfe818f031c0538eb503c6031c05383e902aa1f943ef83211d3616bc0db8b110b5e04e419683ab063a3c745748b3f107e1e54abf90130f4a4fec322827c8643029c06385c70fbe136474d82c3018e214c05383e9095e05520f1c0c70586214c05383e902aa1f7c2e383c503c6136419084af8b5e06dc58881390756062c3f387d3063a056459f89bd0f2a1edc1a49119119e0f1c1ee897515ea302c3948675095d16be54a8a8f15862a9a26cc027002a108c26c4321814e031c74d41e3818e029c75a40f1863a0c82063c2c310a6029c0aa87e50fbe171c3e083f5018e1844a9795170b0a4c943d280f1113e26f2078c9ab036e26e2063c2c307ea1f9406388530b8e1f7c2c285af11ea1e9c0b58253014e0fa4078841d078a0a5c0f1864188e2065474c8eb307163a3a238cf3f1e360e2c79141e3a98a2a3a078c2c307ea214c20e82c307ea1f9406381712546214c23887210baa03c42e387df0b0a38d42d788f50c8208541e287e7014e16540b5825303c61a4c3ac94750546003c589809b0236195e1d787b483c71e9c32b8939104a09fc1e286e905462c4c08d81e2904b2b440db8a968caf195c00794752b1d195e04b809b296214bca554641a27a0b0a2d7c2c32546214c2388727018e1f942ea80f11c6a1f042c285c7014e05345d8816b029201042fc84390c964c3441e81712a0620fc07d811b17b5031e161885308e21c8495183f50f82029c3f280c704aa0dc41b982150ae700348f840c78fca0b0c42984710baa4a8c0788e350cae029c1f480c707c6493a1d7c1b70ae5031e3ef87e50586214c23887270baa4a8c0788e350cae209441b85af0e0a029c0db83af018e489c296857383722902063c155036e17d405383e90316179c3e98abb15422ac455a80c70a0a4c0424d915f0ae624421d7c5c72856189c161885308e21c841fa80a702aa17642b18def0c9e19041d787cd8f2a2aca1d7c2c310a61d140aa83e907560ebc3ef8f3f206241447c5813f078a09b45ed822b01fa21ea2d7c2c310a611c439087270baa4a8c07887e51c6a195c41288370f9a029c2d748378586214c238872125460fd43e080a702aa1f943ef85c70bf220dc0a687a7113f06dc55e879b02863d5a41bd44b0b5223d412a957d06e1209605386948f9b0fd43e085d10bf2476cab7846106e200648554695836e2a8a32bcb030586214c23887270e424a8c1fa80a702aa0fa43ef86950f2a1ed41b9841d078a1ba432b8a8b164619d434194b11521195e161837307ea1f04053815507d20eac3f287e70fbe171c2fc813915ea2b6c32b87cd06e242ac12a8019003e004447a826b01f616a4598809b16891f3656d8af5127a08549cb8017289609ac5a28b308caf1e540a68b3b0f4e15e446a82b5057608ac7878ed10cae3d2a3daca950d5706fc5234695814e176455944af970e094219ac14320dd0c861ee81fb222d075e37784d0814f171c16180a7140217648408b0313fa20dc429815507d20eac3f287e70fbe1f4c62981d707f24a8c394926b184a09442c187af07be25743d392af20620f14374876d0d26))) (q (ReplayFast.packedGroup 6 0x315ca308c5284c3290c61684bf0d2a09841778bf527ee315c2ce8b0307ce12f66248c4d0d9e30fc05f84bd1206315c3ec80e1031613022cec52522b112f6288842b0979130662b85f3189a14f462485e51c4a24bc24c91d5187e144421584bd120e23f42ce9201105a1d2c23642619486312434a826105de2fd2130c5ab0d9e02fc2f28c2d0316290c1cb80e104c2436c5e3813508524cec44a8909098212f424c851123aa30fa130c0e1077a16ac55485410bee200c40a9253121a0514737811b039e11dc130911c921b16ac48680911e152436070811a897f31245218b450d2a3134625806d0e8a30b40c583970bca02fc367850709362d3c25f890d11324cec09a8c3f01224f44a8c91a7082e06ac1778bf52a3a4d440144b4f8a22118c36780bf0bca1d1424d84bf120624348aa889923a24cec06181350d2a14c462685ab1e1604725a2c5e10a7a30b40c58c4b0be2312428380bf0d9e126c25f8903125e1f6457cc4170356315a575c7710eda14bc9f24ae5882e06aa521cad314860794a8d8e9a95a72fd4174958a9487105c5214ad183162aca560c26328862afe05881ac948728044fe8a4295671f6412483e521aa495a521c163035e061c2e481b3246e307c616839714864e1c62b8c5317ea309497480e32b4231745308c4d1326265405c85e1112224dc0ce813506f202345b29217187d290e0b18c2d183e2e8c1de82ab04c6092420d83751fe64b145218c2893730d344dc83e107da2b924dcc9b9179d2aa62f590fb2b862f1a552c5eb0ac52a76021823303dd2a661468e56952f3a3c1468ffe952309cc13a8e5e951709bc13a8f9e94db09bc1428e9094c7290c5f983e117e1290e1f283eb1845278673882731ed5105605284151f2926e65758bc5063a27824dbc00f136d26ae73982731ed923d648c88f49343182c30691ab04d12636321888c92ff25fc7c4826f1fdd25fe13a92b2831b1f640c683e7280227ac4c982472a55252602181ee923f0cb4195861b003e09a2480c5c10b9a206a47aca6d0bb523ce08a81031c9d22be5fc8287050a3b2a44fc83f2ace4b2a3d2c6430d391dfea9882db03651b962f485fb0322128c3d285db0dee1b943bf487d8bda447a419c83315b520f60c5898c87df0fbc9ba4837906e2d3c5a883e116b520de41b83e507ba2dca41bcb6d07d62dea419c1b914992096569887d169d1fde06291c08fcf1f340b183fb036642040c781870b922dbc5bc8b9b16ca27144e185e702c61e549829019172e0f7463380e316ad1f3656d87eb033e1ed65cd8b6516de2e74a138ada8f4b17a491647478dde0cfc296947b054a389ca268f768db71b2cae24693811646ba328c0df024116d603c91a88b4318cc1a488f30db515e61d6839d186115565218b6488ef428ca24443983822b1a219d44f29750fa627a81b487c717aca45438b85aa016c277811904fd0e1e3a38af8869318cc01c842085871d1c4a4427f815a03d203ac075115e4dc2116c62f045a41f212bc8750219087e052821f04f2095a128c5f90bee1cfa0eec5ed09a106c6016949882db17b4266415580da1cf49878738825b192414e888c814f09d408182b115ba433c189405f8bb205541f482c3013e05b43da805f120206c405381b7104a0772053c15507d2029c04f816d0f6a017c2ec890103621cdc16183ab0b5e0dcc09685cb069106c60b6805f0bb224040538a8e80bf1ed405383e902aa06c402f85af151e07762f385a7036e49ec588405f83621ed4161809f014e0fa40aa87e50fbe17643e985c706e6017c128838715661e540ee827e870f171c3ef87e5014e0b0c1b9805f03621ed404f83e902aa176447a85a915660d263ca81dd15622b1433e8b2284ff2dac2bc42518b3623d40ded205253a1684563412d956a2b1461e8a9a80bf029c0a687e504aa04d409687c100da1ed41f182c302da0fe404f81550bb2017c2c285a90aaa155c1b886a3041e438c32881d30f9a1ed40aa83e90756179c1a588d113124c4202fc0a7029a1f9412a87c100da0f8c161816d07f21f9c3ef85c70bf2094421c93fb02aa0fa416180a7013e05b41fc81b10fca09542e3814d0fbe1f9c1f1806d0f8209445d885f90872192c304812d0f6a17440de8de92ade017c2cc4097967a06dc562405f8b8e1f7c3f387e5014e05b416183f907c601b43e0825504a217e40a684390c96182472c812d0baa134c1a4899100be025c13f82cd02410d262ea85c7025a1f7c3f387e5014e05b416183f907c601b43e0825504a217e40a684390c96134c5d8809f242209fc166811a84ff1f9412a82c302da0fe404f815507d21f7c15183c5070e09dc13ecbdf0d962f9a0dec83f00da0dc44bf8041261a17542e384d30a6204940de4251829a18943d2820f262a04a41b8412d8f8201b43da83e3058605b41fc80a70fca1f9c3ef85c7263204b413e862521060944107837105c20dcc20d858502d6440c13f9315029909f60b6812d1cb21f7c3f293190d921f040d887b505860fe404f80a702aa0fa41d585e70bb21f4c2fc837304fa04d40a684390b0a16a41b8828f156606f43ca812502361fdc29882cd13121bd446883c5069240c41c58fea84fb0b0c1b986c90b8e09f2096c6c9036201b41f1816d05861f942e3825506e604b4841827da8561ed4053815507d20eac2f385d90fa6) (q (ReplayFast.packedGroup 6 0x73c89e85eb0f424bdc2ea87e306d60b4416988f506da1db21b5d3b716260daa4b6d4232ada2082486c7710cc21dd2483c5eb0fc21e7c40f48f5884a241c036486190c20a0c1448e7290c33aac1428f868e3f20fc00f800f0bd64c5455285a924851a3e0e889c72a5e228230fc72b00da4e9a2f7c52716690fbe1f78ea904e63faa1f7c28904e23a3a1b6c68f22fd0a0614082250446374a140cdc9045e39ea06cc11f1d621dc2069c0d301b209cc7b440d981a63f9c1448e8a81a70a2c14682751d05004e009841701b2004c069885505021bb440e836b924e046a069c0d310aa0dcc00983f104da0a041368a432555036600980d904da0dac456841725550dae42a8280858b4b7c0f883c10eda4cb4304860b0e85036600983f107e6215406980d90dda0ef440e83730bde249ca08800d250203ea06cc0d900250a0620b837312a5034e00983f101a603661f98d5281a7215437683bd172a368440e82a1276e4ac4a2687e3004b1504a28401390aa10741de83730e3e0094069876d0ee207c4297852727ca01b41408e6f1aa617ec7198e3102de546c06880d70bae176406c881b002618fc47a88610d42199c1b8428190aa0dcc20e83bd004a034c3b681f10e3e449c99f82e51689034e0128855083a0ef41b9871f224e4b7c069933f05ca354c13082c51ece0fbc0ea82811da609cc72342c585ca3d9c17483ee81a7215420e8805102a00941de83730e3e0b14069836b1aa649f406b80d101b301b407d89dd12d9034e06980e101b20b8403681cd041e0ca48bd436b90aa10741de837325be1c7c37582c504c220541cb912706d61d9c092805b01364cdc30f848b03aa2f1c4ef923724fa0344036802905d2278460c879913d90dae42a841d04c20b141de837325be201440c80250e3e449c3b9852f0a4e0464036861f12722ffc0e6836b06da018422980fb166614ecab742c590aa10741de837325be009438f8977121a083c3338773023226a45a58bab27ba37e41148fa1058a3db24d4c41d077a0dcc96f912704c2187c0ea89aa921b25dc0088855083a0ef41b988151032009438f839705c226442c2816f262a24346a98a8f04c207543914977802a004c3738855083a201440a802506e645ec3de878706be25dc08c808b0d421dca4bbc02510aa10741de83730e3e0b8496f890d12ee2eacac98df904520ad47b0497784c207546fb892f84463d82486c41d077a0dcc8938b4b04c2187e5ab8b4b125e2de2012c855083a2a74012872b0e4a034c06c806d12ee2054402875d0c3e54bc8bd812500820ca230fc90d10aa10741b9861f004a1c9454e80d30e5601b44bb86eb287e1d743738805102a206406c8261072e25fc4ef81d526be2be4194917b136a06dc4d443298c461ef4194802895f3004c008917b0326151462049df8e462a3a4bfd0db154a04942d4938e92ef243442a841d0c3e09841de83730e3e0e5c73781d321f618c4a8f8a8f154a1c8e46a8591967611be0db8abc81ab0cec19e8f06804b243430f8a9d10aa0dcc20e83bd224e164429380d5004a25fc0f88774804b1c8c2fb8819102a201437586e724a600940c984f50b122464237858b2a2d009601289770f7a0ca619487868b23449c42a83730c3e24344ef8a9d05b610741de87430c1219841e0921b12fe206440285911322006400f80fa8b23162c2c8817109ea02ac07d49df90aa10741de860b0dbe0f044bf490d8c3e21541b98a9d05b610741de871f224e17ec91b8e331c6205bca8d927d0ba626443a18a5121f24ac41b885831219187e42a8373153a0b6c20e83bd224e2d2c6a992371c6638c40b7951b24fa277c2ec93e10c3e43e43a189918c2a1f0c652461faa3605bc718923714f60dc42c187c30e86182c30f92b108a61a4c4c886a112712a7642a841d077a0dcc893933f153a2a2c57c8b459aa625fe42a841d077a25fc1304af98eba04824bfc71f12fd2a2e0f78043023525fe4bf8a8b07dd2a7642a841d077a0dcc38f82df0e561c940e6835f06da01b42378a9c951707545458f6c953b215420e83bd267e354c42a841d077a0dcc38f82df1cde2a7408d446f902a2014237471f95d6290c0908ad30a5e003c2d882690e3e3912575c0ad1d6216c4575826895a7290c090811b0a5e026c00b805d04d21c7c1734a4384c6510c090811b002e003c297809a925f092449783e505d22e7a497c2e9153604e478b951f1ecd24362f583bd15524c5440a8e6e920f149c27d4903992a2c7a418c1b716851f460a1914f217a1f42237c78722f509865698af9120e0984481841b1486314c3d98c2d07ce1a540c587d9077a0e5c02a841706ea30940ae846f121a07c44bf824707262394473911321ce228c4c9835b2b0a20c40fc80c3283d11be48382611206290c34a8375184a057420b8af90836314c3d98c2d07ce17cc40a88050dd611bc6249159017e30fc6c48c4d08863ab2237cc490d2a14bc2938c3f1b12312c2d1846f1899243690d8c4929621dd43b68c3f0a4e1c1462595d51061241e5218b029207290c573426198a20bbc1308bf48b3b06fc54241eb828617840f5914e897f038c7a444bd8b562aa2130cc2d14862c0c9fb8c5707ce1a5457382610bda17ac6268b450b3a12f2130ca4315ce098434a84bf11fb0244a8444c1830a04d40ce44bf95ca30fc6168a431606) (ReplayFast.packedGroup 6 0x4b7c40c86df0dd6251c06a8261123e0cac00c832d0c2a085c20b8783258627cc0e880c70dce1a847b3895303060044229813102c2007caa08d79135616648308c4103aa3d0c9ed882481ab02cc40c8805077a004c1bc885525be1bac0638b4b0c22053c06a84172a820cb43c1832b0afe06ac30a8019003e058409882171272564c5d0818311ee16648308c4117563d0c9ed414f877a1bac36f894710aa20146c48443176e2ee45da93df177d035642a8013018e18441de80b3103220144f9837925be1b7c20b81ab297e155c47c8163246e0d446ef8265272a272c88e89528167004c1bc83bd10aa19043b6872f0166247c583853327ee23e416980d50aae2eea06ac3bd0d823e94299891f04c20a040ea8ba1064e03543788803102e11dc0a78d40864f399c1468f74850315544f140b390aa004c1de80b30c821db439784170356149c1bc840f0e8a03f4480811b085e0b141308e6f21f618c45378280858b2d2cac9893914de0b1447c8326920305f40438183023207bc0d98e6f1776155caa0832d0f021e0c30a890120c11cbe1ba80128c83004c1ba885500260ef41bc80b30ec2031c320841727ca2baca018d050235190642a8013077a0de40f880c71cde18461de837903e2105c0d584f91776155c196860d2a6d155e0e494be89f323e421b835115a62e92059c01306f20ef406388550eea1dc448689c703e21a849f2860d0c1e184431f841706ea06ac27c832d01662d2cac982af064f07245dd42af96e223e43a141c993722f0a0b9c5ed0d42309c31f92f0818f45e400940b384c2268c06a872e8027004c1de80b300571bb415240138166004c42a840f0e8a03f43f58173055e0c9c4968557018e354c10d857f1fbe3de418c88c5118622a44a0864103924d7483e90a1203e385c015902501264892320c6350c72409481486eb0dbe251a2bfca1d0655155e5e5831d17850c9e0b982af016639bc37586df128e09840098855064e43141aac3550aae09bc4d5455793560cec1428e8e86ab267c4f3432782e60abc0598e6f0dd61b7c4a38327227a1c7c2a084172396201440c86e70436098400988550e8a436c552897f0afe161492185270eba00448a4832b03264ba41aa899f0aad0d5607e89f506aa190460049f586760cf47298ef71a1a3c0a4f9c06d11ea17dc06f925292a7049449c875d05c220da2abcf631fba0d14789432780260dfa157c1730166004c42a840f0e8a03f487d8a6f055e18c40f881ef25be2a2ca8f80430eda0b6c20b80c704c20a064a983270aae0a024a9ca9104e609d42c0cec9067a3a5a157c17310aa08f408d8417046202cc2c08d5301ba0abc5d5458182e644f442a823f2436254c20b8231047a086c87d80b3081e1d1407e8581064d254e2f586df2842251c9944327864e155e14689f31ff63eac70582b50aad0c9e7458e891b9639d47438e85056a0c9a2c0c173227a08c411e823f21f602cc207874501fa254c552881504e63d6c13a8f510b023b0a4a9c17310aa04b413982751d9522eea1092a510391a3e1128221856e08822abc22f0aad160611782ad0aaf29dc0e3422194ee08821a7c0530cb64bfa0b9c34f0166004c42a8581255622ec4a9890720fe27d402a868f107e43bc3d085571bda05cc40092b9166a1db4094866d034f01fc122417390aa160405992ab1176004c1a78953120e41fc4fa805524fe43bc2ab8ded0f4220fc34785eb0a82486c41086df0bde45ec255889f0bb600340088089048a19c40b981a708392cd640092b90eda19ac3348fb093eb004c2c080b32556031a45dc0b30b024aac00988551176254e89e80c69177241c19688a11d35160642a85810166034c59a92a721f6254c10d840f0e8a03f489e80550a9227d418c88c517a226a475588bb2095160659a864d16be010c00a895303960d3c42a86df024a44f4118875d120e2aa431285810b0619ca5a2cfe9057e3b6259ad0fb10aa2074a2a895315f32a9489e48f5884e23d24a9c85512a5290e13982891fc90d3e1a78af914852cce5998fed05123a42599c27304e23aaa57cd3550249290e05980132556290c0634ad385564e641574a43869e3c9a157ca431f920abc7d64a43855a0ad47f949ed858223024efc0cb110e231a38cc5ff0e3113e63338d052a16048a1b6d40d04e2526a1b5c425084e13e403640c7818e354a1a7c7670a4e01b4059801301a60d3c11f837e869f215475a925f0bd620841bf868f06d902ce0098eb50bd60dac0098855069e25b41bf89df115a0b4c059922f0235277e42a834f083926d6a238b11163e0f845a149a987460ed45e5492d84c22eea1a7c39706d6091c009834f125a3a6c4d48aa7155a2a544e48ac69353004c74d841703562a721a7c41706d62d242f589df002621544f6881510061e7c3d089c7136a0dfc297876d135208e41a749ed882e06ac1cb88550bd60dac4ef801321f2428c132826925de1c7c4f6881b00aa1f4c5218a9d9a1606dc58892731685290e5538aad152a4b4c56349ed801e02b456949df96922b7a059c36b0dd61b7c13480ad0166048429789df227a17ac38f88011351278605681208423084449c49df84d2005c00780ad0136046a4e3c771257e04824dac1cf0c3e2c1a4d4c00f016220fc7c7952286d7004c1b5837e92ef06dc59d436b90aa0ef420e86ed103a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f942ab8a7d013e499c60a82f30e49053e0a78c1f0e5d103613683c487532f942ab92f8864f0ea41938665081a2f941de872b99d231cc6268f1f19da33aca628b230cfe44f43f3440d8cca31cc1d4840d0e5633b2206c26d0fb23c7c206472b87522b9413683c5075119961ba8327875219943958326881b3174496899319d637948e9432798e62f9455e839719d20c9c67687230fb2317493a892d13261d446758de50bce1fd2193cce90f6e289451081b71676307c67587d723a6260c4c488e1126e10340df90ff182a29f41938cbe8e570ea43328be5157a062c1cb8ce90e5633b42c887b302de2acc69d472b8752199489383c48ccb2af40a68c4d027219946398723063a06dc59d83fb246e0cac20d8f248ccb199467687c107ea017c20d88468ccb0ef42c4cc4d19d6478c67443a98cca2f941d3872b19d20dd4639877d19da200c59d83df1136305412483a919d617b442885888753062c2f383a891374fdc675882595863132401cce906ea31cc1d383fb183e48dc62687a7298a0cac18e90128efb0dd463987479e3e3132397d57916751cae5f28abd0e8e31cc4bb872b19da0e9c60f872e8e572af43958ce88e8f2f941d3874719da449c397474799d22af40c58be5074e16443d98ab3182a546c97c46658cca44f41ba8b9718e63134674867f1e3e33b42198ceb298a2c8a332c665086633ac1d5872f99d22af40a687a7298a313409c8f328e5749d433f8725a27a2e5a332c6651d691c8e55e8ced24e631ca332c665227a10745cb83f319d233b40de867f28ba2cea332c14d0c8231343a286650dee54841548cd9157a33a467681d30e1604e41d18f310e46546c39f46658e8a215a320ca7d037e2af22bfc52d024a05fc2bf4611a46e038c0d9457f8dde14b419f91770afd17be3dc8ab28b83003c135457f8b4a15fa1a8c6ef0a5a0d543a382a5011e0d44758811e8b4b049409093471d621dba2c4c96d1fd9155e2ab94e68aff389c15145578a5a1bbc19f93470ee90c9e1fb832689f314b406e812088871f041fa885300be211a1d4d0a711d20ea2219c5ed077a1bdca05440d87ba42ea1e6c3bd08390d5619f8be128f50d46294949c864f3b1c22942c5990a484c85c41538a16534c0a942af87e6114a0a9c5a500e6054a109c21319ca1c3c61042138e1a2bc2108d32711365044a9641db816e126c9e74197a5560a7c5a5417d80860a8a06ac0df0a4e0482059c0df0a4e13f44a185d72ab9008606a80210ece02cc09240c79f4608a472140b38042004c0598379018e035437386a10cca18548c9814f10aa021c0bf817d03063ea47d895230799008606a86ed00260de442a92df0042065c7678fa3270a41d20cbc0d50dda065c5dd88550026031c059837906ea035437692df0042065c5f48b4b21de1e64862832d1c0e241c3418bd6832f0354376801301660de442a92df10c105ce0b98283050a3aa20b9cf85051239c2010c0d50dda004c059837910aa4b7c36f86e7029e0dd420e80c71026008430a86170c321ea42f7807d02e62ffc6904173a34e16ac2a086190c2e049408d875d02e6051c9078265255610ca0b9c5ab2a46455c90e8185001a003c339816326f501f62d581728043035440980130dce053c063807d0eba00843d485ab024a05ce0bf8f0a804301f442a80130166035436f80210eba05cc395841d06ea188c31082af081905ce20e87431f86048203ec0d51002204c376801301660de442a92df0dbe1b9c0a783750ee6149c036807d039e09a47248625002e02c42a282172712176a03ec01301660354376837925be01f41ba837911f2084c9558b4b127205fc0cb407d90aa1dcc010801301660dd406a86ed06f24b7c20e840d02e6542c10b807d023505ce17181191f69008642a931f01aa1b7c00980b310aa384460f841d0bf21b9c409814f018e05cc87a85830b2e16242c9919513b200842558193216905ce1ba841d042205cc0bf818303923c2c8d841738eba049206ac01301660dd41bc8855083a207406a87750eda149c74a806d02e6076c2e085c30bd64ac410881c902360b743a18c1f16264e8c22d80d32b3652ea108c8430efa1f120edc01310aa02cc20e837501aa1dd4293806d02e61db4410940b0ba217343f087e30e861f1416e811b0393060c830417390aa1db440e86090c2a186439287210f5217ac2d58821081a058c59a40d590aa02cc40e801306ea0de420e80c724be464c35092a90cca17ac2d58bcd10421e047d8817b02fa4ab406a88a11775053e0098379018e2154296921b0dd624340b940b3818e215400980b30a5a486c375890d0dd621541bc817281ab046c4568e6e816702cc1de88550026105c1bc837502f605fc0d5951f218a03545a5814f11f213e40d980d70421053e5dd81c91c5208a47c640d590aa004c05983bd06f2547c0bf80d502362bac73740d581660ef4063885500261b7c4a3880528aa36244db826906ea431406a835504c1035600980b3077a21540bf81250ece046c1ba90c5082e06ac1bc945501aa2d2c16293dd272a23e40e440d5877a24b2059c01306ea02cc36f86eb077a251c009885506f24b7c06a8261029e105c0d581db03aa3c1c0d28f7883b70de419388f90aaa076c5bc9377173d0c9e13288371ecd0a066978d47067a35520a7c013016620141de837910aa) (ReplayFast.packedGroup 6 0xf0c1a8889a94572a0421c8a2b16c527063338c048bef17dc3e189c095a718943d0843d26c92afe99382a2957b128c1ab84350a5205140414ab3887e0cfa30fc60f0c42187a543d513225d28be42785b68aff33cc2bf843916c6070c5408a2baa36528c512cc8f18ee33ec78f8c52944315042d58c35276a1f040b385f90fce1004335951700be275c42f85eb1442294439e84f708ba427c4ad8a7b028e436a510c167143b2a1c1b84a0382c642224fac7df0bd60f8ca6c90da88e311c488849f3946e101c51c8b5c933b26749e549e79e3e2d924f1c0df219520f62f3883c93b319bc82949cb958a263c67b49c78d8e553c2e2909d21b5075e29681d681d3051c07449b98382268e78f8aa28f1f1e3c648499fa1c21caa4cec145028e038a4c7cc7518a249cc64649818e2a57549a4497f809612424bbc4fb00d925c687d898092db324c60e824917d9232e0e681cf05bd20b6036920e87a317c490f43b396c6070c540843918a60f4464783cf076633e43ec818b028617cc2f0853d1e3e31dca8d8c1905f233cc41689930d1624ac24c8adf11963342416d349105a337438280b287a30f4467d49538b5a49b230fc61f084e49740364945817e29d2496c5d303690c1e18382f716ad1c4e63d8b9f03f630721ecc3d9079e3002388c7110e262512480ca6114ca3c7c53348f783822b121d6c39d075a30b2471c11b217e022403f91bd162d019e2cc867100cd1e3e78f8c548af30ff477c43b3876617843cd93f124b515ae944855087a32d8c0e18a810872528c62983ad02860f443f5805f0bc215242078a2f1456306464788e319e6213cac189710af231dc66e8cd105d60bc424d856b17d22e6c3c786ed11d2330c2278505097223ec302945e91d31a64a5848e38872528c2bfc2f9183115e670a857f077d0f461e881c315010f462bc83d116c61f0421c81671c22017c2008ddf13ae47d491b95170ec627e21e8cb630872528c1e885e1191e31dc6298cf9031630ea2bcc40f10be15243d385790786413c629879b19f1237637a936c91974a2c8bc8cc291370bac5f443d1913631941e88c02915b191c24848a181be237486f489b87960f245fe484b8806209491b806d097d2096201899d01de165c0d948038536508a3fac80f10bd1f9e3e084010b13212c2c4884c8fbb43d4371910a8fb7212c424859719c51df63a08eb1157d058600c816124751d1e6258c3f28be3122397c5f1243e2ad230dc6150c351cae39b806d21051c962e981ac8ad70c74846906f119a15b42b592cc8e47103c577461b8c361cf2332c6f7228d16ce06f91368b23037c6f944f98ba6232a127c59119cd07f624d85070bca1c342f9818b23de1f6427c415b818a143209fc5b306a60e343ed87dd02b6057c8f6813f03fa093ca87463983f64544a9a45b3873a062c1e8831d212242941a3908d06a60e340ad815f0b661f6c3ee863903fa093c0ce8037001516462c8856f05f23052320c4010365169606b80688b2315bc1cf85911be216946398b3b294633b43a38c8a8b4b546c59d4591837615ba2c4c7df10bd0ea628391530e1e0ea22b7c013194102060b7895701ba0204a1e895a89c338340e341db8fb217cc0ed44df8be21edc33e850b21fe113c4b9890522aa137a1d4cde313050e7e0098ca103822af2197ca03242d027e3678bea8027322c009809f073e0cbc3be8cec865f058c840885306ea063c87287bb065e214c75b837507f631cc60a8c3318990e7e04f839f00421cba1cfcc8b00260dd459d8ceb18e62094674409f99ce322c009877d073e027c60f8cec873f004c1ba872b0025027e64580130efa027a172c67d0b46263a04fcc8b0e5e339c676809f05ca004c60a8851224e33a463982ef17ca0ef489e8b972b4e31340fd83a3009a1a8c95a8fbe813f322c673801306ea027c6668ceb09c231cc1d587d725a2260c47090a518990b9617293f719d90b963978ceb0026027c1cf80e10752333464583ab19ce1f5c67683f90e6e0b9412392d1130623841c9837509c32cec1ef8c72873f336467583a9199a13840488c8b0b1217941d58ce709364b441cf89830ade45548df44e1875214c46458ccd0b1217941d58ce709364b441cf89830ade4554a7c84e08b13141c67345579ca2042476044f99326265c495891528f911be2f9849b0e2a4d244c9901b132d0ea60c4818b163906f62e285d5103d053e02f94368027053c6458ceb037a339c0098640837b027c6668ce9157a053462683a3027206f467687230b224be493e83a919b224544cb80b6837b21440d584171e69053e55e8c8b19d2053c0de88530aae33b20dec3ab19d22af404f8ccd037a339c96889831312455449b81bf14fa11bc59d83a918e65404a9a8055172d053e3f58ce9029e2af21d4d51b24fa4cfc60a8cd901862c62193c5e707721e548c1409f813e322a0a7c14d189a1e9ca6281391ead027e04f8ced0efa13e455e818b013e33b41938ce719d216443d983a910aa33ac97c852d029e238c5f286ef067e169415243a98fb244fc60a925707ca264c88990bb075113e655e809f19da0c9c67384f910aa16222abd1e3189913e61cb8abd0316027c676832719ce33a42c887b325f2155c5f28ab3029f13e460a409f864e339c0a78ceb013e0eac4298ce90f4e5314827409f864e339c0a78853081a)) (q (ReplayFast.packedGroup 6 0xd440e189a514ce2994530817d260a29f42f5857e8297002c0328a39146e058c0e1916d15090196032800b029609b4a4b414b8646058c1368ac107620d44207814b077e0e44126884f166509361928b2105d609321c8c2eb1fda2fec5fa8c01109e0f2460d432597f60924630432385d6307218dd33d2a09052e1bb814a85ef02e44a2417d94c205f45324065801601941bb80650386058c207832308021f043bf81b3246e0dc41d6831b04a6052c51093c9049e037c17b8a608297100491b81630f821dfc1b882530c422e8ca8b90592a621d8c4fc814a864730741788b9e827f45dc0a2860280cb070c032832281ab490c154406582c6181c6ef83cf06a222e4047806517f627c44f78bf5260a0b2460a4069a04e1d2481240658c0e0f3c45c806501aa309403482f918e901a65e18a07141228143f5808f06a22dec42786ed29ce31c44748c6f093631b40348505089e31cc3cb8143247e517c25c87b10c0903561e786071172035433c8351260a093c1c881630b560c94047813e87230be451343258bf61094213806d27de037c2808843036504fe8d38163267a48aa06ac3cf0c0e22e403287eb011e2dec42780d513fa2eec62586ed29ce23a46248c3f0bca126c2828069189a10ac09f858321ea1c143a39219032a12ec488413f989a312c61f844f1892141424d89fb13fe0d443db818b075a103c50183cb026a0c943a3839111f501a64278e1100d103567088351081e4c1406a89dd077e28bc5f240d5863a0d44982884f16f638443db808f03160eb437694e711d2035466c8a23143e32fc66683cb0b0643d438292191222244c44888cf222624dc873813e87972e941a8840f140611ec09a84451c2e407c8128469096e471c449819c81ab0c7442785ab08a211ec0e681cf1f720ab47ef40658796023c0b18ddf03160d441d6840f078601945058a0718f230942f387d72256260c4c588e112460e4c8a782b118e60be499e91a718ea00a406a94e701ae31c46378d2d07a1019604784ff00ca19e617c8c5080cb0d441e48a3500c913fe1a887b7011e058c6ef8e1100ca27f462a84ff189a0b2699e91a72451019620783c302c6377c1d685fb06a20f24982831d146633ac2a085ab16ba4cf48d3847b0052405406b883b107201941644607879e070c2078a6514c2294c1bd8351260a29f40be89a5134e3c24228c84f0dda48c4ab481350f12465c846876d119e2c1a1e7c1c3066a299a1c8c60509710cd60b18ddf18c20d443db8c2d141a283c2078797191616ac99e8a03028a05fc914432386a2103c63d8c93150a27cc676930518ad0c1e5ae8c7285ef17841a8859f066901a60b18ddf16ba4cf4ab491a7259e465c01485930eda035c72e8068849b306c1e48c00849707ec1a9417d94ce0f24541415f8bce44aa0a5c30714ba0bdc1788a4c8017103c50c87231726546c556817d0762062c47183cf0fb20d44487899322260e4c126824b0722265449b8de5112226b44d88723172603743d985f3154e0c0c8948323064a23dc17e827304ea2a6c0a592eb1562168c92687cf0c5619e4303895f0f3a14f42f0819d0282002c0af845112512e4e1a888e30f6605f41d889b995422b4455648e382fa0c0c47143358f320cd2471c17d188a103c5658ac52b06556c1758aa082fb45041a8872302fa558c54a417d8e4605f44dc951b05f22a820becb9315920d440be8aad073a0f3c487840f15de28644dc951b15420bc454d816f03161f644c991130726091c47b87b315461e5c1cf82b30562238c06f8abb17622ad42f2846e97631bb44d989af0d2214b455881dd089e126488448e3936626bc0d685d711c52e4e1a8817d155a243c4c98de50bce44ac55149b9955a05f44dc8aa682fb103c0be8acb15de28644d78b9301ba212c08d808906122a6a5c9caa105f205f209fc35107960e743db831d211e04fc852417d881e2e4c0be8acb158a2a54ac18c4482fb103c5778a1911ee26bc4d98acb17624164a8d840102de54c4229877d0ec61d6c0be812497630d445648aad154e0f245514ba58bc21794666456b8b3e1e4c2b547978bc2050c89d44ff8bbe1e5a1b5c36b09fd187e30f916a879b21541e643878c520e1a20ac27b08292e1e1468e64886318b421849cd87ee27323a7c2270e9d2dee01094c28c3f109430f422d806208b21a4c4b70691255e1fe8956947b0a6c51e454f8bc2153a030c0612aad2dce3178eae81d316ac0744a738bf229ca5b6c5df2b8d2d8e0c095ac96b7086cac949cdaa3627325a8c3d91abd2d3e0e695a28e2f1c5c40e4b35839e470a161c65505850b267d78edd059240421e4c3c919652c76301849496334c9c14f471d8b261ef438e4b1782023782583c6751c5d2bc62b883d095d71d448224a2b8f7653f2473c40308e1226e06e88cb28ad16de5d8869a8aff319c308435183860d4221cc16707fa18420adc71502b50ece3758529157a4ee21a8c439150228ac1a88c1906ee0bc45cd435196c610e41d98ce90b5628b4518857f081e058c5ae933d1bbe101c1a8884f0b6e280c1df90c5028a05fc376953d005243d43b680d70b2639749f1435188720ecc6748c77191e30641e5839d031616ac2bf840f19f2179c3eb8c53140621bc1e190a5218a35ec4738c8f19f21f5c5168a3106a233445b89085256e33721a8cc19081e) (q (ReplayFast.packedGroup 6 0x439c31c8d00894b129478f8c7517f651148f744a598023184646944517b90ece1de81630bd6319c42a86ed25ee20743f1837928224eda075d287077a324c60e8c7b063a03ac42a8cf7076625cc87f8cc7009a0bec54243b3983a31ec1ee88d706a70d4c1bc871281d7241c196901481071114126800b17a630dc5958cad19521ecc25c800b186e32b463e8f1f18d2285c50983cb0bd616ac2a0800b195a31f478f8c690fb2062c65487b302c617ec50b8a13180e0f9492b8993132a444c49b8393048e0ecc653885d21fe325c8a19519234a45fc0418c9b03fa327ca0387bd28a6189440d84a50f120094a5b8191031e2dfc01480eb0411020e8a1917f0bd654642a086f70cca0d5c21a879f028a1b9431280832a9e147439f43b38bd616ac2a087b302c617ec0058a171426319c25d8c97228646941d98c9b0bca13fc64f845108de53b453444ff8a461c74a0344bb8f66460485444b98f2e3282228c7150a12031491c4445849a002c5578acb15462a545638a9f0f660ec40058aaf07222ab42228451158a546c520837306162a6a228d51b0bd615041f9816f0bf60ef44d789b310aa1bb497b8373120e368440e87e3153606d43d082a50c4a55ac166929b1f8a36741118e22888b002c55783f315960ef455083e520662154562870d205e1cfc93e9432879f1c54884424d801609345e9835197da2a7c5e5818b06ea05f2126c351079e093454a81d996062d0c58f8f1f03b1093620f8375049910e63eb8b6a849b107c5658aad15922b1c1b98aa302be260c71291e10e0a262449b87950f66179c0c587d51536461459194b72302159433a8ac5156242c4126872f1575107e15583910b6a17240c783d92b42004c1f482eb083e30b46128c5307c24bd220fc5e7028615ac63b8f1f191d0fa66498c5718f64c1467d43d9941a281c51b8f1f13f90f3e0058b2b155e002c61b8cad18fa3c7c6348a17142632ac42d8ca90f2a533c1e5c3fd02c638c4633843887631e5c009435186a20ec41ba800b1956301c61b8cad18fa0f9419a8ca887632b2c5568ac915462a841f28335158d0d461a88391073a0ec463c8c2517f631841f2833518ed0ec61ce878f075a314c61687b917ea495c4c98a63222641dc4ca893707920ec453043c9809a0de461f92170aa90ec65fa837905e62d921d6c5e71e3e30041f591b9132637945d98795191d0e7667e8c9318ae31ec60e831d07ba20f43ca8cfa87232b2c55389a315590d460058cab180e30dc6348cad0bce0fac8dc89931bca2ecc3ca8ca8866b1e540e043099f8e388a0e0c5e72235002e0e0800a860f1e84a6c41bb8bf60fa2034d04d159e3baa032c05f2999002e0dd830700d201940058b03163e3c7c1bb8b10860f0d440328adb00d21ecc0058307163e243c4ca893723022cc4184917916790c1e032938c86072c4458182f99e3e2c7a0e1c7b324c6443ca9a40e383f221a2034c1bb00d201941ce8b1e80d306ec005806901c601945a1839106ee2b6c3ef94cd06122cf2034c1bb01c601945a181c3148e0be458889bf137a002c1a88b031172023c58f831d260a2cec2d58307167a11ec1818ae9066a1e843cf872b075a1f7403443ad9016201c8088749201d0cd604791a70bd616ac5e390db0092480a183c5eb163e2c0c3ef89bf137a103c9ec884f2a224cd451787bf0f7653ec885919517920efc598825d25ae1e242d18abf0cea548c920813522e10be60328af506a22c443db840f16060be459e83070f2e2cea183c9bf137a10149e340e383860c1c0dd835100be103c19a913300ca038c588433583760cd41c8c06500162bd4178837715b50cd6032800b06a206ec5818a4716822bd458887b705f20bc459e8adb011e539c59b833516720e448bc8b308723168c880897322aa576219ac52729ed0c1e032939e81c72d0458f83c9160502ce2a5824e80cb019400580b3060e0d443d9951b07fa058c1a8840f03862a349e592371c62269c4d2879701c6319c53e4307860e037420794ad06f50bae3c78c788167019400580b304da0bac1bb948e85d70bac5fd8c011e3e2fd2183c1c3120102ce03280b30015052e03680df11ea3932059c1c306a21ecc0b185fb029602cc4f889ef17ea300452e8797121e377c60a89950a8216ac99e8b5d126e0ddc1b48b570b32460409f8c0c8167052c0e1830701660ddc1788b4a81670ddc1a883d9075a1ecc17c80b305e2264c88981630bf60cd45b289c51732270c5bc879703161f645b88b9707262e442a085ab16ba0acc15883690b321134884849909362b7c5c640b38f66243c9ea841f191a1c140598c88866b0eb41a887b307b2103c1e1949505e20d545ce8af719721e545b2430785e20ddc526414b875a0f640e18827081e101c48091a9030e052c5fd8bf5225230020a5c3ad2352061c0be814b117105f65e18bbb22522f2a0a5c3ad06a20be40b181b301be01b406b91a9030e48dc6ef840f104e052c19a87d9121e264c8898393048e05f44fe8c5100521bb4a52417d82c606cc06f806d06a21ecc78f8797140e0c1a0a5c85b078640ca032c00b00ca052c0be837729460d44207805f226653341c8824f038629845268a7f0cfe1cc21c8c40302c61f04a8b878d00da26742d589f482fb05f40054325a3520c8e2e48c66849b1bbc7cd417d8f1a01b420194a302c6) (ReplayFast.packedGroup 6 0x389414782f90f66496ca0092d5155a32440268021190619f464642f986ea2b2a147ca6728022a12126c0ef02fa004c2f0853d005606242fa800b0722511c1f48a250f661e5c6128c2d0fb231744c98995133206e4889892b126e228c0e183932b0a01343598c3f242e4d4a123c1b91501067e0dc8a6482fb03bc015817d06ea0de4a238a25033e0ef40dc81c3009a0084351824d256a323463a8c511e3e091a126d02b08324112123cc9318f62e7c663820d865e4b1a0e1c9011509067e51294470372067c62a8c57184a298461691bb132626548898937079241da0cfd447033e324c63d8ac319f9067e19a82ea82fb15040c489b315962a8c4d78ac7155a0e443d987d907ce500419a8993132a2b248898937077a17ac1c98247075e008456290ff156216a41b98a9b0cfe52dca2e878927d615a498a8bc7156a138c00f801117c22aec90582a0827706e454240ef801600ac071cca9013b067c38340739632116a037c683164500ae015817501c6070c0398b0318ae28044fe8bbb0bf60ef4609816f07e601545b28c53185a169c05b8d93027640cc2f583e517ea546c530806f286a388c628809d25ee16a48a191a522fd02de3d9805516ca215462881b30cfe1f3c72a897317ea389407780b7189501ce01580e3038605f45748b43077a076c0398b3f0b4e0dcc56d8b1f0fb210741e38365174d01ce0ed83bd168604e40ba8855167e2cf42d387b306e6106456d867f0f9e25cc71281bf148e093458f87d9016e20a459c870501c2432c1738b310d4608340398f2d051e387a126cb3d15b60bd457a41db81d62d0a0bec02b01c6070c0ed8bed02fa0fcc17c824d2066531ca8d84ff1795093601580e30386076c5f6817d049a0be61f9816f02ea2f2c7198e3117d217642d383cf00260be41b98b4b27c210ec5d5951b298d10ee1f28e5504563e3217cc7b303662f2c42a880b17ce10ec5ec867d21fe395449b8bab0b7603bc5f1417d8056038c0e1817d03b7076c1f983bd083a09361b983f302de21540d981bf049a546c0778a8514ce2a0453f8a4d0a4629e2126c3f3049a49f439f82f90932300460c8c1716ae3044291c5a70f6619fc94f80b689331264386902f07ca0bd45bc4499991a336c1f28715205d0be667b8b9f05ea3072126ca8514ce2a0453f8a4d14ba084e2d3867f1ca9076e0ba8eb5077a04e40ba81db04263cd441f841d00f20fdc0df89010042263c386904d0e7e1d0406f8fed05623baa109c1db07b20ef40ba8855131e0dfc20c81bf120207741e8814b09721c34229902f011251e439f41dd8bd64ba42c28ded1135076e1de813918f6076c79a890720fe405418e8c9283b728e451b83bd02ea06fc542837f0832114c0f3808905520a7c69b811a827705d409d41c3801630dc0058bd301c600ac5958cad03b6070c65083cf1951070e0ba837d001632b4654838303ba326c63e81c3193e19442938ca70426149464b42138b4e002c33e8e552a36301a0e1c7d9031617943d9800b0386329ca8d8c0707ca11bc44480c325d6325a0eec00b195217ac6568a1714261bdca908691193e325c63e87b30b4e05bc00582f903ba12642eb8579180e06b41f2824c83bb2b7c0ee84d3194e140c21485bb0cfa52ca0edc02b02ea2bba0e1c50703b5038e01581c3042631545818c571776179c3ea805501c60fcc2b58c2d03164c2499f951b24fa10740618bf51896215c1f283550a4515ae1f9816f00aa2d9420d8c2d03664c24a8d927d17ea312c1f2871516b60b6c82d40e380aa2d9461281590f7215ac2b88c2d07c23174071894c8ae30f1c03c91b91336253a2b5c7b900aa2d9420d8417185a0f8462e8b5b01c7038c4ca452388de312227fc3e5175512ee758904c89730f941f58c6087a315ec60042138056070c1098b411686478c59f4213837e0f445f58a8319f233f41e780130972215c67a8c910f1e31e41f9951b24fa1cfc60d82132ba112e65198a3519221e3c3ec8c792a3649f41578c1b19be1a4c1f28cc513022acc66943d1837e12e442b83d123c633cc5408a25191e0fcca8d927d0e7e306438695d087a312e42f38a37147233ec67b8a850b4e1e5425d8ce11926062c3eb815f225a2c8c4c18571250e19f41e882af1c66331ca1e8cd4897312e43ea91e317d228b45188a8109fe33442918cc3144a1a4c1574523944a323ca8d927d1832076466e44ff946228b4a7386ef0a5a47a44b48a248973179c5f68cfb150a169c25c8cd509763384649818b0fae057c8968af1130512ee93e8444897328e451b94e70dde14b48f48969088b4a1c8968c928277004c0a6813b1e690f3e3d995d2879b169c89642f9889a113c2c88c9e849b030c1e7412982524c520ecc3e51301070e015800b195630dc041ccad23c632a2015c24d088a020c01581d881d70be4588402b86ea03ac0098a2502fa0fa4943802b07ee23e41e6890106f21e5c5b2830b18a100ae009859f0f2e2fd46168a63184a495c0c587d91326444c1c98247005631440e184a480570ef401540eb86ea058c2f58c670b5617ec1ec946b144a05f407583b387ee18420becbed1796062c0be40eb876603ac6288c5717ea30b45318c2523de265449b90e70c7212961bc8b6481d74a1c1d980eb094a12e478f8c7518da2fec02682fb120112e66008c61191a0fac5ee8995126e)))) (q (q (ReplayFast.packedGroup 6 0x1040a48335038610748f183f305d5070e51283f30839052601580b70246010409c8f3504da33ec67e8795209e4a9c4304083816e002c0418caa808302dc020817502921a54015804118ae314c3d9800b186e09b402a89cd0795061e0058c3700f22b446164149816e4c24020c85b024602dc09c804102ea053400987a71e6642b4a5e8cf882771b343688cce808304ec42d802b016e048c0ba8857030e0cd40209567029238cc1758cfc808301040238351024905260ba952f0292009c2f382af144a169c8f18444830f02dc0db813b0056048c42b8139030e2d040e181dd19a5070e29681c2830f00ac05b81230272061c0ed91e319a2077605f8e5a83b709b467d8cd50f2a1b447998f2f287624fa0c3c0b7036e216c09d802b0246215c09c852d030e0bdc0e1c26d1cb60484139828d01ba034478a8e2b1e5d061e2968f2b06ae2d0c51b8a39198e1064229843f1e521d9468d4123805609b4091828f04c20efa091c0b702ea00ac09c812303860a3c20d81db002605340db8373082e061c54783cf11aa0754570418784da38cc71881870bb24f8478381d5050a07ac5cd41db82460a3c015841b038602dc2a085eb06e606dc0df81db06a62b6c01083011679076e1b9802b04da17ec71985d927c2076c0ea8b79173e2e6c52687b32a3609320edc26d13562ebc5fc41c3824602dc09c8175005609b40ee814d083606fc0e181b703b644f420b89cd1e820f44174883683bb00ac05b8123051e05d457e8a9d083605d413681bf038607741e8843713d612e463d92c519250d4e0db86aa866b20c417bc175036e2a3c8f18b40851f1034015418d8b4e179c3ca86cd0f9504ee05b81bf0b3a18dc8f18a80824709bc01540eb851a398205bc35301d62a8c1ba802b06a603ac616818b016e2a8c09d8c250bde2fd447c8123094a00841808c5082fb09b413083c4824704ec0758c550faa2c0c0c480b7154600ac612815d07da384c4c989951332379449b88a323a64aec0d18c511892030c296915d024630fc0478b65242e314a075c35302fa0dd40c6817d016e0d4c09d802b04da28941ec87b306f21e5c147801303aa16ac1818f8708320bdc7bd944701d50c0e318897103dd06361a9817d06ea0632126cad116ad0636015835304da0f1420d80b7004205f409d8a2507b21ecc1bc84170f2e004c17b80eb03120634126830116f10bde2d585fb02c651ac5ae428f96f20a3c5b7417d816e0d4c09d802b07222b1c55687d903161ecc4dc951b07e22a541f39401031a264c889841b072609cc74e40b7871a02dc1ba8352816f05f41c6835306ea02dc09d830300560bdc19a835302760eb41308c25185a062c1f085ef00f23a721d6c13b06a628943d9802b05ee0ec41a9838d07b2289419a813b005609b42f583af075a3c7c1bc83b2816f0d4c1c683750276240419a85ed071a0d4c09d802b07922c0c13089fd18a630940b18c2d03160f842f7807917ea48dc81995a12b3202da1e4c02b027602e407583350bda0e341a9813b005609b451283d90f660eb478f879700260de41d783b396f2075465a8e68875b1ecc630818b15a201e45fd92372b4207ac0094335871a0d4c09d83ad066a06e4541433583722a0453083c906690eb61c6835302760ecc1c6835306ea00ac1c68353075a10ec52343ad86a604ec01583ad083e0fa4612443b86f20bfc56d43e98f720f2e6168ad117e90f261f6837514c90d2e0ea834a87670dd417543ad86a604ec512841f066a0eb425c8bfa875f16ac87d95c326c90e36520835300560e441b982ff15350d4e005835316560e341cec25f19510e360cc835382760d4c0058c3719424e2c654435380162abc09d802b001630dc50b8a1319521ecc63e818b22522b4463483cb180d0d463b4954a865f106c75242f985f22b343688ab685f31b343678ab8851f062c894426f84da0efa09dc28f1596315c0058cad19f604ec009914f0d1625d46318350827700ac62b8cfb05f204ec0dc8a85001632b413685ab15520d4c66a80bf065e106c649839d06ea024463d847b07420c741378f78865f315c73481d5065d0d4e13685ab155228dc62b8b0506f20d4c20d838c873b0de41c6ccfb19ee331c33e8b9f0d4637721a9ccfb19ee331c33e8b9f0d4607547c0435186ea31ea09dc00b195a008409d42f999f6315c0058cad031200ac1368cfd0bce1e540dc8a8505f2004c3d381430fa2453c66a89251ba222644c4819d2a921fc467b86c90526539487d86f085f3315c67d8cfd0f2a002c656802b05f233dca7a8989126e52dc197c379173d0be662b8cfb19fa1e5401582f919aa45e4a098cc7131224dc19742f9801632b42d58c5719f633f43ca85e7146e00ac1368b050bd203a42968cc705f20cbc4ba88911bca06743f881350d922d842ae85e306f218546138b9f03aa1a0c7c0841b0ee90cbe2d194d7230e2e7c1bb8c7a85f314b43ca94f7173e535c4ba8de5051a1fc2147cc57001632b4565828f00260dd41f4428f80562b2c0058cad1686058c51c8a3704da0dd414785eb18ce0ecc1ba8c7b19260c744b68c1d07ba0e3447290e706a50a3e0058cad1686107c1ce40efa54e3e1a015c02b036e03ba126cc8d225231d20bec1b9038503be077835101de00ac0be8013049a0a3c1ba8ac6851f54ec2cf85e10286453c3cc81b91236) (ReplayFast.packedGroup 6 0xc4624483b0846f04f4059823704770b3c3609338846f0aa4059813d1f0e412c143823b046e41343a482390eda12e45d682bf28863baa150c00b040a0b341658c75206631fc1e983e107162cb211dcf8720960a1c09e80b304760e4a13dc4b916b108ee11b8f870456105482242379f0e412c143800b05522f4a09ed04b016604f43a282370ea215a48224237827a1d147f6904b01663e1c13d82a10ea61d44820904504722d2c11494591c4504f6059823b046208ec10d86b320963fb400580b31f0e09ec31a813d046e413209ec2b30622231446088a91bfa04f211bc2370436388c2458373085e3baa1ccc8c511524d7211dd04b1fda08ec1cd82a50d5a2ea45a5903b0c663aac0528399096e00e41798cca84771acc8258fed01663e1c13d82a1169608a41158e23208a08ec20e46b380160e6c1528bd285d30b2c17444e39636320427144bb8cda0b3c4f444a5859e085220ac4a508390ec611a83b087cb0f9465640b38166086c8258fc500161054755828d0d6641143a886ab1dd612ec35c46b3a0963aac10d86b31dd608fc35cd04b1d560a340058f8705523e5495f88a7209a230c3a482b906211ace146800b04360adc3bc88c511523e5434f441580163f1482580b304363fb41cd82ad0d5a3aac052934b082a4b246fe8f8702162304711831104822baa25dc23d088a3bac0058e2309fe12ea245c00b20963fb41cd86ad09151a7e11f8f868cbf1b642ff86dc8c2329dc27342c18582297a215c5db01621d0207fc0a301fe56040608463095a14e21d9c7df22290e2e3ed8cb08693198427790c88587002c52d41dd801629aa059d04b1f8a077405990450ea20894215834900861a7c5a58eab054a18442228eeb07160ecc8268463071a0b0a308c2251d56412c3a88349208212d45c784cf0c9e18421a4c225069110ae112904b0ea2002c711869f1696197c8268eab054a042c976842a8d3f19e482540b39f8a0774059448b82064d4a059d04b01661a8c2458e2328b21214820903b0ea612c42678b8e89171a8c231904b0cf202cc5a5800b091616f4826865f8e9213fa245c05320963e1c15080310da622944558e0d10ee139c03b8f91209a0454775866106624102059c21d04463e1c7118643124e516c79a904f0d461214245903b0ac202ca0eec7452096077482287750eda196c112865f1d560a345a582a507161a7c77546ab856e43b428c465f83ba4114112904b0c521dd43a28e2306921aac07e94b10a5a433481d889d0cbd1aae0ee9045044a388c755810b14991a86458903a8693412c7c3828707250776825800b03ba0d24711904b0cf23f1c1c9c2a916950d2633c874500a613fc82687612082045418c88c511521b4c7c3839306923aaa33cc28d1d55198e02194108cbf00cc1a746518b92573a308d45b032a3cd2303c5c723ed18160058c9c86870d0c77d45f580162e022f7c00b194d11260058c06842b19b4224821488cb119481b846b1c35119623284671c3d178e16984708b834ac42e0457f8d8243243fc826a8137005c007809a8ad715fc2b545bd8c861ae22ddc5fb2a1916d68de81b489ab198c26a459d85ba10722bfc11502163a821c9c6610725126624c8e1d0212376a2bdc04b09a515c61ff94308ad7373408880068ad308fc29ec64313a90ec632183b08a4708946fd44ff89ce0ae487644e3968a0acc1588ee889730b2c20e44a58596397224cc11502063b8a1a4c46317a221d41a4810d207611fc820410580a20414065444582024bb221fc26d03dd0ece02d83b286271d4c08482b711da0c4c1b7934c887708fc351443785b20552215ceb11dd5107e6cf84e7070e18cc7e290452076199c11a847f184d0fce05685b087e308e47e243e9896e40ec23f90cc87b31d54110413d827a000c83e43d1855a3f121e5ce23207622741e543cf8eba48321e5c0330c5a3e4497d937c8793028c28c80571ee10ece08c80988763199c35043ad84da08b21c9c6430d410e4637c93c111590d4e82582a9096e0d4a1c6c4b5096e4104240903a866b0cd48224353a19a40ea1a8cc69180e07ec5bf40598cbe016410143358a323f12198c4ef24410c26a4a8b7f194e0bd460342f7993632842158c9685d7100c39487da85d3112412c42af8d862c4a147ccb719761444664427d856e3f12126cc9318f60f7460e41eb8fe631f20eec225043a088c82283091f0d070e1fc841c80d30ab415882b300d1067635d944d127609aa09dc3310bb5027e09d8cf5013e334a09dc13b04f903be51d85b0816f2c9459340838bc244944928dd1113226240ce85bd292500ae07780b7008200ac0058c370042020a0c3cf35032a3aaa077c1c3016f061c0208123016e00ac09c8f3504da3aac0ee826d2096207414980ee83bb51544304187808200ac0058187186e2154041c08318a1076e3678ea483874c2405b4187830e00ac05b8123008205d441f826d03ba05342f5883f03b5061e01580b70246010409c81c3027205d4005839f030e201c7998799195221546798301227a2e6a0c3c1871e5d0776a2a85b12555076e13680d32a9655fcaa341c384da070c7978807154a43ec72d82851df5070e1468e5a830f0a34aa940838602562a020c083038602dc02081230056315c0ba8c530f661a540c3841c8387020c0a4c00b186d020e04180b70246)) (q (ReplayFast.packedGroup 6 0x40c11c90450152413415f8317118a22a41188f8716e63aaa054ceeb020608e4822821b0e8a002c030875d208211ac0548fed1d56560443b88c7063209b44ed40a99dd6040c11c904500c21d74820846b04361d1400582b1062e231443a8f91006208c47c34035800600d416b80351c460ba4822822f0006002c0308eeb020602a4826874b07960afc52783170c8e231445482b3059a131c08f42cd875a0182159cfed022b343475540a982060144117800b00c21ad433684a505b204547f680a908fe002c030864902aa3aac20e84d70d1100d600180351c460ba4822811300c2049c826874b045e002c1668c17056613fe7f6842f9e8a18bc136839b1f0d0b36117800b05560b3418b88c5046222a47c3836d0459049e1b9842e806b388c1749045045e000c0058eeb020613fc82686550e960f2c15f8317118a230401a8935024e410423584db0e324df2093c103045e002c15f874b062e231445480610c8e131c09383ad8d764ccc37e83ad1f0d049e118812689ff388c77582e90006018435a84ff022b19b415582bb05621cec08a903289ff19b403086b502060144822822f001613fc39e873b09ae19e426a8eab04da1a76051868993be1de233cc00b1fda02a4065888511822ccc18744ffa08a08bc00582cf046211fe1b68f87129608b2174c0610c7a000c333869d04af08e4001412780163fb41b6936e822b3fb41fa82e88007000c3a28fc51c46002c1118115209a0ae42738e0d1182044c18b41159f8a388c0018127208a088c3a28053001601843ae9041022a11ac1108eeb09ba095a093c223001601843ac8767209a0414820400380063f14711800b00c2088c093904d0572197427388b711d611fc822874b09fe10743138647113a4df223fc22300a6002c030863d0cf210763448060824f3f14001847f1c46049c822865b09ba088c029800b083a19e6101861182163aaa20ec61100c1080e5fb8202824f088c029800b00c21074093904108c6045426e810d10ee231c1878611855619e223fce230446002c0308eeb02060adc30890450c7a11fc82684e71c1a2304187868996660dbc4304611856e388c08182230016146445a8e0d10ee2304187859d84da388c75588612b022ea444e447fa12e0182232c463056e040c111800b00c211fc319903b10e221cc43b80331c1a23c44639573061e17f41368421095a2542086c10d1d55000e001821b1c463f14029800b08ca410408a8105209a13742ce90450eaa11ac12bc3191d56095c4624105822a0ae4082459d822a01842ce84dd0c2219e61568ad91fd9184610d805300160c3c46288a91166080c2fe935b0d3d137613692bf1665119603088db0006086c7e28e2300161194822932b06e60de4755810b09ba413415c84e70e9629da26ec0610d6a13bc03684dd15aa442c02f92db15b213ee7f6806924b11376755810b00160aac16a81c716662fda232c061083a413415c84e71c1a2304005821b1d56042c187823f10c1107635a84ef0cc24b8439c41c3895a131c35040039dd6086c7e28e230016018446d8103056e10748208105209a1ad41ec90450cc2000c39e869b2166115437e84fb04da513418789ed1fd9000e0058fc504363bac7118103083a41041ec9045056e0414826806111b6000a082c74d0c21000e08186b50386198439c869b09ae118c85986fd04da0c3c46288c110ea22147c88003020910767758fc5056e388c081806111b6086c005841d08ca137482684e71c1a2304187826d28460b02319c46308fe3e44019903a89bb1ad4330869b0e7a149452e44659dd6107433a8fc5056e388c081806111b6086c029800b06e6119435a81c30cc21a6c39c8463216611fc37e903b04da00cc9b3830e88cb3bac7e282b70206014c0058d911b2a413417384e707f222d47068eab10ee221c46080a31dfa032c18b870b09ba31ec4828cfa883b3f1415b8e230206086c0309045048a3aac16081b12666131c44e42c1856e002c7f68b3305810b5e16b841c87a711941e9462f85323d122f1c58312b90b6633695b305b230ba218c033086110de33681cd0e6e10da2a1c00b16fd14f60058a4a8a0b15143f283e9108d12e60058cae89171cdc03681cf0bc5107e6608ccf0a0a336a20ac04302490fa62fc88410855055635a81cb0c920552097c12f06550f4e81e8e1d08d240d21d8d17f0f0e424a1c5c23d02490d4e1a9838a873718bc018887a8727002c509438d884a109c4bb438b9c960424750438780220caa1b7c2990d110d4e08881011dc50c466a482851a3d0af672d8e9f0a963aa213dcc970a0a327a13cc31d14b108de7bd8fe104f23a7209ec1bf159502ce37987dc80c302cc11b8231016604f425280b3046e04f4030904b209a0c4415e827b1dd60b3449e8613162509ee3a482bf04f50af6059813d046e0af477582cd1c7224f48228609045e388c02181f4857b08dc825904d1d56002c15e8be120750af631982bf0e920a34080854306de0c52030c4a50016412c826874906220e2c1a98c09057a0afc81980611dd50d4e755826d0016412c826874906222e0415582cd1dd6040418a88c3128214f4822822f070e388c256838d06a50e2e005904b0cf22f4a188d04b209a1d24005876d0ee238e433c8eeb057e3aac0808315118a230c45989410622388c20f84ad07d1) (q (ReplayFast.packedGroup 6 0xfac12645fd83f63f2417983dd14cd17c6a0285e38056177e5878afe8bbb324460d83dd18f11696766819b1ea9035602480d48a4b149452e830b182d15c62b88229125d1686a0882a88b3b390c716854b1bd515c66fb821d1c05149617982f514fd13fe31b8ac887730ee402044e994c20ee454144e3837e2932063c0c70c863d1a26ed36115b5136e56d82f524b1135658887b716822cf459b83b90db512fe5b38b6918b21a0462144bb877653721a7c68316ed052e29485e9086a0d3c266413fa2ee0514048852f1c02058c99e85ab1bbe2d7430f813f097e2ef41b2814a8593058c25d806d0122377c16444c98786217c01a44bf8052180c2d244bb81be575a252cb5d00250c8e191810d87ee043224bc8f902c646a40d98b4f0b92175c06f893917c20494549853088ff058c23f414b8bf62c6c392944e810f021c47c814b02c617ec8d481b308a6174c06f86190c461f140e4447f835a4f8c24b41c5855e513458980252561069e1fd9237183e017c708926710a64b74a1b92db038a4b941bf8eb50f7603449a09315264a4fec3f781a688cb17b42c885871e99035686680d48883172487944378f221e2c388425787ee4ba412b92ee883f1c0c27143c9844a1aaa080c10107910d3e213834e87e70a341f9438d871a2482147c28f083d0d2607e8aee85ab0b541a443d58f420f52162c509058910be8e4889e883b182c4e3434f81d22af20b0c54702c102061fe8080844f089c1a743f39eca2e1a1f8c3ab10790fa648c8a508653188419441b1844e06c21f3c4b70b410f6e112868487b3165c948884687ab110455243cb909e1f7c79d8708827b04f45424247848e2cfa1d6c3e107ce2c421d4c00b142d0e860058c68833f067c588439b9a062ab21ccca6d13550db60058b2a861f002c63e42578b92161444d422d845a095c03642e983161f5c2f383a885b349548b142d7813a2caa166c0df0b2216540d942c18a0e126c2ee41e38e520fe40f188530e52499c1fc926b08e2171c2f142b3836e2cfa150c273200109964eb837c84af1cdc2b8424984920e8211acb171bad08b61ff847084431e4c2ef9265130a4c42082cb09020907662d1913883872e0c12f8ad6830f1f640ec41558226041c0878dc6824f043c0898dce820b04145978c6a820b0f6c08241158be25352086d237097d04161ea8b0a81ff1edc8cc40cb8d96169ca6040a9821204446e340618bbe524a028c6ad0dad00d67118113006a000c711800b00a201847e282db209a02a4822822f0e962e02054c03500c203fc7e24061800600d471182230a85014601a80031c46002c0308eeb00a2032c0829045045e2e043a5904d0d6a12943368fed01520ac43248b53086e3aac599873909ae1a72082c0cb006a03fe4ac80608197388c7758051006a002c7e28223056e032c82285190cb622d410188770b39032e7118fc5044600d40309097019500d67118113006a086c711800b00c203fc820810d208a1d54082842f020a03fc820810d208a1d5410d8e23001608c47c3836d0735043611c810581fe410401a821b1c46002c7e28105209a13740868eb11fd90436029800b055a0c3c10188c10c0237f49a58eaa81ff00d4001800b00c203fc924904d022a04348224115806a018407f886701fe08d4001800b254103fe01a821b1c4601847e2805301fe4114122865b022a02b499982991c5612b426382ab0d4104560058fed055a2ccc10140ff9c463f140298061006a086c001800b01fe413432e82b9040609b41f9823f06d903fe35a866109de1cf419882dd02aa4a8201ac0031c46002c7758103006a411407f90410eaa047c53540ff806a4114001800b01fe4134086c74b194d03fe0868035208a388c775810300a2086c0058d9300c2045416784bb0906135426b84e91d5609b414c802d0d3a3e1c15d8b73206622ac1b283e9110221dc12c84c901fe560400685252486227208ac66d00c21ad4081805104363fb405482b10c9219e426b8739086e1cf2086c035208a388c775810300a2086c00580611f8a236c15b822107b2196c3a590410406413413681c3241900d6775821b0006388c0058035209a0afc065823501520434820874d05423022086cf870062040c028800b1d56218405187790d3a231446184d710ea1ddc31993910181032e775904d057e018431e8e2302060144001800b1b2e364c7e293790cba22d47068203110e2304136831705821aec86b86fd0bda3aac05180cb175e1c2c3ef8cac806b00d41f840a99f0e040c0058fed06da0ac49a9830f0bfe0e6201ac66100c21ad431e8e231dd6040c028821b056e02a41c682c1039e00d43128e7912a21c5c84d82652166122c39c40a98cc2018431e8e2308ca1a6a01ac00b00c209b414c8203061e3aac7c385fd290a2312001ce2300c202a400182291f0e1924a2d8186800702a4001803505ae3baa01ac0a9006a1d140018e2300160184081810d209a0afc1598317118a23044548875110a045482283cb024e3e1c2ce822c824f0a645d4411580a201843b3904109b6032c0518eaa821b040c0288745001601843ae875920824114235810d10ee231c18b8319056209b44ed8fec8153388c3088127209a000c054821b006a1d14711800b00c2095c822811509fd049e0548127000502a610d80350e8a000c711800b1dd6) (ReplayFast.packedGroup 6 0xde402a83730832106c42b806f01e20b34036808681e32e2c03c8a8e810f130c998825703ce0224971811a80f31e5416c8b2329de31d2037c5df191e31846488c8d1906240c2d387950cfa1edc0ac95010bce0b348c18973191216e4886404d81e201bc0268b79173e13fc0ba89e7069d013607881e501e201cc0378021009a01e4043802b06fe13a41d1951b18a22a8c1098bf4810f01cc03780f1009a01e40108c8d06fe546c17a8c0080f300841ba802b010e01e407c83a305ea314207cc2f519190136078804d120600ac1d18694809b03c4039806f00420dd4026802b01f213a41d187d9075a31441728c3e81f303c41ba928700e601340378021192631846468b1f027a320c1ca815d07da062400985a323be43fc2f585ab0b7225cc07c88d71c4a44340d1835b105e322406181f90e0a5484173807d042210642b840f180de449c078801303da07ee5bc8b6f16ca4c145cd41ed81e2004c037885127ee449c60f807300420ef40f6809703f606dc26d41fb85ea2a820f6c04d027a07b4629886f0746050c1ac41ed83da31449828c7483db4ad43988cd6827b30b46308c8f0646561a078c06f10a24fdc21987df0bf201cc1de85410bd6502c0ce81fb009a16ac108829e810f008402686a3010e125a046c387169901be2f1807300de2e7407883fb246e2de402f813d267e49f40b7951b011904f65b28b9b138a270c5b7837f260a1292078c7cd06ea1372037c07300be01bc078837507ea2b240db81ed168103c60378a351466017c2ef807318f203c45a083fb26620dfc00694a3264204f2078cc9118aa31e40db8ac9009a33e41068cc480df017c039806f06ea110c1fa80f103db4cfca8d927d02de48dc04640f192061a5454784d9012d01be2ef807301e20fec1bf804d29462d3c037813d80e60fec0b181b301be01b4a5181ed027a56341ee831d183227bcadf84a4827b058c0d980df00da28346168c8f16ba476400940f180be177c03980f124ce0dfc02686a3027a318461284af18ed04f602f926707f2088409e839b167e330c1ef8681064d0e6e09e84af0cfe2c0c1ef8327a056106c8294221990630b458f8c8f064632342d1921702ba1edc1938aed12e616e4643910d229a3222078c07306fe03c4026806f98c2309463b8c6d0f2a01ba078c5df00e60dfc02680f0827b34c462840f1872a062c3eb813d18a603c460c413d87e20dfc2fc87b70442004c2a085ab289e0e6c0f6885302790fc61ef86e8873712bc66b8c50872b320c58f8c01191e311c90b41ed96b6106c4a6413d882e000c7e2821d044a3e1c7e39044811b110ca9f8e4080e7023403981ed027a0e541b992fc872b2de45b7844308e504f60f68073011a04f41de8395227a01542f5948700560e8c6814395811a138c0f6413d82ea138c02a81391a0649cc18e813d0bbe0d34429805f24ce0d6420b88470f5e062c0ac81750c6e237c3eb8afa86b340548628f3483db02340f6834f872a0dcc1bc8aa683db01cc046834d069e0ef442a86ed103a0e6c5bc8b650aaa1e040f6434f80e602341a7913d00aa0de456385df15922ab43ca831d13662b2402083f103c60f74550434f869a2e743da8b7916ca15545cd8795173a0eac02083f11d6e0f745ab4073883e0154039817506b20d3c68144ff86fe449c5bc8473838a2d9220fc073011a138a039c35900e60e6e02a8379155a0d3e1d1834f005501ce0468073072b2a6c1ba8b6e80e702345cd834d06b202341bf8b790aaa2d94adf83a3002601cc0154359811a09b40cf817509c60dcc02a8e81257a169c3db81bf1506299c18fc5e72259067e18f837906ea0e6c5cd8b79173a2d940cf8b6e863f177c54d89ad13622b245518ac5155a0dcc2f387d703162b1c55387950f6e44ac18e9019164644b44c183dd0cee19ec2b3856d0aca235c470831f06b20e5435888be8737177c1bc837517362de43da8b9d13862e7c5b2855516de1e543eb818b02c642049828ca30b92004c1ee8c6710962d5a1a7cc1f0cad0c8e10d834e83cb323c62981c5874600aa046c08d064600ac1cd83a303c90236191808d077a11cc42a86ed172a20746d082a5083e058c0d6913f0389107e191841e89d300ac1d18c5688e7086c0158473074650d4628447394ce0c2c646441f93ee107c0dc802b07462c0a20fc02b07462982191c08d27ee21441de821b03f601cc191852480e71f7c9fb85f9077a15042f585ab2816067403943238dda303c15285c10b4107ee0a7837e833f0f84874856d233d023604685df00820dd422184ff03f6067c0f281bf08e61364563408d811a178a0cfc1bf155902360cf85df04360dfc0468c91150628cc51a8c7918aa33e4982801303722d040b183232101023602f926703f602341858cf2811b017c933821b06fe107c27492d90f1a058cac6806d0f2a057c59189890cfe1a0c4688a2718ea330493c810d026a0232274cae3095f1e542578d30883f28345078c8d18c230b461e91d9190e004c07481b9021a2c7a0fdca6714c229fc26c8a80833f067c2f184430a49067e0cf841708360e5c10d802b00be4c5c9e98b5b0bba07ec6008bfb18322fd43ca831d164608947dc41fb85e617f4532419f8be210642f183fb033e2fec60c8b0115e9067e20f81fb033d107e10d841f05e613a220fc41f1f8917c62f88524849b))))) (q (q (q (ReplayFast.packedGroup 6 0x421a06ad1270f8217e40b385ab0a82287205ac5eb09a210f440780d5097a002c5e980b5046e0ed471e8c2a816b31f4a3b8b2a80cf07940318167017a15042d58c3503c6449c01f819d08ba058410587df0bd617e4033814500520dac25385db016202649b295af0bd602f401f81e500c6059c2a085ab186a078c893819d08ba05841058067028a00a42fc87df094e176c058809926ca0dac05a860d210e14840cc40b5a24e078c2a085ab186a018c22e80bd007e07940b3819d02c2082c0338145005217e43ef85eb094e176c058809910460efc20e93650c4a193c15140998f421e7c40380b50c49019e0f2806302ce02f42a085ab186a078c893803f033a11740b0820b0bd616dc2fc855f06ee548c40588070196448429080990552019a105c1e30a8216ac61a845d0fbe00fc2f580bd09ee13b42798f43268a02aca54957b0abe0f8ca91879f100e548431282630d8d05863f3840121e2256a031c03f0a8216ac61a816708c2018c3208160833729ec2af41618a8216ac61a803f08c2018c3e085f9130e005c0b081e5017a17ac3ef912703360c1ca5493650326009494684c5040304740cc419b8a8216ac61a803f08c2005c2fc87c102c2079405e819d0fbe17ac0c98025289a24cc0cd84ab15a615042d58c35007e118400b85f90fbe1f040b08193017a06742f58933109a1e7c0f6c35d0f0d066e2fc87df0f8216ac2a08c35007e11844c381670bd616dc05e912703c61adc20e880b06ee50440cd806683cb1f7c89389d701c70db400580e2834f4f148ad419d8fbe449cac1884f299a0f2c517871b150d066e1bb81e308b5065e61b83a318f903562f588070dee111c9b2403f8b5615040b385f70f86186430b860903c617ac01f837506ee032c06a91a5253619c42cc866b08be065c2af9365028a05fc84380291272128c0d3819b024a046c26380ad0339069e2f585410ffe203c2ed80b1033b0a8c1df419baaa214dc2fa906920e61d54836419782ce15042d587c301aa1664335803f101643d403740d58bd60ddc0658375007e194c1a687eb032e202c40a80d5033619846dd8d591ac6370431a87490d520a1c15c821d0daa1abc100419b974201f206ac66d0cce1db406a8d58832f17ac1bb80cb06ea157c0bf81a700fb17ec5cd8b85013a2b5a01fc03f097a059c2d5854106ea0ddc03e8671041e199c1b283d71a9a36146cc822b169501f61bb8375007e12f42d585eb032e066c03e819d180a2e840bf84850ab9067601f84bd06ee34840cb407d897a34842f58c05174201f437586a28337352c8ba8bd2832f0ddc1ba803f097a065caa59164832f00fc1ba83770a8216ac0b3929b032e200425e85eb0a822ebc9559164832f12f42af817f12722d2caa58197033a218201fc03f055217ac0cd403f8bd600fc0cdc377019503566e0858d0f86082c3398db3041e08ac5aa403f8dee1bb402081e30bd60a7c06a88071002079401f825126d24dcc1698ba11b460ddc5ba403f8bd6078c37b829f01aa20040f288070dda010413685ab0a82059c2fb81750a92066c29a853101fa02442318d591a52344c1148001007e21cc6d388a722d22dcc6d940d58dee1bb402081670b5617ac2a0855f26ca03548d285cd2702207a0cdc5ab0a82059c2fb81e30bd6201c40081e50b1a37046d48d971a521d34147811103da066c69f41ed8b5615648c481dc83cb16ac2a081670bee39243e186190c2e46942cc85db2a46117c058913480cf201c3fd854110ba2f0418380670939078e2f5816718cd069e4e08bfe834709c472b854b1d0d06762f585410ffa34645d74189a1f653920aec373169504f62f493648247038441641038f0243f419640f98bd6520a078c1c518a1032e2d58be1264e50449b240878b4e4512042c3eb08a101e611a810302163942039c085284901be1cb8122809b0c741d29014808301cc026913d06e601541bc806f0042177c03c81a7008101e62ef8b151206062c03c82b3036e2c445a0831d0f6e05643eb85e32232078c1f840798b5e2b22037c073009a44f41bc805506e601bc1de8079183e00ac4e583a3141e323c6308aad1926095c3db81590b4e30041268bdd132a24dc87391f9249901e62f5854112060e8c01585f910a24fdc3ef940b033a13ea037c04d06e60154039913d00de09b410d819f15ee177c06580f100560fec91b832b01f201e45188c7704ae021c60c841b186503e6026837307f648dc1958073227a015451a8c7904ae021c18e85dd0836407203cc26d009a086c039913d033e169c1b9805506f201bc07885df00560fec02f8af7019601e489685a90f5e10b4423841b010d032e6488c8d191e31846438795019503c657b82b30b4e06dc26a406f80e601bca73806f0dde01cc296804d048608f43ba841b055101be026806f086603c41bc8055038a240a078c04d00e60ef437b82a903ce08f489e85e92a8a095c1de86f7054a130c08d8453055e106488a406f84da013410d8073033e0de402a837323ce01bc07c85e307f603c207cc073009a0dcc02a8379227a09b410d819f23ce01bc07c85df0bd2010402f9317108e21242c187bf0f761c1421693250b6e2374a6f813d00f231e46628cf509be337a09eccf310de408c3a8902480df323c64881b723c62c7c64983fb00dd03e6039804d23ce09b410d913d033e) (ReplayFast.packedGroup 6 0x548494123802a1892014c0150051031e1dd802a817f0104026801d1891008e1bc8023026e048c0638175008201341a78b9916ca2e6c5ce86cd076e1edc3ca85e716da12ec3e58013131626242cd85a3121624dc5c487c901222c1433a8b8d234602fc1608b908047031c020804d0046007460f8041009a4fdc8938adb16f22d5c5b782491735048e1ba8123018e07ec0094123802a01042d58021018e0dd409b830302462d743da41238082013420c841710c1031e020804d0246084413081d5026600ec06386e11032201410d92df0836355c6ac84770731031e091841b00820134457813306ea048c0f280410076106c10d804d175218c45458949078204f4304950b018e0c0462741e5883600ec10d80410bda07945d4860727c108460ae81238266086c02082110d460244091950910c9048e020821b042207c409142118422086c0208533042204cc10d8041009a2fbc109893904ce046a109c21b012205fc25f81d5076a0d0a108c21b0082013401392aa82670dd40108041078a086c02081330a66009a099c133041b0104430804c8267086c020804d10a6106410689cd026626d47ec413380821da409989e10b610836020804d041a508c955420d8082048a100c2a90245078e64b8c9f0a16329a0edd55514d1059e0b38a1883a335641428d2882773b3c75d854b1cc103ae48c813a813f002c64b403b8402010402680eb007607441bc82f88077078c020820d131a2234075803b03b605d40a6896f04220d3420b841b047a48dc32b8125013e450cab4853128f20c844da89d8813f010404f8200842303ac1008041009a0dcc63a86cf18dd0836075913d007601040f190fb154a0f12075c2010082078ca8f8949083603ac02081e32a3e00ec10090fb03b6013410680131de6067a106caa50ac216ac17c419f84ea2a5c0cf854b153100ee0f180410c620de402682010076074417c4193835601ba01dc1e304020104326804d032600ec1f9419380824a94021804d007605dc13a828d1b9503ae020804d01d605dc1468dd6807701043188231227a4a94008800f254e2d24134957f007650ec40b8aa903263e3a0d8cff51fde3eac7058ffb03623a2a105ce9704e63f6a100c1e303b6106c020804d082e415c10585330401082e02090fb20ce08fc11e82311d9638fc8388fd10363043c23482b5036108061508eca83db2a4478c41e58082013420d88ae83c7106c02081db115e01320edc0410dfe0746572806e834f106c0d2c0410732013203dc07b19b606942848cce834b29fc03dc07b034a143c53a41a580f633220cfd3e71d0d0676376804c826f04dc1c9419b8f8207340e8840102de0dc20bec1a5147d04ae0e781cb098604aa09bc1370836010402681cf03960e620b0c04102fa01320aec041078904de0e781cb02670104095d2ab009902163dc808481071824991406d802a073c9304027a5be034a011c02318a200840a44023801630dc020804d06f20c045b2401d876a00aa00ac015003a17ac1d481370082013450783a7005500761d4801d0082013430e860f0e0228d450d83bb0da202fc1978eca803b010400a806d0846109c30e860f0bd204aa00ac3a90082013400e8a35077628c42df80130c42183c3d18015004e05445008b5f229e050c6e88f050106262414987f0803b28c4005801d02ba3e7400ec16100da108c21386170c1e0ea4020804d003a01bc4d380b9004642bc0b68a0f0a3a0e9c7ae869b1d45008e020804d017218743078a1b141e0e9c755885514521bf40ed401d808201b400a861d004e1094011860f003a164401086fd1b1a04ca0b0c3a9183e3e720aec09d137504ce020804d002a183c5af8e6e82575514266851f0df5048eaa5804c81a7034c152804c823b0a9c13b804c817b128435b84ca816b17e4a4f40998246046a026c04d013206dc54f800b17a602d41ba8bc2816b2fac5f48bbb15862f2a04cc04d00162f4c5f48bbb0132449c9fb8bc3179626a45d58aab0562272204cc099177501360058bd3009a02d45e18bbb224e026205ac0bd009a2eec5f5800b17a62f0c5f484430f2a2f2c5f39163131224dca5b815c809b2fa405a8beb00162f4c1a680bd17761e5457483fb246e2f2c1e2832b05b2458c026898910a624dc0cf94b717cd02f65f583b9177502d60058bd317762ba460f8099935200aa033cb0d0352114a031d1270726449c01f85eb0a8216ac61a87c102ce018ca038067080202d404c812b0aba0ddc0d3409980ce100489381990a8216ac61a80630bd602f401f81e5016a02c4033883b015602649b284750f82059ca0393c5023902d60f2806710760ffc3e08063228616ac05e803f0fbe078c2a08c350bf20094a2680b50c0602bc254809903da189206ac00b193502d60b3814506ba04ca033c7df2abe1f042fc806302ce501c2d580bd007e067489385eb0a8230d403389f5060e26749b290d9278a11d405a84f5040102d60f187c10bf2018ca6487df017a00fc0ce8167280e019c18385410b5630d42f5936508ea4f144fa899d224e4d1410040678fbe557c01f85eb0bf21cf41f480d480c707942d580bd007e06743ef912703c617ac2a08c350bf2059c031845d02c2019c41d873709d613c42ed80d5016a04c40cd40b58bf215043ef85eb0bb6051409580b114f609549b2860d016a)) (q (ReplayFast.packedGroup 6 0x7403f873304de007420180dd03960a5c14e82df03ae02842e485d70af6134c12a81e510da2f82050c0dd039617ec4ab81af054a16142c5859703ce028203fc0d1078608a400883bd0c360074068805f039617ec13081631bbe09bc1db88fd0c9a1ea403f90f10a8216ac13a88430b31098600e805f0452099203fc1cb02d2046c03f8662845317b4068801d1076203c11484d30bae07845944229803a20ec0e5804b0469036e2bd822881a3007400880db0c360344130883b01e21124177801d0fbe17b40e581ab037209f418181d7036619340e5858504aa4c9c3d443038bf61d04a268017001e06442ed858b03c909f675880d284c300740688011076603c41778448836b0c0c90440d181b600440da844901a232f435a873d078a19b41e88fec81a3034400881b501b6098424180d281a303443a080d2836b004442f40db803a148406f849f0b22036c2ca83bd079620d441d81b50b9209f21e5c0df23ca51b413043c5801631f41d58caa84c3112400580bd04c231f21dec49f0a42036c00e85ed0fbe119413ec191044d09861d5827d1dd500263248008803b00740cb4055847a0ef200ec0410bc6023402a8041003a098219fc33f078a00440468856878b0cfc1e0c41b07170154020436b84aa06b219fc01110b9065e00581970055075e0c894ae802314b4090852d0716004418086490a5a0ef409240bd801632aa008c189002217a419f8e2723ce02f2008c1d7002202f65f0833e8023075c1b580110782063c2a380df01ba14b40e585fb064607cc05e86090c861dbc3ba83cb04690f0632481f306010dae29681cb01ae034420a802883af0f040eb852d047e1dba0ebc52d078203440e581d70b9e06240f3836b121a19ac3908669054e0cfc02083c103ae17548f3885b1c4e154c037882286d70f04296818906d61dd47e394e686d714b41e280dd01be1d0c427836b079f01041e143cb90761d0a0ebc52d03ae0dfc26543c581a2035c35f86bd044d0f06180852d04db10541ac42278bf64c0c0e580290096133207cc62d08d2089a004c26d0011009e1368026809b03e4026418984da06221dfd54d0099075e0eb804c8083010402642b3856601321dec26d1aa10ece1d9804c875f09b41d743bb84da0f3a077c26d01dd02ce059804c876f199402643b5a22a01321d8c26d12910d561aa804c875b09b44d043a984da2eba1d3c26d0b610e96add804c873709b4a8f41f184da07c219fc33f00990e561368630870f09b44a3437f84da43ea1bad47b00990dce13691cc86d75224026435b84da156a1acc26d28410d3e1369454869709b4a114237846e01321a1c26d26a90cbe13692be864f09b496f432384da2ea2190c26d169104ce099804c86371b8c026429d853a01320f3c1e700990c1e1368b5e85370a6c02642998532013214bc2970099097612e804c860709b484a425b84b601320f9c26d03e50c06377804c85f309b437f42e784da1c02134c26d04d10aa6154804c85470a8c02642bd8dea013214fc6f3009907a60f4804c85030a7c026421784da1bea0dcc87d009906ae37b804c82bf05bc8d240f18bde01040018c8d009a33d41dd80f1158a06ac63a8c51027233cc0af8795131223441b9834b173106ae0018cf501e22b146468cf305b21e5462840f18bde008c0dc80f0800717bc020804d18a20ed40d5802b10a2000a0d5c5ef082e17bc020804d18a20ed40d5802a8007010402688610006010c45d420b9dd620ec77041ef87fe46b20f6c5db0d6e12aa0dcc1b914fd0746020804d0ac2068a078cb3d191a03c42f78041009a32341d3802314fe02e484083fb0356063c1ba83c518ea3144195831d1d2506c68fa840102c6546c91b81b301be186c12983771c81069628484510aea1fda0c6d2710051015611f823d04620de489e805506e606c413690fb14de15240d2841903da074c0e8886f003a214c0c68aa718f2318409c815f0f2a50520c6c7b7063a2ab4648818d191907b680390091c1e3ebc8068431056a138447741d1834a214400e41b1876a01520d2c3b50005025e547867f012d068e009819f85ce0a241458eb91d92152c72f414f87de053c14481a2829f0af413981951e29023602092df001a14cc069400d80820134130814f034a2ea496f81f1078225240f7951f0c6214cc0468609001a0f5410b8013033e07b420b858104e606c20d2c14f034a008c1bf41a5829e082c020804d083620cc0d2891f07310696020804d04c2075420d81d1115e06944028815103216c45d7800f23920a020a7c41b029e01ba105c041009a098417c8ba925be0f040f7951f0c6214cc552860d0022004c129819f041607b42c0833d04e62a5a17cc041009a106c0d388af008203bc1fb880285cf0af41468f2f2072152c82440b58d82048a00ac0150169019e00a806681f3005407c42e5802a2c32166c015265d043600a810c8583005423f42b3802a0ec2153c0150b750a9600a85b48543005418d4293802a239a143c0150a7d02ce00a80b2810300540404277802a11c213ac01516b9099e00a8b7080ff005403f4263802a28ba12bc015168d095600a91bc84a3005459a424d802a1a42124c01527fd08de00a9452846b00542294229802a3d22110c0150d2d084e00a917e8423005488541fb802a438a0f2c01512b504f600a90988267) (q (ReplayFast.packedGroup 6 0x6402080d10a8a151c1e182530fd605740ea820d0d5a0f9a113c3071b3607c2106cd151a4a0cf468e41d59a6a36d419e8d7e82bb3694699833d1af904b602085d30ba2173c2c585c315de28642958ddf035a035c11340bf808e472201bc0370621025e74482711d4500ee01d82711d461d2c753403b9d1a1d2c74440378506345a006c041001a0be409686bb05ce1d1432486470076214c3b48645083605cc0108041075a010404b81d506820cec8058e93006e402204bc041012e3dbc1448e66812f0cdc7bf8f7d1cd212cc05f403b807600340ae403b825a1aec020800d05ce1924430400d825a003401d820d008204b435d800d1c6e18f4999803b17de0a6c04b80ef81de0fdc1a54097812e008c14e429b808234643fe880d227a15041d4420da6660832006c12d0d760a6c006800f0dce069c42a820c801b28f400683790e3e44f2096c12d00820af41c58326857b04b413a41a7860e0102096c2bd0082069c09686df081909de54787951a8504b613b8041025a1924193837f15f20b9a15ec04100760be413a8b330c922034403830704ea0104994804b008e053c0094097812e1372159d2770ac50a960468cbc853b091c419867f01e1031e324804703e500860638ae30041031e0a4804100420344063913f05da2fd2063c1490082214c42a80c6804305240108a60818f031c62a40218042178c0688023231a1a52142c43521b2317c8a1879f0942048a044c089046900de142803681431f7c050429b84d2010214cd339023903e601980f88527142c3d6428f86420102080c2b7020102d60e780b485031d8416a427d9cde0a8a13bc387003109d6955828084cb0a7c159426185a610aa12ac7bb0a0908b694d88628453002c64c421f867e0dd20c9c5d10b9e064c28d8d86841f079c15441eda9720df20edc3a70531071e1458ebe8153014c52a84e6800f02a44798006835f071c45b88eb116a21dc32d80530c5a11a4343830500ed06060c0826e832736b46d585da8303105c0c9840c815323cc05440b58cc202d20b3c23d0761057e3498234825f0cbc09041058bf6057a01bc111006e18ec005887a81e7333453e850919b101ee3ad91f510b5006613e807b00821fd408281670f061e140c081670a8a1e0c00c804106ba03cc1e1812f080e06b440c81ab14e506061cb88470055059e73586a6820b010407140b3835e0db203dc22901660a74068816700f502ce08280b3072e01043fa818114310416059804106ee04142a14181a0b200aa082c04101661fd40c0817f06ee05ec00c829d0ae20d7c1b28105033217ec27c91a8820b0a7402087f50ae20064068811b02ce24f408286670a7619c2059c0410fea010405988150785059e40a8265287102ce02083c3026206040bd829d026e03441cb90c502ce0414015831b053e02cc10885990cd60aca0becfa1204e0cec83d416781a224646c08d570676370a098c04106f904166c18d5906763712079c13106550066132827d003103860208a1880fb1f041b8401980320f3a03dc17d1ef209d481440198032076c03d829d026e03440208815053e203c0798f9701c208dc159807d0e6a14c429a810504c2046a082c04101a20a740ed8815101e04dc07980e105ba059c12a407d8082034414e81db00322054407813701e6038414f82370566083c03d8f97053601f4171867308ae07b2070c105081241747c6833b203901f6068829d00f6006440a880f1f2e04dc079831b053e076c14d804100fa04cc15989e50f7a08e420482e080fb04dc30a866701c20b8c204836703da088424484870ae201f48d2803d1ac236fc6938d57043e34420f6d4650a7103ce14f899f01650386330866705c100660ed829d026e010448c801906560cb400f813128521e1440c880f03da102413b401983b601ec14d829d026e01041e1829f101e0c6c1168819100a0d741af82df05c228641af835d06c224641bb909701c21ce44c88019003e04c407984f500fa291408c893883db17e4059873703d909de862878101a24c5c082905d1f1a0d147a040e181c2066213ac3451e49095611b829f1c120aca0edc3cf053e04dc407829300dd01ee005804100f609d413b827b04aa076a13dca690a2a03c212ac0f11936172c12a427584ea002c2818041051e505c13d428f80f6140c020827d01e2141ca0e8c9e84fb010413bc19d078509d602083c3008206ac06a407b80f601ba132c1ab079d01ee394822900f5095664f850f14d108a602087f480f71ca439b86b50a06010412a82bd04520a3c03d8261812602441c142558e521cdc09b804104ee0b74078850303ca143c09081b083c7002c0f14229857a0a7c1c8828e83cb002c64f41b1801629a20d7c00b073905867af8ef5067a3d6209ec1450051036e7ea8f6106763ee2068c1610291026e295809a8143560c0d8407f8422211a004c01d002201fc07880a101a2036c09e800910be06ba09ec0db003a00440e581e910be0a4a06dc01d080603740e585ed027a06ac0f380d304b6036c152413d803a1f7c2f68733027a208c32683070af60c84069413d803a1f7c2f6840301ba427c0e585fb0c9204f41498545100e438419581d7875250b2068c01d00fe528c068838081b7175c06d41af8806072c13b8643078a2bac82540db803a100c06e81cb01b50346a8d807e8143) (ReplayFast.packedGroup 6 0x1d043ef85f9052e006440b8411057903660c080410a8502d61bb80e08137036c04d81850fbe060400c8003016a206c2e180790cc203842fc804106f61f040f7819902621c9c3b081c901b104c6330857f0d45036e04d818100f23ac402082430419026e0018181030a02d400c809b01c201e47588cee816b01e436081850fbe04dc00188170c7e084405a4079800606143ef94a103022124020837b02c2090c06d82d100f2046c0d840db800606143ef94a101c20604020837b02c2090c422921d0302061400180410fbe212479d944d294203841bd81610472090c42287bb0b26165c2fc813701b617ac0128c67028a06a416040db83020cb414b8041000603444db826b2562036c09882b9089104c6001817d01a103860c080e1000601bc82c813082c3060400c80030eda058407840e1830203820b0c66f20e61d24838414f857606842098af28257000c9e689d1108d01fe09b800300be01fa086c199011e0912077c00301a236046ab83391a7903a60238384819f419c3a89064819b002c6348cad07c20c3a04dc5c91f9d004e0bf8126801b026c009800d0082000c1d88200800b033400280ce8137004c001800d047a0802046c79f0f42048a009c003001a0804009800307161064001800d00820c8c1ca839b0566026a009c4190026003402080030782023419183950736026c0e885630b0616ac32b85c702360cbc42685e28137068c020402785123752011d0430e96411a009c003001a0474020838b004d0036020800301d2004c89e800d04ea1924a2d8323072a053a006c00d01d244f420c802301360102074c1d30046010400180e90d760434095837302e603bc13b869482570104001810d1a32003407485e90a821ff41d4410d801a03a40e985e90a82008c020816d197a195c3fe85fb075103a60e9800d0082000c13a864906b24fd4403943b042d008e0e981610b5600342f49503000601041d782750d7634640748541004604ac0ee82170bb202c4403834b0abe0d6c086813d02ca0de4a33829d17dd058610e880d0f4e07ac10e85c902c10876020800303d6346401b8275043a17641d4421d801a000c0f58275051e010468c803703ba176c42a8769244e05820f5c041227a0c9a0eec003008209d401b8d19051e176c02f87fd10ad025e5218096807700ec139874b05123fa20b6c00d051e077465e82a5100e05b4263834f15f105b6006837f02d907763b4826c83a7215442985e281370e9c0568a3b0cae048404d811a82c301040018173083246a40098023048e1e64573412f825e1dba0a3c04306b1050e13587412581038e0718161044a0b72071c22b043a0b82031c1eb01a1000e0c2841b01c6018c20d87ff072e00ac0018aef06fa02ce0b791f52a361df2001c3970056213c005806308361ffc0b1800303ba10048fa8eb10365000e42780030836202c09b855f028e212c16a8137016608d2031c00b0286203c13782a303a6106c408880b01a20e5c14d806f109e0c3c65480030592018c18142c98316074c09b80d1072e0e848ec831d0f6e32841a39365119a234c46788d7112e25d496390ff1656325c164843514d203542f295cc86072354127429b88360c3c0a1880f04de0a8c0e9841b1022202c09b80d1072e0c140378ca911aa32849948303053608d40688397078e10041d0831d139e4a4a182c41b155d050e20d80d10286002c09c8aae8287202c09a855f083603440a182e28607106c50c40b38836213c05942f98012557c00e42e796a2301c1f28c7c85c7002c65042e19e1a3ecc19e8fcc85bf04dc50c9567107e0daa0d7c033035d0b767cc8eff067a3dca142c5290b520a1421a868d091909c605180c884ab19f42d194f08167217c40582710abe0954059427181c6217420081dc84ab051c0a2813700ce35aa05ad0f504e202d4a268254827b051c09e426f883609ba16aca6905f6301a03ec40100f90af612982a28537106c5774299801632a203ec16f00f90a0e0108c50845308a414682890302412a114cecb0516060475541c38d4a070c12f84b883871a9412f82290d02002c0e1427189162112129c0b11bb100fe3d0879f007e048a106c11b03310776068800b049e32a48ec8c6883ab04dc3018b62839f072c0e7811c8327113491a4185881a0f3a0a8c04312fd04b60fd8ebd0422211201bc03705120c4205fc2990d821ad408e403d82a200f4025864f034e04b43f58541242a173c2a285870b8615f41bf8be10f560e1411e81d5092a0efc2638185017e1e6c6da8d251a1e36bc085875103b902fe2e985c301a231440c98751017d061653e8ce7061a32820a8c03d00964722096c5470a82083401e804b06fe054490a85cf0b86006426884810b1615f40c2803d06fe04b2106c20d0a82151494b420d807a012c1c2803d06fe00f42a092150ba206e41068227847a2f82106c03d0a8248542e785c3077e00f4025864f034e150490a85870afa125429584c710be36c46dc8d111a4e1d440858a88825b1504096921483ab161c2be852b290105763b39332817f1964691403d83aa059c0ea820d052e00f449380bf08c60572106c1d5124e0754021820d047a29c2106c0bf0b8601042e885411046002c23e8d390fda34920eac1d5008202fc9f4857d0b0e124c11f838283ab15f42c384930c86123c05f822682bb)))) (q (q (ReplayFast.packedGroup 6 0x64017875f0ec620ec019803905860bc453440398006089424c810702ae3b52019c0031dca40f481581090576104c52d402f800600b4390872900323bac01c802f208a1d848208109058500be001822f044a388c0ab8fc4805b000c394802f00663bac016803980061ca415b82b11f8a08547f6403380061c9c39482db01ee00c47e28e23006610047588fed022601a4524403380061ca481982b516ad00be393872900321d8c0178003006215ac52640318006016c13f80d2805f000c1a9853c805b041c5244023801a2162000c003209600340058023000229a2011c003004500ae00180d28047043c752401184620062000c0030402000c0088fc10002088c1128e211f8e410a000c003005e411c000802b0e9a008c81f823f28b200b2015c00300563b9c017904726f2383446080fd057e002c18b4011800600bc00080110ad2008a017c003006200bc7e0800101a619b4167848302ae51e2018c003005e3f0411d811c805f000c100802b023600bc00082410b7900be00180d30006410c001802b1dce146445a8887056e015c00080fd1d4a028c08080c909ae068481682d30e7e20ec825402d823600ae001800101fa00bc08c8e2101a600ac016833105020ccc19784ef0906194c821902d1f8208bc2098053056a080a016c003005e04647108ea5005a080400080fd208e004401186430ad23f0401881771b7a3cba018c22300a60ae403a402f800640fc008875520861d348238661005600340009079205a104c654825f1656037c91080d2802303c4000c0310002047c0008031005e004416d80330edd00060018001207200c471080110a5e00e48218469045e2e22000c003006200bc00880010086410c019c00301a638e408f40018006000429780328087000c33a802f0022010c77382db0edd010e01880c3023d00c600180110402010c21f8003005e073401880110a5e0174100838904ae0464773904b001a01449ca814f06ca40b2028c003005e073401880110a5e0174100838904ae0004028903902323b9c825800d01a60b2c12d902d0826068405b85ab027a249c2b04031800600c43b78fc7040100c6001802f00ba00449c182cf01a500be00180011f8200bc710803120724cdc028876f2086089432d80110e8a03f410080d3064623b47588ee680a3000c9ab82008063000c7e080310006410c0178e210022000411280511dce046475280d3025e40fc259804100162df2028c0030c5a1d1407e8057056e146434783db116a103c4438ea504be09c2018c0030402000c7e0802f1f8e3882017c22300060044000802f00a2118c018903900674334100403180061d1407e80f908ce410c01c903e805f000c0198031005e40e47c18f2f0c9e516a028c00300a600443a280fd00ee21e44758051208603e40ef903917c23e0a028c00301fa412c001875f0152411a008c011003100e6001876b209500460018011000600043a280fd047e08c48218fc101f240e48e590cc802308f47104001800608040088039000605d4296903f0e8a03f40c483550436023c710823f208611ac0008877118e002c18c403994320034015c0032095007e006885e80330804001c0510302010400180d1072e002c015905918d232a48ec8ca100a2000c82c8181008200e400c801f026e0df40b185ab2946469c99e806308f611240338fdf05623b7a028c1810082002c16b81810016010465440398302014408780190006044c6eb401980f201fc1c180390122000c730807900322f8475d89271d9e152c03f81830ac20b8a00cc01f0006006203fc01f000601fa048c01f000605fc03c838300ff01040b3839880f3007c001823d00330e6400c40398072007c03c801980320a8a03cc039003e000c1cc4039808601e401c810f00a301040d8403980fe010c11e81f50c4e2f84a088079003201047e38137000603f4028874500723cf40678119096e41c40ca8f5305be095c04881c28073029400c80410006033c01c80c110fe220c5e8886b0842026c83886810a85026e00180d10d5a1d444e9907480a3000c7e3804300f2010400c823d17c2002c05a811901fa01fc028906701363bb205ac775099e3cf464e409b95ba0ac46ae405181fa002c03f8043047a07d4313860917c201e400c8041000600e402884b71e7a04640ca8f5302fe0b7a028c0a50182220c440886b118e0c5415582ad272e01447e8407f808608f40fa860917c201e400c80411f8e007c0018ffd200201fc7fb87510072026c087800b14d2046476d83c92aea3eb44408157118e0aac18a409b8006007c7fe801920021d440208775099e181203fc01f0006010c03c8019200212b425a84b71ff24d5c7fb407986b2000c114406f8b3a042c09d401f80de038403c801f02c63ac40d982d30ef9007e03f801f0c1a026c0c0818500f21f7c2fc80e1052e010400180d1016a036449c837b02fe1f040f790f7289a39ac071881701de098205ac07f0136060407082970082043203fc01f0c1201e41678741002e086405a9382803f01e43608003091601fc3a08017003e4e0c05a8258803f03840c287df00060604020807909160f64360807f003e036c3be840481b702d406c401f81b606040c280790006122c3a0944d0fbe17e40588025136e007c04d829701a204ac07140db8302061403c80030916) (q (ReplayFast.packedGroup 6 0x6f60068350837300342c441b5801a1f9a0d8c00d20f106a60068bc0834f00349c041a3801a097a0d0c00d27ad067e00690c2833700341bd4199801a2dfa0cac00d142905f60068a1082c300345094153801a327a0a4c00d070504b60068c368247003442e4115801a102a086c00d080d04260068b2a820724e4122818081df003442d40d98bf604c2069c37f003100f62a0803d1c4d033e00682f6814f00341b6409b801a32b2044c00d236901ee0068c9a80e300346954069801a0522032c5c50baa026a02fc00d06f900be006819d0e52529c87a917301b24b5c01787bf0b8a033c091825d025900fe911809e8007003400180710306027c0a480b30b46002c05e8c690f6e0c7a001c00d000601c401f85df0802017c032905923ea004403d87630ebe000405f806905f2433405384b101a9000e006809f00e200fc0cd80b30bbe100433a86830302017c032905923ea004403d8763011202fc00182f9219902ce006829880fb1c9ca98403f8016003403e8c69013e00fc0be88250312113c0b0807101e232a43db90ff12f623fc0ec806b078a132203ec03f02fa01c4006955a807f01f4078807102060034078885f007e05dc02ec24300b901f62ef8071801a002c654807d18d21edc0ca809f01e2534c0068195001603c403882d5001a002c038817d195201f463487b7013e168c0ca80f10cfa02cc0b08189089e11b421480d301860a4c98d891281a7003404f80f1195231a438784df155e113c33e8cef0b92034c4b9897b22aa259c90c897901a9034e006809f01e232a48a58c68816700340058ca900fa31a43db809f032a03c487f800d0016060c038807d005a32a4634897311ae02cc5579293029102ce00680df0166027c069800b1952168c0ca80f10cfa058c0478cef247a06cc2eb883b09fa14042d98503089a455c22e846d026e04f417b40b3801a002c038817d00fa060c0168ca918d2027c2d1819501e219f40c0916712e6235c125831d029101c6006800b195201f463487b7013e168c0ca80f10cfa20940c4844f016606048b3815312f62abc47f94a300e229a2059c00d001632a403e8c690f6e027c0ca80f129a600340ca88250166002c534809f0312113c0b08ca901e2044c0ec40b3801a027c00588250312113c0ca8161080632a403e8c690f6e03c43ef94a301ba2abc91b88cb19e2056426f825512f60454382842911fe0e7c4268db703b217ac2c185970f7e081c035855d0b6e0a1c02381ec80fb00340058ca9013e0654078867d0fbe17e420087e70e0a02cc41281610312113c0868b7f040a48dc2bc807d0b92174c53d80ef0d924a3c4b589610936455406a84e50212030c0eb410d801a546c1858a68816700340ca800b01e21f7c0be82fb14d202cc081c2f5030102ce200819b016608d417781e70071034e00681950fbe060c04f89d701a617ac0cc81490206002c0068c6901e232a418e867d2045034e0068299001600340ca81990fbe027c078867d00ba034c08681b50355034e00680d305ee41920ccc7df019e30e20cac00d032a0a62070c13701c10656006958303060e4c1d080e1001632849828c36831300340f24185801a2aba0c1c00d061d027e006809e802300344eb91f510be01ec00840718d02145c0384181801a150a060c469018105f60068c0682ef003426440bd801a02f20b9c00d069105b60068aee81ab003406a4161801a078a0abd3cb001a0e0204ec00d0139053e0068198827700340da4131801a2862001c00307a500ee001803a8257000c10740978006025a08ec003039d02fe00180be806f000c01b41198006087a087c0030769043600189168217000c0cf4109800606e2083c00306e9040e0018102809b000c026410180060aa207ec003088100d6001803481f3000c0de40ef800645f2071c00316650386001826281b7000ca9940d980060922069c0031cd903460018d18819f000c92f40c9800639da060c0031d4502de001881e816b000c74f40a980063f8a053c003206d029600188228147000c40e409b80062082048c003209901fe0018ee880f3000c808407780063cca03ac0031b2101a6001903c80cf000c6e640638006381202ec0032089016e0018fc480af000c7754051800640ca021c289051a0002020c0010ea20102007c00f0006010c1468ea080870a540e3400f80020a2475f400d801a003a020c003051a3a8a007c00f04520102007c003001a010402183a710c2003c32481a68087000c0068b33008100fe654867d192d00e60018274806700fc1bd403180062182017c7e5145500b60058c6908920f7418740118e521c6c0158b1300061d1400c802d005e214c3af8763107600041a980111dc640f4750828d088a08c47de4011800600640008011006239dc7258ea30a3208f445b8dcd11d61d3a018c0030e52086c000828d096a0b0c0189131041500c6001831305763eea017c003005a1c9c39087290032072c3a28001045207a40fd8021005e3fb40198eeb01ee1fa401889d71c4601a4195811314ae09e480a40338006086c56e80a7117a388c459823304820cd2017c0030e8a3ac47558eeb047e08c482284451f8900b6016804110a608a2016c7270e5200b401782db0062000c019822f0a4500ce001803304463f143af8fbe8067000c711875f1c3d00be01687210e52) (ReplayFast.packedGroup 6 0x24c01691a30362473a016c0f90bbe05da012c00b005900660128018805700ac2b740198166006433f8181002e065c001874505f604fc0498035006701a41d18182804b02cc00c867f030219d400b81970006002c09b85fb038e1d1400f8001004a201c18d829f04220bec09f80930066058c2d6806908f6476413294090add00ce0018093003e0004005831b101a201c3ef85fb006215bc2d48bc721b6468c024842e8063002c059802ba3b204b2012c1970e8a02cc00c867f030219d400b81c7003e1f7c00180b3001601a48ec856f0b5217ac0528789211606140b180952a3200949088559034100960b191771bbe469c0ea4019802e065c00180b3001604dc0e3874505561dec3ab818505f6070c17786c9012a04fc0959177046a01a4862818307460c7401a81b100f1005e04080a6802b1e243c980bd000217b40d581cc802706fc09f400780260364000801300be4854025864f1dae2f841c290cd0b52072c01880192a5a1e7c01c804d011a04cc0128007002e01cca25801506d206a4015852f04ba04fc0e98126800f00c40e5804b007a4854866864f1dae004c1c2800100be00e410980192a5a02343cf8133004a0134019845508ea00ac00382530d8a097403680eb22de03ea019c5a9092a00dc2cc81a90a5e04fc0aa8033005645bc12e8f20804b05c40124039a42a004c86685a9007a04140984019a42a012c3278ed7002643342d4803d03960004027883f0ae600648d28213065204cc052402582d600ca003c007023e04fa009c031009600f490a90cd0c9e3b5c009802527a2469c019c02b00da046a012d52d0f3e032c0e5800106362004099822108ae4e849e891a7243a046c0148231015613d43394013a42a013c025864f1dae032c86681cb0062000401280e90462004c05280b7063606740d394c9200a048a009c1450b52005c58e816501520ddc00085d90fbe004c015819d019a00cc09f8535024e025c166811480270abc12882d1013226d4009813e804b4854025864f1dae032c866804f007a072c018813d02f60ddc0a285a90002046c05680ab015e00ac0ce80250b9a1f7c3f08213045a115cad480cd2a0e00cc09f8535024e0394073811480670b940334025816e069c0124031808a00c4019864f242a433476b8095019500ce0188045000200ec32591b30896025409b8039063600ca01dc031007207fc0bf855e806300c411380398002040201bc36318b500c69238479008a07fc0188001063604dc04685a90a82052402f8093020a195a018c1370b521504000805f046e1c7c1538130803304a4a964001800202e40b38018800302e405a80310d7609a40588321017200043fe8147006e0342018c0390c92015405c402d99de0612013c58b1259003e0058116800317b4000803f004e00b42e2802b0a0604bc090800f01e1009e01f85eb0bda00c490a80010686011c04f803b0086119c14580268087010c0294047806200b42f585ed242a00042e28047253203c4059804121be018a023c0310c8600fc2f585ed242a06040f98229008e202408582fd0add00b601f80010a0600b409f403f8bd617b401880010b8a2034409803f027e030404f813f242a140c0719333019e1dccace83430d32031c03780f2819f038c19781108183144c06a403f80622034000803f047a038c281811f015a076a01fc031101a19241b780e2806300644068030801f0104197803f01a900060008043101a003c05ac1470061003e00082890075000606085ed0bd6002c00c921500a6003c07880b50276000205ac6cf00f5014e75c828b0169003e2f580530182003c297800b0bda033a060c0530bd617b44068ec101c600c40ae9215266619247628ebb0a5e027c23480551bad014e2f585ed027e0304760822901c600c417f82ed1026057490a933303023b3c7628ebb0eba18ac766823d0462375c73f846900a64dac9b1937c818304fc2f585ed101a0064007816d242a030429c80d3076216b40f8921081a716b404a823f242103062f585ed101a006490a876b01823ae476182ff05da060411e82311baa06bc73e40c180320bfc1458181047a00ea05cc13b007502a622c820927c6017a04bc45d01d9019e05980638346029a020c0d50a0e062201dc03b000206340318097013e019c1148041051a1dac06080b4812f02e409280b90a5e0106078803b0032025c0f88040812f00ec00c823f0081018e069803b822600e4033803b274a00ec04f811302d2025c054846900c500ee0898067017214bc01c86490a560eec0b48097007603c20b4c067022600e405c876703a205a4309823f0f4907460338767022610ec01c4067824a02e2031c06704e6018a054c0b504e602a20b4c63d0ece14ac71b411382d2046a05cc13f022602e403341cd8fbe02920c6c28d00cd05a605683a681a303442ed411b8236055409f414382d2063209fc00b03a100fe2818511007d045e0e6807a81c3000c0c180f10016073c09b819b050602cc3db93050ade04fc070931d030a02f457b83cc8103027405940098f8210040da8081001207840c88143007104462ab811105223bba016c117001d0036006802c8067003401940cd801a03320e9c00d05cd07460068a68839f00346344197801a065a004c00d00110736006827a8393003422441c7801a0e820e1c00d0611))) (q (ReplayFast.packedGroup 6 0x100c00981b28013002409f4007800e04fa009c0dd027d0006000802e8023000c0e4400f80020672004c08b013d001e049809e80070204053800702de00240058189026e065c03e87c100061004078940708aa22840dc80b30ade1cb4034914f0f321a2c4ba94b7030205b449885ad012a151401382211e6d00360e2806880130aac00584d7001204fc062800d001e004400b83c70026006c04d871503061f64a4681a5132626544cb80d52226379449b891521761434180809f002a02f42ef80b302da052c030856e802b002c2f680a5050a02cc3c4856f0b3e4932009c017078e0044007800d0e8a002409f80c5001604dc04d871503061f64a4681a5132626544cb80d522261a2c49b891521761434180809f002a004c03f8ef10bbe0eac2f680a5050a197c05987890ade25543d9859f0f8e17845e885510a9a18a40a08420802b043c2ef8056802700340058013002e0f1c007809b001204fc00381830fb2069406a80c50e2a52344cb89150a1a027c2948993222642ec180868b02de0aac3af80bf02a214a4180800b026e06b40a185d70029005e004814f002e4c1c0034017801e002c155800909ae03dc04d8715000e05bc006813f018a3be45d185d70306074c07a87d9291a06944c9899701aa444c345891521761434180809f0a5200561d280150ca100462ec85d50fa6171c007800d001204fc062800b00220f1c04d8715269206940c18993132e03548898915217614341df809e802b15bc214854f0b1e0612009c009029d004600480071df2053a007c009029e003400395830012177c82a8010801b03c400c8009801a03c438784d70556002c00780bd0002060c004873f0136048c04881fd00f606ac2f6810f00ca028c30395b5071e1692004c183001e02f4059800b02c2003426b8007055617e43e087df002e05bc0048003080202840da81850106186c03481390746004c127814d0f521e6403b40138a8217aca2581f70b5206ec3358191031e43247c98029264e09f2007c1830fd602cc0058161001a03c438784d7000e0aac1d582e9001e01ec004809d021100260048002801f1cfc0118090801b002c006807100160584003840102be000a006c00b001a01ec00a800f01790036005809b001a027c0c38182801b001c00980bd0166003404e80a702de002c297801500f61794000819d023a0aac349818303a6062c3ec846f0186506c0a1401580020074083400d8016026a003c19b001a001c04080a702c6002c0b081c700560aac00a813f011e02246ef80b301ae0a842b791d90041005600a81c70016003404d83eb0066265c48a802b000e02140ad80d5013e14a404a8699092210d4018856e801b005404080a7001a038409f80c5000e000c2d68163038e00ac01b80d50bca02ec01280950d3200d40168182806b223c44a915512120b12012c081014e0034070813f0016001c01581c7006e035405d82ab037a009442795a71cfd009604080a7001a038409f82ab001606f4003802b038e00dc06a80bb000616b405985fb017a00d42b78541289e009201ac7b7006900de005816101661edc00180db029602f42b78035ab2e060a019c71529d500ae00680f0802b00340788015013e062404080a7000e254c0c0813704ce0bcc09f40258bbe032200ac01508c6005c00580030135005600581cf03063c7c0344007800e04c4006800b013603840b640078262003400585f301e2001c0e78185026e06240ac87b907d605cc09f80df002a02f4000819d0166169c0128995105e20ac38285b92686250c33a8192804b003441380f10002067429380df0556439c4a78181025604341c64007801606140e38715001a209c07881310f720fac4178995132e24dc8738915129e060400a80bd0002067405981bf21161dec07f813f0f1219d40fc80a30232035490c809f2532024c0038102802b003441380f100271fac007c3b9004100360e387450016005c09b80b3032e000c00680190026003c582802a8027002c3c4801521b215ba007c00b030a056405985a7000614ac09b908b12ea25f4345888b1cc615bc2d48357086a436409a817900d6060c8c582d9049a02f2006c017032e000c05981c70556002c06a800f12c2258c4b288d7112224dc012813f002606140b18183001a00b431c8198805b02542d6800b031600b41d1812c805b02ec2f284c0804b003c4b088d7002e065c00180b3038e0aac00580350066037c8ea88d90bae0f1c012818302b200b2019c70512c2455406a80b303120104863857712c2235c0058032806b003c4b0915511ae002c00b80d5032e000c05981c70556278c0c480410e1e431c2bb803383060034016d08f0259003e00b81970006003c382870f0312278c00c400f801e006617d813e801f003c4ba88cf002e065c00581c700321e240168035030900b60019177006604d4034891d03050066007897322aa235c005801701aa065c00185fb038e1d1415580190312010498090c7018611340168035030a00940b185ad0ba616640cf81b2806b05d402f402d818602cc00b81c70556060c00682e9017a03f401282b701fd00664b988d7000602cc00580df23aa432c2eb802511b20f1c0d880ff005a024c0de400f802e065c00181c701661edc3a28019001e010406f91d52196175c012908b0ef6021c3c486750302) (q (ReplayFast.packedGroup 3 0x212a000c84f0001000e00485df002e02cc00481bf002a000c0788177000e19f402e4003802e002c00881bf002a01d40db80a70026015c10d80b30b4e002405e817d032a000c3a282eb062e026c46288c111921f544598885000a00648eb8051038226541fe843721ce073c8ff805901fd0066001821b00161d1418b88c51166004c02b8019069a0814163805a8033004c17580cc802b00440db80a70012005200bc1bf036e029c00881750026055a00ac01f01de1ca400a40098306003400581b7014e00440ba817300264f2c0e7816122e6209400a884b016603c40a9870509be002408d40158026005420191c4802b) (ReplayFast.packedGroup 2 0x1a400280b30b3e000405e8439030500060c1800d0166004400080f100d2000c002914f23b21e6434581c712ea0ddca5b81808003003c08e80008007000c0058184800b000c0058185001615bc0058161002202cc04e80a702c6060c0068403064a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37722 : (runProg 6 (evenMask 217) (s37722,get4 s37722 0) p37722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 57] [40] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h48 h64 h70 h78 h88 h90 h92 h93 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s37722 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3189,(R Z7629 u64 64),(R u1 Z3 1)⟩,⟨Z958,(R (R (R Z4452 u48 48) u90 90) u112 112),Z958,Z958⟩,⟨Z1617,(R (R (R Z5537 u48 48) u93 93) u112 112),Z1617,Z1617⟩,⟨(R u49 Z2495 49),Z6801,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z174,Z3378,Z174,Z174⟩,⟨Z1105,(R (R (R Z4895 u48 48) u112 112) u124 124),Z1105,Z1105⟩,⟨Z1876,(R Z5716 u93 93),Z1876,Z1876⟩,⟨Z2647,(R Z6960 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R u24 Z356 24),Z3658,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1214 24),(R Z5240 u90 90),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2048,Z5903,Z2048,Z2048⟩,⟨Z2785,Z7198,Z2785,Z2785⟩⟩,⟨⟨(R u92 Z607 92),Z3868,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R (R u92 Z1464 92) u124 124),Z5378,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u107 Z2228 107),(R Z6530 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2928 113),Z7456,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3208,(R Z7722 u64 64),(R u65 Z29 65)⟩,⟨Z993,(R (R Z4674 u48 48) u112 112),Z993,Z993⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5586,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),Z6852,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z194,Z3464,Z194,Z194⟩,⟨(R Z1143 u88 88),(R (R Z4974 u48 48) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1924 109),(R (R Z5774 u48 48) u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2678 u124 124),(R Z7003 u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3712,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1261,(R (R Z5265 u93 93) u124 124),Z1261,Z1261⟩,⟨Z2079,(R Z6068 u70 70),Z2079,Z2079⟩,⟨Z2818,Z7244,Z2818,Z2818⟩⟩,⟨⟨(R u16 Z732 16),(R Z3998 u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1524,Z5414,Z1524,Z1524⟩,⟨(R u43 Z2246 43),(R Z6626 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2989,(R Z7487 u64 64),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3252,(R Z7786 u64 64),(R u65 Z63 65)⟩,⟨Z1031,(R (R Z4746 u48 48) u112 112),Z1031,Z1031⟩,⟨Z1777,(R Z5621 u90 90),Z1777,Z1777⟩,⟨(R u113 Z2551 113),Z6881,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z270,Z3545,Z270,Z270⟩,⟨Z1160,(R Z5044 u124 124),Z1160,Z1160⟩,⟨Z1968,(R (R Z5807 u48 48) u112 112),Z1968,Z1968⟩,⟨(R u113 Z2720 113),(R (R Z7026 u64 64) u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u14 Z477 14),Z3771,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1325,(R (R Z5305 u48 48) u112 112),Z1325,Z1325⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6294,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2838,(R Z7271 u64 64),Z2838,Z2838⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4274,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R (R Z1567 u90 90) u93 93),(R Z5442 u90 90),(R (R Z1567 u90 90) u93 93),(R (R Z1567 u90 90) u93 93)⟩,⟨(R u109 Z2313 109),(R Z6708 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3044 107),Z7535,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3318,Z7819,(R u65 Z126 65)⟩,⟨Z1084,(R (R (R Z4833 u48 48) u90 90) u112 112),Z1084,Z1084⟩,⟨Z1833,(R (R (R Z5658 u48 48) u93 93) u112 112),Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R (R Z6916 u64 64) u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z336,Z3589,Z336,Z336⟩,⟨(R Z1196 u88 88),Z5207,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2018,(R (R Z5846 u48 48) u112 112),Z2018,Z2018⟩,⟨Z2768,Z7137,Z2768,Z2768⟩⟩,⟨⟨(R u107 Z542 107),Z3826,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1389 92),(R Z5343 u90 90),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2205,(R Z6398 u64 64),Z2205,Z2205⟩,⟨Z2872,(R Z7410 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z906,(R Z4358 u124 124),Z906,Z906⟩,⟨Z1585,Z5484,Z1585,Z1585⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6747 u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u109 Z3137 109),Z7597,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3196,Z7698,(R u1 Z12 1)⟩,⟨Z970,(R (R Z4495 u48 48) u112 112),Z970,Z970⟩,⟨(R Z1621 u93 93),Z5547,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2506 113),Z6812,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z179,Z3434,Z179,Z179⟩,⟨(R u24 Z1109 24),Z4899,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1882,(R (R (R Z5733 u48 48) u93 93) u112 112),Z1882,Z1882⟩,⟨Z2653,(R Z6966 u70 70),Z2653,Z2653⟩⟩,⟨⟨(R u24 Z363 24),Z3675,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 Z1219 24),(R Z5247 u93 93),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2053,Z5978,Z2053,Z2053⟩,⟨Z2793,Z7204,Z2793,Z2793⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z3876,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1471,(R (R Z5385 u48 48) u112 112),Z1471,Z1471⟩,⟨(R u107 Z2233 107),Z6585,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2946,Z7464,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3232 u64 64),(R Z7732 u64 64),(R u65 Z34 65)⟩,⟨(R u24 Z1001 24),(R (R Z4696 u48 48) u112 112),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1731,(R Z5597 u90 90),Z1731,Z1731⟩,⟨(R u49 Z2523 49),(R Z6862 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3491,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z4999 u124 124),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u109 Z1936 109),(R (R (R Z5780 u48 48) u112 112) u124 124),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2682 49),(R Z7007 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3719,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1296,Z5271,Z1296,Z1296⟩,⟨Z2087,(R (R Z6100 u64 64) u70 70),Z2087,Z2087⟩,⟨Z2822,Z7258,Z2822,Z2822⟩⟩,⟨⟨Z764,Z4058,Z764,Z764⟩,⟨Z1528,Z5423,Z1528,Z1528⟩,⟨(R u107 Z2270 107),(R Z6672 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7496,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3261,Z7792,(R u65 Z70 65)⟩,⟨Z1044,Z4785,Z1044,Z1044⟩,⟨Z1781,(R (R (R Z5627 u48 48) u90 90) u112 112),Z1781,Z1781⟩,⟨(R u113 Z2555 113),(R Z6890 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z321,Z3551,Z321,Z321⟩,⟨Z1167,(R (R Z5049 u48 48) u112 112),Z1167,Z1167⟩,⟨Z1983,(R (R Z5818 u48 48) u112 112),Z1983,Z1983⟩,⟨Z2734,(R Z7032 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z3794,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1330 u28 28),Z5319,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2155,Z6314,Z2155,Z2155⟩,⟨(R u24 Z2844 24),Z7284,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4320 u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1573,(R Z5457 u93 93),Z1573,Z1573⟩,⟨(R u109 Z2317 109),(R Z6717 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7545 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3325,(R Z7836 u64 64),Z139⟩,⟨(R Z1093 u93 93),(R (R Z4863 u48 48) u112 112),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1853,(R (R Z5667 u48 48) u112 112),Z1853,Z1853⟩,⟨(R u113 Z2612 113),(R Z6937 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z343,Z3596,Z343,Z343⟩,⟨(R u24 Z1202 24),(R (R Z5217 u48 48) u112 112),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2025,(R (R (R Z5854 u48 48) u112 112) u124 124),Z2025,Z2025⟩,⟨Z2773,Z7142,Z2773,Z2773⟩⟩,⟨⟨(R u107 Z551 107),Z3830,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1393 92),(R (R Z5349 u90 90) u124 124),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2212 43),Z6418,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2880,Z7419,Z2880,Z2880⟩⟩,⟨⟨Z922,(R Z4371 u90 90),Z922,Z922⟩,⟨Z1589,(R (R (R Z5500 u48 48) u112 112) u124 124),Z1589,Z1589⟩,⟨(R u109 Z2360 109),Z6762,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3153 u93 93),Z7602,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3200,Z7702,(R u65 Z21 65)⟩,⟨Z983,(R (R Z4569 u48 48) u112 112),Z983,Z983⟩,⟨(R u24 Z1627 24),(R (R Z5567 u48 48) u112 112),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u113 Z2510 113),Z6832,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z185,Z3452,Z185,Z185⟩,⟨Z1113,Z4928,Z1113,Z1113⟩,⟨Z1886,(R (R (R Z5745 u48 48) u93 93) u112 112),Z1886,Z1886⟩,⟨Z2664,(R (R Z6970 u64 64) u70 70),Z2664,Z2664⟩⟩,⟨⟨(R u24 Z369 24),Z3682,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1223 24),(R (R Z5253 u48 48) u112 112),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2061,(R Z6026 u64 64),Z2061,Z2061⟩,⟨Z2801,(R Z7214 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R u109 Z659 109),Z3881,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1489,(R (R Z5398 u48 48) u112 112),Z1489,Z1489⟩,⟨(R u107 Z2237 107),(R Z6597 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2957,(R Z7473 u64 64),Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3237,Z7774,(R u1 Z38 1)⟩,⟨(R u92 Z1017 92),(R (R (R Z4700 u48 48) u112 112) u124 124),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1755,(R (R (R Z5605 u90 90) u93 93) u124 124),Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z6870,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3500,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1151 24),(R (R Z5024 u48 48) u112 112),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1955,Z5785,Z1955,Z1955⟩,⟨(R u49 Z2699 49),(R Z7013 u70 70),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3735,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5280 u48 48) u112 112),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R Z2096 u112 112),Z6182,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2830,Z7262,Z2830,Z2830⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4103 u48 48) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u14 Z1533 14),(R (R Z5432 u90 90) u93 93),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u45 Z2299 45),(R Z6686 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3002 43),Z7514,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3294,Z7810,(R u1 Z89 1)⟩,⟨Z1057,Z4805,Z1057,Z1057⟩,⟨(R u43 Z1793 43),(R (R (R Z5643 u48 48) u90 90) u112 112),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2574,(R (R Z6900 u64 64) u70 70),Z2574,Z2574⟩⟩,⟨⟨Z328,Z3566,Z328,Z328⟩,⟨Z1188,(R Z5195 u90 90),Z1188,Z1188⟩,⟨(R Z1993 u70 70),(R (R (R Z5829 u48 48) u112 112) u124 124),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2754,Z7051,Z2754,Z2754⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z3810,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1372,(R Z5329 u93 93),Z1372,Z1372⟩,⟨Z2178,Z6332,Z2178,Z2178⟩,⟨(R u24 Z2853 24),Z7288,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4334,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1577,Z5465,Z1577,Z1577⟩,⟨(R u109 Z2323 109),(R Z6725 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7563 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨Z160,Z3351,(R Z7845 u64 64),Z160⟩,⟨(R u24 Z1097 24),Z4872,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1861,(R (R Z5688 u48 48) u112 112),Z1861,Z1861⟩,⟨(R u113 Z2617 113),(R Z6944 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z347,Z3633,Z347,Z347⟩,⟨(R u24 Z1206 24),(R Z5224 u93 93),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2034,Z5858,Z2034,Z2034⟩,⟨Z2777,Z7167,Z2777,Z2777⟩⟩,⟨⟨(R u107 Z558 107),Z3854,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1412,(R Z5360 u124 124),Z1412,Z1412⟩,⟨(R u43 Z2217 43),Z6434,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2890 u88 88),Z7436,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4404 u48 48) u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1603,(R Z5509 u90 90),Z1603,Z1603⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6787,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3180 u64 64),Z7610,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3204,Z7708,(R u65 Z25 65)⟩,⟨Z988,(R (R Z4604 u48 48) u112 112),Z988,Z988⟩,⟨(R u92 Z1658 92),(R (R (R Z5578 u48 48) u112 112) u124 124),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2514 113),Z6848,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z190,Z3458,Z190,Z190⟩,⟨Z1128,Z4946,Z1128,Z1128⟩,⟨Z1890,(R Z5758 u124 124),Z1890,Z1890⟩,⟨Z2673,(R Z6990 u70 70),Z2673,Z2673⟩⟩,⟨⟨Z386,Z3694,Z386,Z386⟩,⟨(R u24 Z1227 24),Z5257,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R Z2074 u48 48),(R Z6044 u70 70),(R Z2074 u48 48),(R Z2074 u48 48)⟩,⟨Z2810,Z7223,Z2810,Z2810⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z3885,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1520,(R (R Z5408 u48 48) u112 112),Z1520,Z1520⟩,⟨(R u107 Z2241 107),Z6612,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2962,Z7481,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3244,Z7778,(R u1 Z42 1)⟩,⟨(R u92 Z1024 92),(R (R Z4708 u48 48) u112 112),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1771,(R Z5613 u90 90),Z1771,Z1771⟩,⟨(R u49 Z2531 49),Z6876,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3517,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u24 Z1155 24),Z5034,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1964,Z5792,Z1964,Z1964⟩,⟨(R u113 Z2713 113),(R Z7018 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u14 Z471 14),Z3763,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1315,(R (R Z5293 u48 48) u112 112),Z1315,Z1315⟩,⟨(R Z2101 u112 112),Z6226,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2834,Z7267,Z2834,Z2834⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4202 u90 90),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u14 Z1538 14),(R Z5437 u90 90),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u45 Z2307 45),(R Z6698 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3018 43),(R Z7521 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3312 u124 124),Z7815,(R u1 Z104 1)⟩,⟨Z1067,(R Z4815 u93 93),Z1067,Z1067⟩,⟨(R u107 Z1819 107),(R (R Z5647 u90 90) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2578 49),(R Z6906 u70 70),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z332,Z3574,Z332,Z332⟩,⟨Z1192,Z5199,Z1192,Z1192⟩,⟨Z1999,(R (R Z5838 u48 48) u112 112),Z1999,Z1999⟩,⟨Z2758,Z7098,Z2758,Z2758⟩⟩,⟨⟨(R u43 Z522 43),Z3817,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1384 u28 28),Z5336,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2201,(R Z6348 u64 64),Z2201,Z2201⟩,⟨Z2867,Z7400,Z2867,Z2867⟩⟩,⟨⟨Z898,Z4346,Z898,Z898⟩,⟨Z1581,(R (R Z5476 u48 48) u112 112),Z1581,Z1581⟩,⟨(R u109 Z2327 109),Z6735,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3121 45),Z7580,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z166,Z3359,(R Z7851 u64 64),Z166⟩,⟨Z1101,(R (R Z4884 u48 48) u112 112),Z1101,Z1101⟩,⟨Z1867,(R (R Z5700 u48 48) u112 112),Z1867,Z1867⟩,⟨Z2636,(R Z6953 u70 70),Z2636,Z2636⟩⟩,⟨⟨Z351,Z3652,Z351,Z351⟩,⟨(R u24 Z1210 24),Z5234,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2043,(R (R (R Z5866 u48 48) u112 112) u124 124),Z2043,Z2043⟩,⟨Z2781,Z7191,Z2781,Z2781⟩⟩,⟨⟨(R Z589 u28 28),Z3861,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1456 92),(R (R (R Z5368 u48 48) u93 93) u112 112),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u43 Z2224 43),(R Z6448 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2902 49),(R Z7443 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z936,(R (R Z4428 u90 90) u93 93),Z936,Z936⟩,⟨Z1607,(R Z5521 u93 93),Z1607,Z1607⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6793,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3184 u64 64),(R Z7622 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3191,Z7630,(R u1 Z4 1)⟩,⟨Z959,(R Z4455 u90 90),Z959,Z959⟩,⟨Z1618,(R (R Z5539 u93 93) u124 124),Z1618,Z1618⟩,⟨(R u49 Z2499 49),(R Z6805 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z176,Z3380,Z176,Z176⟩,⟨(R u24 Z1106 24),(R (R Z4896 u48 48) u112 112),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1877,(R (R (R Z5720 u48 48) u93 93) u112 112),Z1877,Z1877⟩,⟨Z2648,(R Z6962 u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u24 Z359 24),Z3671,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1216 24),(R (R (R Z5242 u48 48) u90 90) u112 112),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2049,Z5970,Z2049,Z2049⟩,⟨Z2786,Z7199,Z2786,Z2786⟩⟩,⟨⟨(R u92 Z611 92),Z3873,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u124 124),(R Z5379 u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124)⟩,⟨(R u107 Z2229 107),(R Z6532 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2934 113),Z7457,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3209,(R Z7726 u64 64),(R u65 Z30 65)⟩,⟨(R u24 Z995 24),(R (R Z4675 u48 48) u112 112),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5587 u90 90) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6855 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3465,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R (R Z4986 u48 48) u90 90) u112 112),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u109 Z1925 109),(R Z5776 u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2679 u124 124),(R Z7004 u70 70),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3713,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1266,(R Z5267 u93 93),Z1266,Z1266⟩,⟨Z2081,(R Z6086 u70 70),Z2081,Z2081⟩,⟨Z2819,Z7246,Z2819,Z2819⟩⟩,⟨⟨Z750,(R Z4000 u90 90),Z750,Z750⟩,⟨(R u14 Z1525 14),(R Z5418 u90 90),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u43 Z2250 43),(R Z6628 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2993 u124 124),(R Z7488 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3255,Z7787,(R u65 Z64 65)⟩,⟨(R u92 Z1035 92),Z4747,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1778,(R (R Z5622 u90 90) u124 124),Z1778,Z1778⟩,⟨(R u113 Z2552 113),(R Z6883 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3546,Z300,Z300⟩,⟨Z1161,Z5046,Z1161,Z1161⟩,⟨Z1969,(R (R (R Z5808 u48 48) u112 112) u124 124),Z1969,Z1969⟩,⟨(R u113 Z2725 113),(R Z7027 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u14 Z478 14),Z3773,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1326,(R (R Z5306 u48 48) u112 112),Z1326,Z1326⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6296,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2839,Z7274,Z2839,Z2839⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R (R Z4294 u48 48) u112 112),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R Z5449 u48 48) u112 112),(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R Z1568 u78 78) u90 90) u93 93)⟩,⟨(R u109 Z2314 109),(R Z6710 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3045 107),Z7537,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3319,(R Z7822 u64 64),(R u65 Z127 65)⟩,⟨(R Z1089 u93 93),(R Z4834 u90 90),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1837,(R Z5659 u93 93),Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R Z6932 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z340,Z3591,Z340,Z340⟩,⟨(R Z1197 u88 88),(R Z5209 u90 90),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2020,(R Z5850 u124 124),Z2020,Z2020⟩,⟨Z2769,Z7139,Z2769,Z2769⟩⟩,⟨⟨(R u107 Z545 107),Z3827,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1390 92),(R Z5346 u90 90),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2206,(R Z6400 u64 64),Z2206,Z2206⟩,⟨Z2874,Z7412,Z2874,Z2874⟩⟩,⟨⟨Z907,(R Z4360 u124 124),Z907,Z907⟩,⟨Z1586,(R (R Z5489 u48 48) u112 112),Z1586,Z1586⟩,⟨(R u45 Z2337 45),Z6757,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3139 109),Z7598,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3197,Z7699,(R u1 Z18 1)⟩,⟨Z971,(R (R Z4496 u48 48) u112 112),Z971,Z971⟩,⟨(R Z1622 u93 93),Z5550,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u113 Z2507 113),Z6814,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z180,Z3437,Z180,Z180⟩,⟨(R u24 Z1110 24),Z4921,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1883,(R (R (R Z5738 u48 48) u93 93) u112 112),Z1883,Z1883⟩,⟨Z2654,(R Z6967 u70 70),Z2654,Z2654⟩⟩,⟨⟨(R u24 Z365 24),Z3677,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1220 24),Z5248,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2055,Z6010,Z2055,Z2055⟩,⟨Z2795,Z7206,Z2795,Z2795⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z3878,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1477,Z5391,Z1477,Z1477⟩,⟨(R u107 Z2234 107),Z6586,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2947,Z7466,Z2947,Z2947⟩⟩⟩,⟨⟨⟨Z35,(R Z3234 u64 64),Z7771,Z35⟩,⟨(R u24 Z1002 24),(R (R (R Z4697 u48 48) u112 112) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1742,(R (R Z5598 u90 90) u93 93),Z1742,Z1742⟩,⟨(R u49 Z2524 49),Z6863,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3495,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1148,(R Z5006 u93 93),Z1148,Z1148⟩,⟨Z1939,(R (R Z5781 u48 48) u112 112),Z1939,Z1939⟩,⟨(R u49 Z2687 49),(R (R Z7008 u64 64) u70 70),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3721,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z5272 u48 48) u112 112),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2088,Z6118,Z2088,Z2088⟩,⟨Z2823,Z7259,Z2823,Z2823⟩⟩,⟨⟨Z767,(R Z4070 u90 90),Z767,Z767⟩,⟨(R u14 Z1529 14),(R (R Z5426 u48 48) u112 112),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u107 Z2272 107),Z6674,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2997 u90 90),Z7497,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3262,(R Z7793 u64 64),(R u65 Z71 65)⟩,⟨Z1050,Z4789,Z1050,Z1050⟩,⟨Z1782,(R (R (R Z5633 u48 48) u90 90) u112 112),Z1782,Z1782⟩,⟨(R u113 Z2556 113),(R Z6892 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z323,Z3555,Z323,Z323⟩,⟨Z1185,(R (R Z5050 u48 48) u112 112),Z1185,Z1185⟩,⟨Z1990,Z5819,Z1990,Z1990⟩,⟨Z2748,(R (R Z7033 u64 64) u70 70),Z2748,Z2748⟩⟩,⟨⟨(R Z507 u78 78),Z3795,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1333 u28 28),(R (R Z5322 u48 48) u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2175,Z6316,Z2175,Z2175⟩,⟨(R u24 Z2847 24),Z7285,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4322,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1574,(R (R (R Z5459 u48 48) u93 93) u112 112),Z1574,Z1574⟩,⟨(R u109 Z2319 109),(R Z6718 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7552,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3328,(R Z7839 u64 64),Z141⟩,⟨(R Z1094 u93 93),Z4864,(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1856,Z5671,Z1856,Z1856⟩,⟨(R u113 Z2613 113),(R Z6938 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z344,Z3613,Z344,Z344⟩,⟨(R u24 Z1203 24),Z5221,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2028,(R (R Z5855 u48 48) u112 112),Z2028,Z2028⟩,⟨Z2774,(R Z7144 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u107 Z554 107),Z3831,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1394 92),(R Z5350 u90 90),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2213 43),Z6422,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2883,Z7421,Z2883,Z2883⟩⟩,⟨⟨Z925,(R Z4372 u90 90),Z925,Z925⟩,⟨Z1590,(R (R Z5501 u48 48) u112 112),Z1590,Z1590⟩,⟨(R u109 Z2361 109),(R Z6763 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,Z7603,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3201,Z7703,(R u65 Z22 65)⟩,⟨Z984,(R (R Z4570 u48 48) u112 112),Z984,Z984⟩,⟨(R u24 (R u16 Z1633 16) 24),Z5570,(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u113 Z2511 113),Z6833,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z186,Z3454,Z186,Z186⟩,⟨Z1114,Z4931,Z1114,Z1114⟩,⟨Z1887,(R (R (R Z5746 u48 48) u93 93) u112 112),Z1887,Z1887⟩,⟨Z2666,(R Z6983 u70 70),Z2666,Z2666⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z3683,(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R u24 Z1224 24),Z5254,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2062,(R Z6028 u64 64),Z2062,Z2062⟩,⟨Z2804,Z7216,Z2804,Z2804⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z3882,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1490,Z5399,Z1490,Z1490⟩,⟨(R u107 Z2238 107),(R Z6598 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2958,Z7474,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3238,(R Z7775 u64 64),(R u1 Z39 1)⟩,⟨Z1018,(R (R Z4702 u48 48) u112 112),Z1018,Z1018⟩,⟨Z1756,(R Z5608 u90 90),Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z6871,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3501,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1152 24),Z5030,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1956,(R Z5786 u124 124),Z1956,Z1956⟩,⟨(R u49 Z2700 49),(R Z7014 u70 70),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z455,Z3737,Z455,Z455⟩,⟨Z1312,Z5281,Z1312,Z1312⟩,⟨(R Z2097 u112 112),Z6206,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2831,Z7263,Z2831,Z2831⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4104 u48 48) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u14 Z1535 14),(R Z5433 u90 90),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u45 Z2300 45),(R Z6688 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3005 43),Z7517,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3299,(R Z7811 u64 64),(R u1 Z91 1)⟩,⟨Z1063,(R (R Z4808 u48 48) u112 112),Z1063,Z1063⟩,⟨(R u43 Z1801 43),(R (R (R (R Z5644 u48 48) u90 90) u112 112) u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2575,(R Z6902 u70 70),Z2575,Z2575⟩⟩,⟨⟨Z329,Z3569,Z329,Z329⟩,⟨Z1189,Z5196,Z1189,Z1189⟩,⟨(R Z1994 u70 70),(R (R Z5830 u48 48) u112 112),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2755,Z7069,Z2755,Z2755⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z3811,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R Z1381 u28 28),Z5330,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2195,Z6336,Z2195,Z2195⟩,⟨(R u24 Z2856 24),(R Z7289 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z883,Z4337,Z883,Z883⟩,⟨Z1578,(R (R Z5468 u48 48) u112 112),Z1578,Z1578⟩,⟨(R u109 Z2324 109),(R Z6726 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3105,(R Z7565 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z161,Z3352,(R Z7847 u64 64),Z161⟩,⟨(R u24 Z1098 24),Z4876,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1862,(R (R Z5693 u48 48) u112 112),Z1862,Z1862⟩,⟨Z2626,(R (R Z6945 u64 64) u70 70),Z2626,Z2626⟩⟩,⟨⟨Z348,Z3635,Z348,Z348⟩,⟨(R u24 Z1207 24),Z5225,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2035,(R (R (R Z5863 u48 48) u112 112) u124 124),Z2035,Z2035⟩,⟨Z2778,(R Z7171 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z559,Z3858,Z559,Z559⟩,⟨(R u92 Z1444 92),Z5362,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u43 Z2218 43),Z6438,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2891 u88 88),Z7439,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z932,(R Z4422 u90 90),Z932,Z932⟩,⟨Z1604,(R (R Z5510 u90 90) u93 93),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6788,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3181 u64 64),(R Z7611 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3205,Z7709,(R u65 Z26 65)⟩,⟨Z989,(R (R Z4632 u48 48) u112 112),Z989,Z989⟩,⟨(R u92 Z1664 92),(R (R Z5579 u48 48) u112 112),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R u113 Z2515 113),Z6849,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z191,Z3460,Z191,Z191⟩,⟨Z1130,(R (R Z4947 u48 48) u112 112),Z1130,Z1130⟩,⟨(R u45 Z1892 45),(R (R Z5763 u48 48) u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2675 u124 124),(R (R Z6991 u64 64) u70 70),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3707,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1254,(R Z5258 u93 93),Z1254,Z1254⟩,⟨(R Z2075 u48 48),(R Z6050 u70 70),(R Z2075 u48 48),(R Z2075 u48 48)⟩,⟨Z2815,Z7225,Z2815,Z2815⟩⟩,⟨⟨(R u14 Z688 14),Z3886,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1521,(R (R (R Z5409 u48 48) u112 112) u124 124),Z1521,Z1521⟩,⟨Z2242,Z6613,Z2242,Z2242⟩,⟨Z2965,(R Z7482 u64 64),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3246,(R Z7781 u64 64),(R u1 Z43 1)⟩,⟨Z1025,Z4739,Z1025,Z1025⟩,⟨Z1772,(R (R Z5614 u90 90) u124 124),Z1772,Z1772⟩,⟨(R u49 Z2532 49),(R Z6877 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3519,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u24 Z1156 24),(R (R Z5037 u48 48) u112 112),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1965,(R (R Z5797 u48 48) u112 112),Z1965,Z1965⟩,⟨(R u113 Z2714 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z472 14),Z3765,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1316,(R (R Z5298 u48 48) u112 112),Z1316,Z1316⟩,⟨Z2102,Z6227,Z2102,Z2102⟩,⟨Z2835,Z7268,Z2835,Z2835⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4216,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u14 Z1539 14),(R (R (R Z5438 u48 48) u90 90) u112 112),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u45 Z2309 45),(R Z6700 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3037 107),Z7531,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3313 u112 112) u124 124),(R Z7816 u64 64),(R u65 Z115 65)⟩,⟨Z1071,Z4816,Z1071,Z1071⟩,⟨(R u107 Z1827 107),(R Z5648 u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),(R Z6908 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z333,Z3575,Z333,Z333⟩,⟨Z1193,(R (R Z5203 u48 48) u112 112),Z1193,Z1193⟩,⟨Z2006,(R (R Z5843 u48 48) u112 112),Z2006,Z2006⟩,⟨Z2759,(R Z7106 u64 64),Z2759,Z2759⟩⟩,⟨⟨(R u43 Z528 43),Z3818,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R Z1385 u28 28),Z5339,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2202,Z6350,Z2202,Z2202⟩,⟨Z2868,Z7405,Z2868,Z2868⟩⟩,⟨⟨Z901,Z4348,Z901,Z901⟩,⟨Z1582,Z5477,Z1582,Z1582⟩,⟨(R u109 Z2328 109),Z6739,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3124 45),Z7584,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨Z167,Z3372,(R Z7852 u64 64),Z167⟩,⟨Z1102,Z4885,Z1102,Z1102⟩,⟨Z1869,(R (R Z5701 u48 48) u112 112),Z1869,Z1869⟩,⟨Z2639,(R Z6954 u70 70),Z2639,Z2639⟩⟩,⟨⟨Z352,Z3653,Z352,Z352⟩,⟨(R u24 Z1211 24),(R Z5235 u90 90),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2044,(R (R (R Z5867 u48 48) u112 112) u124 124),Z2044,Z2044⟩,⟨Z2782,Z7193,Z2782,Z2782⟩⟩,⟨⟨(R u92 Z594 92),Z3862,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u124 124),(R Z5372 u93 93),(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R u92 (R Z1461 u90 90) 92) u124 124)⟩,⟨(R u43 Z2225 43),Z6497,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2916,Z7453,Z2916,Z2916⟩⟩,⟨⟨Z941,(R (R (R Z4449 u48 48) u90 90) u112 112),Z941,Z941⟩,⟨Z1608,(R (R Z5527 u48 48) u112 112),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6797,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3185,Z7623,Z3185,Z3185⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3193,(R Z7632 u64 64),(R u1 Z8 1)⟩,⟨Z967,(R (R Z4493 u48 48) u112 112),Z967,Z967⟩,⟨(R Z1619 u93 93),(R Z5541 u93 93),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u49 Z2500 49),Z6809,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z177,Z3382,Z177,Z177⟩,⟨(R u24 Z1107 24),(R (R Z4897 u48 48) u112 112),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1879,(R Z5721 u93 93),Z1879,Z1879⟩,⟨Z2650,(R Z6963 u70 70),Z2650,Z2650⟩⟩,⟨⟨Z360,Z3672,Z360,Z360⟩,⟨(R u24 Z1217 24),(R Z5243 u90 90),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2050,Z5972,Z2050,Z2050⟩,⟨Z2787,Z7200,Z2787,Z2787⟩⟩,⟨⟨(R Z613 u80 80),Z3874,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1467,Z5381,Z1467,Z1467⟩,⟨(R u107 Z2230 107),Z6572,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2937 113),Z7459,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3210,(R Z7729 u64 64),(R u65 Z31 65)⟩,⟨(R u24 Z996 24),(R (R Z4676 u48 48) u112 112),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5593 u48 48) u90 90) u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),Z6857,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3488,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1145 u70 70) u88 88),Z4996,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u109 Z1930 109),Z5777,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2680 u124 124),(R Z7005 u70 70),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z3715,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1267,Z5268,Z1267,Z1267⟩,⟨Z2082,(R Z6094 u70 70),Z2082,Z2082⟩,⟨Z2820,(R Z7247 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z761,(R (R Z4030 u48 48) u112 112),Z761,Z761⟩,⟨Z1526,Z5419,Z1526,Z1526⟩,⟨(R u43 Z2251 43),Z6646,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z2994 u90 90) u124 124),Z7490,(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3258,(R Z7790 u64 64),(R u65 Z65 65)⟩,⟨(R Z1038 u88 88),Z4750,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1779,(R Z5623 u90 90),Z1779,Z1779⟩,⟨(R u113 Z2553 113),(R Z6884 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z310,Z3547,Z310,Z310⟩,⟨Z1163,(R (R Z5047 u48 48) u112 112),Z1163,Z1163⟩,⟨Z1970,(R (R Z5809 u48 48) u112 112),Z1970,Z1970⟩,⟨(R u113 Z2726 113),(R (R Z7030 u64 64) u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z489,Z3774,Z489,Z489⟩,⟨Z1327,(R Z5307 u124 124),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6298,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,(R Z7277 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4296 u48 48) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),Z5453,(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,⟨(R u109 Z2315 109),(R Z6712 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3047 u124 124),(R Z7538 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3320,(R Z7826 u64 64),(R u65 Z128 65)⟩,⟨(R Z1090 u93 93),(R (R Z4844 u48 48) u112 112),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1849,(R (R Z5660 u93 93) u124 124),Z1849,Z1849⟩,⟨(R u113 Z2604 113),(R Z6933 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z341,Z3593,Z341,Z341⟩,⟨(R Z1198 u88 88),(R Z5211 u93 93),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2021,Z5852,Z2021,Z2021⟩,⟨Z2770,Z7140,Z2770,Z2770⟩⟩,⟨⟨(R u107 Z547 107),Z3828,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1391 92),(R (R (R Z5347 u48 48) u90 90) u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2210 43),Z6406,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2877,Z7414,Z2877,Z2877⟩⟩,⟨⟨Z908,Z4364,Z908,Z908⟩,⟨Z1587,(R (R Z5494 u48 48) u112 112),Z1587,Z1587⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6758,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u109 Z3143 109),Z7600,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3198,Z7700,(R u65 Z19 65)⟩,⟨Z979,(R (R (R Z4534 u48 48) u93 93) u112 112),Z979,Z979⟩,⟨(R Z1624 u93 93),(R (R Z5554 u48 48) u112 112),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u113 Z2508 113),Z6815,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z182,Z3439,Z182,Z182⟩,⟨(R u24 Z1111 24),Z4925,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1884,(R (R (R Z5743 u48 48) u93 93) u112 112),Z1884,Z1884⟩,⟨Z2660,(R Z6968 u70 70),Z2660,Z2660⟩⟩,⟨⟨Z366,Z3679,Z366,Z366⟩,⟨(R u24 Z1221 24),Z5250,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2056,Z6012,Z2056,Z2056⟩,⟨Z2796,Z7210,Z2796,Z2796⟩⟩,⟨⟨(R u45 Z634 45),Z3879,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1487,(R (R Z5392 u48 48) u112 112),Z1487,Z1487⟩,⟨(R u107 Z2235 107),Z6588,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2950,(R Z7467 u64 64),Z2950,Z2950⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3235 u64 64),Z7772,(R u1 Z36 1)⟩,⟨Z1005,(R (R (R Z4698 u48 48) u112 112) u124 124),Z1005,Z1005⟩,⟨Z1745,(R (R (R (R Z5603 u48 48) u90 90) u93 93) u112 112),Z1745,Z1745⟩,⟨(R u49 Z2525 49),(R Z6868 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3496,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1149 24),(R (R (R Z5007 u48 48) u93 93) u112 112),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1943,(R (R Z5782 u48 48) u112 112),Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R Z7009 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3722,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5273,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2091,Z6133,Z2091,Z2091⟩,⟨Z2827,Z7260,Z2827,Z2827⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4101 u48 48) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u14 Z1531 14),Z5427,(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u107 Z2277 107),Z6676,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z2998 u90 90) u124 124),(R Z7500 u64 64),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3263,(R Z7795 u64 64),(R Z87 u70 70)⟩,⟨Z1051,(R (R Z4794 u48 48) u112 112),Z1051,Z1051⟩,⟨Z1784,(R (R (R Z5638 u48 48) u90 90) u112 112),Z1784,Z1784⟩,⟨(R u113 Z2557 113),(R Z6893 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z324,Z3563,Z324,Z324⟩,⟨Z1186,Z5052,Z1186,Z1186⟩,⟨(R Z1991 u70 70),(R (R Z5823 u48 48) u112 112),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2749,(R (R Z7035 u64 64) u70 70),Z2749,Z2749⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z3799,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1360,(R Z5324 u124 124),Z1360,Z1360⟩,⟨Z2176,Z6320,Z2176,Z2176⟩,⟨(R u24 Z2850 24),(R Z7286 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4326 u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1575,(R (R Z5461 u93 93) u124 124),Z1575,Z1575⟩,⟨(R u109 Z2320 109),(R Z6722 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3076 u28 28),Z7559,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨Z151,Z3337,(R Z7841 u64 64),Z151⟩,⟨Z1095,Z4868,Z1095,Z1095⟩,⟨Z1858,(R (R Z5675 u48 48) u112 112),Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R Z6941 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z345,Z3620,Z345,Z345⟩,⟨(R u24 Z1204 24),(R Z5222 u90 90),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2029,(R (R Z5856 u48 48) u112 112),Z2029,Z2029⟩,⟨Z2775,(R Z7157 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u107 Z556 107),Z3833,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1395 92),(R Z5352 u93 93),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2214 43),Z6426,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2888 u88 88),(R Z7422 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z928,Z4398,Z928,Z928⟩,⟨Z1591,(R (R Z5502 u48 48) u112 112),Z1591,Z1591⟩,⟨(R u109 Z2363 109),Z6779,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3176,(R Z7604 u64 64),Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3202,(R Z7704 u64 64),(R u65 Z23 65)⟩,⟨Z985,(R (R Z4571 u48 48) u112 112),Z985,Z985⟩,⟨(R u24 (R u16 Z1639 16) 24),(R (R Z5572 u48 48) u112 112),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u113 Z2512 113),Z6835,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z187,Z3455,Z187,Z187⟩,⟨Z1115,(R (R Z4932 u48 48) u112 112),Z1115,Z1115⟩,⟨Z1888,Z5755,Z1888,Z1888⟩,⟨Z2667,(R Z6984 u70 70),Z2667,Z2667⟩⟩,⟨⟨(R u24 Z372 24),Z3684,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1225 24),(R Z5255 u124 124),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2065,(R Z6034 u70 70),Z2065,Z2065⟩,⟨Z2807,Z7218,Z2807,Z2807⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z3883,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1491,Z5402,Z1491,Z1491⟩,⟨(R u107 Z2239 107),(R Z6599 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2959,Z7475,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3239,Z7776,(R u1 Z40 1)⟩,⟨Z1019,(R (R Z4704 u48 48) u112 112),Z1019,Z1019⟩,⟨Z1768,(R Z5611 u90 90),Z1768,Z1768⟩,⟨(R u49 Z2529 49),Z6872,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3505,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u24 Z1153 24),(R (R Z5031 u48 48) u112 112),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1959,Z5789,Z1959,Z1959⟩,⟨(R u113 Z2708 113),(R (R Z7015 u64 64) u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z459,Z3739,Z459,Z459⟩,⟨Z1313,(R Z5282 u124 124),Z1313,Z1313⟩,⟨(R Z2099 u112 112),Z6218,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2832,(R Z7264 u64 64),Z2832,Z2832⟩⟩,⟨⟨Z776,Z4190,Z776,Z776⟩,⟨(R u14 Z1536 14),(R Z5434 u90 90),(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u45 Z2301 45),Z6694,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3007 43),Z7518,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3305,Z7813,(R u1 Z92 1)⟩,⟨Z1064,(R Z4813 u90 90),Z1064,Z1064⟩,⟨(R u107 Z1815 107),(R (R (R Z5645 u48 48) u90 90) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),(R Z6903 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z330,Z3570,Z330,Z330⟩,⟨Z1190,(R Z5197 u93 93),Z1190,Z1190⟩,⟨(R Z1995 u70 70),(R (R Z5831 u48 48) u112 112),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2756,Z7086,Z2756,Z2756⟩⟩,⟨⟨Z512,Z3813,Z512,Z512⟩,⟨(R Z1382 u28 28),Z5333,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2196,Z6342,Z2196,Z2196⟩,⟨(R u24 Z2859 24),(R Z7291 u64 64),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z894,Z4338,Z894,Z894⟩,⟨Z1579,Z5473,Z1579,Z1579⟩,⟨(R u109 Z2325 109),(R Z6727 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3108 45),(R Z7566 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z162,Z3353,(R Z7848 u64 64),Z162⟩,⟨(R u24 Z1099 24),(R (R Z4878 u48 48) u112 112),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1864,(R (R Z5698 u48 48) u112 112),Z1864,Z1864⟩,⟨Z2628,(R Z6946 u70 70),Z2628,Z2628⟩⟩,⟨⟨Z349,Z3639,Z349,Z349⟩,⟨(R u24 Z1208 24),(R (R Z5230 u48 48) u112 112),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2038,(R (R Z5864 u48 48) u112 112),Z2038,Z2038⟩,⟨Z2779,Z7188,Z2779,Z2779⟩⟩,⟨⟨Z565,Z3859,Z565,Z565⟩,⟨(R u92 Z1445 92),(R Z5363 u93 93),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u43 Z2222 43),Z6442,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2892 u88 88),Z7440,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4424 u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1605,(R (R (R Z5516 u48 48) u90 90) u112 112),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6789,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3182 u64 64),Z7614,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3206,(R Z7711 u64 64),(R u65 Z27 65)⟩,⟨(R u24 Z990 24),(R (R Z4656 u48 48) u112 112),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R Z5580 u48 48) u112 112),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6850,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z192,Z3462,Z192,Z192⟩,⟨Z1139,Z4958,Z1139,Z1139⟩,⟨(R u45 Z1905 45),Z5764,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2676 u124 124),(R Z7001 u70 70),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3708,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1255,(R Z5262 u93 93),Z1255,Z1255⟩,⟨Z2076,(R Z6058 u70 70),Z2076,Z2076⟩,⟨Z2816,Z7239,Z2816,Z2816⟩⟩,⟨⟨(R u14 Z696 14),(R (R Z3954 u48 48) u112 112),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R u14 Z1522 14),(R (R Z5410 u48 48) u112 112),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u43 Z2244 43),Z6622,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2971,Z7484,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3248,Z7782,(R u1 Z44 1)⟩,⟨(R u92 Z1029 92),(R Z4740 u93 93),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1774,(R Z5615 u90 90),Z1774,Z1774⟩,⟨(R u113 Z2549 113),Z6879,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3521,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u24 Z1157 24),(R (R Z5042 u48 48) u112 112),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1966,Z5798,Z1966,Z1966⟩,⟨(R u113 Z2718 113),(R Z7022 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z475,Z3767,Z475,Z475⟩,⟨Z1317,(R (R Z5303 u48 48) u112 112),Z1317,Z1317⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6230 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2836,Z7269,Z2836,Z2836⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4234 u48 48) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1560,(R Z5439 u90 90),Z1560,Z1560⟩,⟨(R u45 Z2311 45),(R Z6705 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3041 107),Z7533,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3315 u112 112) u124 124),(R Z7817 u64 64),(R u65 Z117 65)⟩,⟨Z1072,(R (R Z4821 u48 48) u112 112),Z1072,Z1072⟩,⟨(R u107 Z1828 107),(R (R Z5650 u90 90) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),(R Z6909 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z334,Z3578,Z334,Z334⟩,⟨Z1194,Z5204,Z1194,Z1194⟩,⟨Z2015,(R (R (R Z5844 u48 48) u112 112) u124 124),Z2015,Z2015⟩,⟨Z2760,Z7119,Z2760,Z2760⟩⟩,⟨⟨(R u43 Z531 43),Z3820,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1387 92),(R Z5340 u90 90),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2203,Z6384,Z2203,Z2203⟩,⟨Z2869,Z7406,Z2869,Z2869⟩⟩,⟨⟨Z904,(R (R Z4350 u48 48) u112 112),Z904,Z904⟩,⟨Z1583,(R Z5478 u124 124),Z1583,Z1583⟩,⟨(R u45 Z2334 45),Z6740,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3125 45),Z7586,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨Z172,Z3373,Z172,Z172⟩,⟨Z1103,(R (R Z4889 u48 48) u112 112),Z1103,Z1103⟩,⟨Z1870,(R (R (R Z5712 u48 48) u93 93) u112 112),Z1870,Z1870⟩,⟨Z2645,(R Z6955 u70 70),Z2645,Z2645⟩⟩,⟨⟨Z353,Z3654,Z353,Z353⟩,⟨(R u24 Z1212 24),(R (R Z5236 u90 90) u93 93),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2046,(R (R Z5868 u48 48) u112 112),Z2046,Z2046⟩,⟨Z2783,Z7195,Z2783,Z2783⟩⟩,⟨⟨(R u92 Z599 92),Z3863,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u124 124),Z5374,(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R u92 (R Z1462 u90 90) 92) u124 124)⟩,⟨(R u107 Z2226 107),Z6506,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2921 113),Z7454,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z954,(R (R (R Z4450 u48 48) u90 90) u112 112),Z954,Z954⟩,⟨Z1615,(R Z5529 u124 124),Z1615,Z1615⟩,⟨(R u49 Z2490 49),Z6798,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3186,(R Z7626 u64 64),Z3186,Z3186⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3195,Z7697,(R u1 Z11 1)⟩,⟨Z968,(R (R Z4494 u48 48) u112 112),Z968,Z968⟩,⟨(R Z1620 u93 93),(R (R Z5546 u48 48) u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u49 Z2505 49),Z6810,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z178,Z3388,Z178,Z178⟩,⟨(R u24 Z1108 24),(R Z4898 u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1880,(R (R (R Z5727 u48 48) u93 93) u112 112),Z1880,Z1880⟩,⟨Z2651,(R Z6964 u70 70),Z2651,Z2651⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z3674,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u24 Z1218 24),(R (R Z5244 u90 90) u124 124),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2052,Z5976,Z2052,Z2052⟩,⟨Z2790,(R Z7201 u64 64),Z2790,Z2790⟩⟩,⟨⟨Z618,Z3875,Z618,Z618⟩,⟨Z1468,Z5384,Z1468,Z1468⟩,⟨(R u107 Z2232 107),Z6582,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2942,(R Z7460 u64 64),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3211,(R Z7731 u64 64),(R u65 Z32 65)⟩,⟨Z999,(R (R Z4694 u48 48) u112 112),Z999,Z999⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5594 u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,Z6860,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z201 1),Z3489,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1146 u70 70),(R (R Z4997 u48 48) u112 112),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z1931 109),(R (R Z5779 u48 48) u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,(R Z7006 u70 70),Z2681,Z2681⟩⟩,⟨⟨Z406,Z3716,Z406,Z406⟩,⟨Z1279,Z5269,Z1279,Z1279⟩,⟨Z2085,(R (R Z6098 u64 64) u70 70),Z2085,Z2085⟩,⟨Z2821,Z7257,Z2821,Z2821⟩⟩,⟨⟨Z762,(R (R Z4032 u48 48) u112 112),Z762,Z762⟩,⟨(R u14 Z1527 14),(R Z5420 u93 93),(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u43 Z2252 43),(R Z6652 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z2995 u90 90) u124 124),Z7493,(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3260,Z7791,(R u65 Z69 65)⟩,⟨Z1042,(R (R Z4779 u48 48) u112 112),Z1042,Z1042⟩,⟨Z1780,(R Z5626 u90 90),Z1780,Z1780⟩,⟨(R u113 Z2554 113),(R Z6886 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z320,Z3550,Z320,Z320⟩,⟨Z1165,(R (R (R Z5048 u48 48) u112 112) u124 124),Z1165,Z1165⟩,⟨Z1981,(R (R Z5810 u48 48) u112 112),Z1981,Z1981⟩,⟨Z2731,(R Z7031 u70 70),Z2731,Z2731⟩⟩,⟨⟨Z500,Z3793,Z500,Z500⟩,⟨(R Z1328 u28 28),Z5308,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6306,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,Z7279,Z2841,Z2841⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4318 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1572,(R Z5455 u93 93),Z1572,Z1572⟩,⟨(R u109 Z2316 109),(R Z6713 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3073 u64 64),Z7541,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3322,(R Z7829 u64 64),(R u65 Z130 65)⟩,⟨Z1091,(R (R (R Z4854 u48 48) u93 93) u112 112),Z1091,Z1091⟩,⟨Z1850,(R Z5662 u93 93),Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R Z6935 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z342,Z3595,Z342,Z342⟩,⟨(R Z1199 u88 88),Z5216,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2022,(R (R Z5853 u48 48) u112 112),Z2022,Z2022⟩,⟨Z2771,Z7141,Z2771,Z2771⟩⟩,⟨⟨(R u107 Z548 107),Z3829,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1392 92),(R Z5348 u90 90),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2211 43),Z6414,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2878,Z7415,Z2878,Z2878⟩⟩,⟨⟨Z921,(R Z4370 u90 90),Z921,Z921⟩,⟨Z1588,(R (R Z5499 u48 48) u112 112),Z1588,Z1588⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6760,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u109 Z3145 109),Z7601,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3199,Z7701,(R u65 Z20 65)⟩,⟨Z980,(R (R (R Z4536 u48 48) u93 93) u112 112),Z980,Z980⟩,⟨Z1625,(R (R Z5561 u48 48) u112 112),Z1625,Z1625⟩,⟨(R u113 Z2509 113),Z6830,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z184,Z3451,Z184,Z184⟩,⟨Z1112,(R Z4926 u93 93),Z1112,Z1112⟩,⟨Z1885,(R (R (R (R Z5744 u48 48) u93 93) u112 112) u124 124),Z1885,Z1885⟩,⟨Z2661,(R Z6969 u70 70),Z2661,Z2661⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z3680,(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨(R u24 Z1222 24),Z5251,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2059,Z6022,Z2059,Z2059⟩,⟨Z2797,Z7213,Z2797,Z2797⟩⟩,⟨⟨(R u109 Z657 109),Z3880,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1488,Z5393,Z1488,Z1488⟩,⟨(R u107 Z2236 107),Z6594,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2956,Z7468,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3236 u64 64),Z7773,(R u1 Z37 1)⟩,⟨(R u24 Z1008 24),(R (R (R Z4699 u48 48) u112 112) u124 124),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1754,(R (R Z5604 u90 90) u93 93),Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z6869,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3498,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1150 24),(R (R Z5016 u48 48) u112 112),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1953,(R Z5783 u124 124),Z1953,Z1953⟩,⟨(R u49 Z2694 49),(R Z7012 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3733,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1304 u90 90),Z5276,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2094,Z6174,Z2094,Z2094⟩,⟨Z2828,Z7261,Z2828,Z2828⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4102 u48 48) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1532,(R Z5431 u90 90),Z1532,Z1532⟩,⟨(R (R Z2294 u112 112) u124 124),Z6682,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z2999,Z7513,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z88,Z3292,(R Z7796 u64 64),Z88⟩,⟨Z1056,Z4795,Z1056,Z1056⟩,⟨(R u43 Z1789 43),(R Z5639 u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),(R Z6895 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z325,Z3564,Z325,Z325⟩,⟨Z1187,Z5194,Z1187,Z1187⟩,⟨(R Z1992 u70 70),(R (R Z5828 u48 48) u112 112),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2750,(R (R Z7036 u64 64) u70 70),Z2750,Z2750⟩⟩,⟨⟨(R Z509 u90 90),Z3800,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1371,Z5328,Z1371,Z1371⟩,⟨Z2177,Z6330,Z2177,Z2177⟩,⟨Z2852,Z7287,Z2852,Z2852⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4328 u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1576,(R Z5463 u93 93),Z1576,Z1576⟩,⟨(R u109 Z2322 109),(R Z6723 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7560 u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨Z158,Z3339,(R Z7842 u64 64),Z158⟩,⟨(R u24 Z1096 24),Z4869,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1859,(R (R Z5682 u48 48) u112 112),Z1859,Z1859⟩,⟨(R u113 Z2616 113),(R Z6942 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z346,Z3632,Z346,Z346⟩,⟨(R u24 Z1205 24),Z5223,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2032,(R Z5857 u124 124),Z2032,Z2032⟩,⟨Z2776,(R Z7162 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u107 Z557 107),Z3847,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1397,(R (R Z5358 u48 48) u112 112),Z1397,Z1397⟩,⟨(R u43 Z2216 43),Z6430,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2889 u88 88),Z7435,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4402 u48 48) u112 112),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1592,(R Z5503 u124 124),Z1592,Z1592⟩,⟨(R (R Z2381 u78 78) u112 112),Z6786,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3179 u64 64),Z7608,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3203,Z7707,(R u65 Z24 65)⟩,⟨Z986,(R (R Z4572 u48 48) u112 112),Z986,Z986⟩,⟨(R u92 Z1652 92),(R (R Z5577 u48 48) u112 112),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2513 113),(R Z6838 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z188,Z3456,Z188,Z188⟩,⟨Z1126,(R Z4939 u90 90),Z1126,Z1126⟩,⟨Z1889,(R (R Z5756 u48 48) u112 112),Z1889,Z1889⟩,⟨Z2670,(R Z6988 u70 70),Z2670,Z2670⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z3686,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R u24 Z1226 24),Z5256,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2068,(R Z6042 u70 70),Z2068,Z2068⟩,⟨Z2809,Z7219,Z2809,Z2809⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z3884,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1519,(R (R Z5403 u48 48) u112 112),Z1519,Z1519⟩,⟨(R u107 Z2240 107),(R Z6600 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2961,(R Z7478 u64 64),Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3241,Z7777,(R u1 Z41 1)⟩,⟨(R u92 Z1023 92),(R (R Z4706 u48 48) u112 112),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1770,(R (R (R Z5612 u48 48) u90 90) u112 112),Z1770,Z1770⟩,⟨(R u49 Z2530 49),(R Z6873 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3506,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u24 Z1154 24),Z5032,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1962,(R (R Z5791 u48 48) u112 112),Z1962,Z1962⟩,⟨(R u113 Z2712 113),(R Z7016 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u14 Z466 14),Z3756,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1314,(R (R Z5287 u48 48) u112 112),Z1314,Z1314⟩,⟨(R Z2100 u112 112),Z6225,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2833,Z7266,Z2833,Z2833⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4194,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1537,(R Z5435 u90 90),Z1537,Z1537⟩,⟨(R u45 Z2306 45),(R Z6697 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3009 43),Z7520,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3311 u112 112) u124 124),(R Z7814 u64 64),(R u1 Z100 1)⟩,⟨Z1065,Z4814,Z1065,Z1065⟩,⟨(R u107 Z1818 107),(R (R (R Z5646 u48 48) u90 90) u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2577 49),(R Z6904 u70 70),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z331,Z3572,Z331,Z331⟩,⟨Z1191,Z5198,Z1191,Z1191⟩,⟨Z1996,(R Z5835 u124 124),Z1996,Z1996⟩,⟨Z2757,Z7096,Z2757,Z2757⟩⟩,⟨⟨(R u43 Z521 43),Z3816,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1383 u28 28),(R (R Z5335 u48 48) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2197,(R Z6346 u64 64),Z2197,Z2197⟩,⟨(R Z2861 u64 64),(R Z7292 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z897,Z4339,Z897,Z897⟩,⟨Z1580,Z5475,Z1580,Z1580⟩,⟨(R u109 Z2326 109),(R (R Z6730 u64 64) u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3115 45),Z7579,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z164,Z3357,(R Z7850 u64 64),Z164⟩,⟨Z1100,Z4879,Z1100,Z1100⟩,⟨Z1866,(R (R (R Z5699 u48 48) u112 112) u124 124),Z1866,Z1866⟩,⟨Z2633,(R Z6950 u70 70),Z2633,Z2633⟩⟩,⟨⟨Z350,Z3641,Z350,Z350⟩,⟨(R u24 Z1209 24),(R Z5232 u124 124),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2041,(R (R Z5865 u48 48) u112 112),Z2041,Z2041⟩,⟨Z2780,Z7189,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z576 16),Z3860,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 Z1447 92),(R Z5364 u93 93),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u43 Z2223 43),(R Z6446 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2893,Z7442,Z2893,Z2893⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4426 u90 90) u93 93),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1606,(R Z5517 u90 90),Z1606,Z1606⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6792 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3183,(R Z7617 u64 64),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3207,(R Z7717 u64 64),(R u65 Z28 65)⟩,⟨Z992,(R (R Z4673 u48 48) u112 112),Z992,Z992⟩,⟨Z1678,(R Z5584 u124 124),Z1678,Z1678⟩,⟨(R u113 Z2517 113),Z6851,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z193,Z3463,Z193,Z193⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R Z4961 u48 48) u112 112),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u109 Z1918 109),(R (R Z5769 u48 48) u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2677,(R Z7002 u70 70),Z2677,Z2677⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3710,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1258,(R (R (R Z5263 u48 48) u93 93) u112 112),Z1258,Z1258⟩,⟨Z2078,(R Z6066 u70 70),Z2078,Z2078⟩,⟨Z2817,Z7240,Z2817,Z2817⟩⟩,⟨⟨Z724,Z3990,Z724,Z724⟩,⟨Z1523,(R (R Z5411 u48 48) u112 112),Z1523,Z1523⟩,⟨(R u43 Z2245 43),Z6624,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2978,(R Z7485 u64 64),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3250,Z7783,(R u1 Z45 1)⟩,⟨(R u92 Z1030 92),Z4743,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1775,(R (R (R Z5620 u48 48) u90 90) u112 112),Z1775,Z1775⟩,⟨(R u113 Z2550 113),(R Z6880 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3525,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u24 Z1158 24),Z5043,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1967,(R (R Z5802 u48 48) u112 112),Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R Z7023 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z476 14),Z3769,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1324,(R (R (R Z5304 u48 48) u112 112) u124 124),Z1324,Z1324⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6232 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2837,Z7270,Z2837,Z2837⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (R Z4236 u48 48) u112 112),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R Z5440 u90 90) u124 124),(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨(R u45 Z2312 45),(R Z6706 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3042 107),Z7534,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3316 u112 112) u124 124),Z7818,(R u65 Z118 65)⟩,⟨Z1078,(R (R Z4827 u90 90) u93 93),Z1078,Z1078⟩,⟨(R u107 Z1830 107),(R Z5653 u93 93),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2591 49),(R Z6913 u70 70),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z335,Z3579,Z335,Z335⟩,⟨(R Z1195 u88 88),(R Z5205 u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2017,(R (R Z5845 u48 48) u112 112),Z2017,Z2017⟩,⟨Z2762,(R Z7127 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u43 Z532 43),Z3823,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1388 92),(R Z5342 u90 90),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2204,(R Z6397 u64 64),Z2204,Z2204⟩,⟨Z2871,Z7409,Z2871,Z2871⟩⟩,⟨⟨Z905,(R (R Z4352 u48 48) u112 112),Z905,Z905⟩,⟨Z1584,(R (R Z5483 u48 48) u112 112),Z1584,Z1584⟩,⟨(R u45 Z2335 45),Z6742,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3134 109),(R Z7587 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z173,Z3375,Z173,Z173⟩,⟨Z1104,(R (R Z4894 u48 48) u112 112),Z1104,Z1104⟩,⟨Z1875,(R Z5713 u93 93),Z1875,Z1875⟩,⟨Z2646,(R (R Z6958 u64 64) u70 70),Z2646,Z2646⟩⟩,⟨⟨Z354,Z3656,Z354,Z354⟩,⟨(R u24 Z1213 24),(R Z5239 u90 90),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2047,(R Z5869 u124 124),Z2047,Z2047⟩,⟨Z2784,Z7197,Z2784,Z2784⟩⟩,⟨⟨(R u92 Z605 92),Z3866,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R Z5377 u48 48) u112 112),(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124)⟩,⟨(R u107 Z2227 107),Z6518,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2924 113),Z7455,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z957,(R (R (R Z4451 u48 48) u90 90) u112 112),Z957,Z957⟩,⟨Z1616,(R Z5532 u93 93),Z1616,Z1616⟩,⟨(R u49 Z2491 49),Z6800,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3188,Z7628,Z3188,Z3188⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37722 ok37722)
