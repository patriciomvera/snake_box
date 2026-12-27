import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s12518 : Store4 := (node (node (node (node (node (lf 2113540) (lf 104466222612656) (lf 3211543) (lf 2113540)) (node (lf 100066162573463) (lf 14027399313) (lf 3211639) (lf 100066162573463)) (node (lf 128104984289447) (lf 12765570287955625000986) (lf 127552879132686) (lf 128104984289447)) (node (lf 101717107957911) (lf 1675407239156768820) (lf 1900648) (lf 101717107957911))) (node (node (lf 109962438246537) (lf 1646665) (lf 3227943) (lf 109962438246537)) (node (lf 1270064576834289691) (lf 14295916741) (lf 7231754255613330292744) (lf 1270064576834289691)) (node (lf 11879702671) (lf 8523604047) (lf 7305793441184017317910) (lf 11879702671)) (node (lf 9076653869361651826838) (lf 2039929) (lf 9003056050843736145988) (lf 9076653869361651826838))) (node (node (lf 43433863553039) (lf 119310502109321) (lf 3195205) (lf 43433863553039)) (node (lf 999903581552459926) (lf 119311441748119) (lf 7305712368694143107080) (lf 999903581552459926)) (node (lf 168228903354419) (lf 2007273) (lf 7231871364596804927524) (lf 168228903354419)) (node (lf 34638576115739) (lf 16980549853) (lf 34638576115739) (lf 34638576115739))) (node (node (lf 936845489248256140) (lf 14027448519) (lf 3277139) (lf 936845489248256140)) (node (lf 11678318759) (lf 9076798002144061472918) (lf 115458116829196) (lf 11678318759)) (node (lf 134702859460787) (lf 15638012073) (lf 108863597101106) (lf 134702859460787)) (node (lf 8523341879) (lf 3350935) (lf 8523341879) (lf 8523341879)))) (node (node (node (lf 2483134469) (lf 1459212463857246212) (lf 3522841) (lf 2483134469)) (node (lf 1253401) (lf 185823237144659) (lf 3342711) (lf 1253401)) (node (lf 101716168319113) (lf 999920078253867162) (lf 90170020102166) (lf 101716168319113)) (node (lf 135802102669463) (lf 16980549813) (lf 2015350) (lf 135802102669463))) (node (node (lf 1269901) (lf 57729259986953) (lf 3391789) (lf 1269901)) (node (lf 981886983952629915) (lf 16443482325) (lf 6125057697579801018376) (lf 981886983952629915)) (node (lf 3288719405) (lf 14967038159) (lf 9002893895968383074326) (lf 3288719405)) (node (lf 12416639157) (lf 1121531563521933528) (lf 127556637229126) (lf 12416639157))) (node (node (lf 13892722831) (lf 647245) (lf 3211591) (lf 13892722831)) (node (lf 29140078370853) (lf 122609976631495) (lf 8560181037701221892104) (lf 29140078370853)) (node (lf 12215287987) (lf 2007205) (lf 1343524) (lf 12215287987)) (node (lf 12819325107) (lf 2089207) (lf 12819325107) (lf 12819325107))) (node (node (lf 12080873624) (lf 13893165199) (lf 3318163) (lf 12080873624)) (node (lf 26940786663461) (lf 14564384981) (lf 135249326424076) (lf 26940786663461)) (node (lf 16443187381) (lf 17114456239) (lf 108864805060676) (lf 16443187381)) (node (lf 12819292335) (lf 3547567) (lf 12819292335) (lf 12819292335)))) (node (node (node (lf 22541666230281) (lf 179225630408775) (lf 3473693) (lf 22541666230281)) (node (lf 14563877015) (lf 14631469267) (lf 3359103) (lf 14563877015)) (node (lf 1351112876781576204) (lf 14832853205) (lf 108861718052886) (lf 1351112876781576204)) (node (lf 135801968418983) (lf 1684415537923153974) (lf 107764085456946) (lf 135801968418983))) (node (node (lf 24740957921293) (lf 128106595147973) (lf 3277107) (lf 24740957921293)) (node (lf 14832345243) (lf 52232641470535) (lf 107761266884616) (lf 14832345243)) (node (lf 11879702697) (lf 1585318752055656528) (lf 127553416003606) (lf 11879702697)) (node (lf 12416622761) (lf 17114833115) (lf 135255500439656) (lf 12416622761))) (node (node (lf 927837191354318991) (lf 5167947789) (lf 3539273) (lf 927837191354318991)) (node (lf 1315079681447600132) (lf 118211661586583) (lf 135249057988616) (lf 1315079681447600132)) (node (lf 31339638579237) (lf 66527500509225) (lf 127554489745446) (lf 31339638579237)) (node (lf 4094009373) (lf 3187075) (lf 4094009373) (lf 4094009373))) (node (node (lf 14228553884) (lf 5436416017) (lf 3309929) (lf 14228553884)) (node (lf 57728185999399) (lf 14564368585) (lf 115458251046926) (lf 57728185999399)) (node (lf 1499191) (lf 139654084542638) (lf 134153572876356) (lf 1499191)) (node (lf 17114325167) (lf 3326217) (lf 17114325167) (lf 17114325167)))) (node (node (node (lf 9740205152083657170948) (lf 117661570236615) (lf 3260709) (lf 9740205152083657170948)) (node (lf 972878684850667656) (lf 14564368595) (lf 9150503894947532996662) (lf 972878684850667656)) (node (lf 1433647) (lf 16980353237) (lf 134150485868566) (lf 1433647)) (node (lf 135801968320663) (lf 139654621749462) (lf 135251876560946) (lf 135801968320663))) (node (node (lf 10537279629) (lf 128107668906183) (lf 3350935) (lf 10537279629)) (node (lf 17044242358287) (lf 65427317907527) (lf 1114120) (lf 17044242358287)) (node (lf 16174686377) (lf 1810649) (lf 135249997512726) (lf 16174686377)) (node (lf 16711622825) (lf 17047716026) (lf 16711622825) (lf 16711622825))) (node (node (lf 114908697059465) (lf 120960239378572) (lf 3342667) (lf 114908697059465)) (node (lf 161631296618535) (lf 135804116066455) (lf 7231862344203410636812) (lf 161631296618535)) (node (lf 12416622771) (lf 1621361843598065704) (lf 97867675353126) (lf 12416622771)) (node (lf 12685058205) (lf 3260675) (lf 12685058205) (lf 12685058205))) (node (node (lf 1252047979033067543) (lf 16174948559) (lf 3178869) (lf 1252047979033067543)) (node (lf 101716168335525) (lf 14564270233) (lf 7748434229762512535566) (lf 101716168335525)) (node (lf 65424633258023) (lf 16175145169) (lf 134153707094086) (lf 65424633258023)) (node (lf 1564857) (lf 3293455) (lf 1564857) (lf 1564857))))) (node (node (node (node (lf 872488965) (lf 46734412161093) (lf 3277079) (lf 872488965)) (node (lf 117658348617879) (lf 16174948497) (lf 3252619) (lf 117658348617879)) (node (lf 101716168335497) (lf 14832853203) (lf 9076842997451894620174) (lf 101716168335497)) (node (lf 135802102669491) (lf 1675405039931916340) (lf 134155988795496) (lf 135802102669491))) (node (node (lf 109962438312073) (lf 44535120453701) (lf 3260711) (lf 109962438312073)) (node (lf 10671595675) (lf 16443416787) (lf 82472499068936) (lf 10671595675)) (node (lf 12819226791) (lf 14967070935) (lf 7748515298953851863062) (lf 12819226791)) (node (lf 9076653868811560468630) (lf 66528440393833) (lf 9076843027138708570180) (lf 9076653868811560468630))) (node (node (lf 1216014782356914191) (lf 128107132035209) (lf 3293509) (lf 1216014782356914191)) (node (lf 999903581552459918) (lf 135804250415303) (lf 8560090965708674318344) (lf 999903581552459918)) (node (lf 168229171789875) (lf 1908933) (lf 107763145932836) (lf 168229171789875)) (node (lf 1414164371881811994) (lf 139104597278908) (lf 1414164371881811994) (lf 1414164371881811994))) (node (node (lf 936845489248239752) (lf 114912858267791) (lf 3293523) (lf 936845489248239752)) (node (lf 12215189671) (lf 5973401673) (lf 127552744914956) (lf 12215189671)) (node (lf 12148170917) (lf 132506789159081) (lf 127555295051826) (lf 12148170917)) (node (lf 12819325111) (lf 3449251) (lf 12819325111) (lf 12819325111)))) (node (node (node (lf 4630618117) (lf 116561924391109) (lf 3244315) (lf 4630618117)) (node (lf 1261056277933662216) (lf 185823505580115) (lf 3187075) (lf 1261056277933662216)) (node (lf 128104984289417) (lf 6241869909) (lf 91269531746326) (lf 128104984289417)) (node (lf 105015642841255) (lf 1135043461982617780) (lf 135256305746036) (lf 105015642841255))) (node (node (lf 1269903) (lf 57729259970569) (lf 3359023) (lf 1269903)) (node (lf 1286173) (lf 9003002018649834406084) (lf 7231862342004387381256) (lf 1286173)) (node (lf 3288702993) (lf 14967038111) (lf 9076680872263355498518) (lf 3288702993)) (node (lf 12416639145) (lf 1121531563521802424) (lf 9003056051943247773766) (lf 12416639145))) (node (node (lf 13892837519) (lf 745549) (lf 3260743) (lf 13892837519)) (node (lf 29139809902597) (lf 135804653068499) (lf 9076689871766028861448) (lf 29139809902597)) (node (lf 12483723443) (lf 1613989) (lf 97867541135396) (lf 12483723443)) (node (lf 12550824091) (lf 2089183) (lf 12550824091) (lf 12550824091))) (node (node (lf 14228357272) (lf 999913480378695822) (lf 3375457) (lf 14228357272)) (node (lf 22542605918217) (lf 14564384969) (lf 90169483231246) (lf 22542605918217)) (node (lf 12685058213) (lf 17047617742) (lf 115461874925636) (lf 12685058213)) (node (lf 12819292319) (lf 3178761) (lf 12819292319) (lf 12819292319)))) (node (node (node (lf 40133852274697) (lf 179226167279687) (lf 3359007) (lf 40133852274697)) (node (lf 119307280507017) (lf 14631485651) (lf 3383707) (lf 119307280507017)) (node (lf 97318390243469) (lf 14832853197) (lf 115458787917846) (lf 97318390243469)) (node (lf 135801968418967) (lf 1684412239320891446) (lf 9002893911361545863218) (lf 135801968418967))) (node (node (lf 42334217707533) (lf 110514274869385) (lf 3309875) (lf 42334217707533)) (node (lf 14832607389) (lf 65426781003847) (lf 108860778528776) (lf 14832607389)) (node (lf 16174686383) (lf 1827037) (lf 9003056025554968707094) (lf 16174686383)) (node (lf 12416622745) (lf 16980336827) (lf 135256305746036) (lf 12416622745))) (node (node (lf 9346855575561) (lf 114912724033677) (lf 3162443) (lf 9346855575561)) (node (lf 98967590600869) (lf 135804116164759) (lf 82472767504396) (lf 98967590600869)) (node (lf 33538661834789) (lf 1621361844068098120) (lf 1359910) (lf 33538661834789)) (node (lf 12685107381) (lf 3195139) (lf 12685107381) (lf 12685107381))) (node (node (lf 1237015) (lf 7583965201) (lf 3342697) (lf 1237015)) (node (lf 57727112241161) (lf 16711885013) (lf 1163278) (lf 57727112241161)) (node (lf 31339772796967) (lf 17047339182) (lf 135253084520516) (lf 31339772796967)) (node (lf 17114325151) (lf 3178765) (lf 17114325151) (lf 17114325151)))) (node (node (node (lf 110512261243017) (lf 13826064583) (lf 3309861) (lf 110512261243017)) (node (lf 1269787) (lf 121510330785989) (lf 9150512902146787754038) (lf 1269787)) (node (lf 26941189316623) (lf 14832803997) (lf 135249997512726) (lf 26941189316623)) (node (lf 9076653869361651925158) (lf 139654621749430) (lf 8560181070686570725444) (lf 9076653869361651925158))) (node (node (lf 11611021453) (lf 119310502125705) (lf 3375425) (lf 11611021453)) (node (lf 10551960982613777367054) (lf 65426780905495) (lf 134149546344456) (lf 10551960982613777367054)) (node (lf 16174686353) (lf 1810641) (lf 1261594) (lf 16174686353)) (node (lf 16711622809) (lf 16913219770) (lf 16711622809) (lf 16711622809))) (node (node (lf 97316510998665) (lf 120960037978252) (lf 3162451) (lf 97316510998665)) (node (lf 161631833489447) (lf 9076798002144061571270) (lf 97865930522636) (lf 161631833489447)) (node (lf 134702591025331) (lf 16175145129) (lf 107763280150566) (lf 134702591025331)) (node (lf 16980091061) (lf 3293443) (lf 16980091061) (lf 16980091061))) (node (node (lf 1252047979033116695) (lf 14027448465) (lf 3277173) (lf 1252047979033116695)) (node (lf 92919941079177) (lf 16711884953) (lf 9076599803072016171022) (lf 92919941079177)) (node (lf 65424633258007) (lf 16174948529) (lf 135253218738246) (lf 65424633258007)) (node (lf 1548473) (lf 3440913) (lf 1548473) (lf 1548473))))) (node (node (node (node (lf 2483101701) (lf 1459208065542299652) (lf 3326231) (lf 2483101701)) (node (lf 117659959230615) (lf 1728595) (lf 3277175) (lf 117659959230615)) (node (lf 128104447402121) (lf 14967070931) (lf 134149948997646) (lf 128104447402121)) (node (lf 101717107859607) (lf 16712114389) (lf 135255500439656) (lf 101717107859607))) (node (node (lf 900812294652559497) (lf 57729259987013) (lf 3309863) (lf 900812294652559497)) (node (lf 12550660251) (lf 14564368581) (lf 7305586267904576503816) (lf 12550660251)) (node (lf 11745419407) (lf 14967070927) (lf 8560172038198548529174) (lf 11745419407)) (node (lf 3825639449) (lf 136905775554793) (lf 135253084520516) (lf 3825639449))) (node (node (lf 1216014783430770703) (lf 8560262142083443769540) (lf 3342661) (lf 1216014783430770703)) (node (lf 999903581552427150) (lf 119311441649815) (lf 97865662087176) (lf 999903581552427150)) (node (lf 168229171806259) (lf 1908901) (lf 108862657576996) (lf 168229171806259)) (node (lf 12685107379) (lf 2089087) (lf 12685107379) (lf 12685107379))) (node (node (lf 14295474329) (lf 14966972615) (lf 3342675) (lf 14295474329)) (node (lf 12215238823) (lf 5973385289) (lf 1146892) (lf 12215238823)) (node (lf 16443154611) (lf 1117024664621220008) (lf 1458226) (lf 16443154611)) (node (lf 12819325103) (lf 3482023) (lf 12819325103) (lf 12819325103)))) (node (node (node (lf 4630814725) (lf 1630279) (lf 3277083) (lf 4630814725)) (node (lf 10268893321) (lf 185823505596499) (lf 3219847) (lf 10268893321)) (node (lf 8560118009301034123428) (lf 8389369941) (lf 97866601611286) (lf 8560118009301034123428)) (node (lf 105015642841239) (lf 2023543) (lf 7305793456577180106802) (lf 105015642841239))) (node (node (lf 10335928460) (lf 99135754527527676485861384) (lf 3162419) (lf 10335928460)) (node (lf 1279072875734867980) (lf 1761367) (lf 7231871349203642138632) (lf 1279072875734867980)) (node (lf 7583703057) (lf 14966972575) (lf 8560181045397803286550) (lf 7583703057)) (node (lf 12416639129) (lf 1121531562716496056) (lf 9076843028238220197958) (lf 12416639129))) (node (node (lf 13892968591) (lf 181425459019852) (lf 3293511) (lf 13892968591)) (node (lf 1315075283132653572) (lf 122609976631447) (lf 9003056017858387312648) (lf 1315075283132653572)) (node (lf 12483739827) (lf 134155989450916) (lf 115459727441956) (lf 12483739827)) (node (lf 855787295844221082) (lf 2089151) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 116560313417880) (lf 1712209) (lf 3490145) (lf 116560313417880)) (node (lf 57727112241189) (lf 16711885015) (lf 97866064740366) (lf 57727112241189)) (node (lf 16443220149) (lf 17047617710) (lf 127556503011396) (lf 16443220149)) (node (lf 17114325175) (lf 3211529) (lf 17114325175) (lf 17114325175)))) (node (node (node (lf 9740061028098951421956) (lf 179226167328839) (lf 3178789) (lf 9740061028098951421956)) (node (lf 12416393353) (lf 1744981) (lf 3506559) (lf 12416393353)) (node (lf 103915460010125) (lf 16980353243) (lf 127553416003606) (lf 103915460010125)) (node (lf 105015642742935) (lf 1684415537855774774) (lf 115460666966066) (lf 105015642742935))) (node (node (lf 9887797112474236461060) (lf 128107132035271) (lf 3326259) (lf 9887797112474236461060)) (node (lf 121508719730829) (lf 47834326425623) (lf 115457848393736) (lf 121508719730829)) (node (lf 11879686289) (lf 1827033) (lf 9076843001849941131286) (lf 11879686289)) (node (lf 16711622837) (lf 17114554555) (lf 16711622837) (lf 16711622837))) (node (node (lf 10035389090457605734408) (lf 121509793800333) (lf 3195211) (lf 10035389090457605734408)) (node (lf 1368103) (lf 135804653068487) (lf 7305586270103599759372) (lf 1368103)) (node (lf 64324987412517) (lf 1621361844068098088) (lf 134151559610406) (lf 64324987412517)) (node (lf 12685107373) (lf 3219847) (lf 12685107373) (lf 12685107373))) (node (node (lf 47832447049751) (lf 14027448525) (lf 3285391) (lf 47832447049751)) (node (lf 57727112224777) (lf 14564368537) (lf 134149948997646) (lf 57727112224777)) (node (lf 34638307680295) (lf 1974385) (lf 127556637229126) (lf 34638307680295)) (node (lf 1441185969646010416) (lf 3211535) (lf 1441185969646010416) (lf 1441185969646010416)))) (node (node (node (lf 92369178460297) (lf 14362935495) (lf 3326245) (lf 92369178460297)) (node (lf 50031738740763) (lf 134705007206611) (lf 6051162634893771505672) (lf 50031738740763)) (node (lf 1360121175547961358) (lf 16980353229) (lf 7748434234160559046678) (lf 1360121175547961358)) (node (lf 9076653869361651925142) (lf 136356019486902) (lf 9002902928456405270596) (lf 9076653869361651925142))) (node (node (lf 112710479126669) (lf 128106595147913) (lf 3547567) (lf 112710479126669)) (node (lf 855771350710796430) (lf 119311441748167) (lf 135249057988616) (lf 855771350710796430)) (node (lf 1466419) (lf 1777873) (lf 127553684439066) (lf 1466419)) (node (lf 1531963) (lf 17047437498) (lf 1531963) (lf 1531963))) (node (node (lf 114908697043081) (lf 1695823) (lf 3195219) (lf 114908697043081)) (node (lf 161631833538599) (lf 8191327264458147414166) (lf 107761535320076) (lf 161631833538599)) (node (lf 103915996995749) (lf 16712016073) (lf 115459861659686) (lf 103915996995749)) (node (lf 16980091053) (lf 3318163) (lf 16980091053) (lf 16980091053))) (node (node (lf 118209782161559) (lf 16174948557) (lf 3309941) (lf 118209782161559)) (node (lf 128104447402149) (lf 1794139) (lf 7748515294555805351950) (lf 128104447402149)) (node (lf 65424633159703) (lf 132506722107568) (lf 127557442535506) (lf 65424633159703)) (node (lf 1548465) (lf 3457297) (lf 1548465) (lf 1548465))))) (node (node (node (node (lf 4630585349) (lf 1459212463588810756) (lf 3424537) (lf 4630585349)) (node (lf 117659959279767) (lf 50033618231379) (lf 3309943) (lf 117659959279767)) (node (lf 97318121808009) (lf 14698569883) (lf 90170020102166) (lf 97318121808009)) (node (lf 135802102669479) (lf 16712114357) (lf 1998964) (lf 135802102669479))) (node (node (lf 1171597) (lf 40136939708425) (lf 3326247) (lf 1171597)) (node (lf 14698143899) (lf 14832804037) (lf 82472499068936) (lf 14698143899)) (node (lf 855780697969049742) (lf 14967070879) (lf 107762206408726) (lf 855780697969049742)) (node (lf 3825541145) (lf 136905775554777) (lf 9076897070334237114436) (lf 3825541145))) (node (node (lf 10671497359) (lf 8560262142083443753096) (lf 3162439) (lf 10671497359)) (node (lf 1351717) (lf 135804250415255) (lf 9076680864566774104072) (lf 1351717)) (node (lf 102816619602099) (lf 2007237) (lf 115459727441956) (lf 102816619602099)) (node (lf 12685107355) (lf 210015244501054) (lf 12685107355) (lf 12685107355))) (node (node (lf 14295670941) (lf 122609439662223) (lf 3359067) (lf 14295670941)) (node (lf 1384489) (lf 5973286937) (lf 134149814779916) (lf 1384489)) (node (lf 12416622757) (lf 16174932143) (lf 135251876560946) (lf 12416622757)) (node (lf 12819325087) (lf 3514795) (lf 12819325087) (lf 12819325087)))) (node (node (node (lf 1122313) (lf 47834058006599) (lf 3293467) (lf 1122313)) (node (lf 12416393367) (lf 14363033811) (lf 3416479) (lf 12416393367)) (node (lf 8560118009301034107016) (lf 6241755165) (lf 107762206408726) (lf 8560118009301034107016)) (node (lf 100617327796375) (lf 1684415537923154006) (lf 7748515314347014651954) (lf 100617327796375))) (node (node (lf 1155085) (lf 114912455614661) (lf 3195187) (lf 1155085)) (node (lf 12684861595) (lf 48934106488855) (lf 97865662087176) (lf 12684861595)) (node (lf 11879702701) (lf 17114587295) (lf 9076689879462610255894) (lf 11879702701)) (node (lf 16711622839) (lf 1121530463204868280) (lf 135253218738246) (lf 16711622839))) (node (node (lf 113811198828687) (lf 1679437) (lf 3342663) (lf 113811198828687)) (node (lf 1315079681179164676) (lf 135804116164807) (lf 9076842994153359736840) (lf 1315079681179164676)) (node (lf 1482805) (lf 1908841) (lf 97867675353126) (lf 1482805)) (node (lf 4094124077) (lf 3162371) (lf 4094124077) (lf 4094124077))) (node (node (lf 14228553880) (lf 7583965257) (lf 3211625) (lf 14228553880)) (node (lf 57727649128487) (lf 14564384921) (lf 107761669537806) (lf 57727649128487)) (node (lf 9002857885867424759972) (lf 16107815086) (lf 1605700) (lf 9002857885867424759972)) (node (lf 12819226783) (lf 3293449) (lf 12819226783) (lf 12819226783)))) (node (node (node (lf 9740205152083120300036) (lf 118211393167559) (lf 3195173) (lf 9740205152083120300036)) (node (lf 14563877001) (lf 64327135158341) (lf 8043708256622689763380) (lf 14563877001)) (node (lf 103365905588364) (lf 14832853149) (lf 1228822) (lf 103365905588364)) (node (lf 135802505322663) (lf 136905775308983) (lf 127555295051826) (lf 135802505322663))) (node (node (lf 9887797121271134789636) (lf 114912455614601) (lf 3359035) (lf 9887797121271134789636)) (node (lf 990895282651873420) (lf 65426781003799) (lf 127552476479496) (lf 990895282651873420)) (node (lf 11879653521) (lf 1827025) (lf 134150485868566) (lf 11879653521)) (node (lf 12416524441) (lf 17047716058) (lf 12416524441) (lf 12416524441))) (node (node (lf 79724190736521) (lf 114362968211596) (lf 3244363) (lf 79724190736521)) (node (lf 1324087980348211239) (lf 122609976533143) (lf 90169349013516) (lf 1324087980348211239)) (node (lf 101716973740197) (lf 1621357445551554600) (lf 135251071254566) (lf 101716973740197)) (node (lf 16980091067) (lf 3227907) (lf 16980091067) (lf 16980091067))) (node (node (lf 1252030385236410391) (lf 14027448521) (lf 3408241) (lf 1252030385236410391)) (node (lf 97318121824421) (lf 16711885001) (lf 135249460641806) (lf 97318121824421)) (node (lf 30239992635415) (lf 202317723467824) (lf 1622086) (lf 30239992635415)) (node (lf 1564861) (lf 3244303) (lf 1564861) (lf 1564861)))) (node (node (node (lf 109961364504713) (lf 14362984647) (lf 3211559) (lf 109961364504713)) (node (lf 1270064574955225115) (lf 14832804051) (lf 76974940848136) (lf 1270064574955225115)) (node (lf 11879702695) (lf 6376087639) (lf 97866601611286) (lf 11879702695)) (node (lf 9076626847213796245654) (lf 139654554370230) (lf 127556503011396) (lf 9076626847213796245654))) (node (node (lf 1171471) (lf 114912455598217) (lf 3178821) (lf 1171471)) (node (lf 999886538786652302) (lf 135804250415315) (lf 7231925392399170682888) (lf 999886538786652302)) (node (lf 32439284441139) (lf 122060556402896) (lf 91270471270436) (lf 32439284441139)) (node (lf 33539064487963) (lf 2072701) (lf 33539064487963) (lf 33539064487963))) (node (node (lf 936828446616682632) (lf 5302181903) (lf 3227987) (lf 936828446616682632)) (node (lf 100617059377319) (lf 9076798002144061571222) (lf 108861046964236) (lf 100617059377319)) (node (lf 12685058227) (lf 16712016041) (lf 107764085456946) (lf 12685058227)) (node (lf 16980091037) (lf 3326211) (lf 16980091037) (lf 16980091037))) (node (node (lf 118209782210711) (lf 16174948553) (lf 3342709) (lf 118209782210711)) (node (lf 97318121824393) (lf 6107586587) (lf 107761669537806) (lf 97318121824393)) (node (lf 101717107957927) (lf 2007157) (lf 1720402) (lf 101717107957927)) (node (lf 1515697) (lf 3522833) (lf 1515697) (lf 1515697))))))
set_option maxRecDepth 524288 in
private def p12518 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1aca35bc23d043517ce00e8023050217ca35ac25f0be9045e0ff81fb0352045c06941e7804600741758281067d02f635b814d017a079c06182cd0d691ade0f5807f01861ad61938292822b0bc4174821c8227044c08a82008bcb102423843e78bca0f9c1be46b38352038a0cac19501c907460e88681835a038a0e8c01d03a21a02358c21b043e0bac16f46af848e0872197c1f3065e030a208c61b035210420b3c16701a51ab614b85ba8d570dac354c3730d4f04cc1be46a584a20812346c68d07051a8e11582048d43014c00b469f85ee0eba19dc12501c9096e16c808484af096c19d82568d3b0e6c1cf82ed075d0fc61f884448d2f0e8c34b83588d370414070407f83d601fc19580c48b7708242dd828a8d330ad42e84697889a11c2202c07b042a1014227469587920e62305c36d06e6182c0704693811205c404243db82ee0f6a31fc3970c7d19ee17683ac81830b4c147405180a20cac03f81eb00560302031c13b00c503ce07983590cf6036a17cc2eb05f20212348c2d9043d029619580a485f70bec1d7468f812e090400f460787ea1004022860700f51a36231847c888700341038443019d104607d80e280af015c00f43e587ca1042345c17702811a2617f828a8d0f00341024685852e081a341c43102810f8e151828e8027004c1f1468181f6008a33fc00d041119f607680d88cf70f84239467982e2053c0a446778b9a08521c7c3a3071d19d620b85b501b50f6e1ed80da8ce703ec0704447888e0842338c0b703b201ba337c1ef018519b6183829088931124108435587460d52335c089004519a60f4819c8ccf05c4071466582f2036a331c17d01b51986156865f852a0a3a32ec32d0185196e0bd81448cb30ef41dc83150c81195e1d1835887030e8c1c0427d84fa0df20aec15d0c21195624284228ca7023400f46518566084a1f3c27904350f1e1f383c68c9f0a2411082ad0439193615682148c970ab41ca44a9800e12a2324c2a1051d179e16885e7043a09dc10e8293047218ba323c43107b11916148828f057a18ba321c2610c55075e1de83b703ae0f0a320c1db078518fe0d783aa8c7b098411a821a8c630a44147820b060a18c20d1c24f0415067e0d181f9033d18ee11a82390c5e0a4c14882c9053a0cfa306c1190c1918e607980da8c6f0a7c148463585420a3c148820b057a08bc317463385fa0ab4149463185d60b82317c303060a0cfa18cc31907750f461e882048203047c08080e086c30d84071462d82f6188a315c22f043518a600283dc81bb05f406e462784620872312c2fd051912b600680050959188e0aa814086a30e4c1a880da8c430894109433186620f1a30fc08d0045187611482128c3703ec069438387460e0a30cc455042917362e682888c2f01e420183d88c2b001c1ee461387ba10cc0a04611838a052a1e5c3cb06d5183e08f80f701c10f7e0a0838307be10b2305c2790c1518361e283728c1704e41be460981ea00140664607855a097410f460581ce0382301c12501c118060ee83c28be30a5c1444495811a01aa198c331092912360bd85fc8917072c0a5447b87a616e4109447985fe0a32234c25f042910e61ca828d078a0bf41de40018872000221ac4390869101621c840487e310e41f8440f88d2103a1f7c46907dd11d623a847a881b11d4206446f891a11ba1f6c48d07d90f7e245847880030f7c00043d387a6000221dc3250be107d621d81f4892709a410f442b892610aa2ffc5b9082d125e0aa84968843108406e43f988d20fe22fec3a30725121623a84848bf70bfc2e945f98b6a11022fbc0dd07b700041ed84248beb0854224c001089212341e945c182c601c21fbc0b9008a00042e083f68be704d40304095812a01ba0c6c18d029a079c04045f184ea09aa0e8c28100c102b60e88031015910f61518290884f109c06d43ff845a0ffc21e84508bdf05940a545ed846600821fec233003d0f961f283fc8827124c2094481872a11ae2178429891a12021ecc3d90001101e046808487f711ac21443e380aa0fec1f18407011517ae1098207088f16fc223444388361026234844287d30fa420445e9839605322eac28d08c30004230847507b10fae24583ea884f109c2ea82128bcf0b4410f40a583ce029406140df83d204c406f8126825f04bc08b45e584fe0df2248c32905b911b612c820a87cf12440fa433187ce11b419845e3866a09aa248c43b09261242200c48d0801078e0f1848383ca0392205c483081517860e4818b0299177e18e83c28bbb078c0e645db82c6052a05ec1e701791086022842109060fda21bc493086d123e1e4839e88ef0a84148446b891e11da233c33108ce124c23545d98846100e23a8402889b11a422643d787ae00021eec00107b70f741ed43e187c2109a2ebc427042a17561f0844e87eb12341fa43d587aa03722e9c2b30ba308542e7c28d0b9b1124246845c88af120c22b443f84120f4621f83d1079f0f3c000441d87c210722ddc5bf08b5034600085bb01a1118e23484628b9711d4230441f81da036a1eac41f07aa10bc0a245c98b6a10ba2e3c1790289105624584148b8b05540a143f389160fca2e1c2a100e110c623a84308b83120c1eb44558b7211522dfc48b087d16f606780010b77105424583ce8b73123422445b785a20a4a2dac48d083d) (ReplayFast.packedGroup 6 0x87c1e2864a815b04e40d582008117077c0384031815a00c404542e787920db2138c1c9077a07b40a6401384e2004a0d2c3270185004e17381a500250146134805109251276003800b09391206240865a897f12fc260822509850b6e19582da84c3098419f40bf817e030a399c5650e6305542c3430784a215ba033c3070bd2019c245403b807600722ecc5d900f51cbe07f810304011cb6013849e8cef00342ea465584be19da2ebc5d701b10ebe1678293059e0e1610f83250d961952042c38505e606ec1d7818901091cae0c9814c8e5308941e842b5856a17d2393c251087d1b3e15b85d487af02e436783d68cff0a5433f4725801a033a22ac25f08d211541264723800a03ac2de472181ce088421340f3874603ca108c25f04210a9615282a7067d03e607c80e28cf70ca416f41ef826203940f782008bd708942f543ad875a19ec381c2f3051d04c6071813101c91b5607f80228d93047c070813906dd06ce0d9814885eb0bbc17a828e8d770bb40da40bf83d6021405f42838146030a09dc283027504d609a813701a5181e046806880cf051c149829100ce02a4015807e853b0a7414844eb801a08942244351885216d42dc82b302f20d443284183830613aa0cac123032917ce04685f28b9f01a4037831b016d0f7e0bb83de8a7f058c088415782ae060c0a444eb82b2052226bc14d0daa052a223c2b70e0601ea21bc13901c110d60468082827704ec03043a985ee0ea21e5c2650795102e34a848f035e0d0c1d74401845211220e8c237004209ec10d409f844a081201cc2e9007102260ff81d080f301e4223814080eb01d404484370b01022611282ff0b9d01d603a8007097201d40448577013e10dc200802709e602e400680fb0ce6038c08c81710c0e117434486fc8803026c390802c813f01d400685488113154c200809f02ee009c27982ff06921c34044440180ea0a2e00584e4813f01d4006853f00ea003400584d705fe05dc01384eb0112027614b86fc811302e4145845d08be1194200840b086a1b2404f8141011202ac35d40758aee01d404e8588850b0c5c188807080eb01d40de84370509103e1e4870b077a103c1dc47218e2e180c38fc13907cd01b6055806c850b026c14283c9077a0ee418a8309066e0994354407585fe1a2c1eb807507b11a8611580f50d41111e0a78446820b0d040824703880211ae22e828c886f09cc00683450a9109ce1a082730b0d104e05c817702890e4e2358392838710dc0e1428985660a22107c203041e093205dc4130175027615b817b07b21754201843100f6027432d441d801a0a5c20e87028e3b02e40504075881610c403a4701852e1c0238dc0b90e360f62384c0b90e120f6238dc40300f50e961d283988e3309a435b471784d204941b745f782ee17da38ac2d90925142629883450a111c4e16c839c8dc70614371471182ee184a323c1770c8d1c3e082834c883b107421a86de84cf0b3c247426384ce098c19f440f862a0c220a2c40f02891c3614b85868e170b54132821e80db0224036438987120ee20eec1dd0771041608285f880eb028403a81448e131034050470788c6121a11dc2c304760872382c1e9024d1c0e23284450e03193c10343a785860e9a37fc1af075d0fde15a847880ab097c1fb404581720114021811b00a91bf62a483490b0d1bee2c086f98682161a344c2970d11193612e864c8def0f241de45cd89ae002c2a14213856a0a5c2e682128db304dc36c45c988c21724376440f8142103c21946f5857605ec20243a7874e0e62379c0eb0ceb19d406746ed81da1bb2378c0e503560382377c0fb0c05059e08481668ddb05dc06d45cf856a173c109410f81c203940d5810e890305ec24046eb8332038a374c2b50d151b96113821084e70a5c17f82728d530f2435486be84270ad4109433386660ce416e43678dca01aa082c6b7020a0384071863f06cd1b9e0b781d900d500e617782eb00d600e400f41b5836a0eba372c1b305de02620f8c1f10735177615e8115051d023e046808f00fa038c0728131021d120e2ee848303990ede1e483b68dc7040c0714367842e0d9c1b24239857a08e410e4683819e1a0c20c46e1883a10d41b046df82aa0d8236ec3c90735199e20d843306c3033c073866702810d7e1f2819906c10b1e0cc83c9091e038c1cd82c706be06e60dc83ae8da708dc10d45c581da1712345c00108ca11e232ac28f06221b4a2e2c17d01b619542fe42c185820a641474447811201ba216c447040d105620a842d0b8917e611e821c88c3055434544438bf2081a125c24b04e50bee0768225088509ce230828a806704ac01941d181f6074208bc1ab022d04b6139812c837706ec17d463f85da18fa031c28300c51b6e32882b30b991b6613d8060814b023420380a501011b5e0cc80e48223064c0a44033806604421f2c2d904390dde2e480da825b04b41bb408b87ca0152008c011011506460c8814903220f241cd81b501c60e1c0c883c90736123c176835f075d1b560d481a08da7045419f46af8d961aba368c32305b91b3e205809e8d9b0c5c05b46cb843a09dc10f46c9817201da363c46f082d1b16119821c8d870a5403846c1852e0e0a102c2050492084235fc3c906d51af6147838507311aee0a780688c8f191c0a246b982061a0401246b38362)) (q (ReplayFast.packedGroup 6 0x5942f786bf0b9e07240d68326882f15d41cfc0ed072f0f742de8425072d0e760a780d08663166c2c6859d0b921482176c00d0012137216bc17d0e35073e0768229066219e421341c3839e070a163c22f0c8907ce150828f08ee0b2c15f83030c5e09043204087868e0b1a027c6d703321a4416c8087073e07cc196804e85130acc2ea406b852a1a34144401f8466086c3628343011a007c03582d705d904ae321812b0c89027e000809e86cf055400286290ccd0d4e137871706a6180a1adc35b05cd0c8613086c8854f0594190424782aa0f74333423582f6184a0e8c33f046a069206cc5b50b720f2406d80d902e20464247864d06e5022e11d823303a20184153820b011608541db41f182e207c2048c2d90e2a0d9c365870b012202fc123436785b21c541b386ae83770b640c9839c83130b641f281bb0d2a06242f8435d85a610da191c2d907ca0d7434a410d82e20b4c2474047821a011a14dc63505421b1411785dd05920c8c14d833e808f0204203832b008d0c76128831c87bf0a5c1d041a5834a08721d0c24b087d0d66156838483e3053c1ac415b8bc2056a0cbc197040207c4072421f87420f7a0f0c6970ca1042e0678417083216e4237842908ea078202dc233026d007602d810b003906ae156821e821b194c086861e826f194c30f8443021b04dc0d5810c8887101c04082d7008d0e6634285e50cad0c9e04681a085030a3c14c8311086a023414083270732007a21bc193091d0bde11382f687370a840ec437984860de41b2439984860cfa1c7c15d040106960d2821a809f013c061404b85b21a441b3804b0869087e203843503d60d5410f429d86060a72179c33f04c21b4a120c241071d098e1e4869505e60df20d3c0db044a110a008c1a70021069615e8262810702fc0414037829e00da053c1eb014e06921bec3990dfe0e7a176c27b0549021e16c808685d70c5c0b042e9867e0bb4381405785d60ba402b429b85360a4216ac643054909d61be86a7086d08be117820b04ea18aa030c2d500c10e3e11f833e86eb0c0c31b4363867e18bc166829286a70d8c38f41b582920f240da839a83db10a423783a3071e0d4c1e2837506d506be0d78009000612aa0d7c4d9000a12820cdc63f035e066c10e40b380e202cc0578308829b07240a6814b03da0db432c45ff856611a22f8c35d0d3d0f061e0834c88db1c6c319870886430a8c1904415882a11b224ec0f701a5118e20f81710292053c2de4115811a0452204c40908c6193c17b4449832606ea198c3310bfe1872155c17103c50a0e2f887070bf9027e222844f013d01a612f8448808f02343298023026e011c08681f903620a0c034411580de01a408a82aa8377096c0dd871287670ab41f1432185220d040a583b30641056e0ad849c811f0b04047465d84be089c2244655850e09321cbc67901b50c861478149071606bc1cb83ac822304440c983208c83094c1054415835606c40a44383882a0e0a316c72f01c106ce0d681b28c230a84151834c8bbf0d1c1a186a9067a102a190c3c9091e0c841cd449d8c2205240bf820083b705341dd814b03b606a4100415982be08040ac8181029111b6085820080af0ce4177805708d90e4e00284ae836f06dc340438987460adc0bd83930c59095612a820a86ef05e41bb432581720c921c3c3310c52106a1bbc3770c4505860b0807087070554198436785b21a4421a808d065a02fa1acc0050de50d56025865c82d305a404a433181ea00140674321870e1aea189c2970ca902ae19e80aa81ef06ac07b430d801a127217bc00d040d09be134821a842b0c4c17b41e18bfa0e0c1d1835507020e3c1ac826f061a0784172821506420cc202fc05f003d0b0e13c837283cf0ba41c4406185860cfa02fc33f05de018402f813703cd070e0e181f483cb18bc14941cd83ca049c0e6432386260c8c19f431d80161ca20cbc197030e08020b0c367051d056e0ad81610401082620484630e01041e1008113020e034a055c2410d1e025c36a8060806f0fcc2df8037041202ac361408b868e082c18e86410116177a382c0eb01da12da0c7c18f03c50b7619b833d05b9186630c824c8ceb03b433a41e382920534098c1d303c604c4382415f82be1842095c2c905360cfa018c12b00611c163598200873b0e741c381488cb7089432d8620846308c411e84b08cf7087433d821a8637089c003820481030234040426184ca0982155c31b05551afe0b2814882671afc1b981330e091cde00384b88e6b0de417345e38246182c0f680e4888f089432840f7834203dc10040f982fe03e21d5c33d0bc50c960bd844685ef0c9413a833e83370bdc1d54079880610c403c412783ee07f4093406384d20144031836e82df06a40cd81f702dd010602080d884fb0f2435f86ab06f609f2123c21d086a020c048824685f30be43574281811a0a4c21a8047064e02fa047c08d048901ae047806f00d61acc39a424580460074140824483b30234148828f00de01ac16681d9062e05bc0d881e68dcf1b9c037473583b205ba338c22b02f203ca32dc2ad0cbe081a0ffc1fd03fe05ba051c08d00d601bc05780a302de06a4040464b85a20e12261c2a10cd91306151866c877b19c4035438985de01aa020c041002d0e161c2829286db051c1c441df82920e1c36e413986e6) (ReplayFast.packedGroup 6 0x4c01282a1051e0ab414d8043017205dc03d840308461bb42d440438a5e07cc26a402586ea009405c813302ee04f4198859b07c61bb415685d8804b14841d7852a80270dd409e838d00260a8423b828f060a0d1c120829b04160b8419e82f503ce009412c403d86ea026c06a80bf0185003e004800d001e026c1a78343007a097c02e804300aa02e40bb840508420ab41578119051e0f8c14a829903ca09b403b80db084a11341fc821107fe011203bc00d01ce032c39a85a7043e0de202ac3430a1d010e12f80910a1d00f61a1801386ea04cc05d4011806204f400e80d507b20f4c21885b5002200f435a8069055a088414783e30c92010c0238013047a098c230852a80271ad4156829305fa0a3c12f808b03f2004c1318534808708341e985b507b210c40bc8665072e188c20f80e7011e14ca01ec01d006200441e985b506ea026c01e804302660f4c2da85750dda1442021c375017e02341608363066e020c169857a807b0dd433280ed026616a2008c3d307ea0f64201800108b2003c04d834f068600f412f86b500d20ab4171828f05260a6417e82810c5e0934136805504a208b422883e90a4e02e40bb807707b6004402140558a2e004e034825f07a60fd41ec8403017205dc02a80770e22010c08d8012807b026c02e803c81830f64218852d085211841e482ad0d7a16aa01ec3d90862145c2148461055a17e41a08578804b1b9c037803d03620092040c37501aa0b04040804706c60cbc13b827f066e19bc1b8408585a6030404286948463093c30c41f984a2186412682ad08a60a3c2df867e806300c42b2408b84be13aa018c08b003a0dd4018800d0326077c1508477051e0bf418282ad08aa07ae12081a283bf0a9c1a640bd857605f42024031803a0dd404d80bd0062020412f839f0bea14541568397051e0f8c13185848103035421a8081008e0b341204031801e026c02e825f00020f641e985f508b210341fa82ad051e0a4c14c82fd0c5e0934136851701721c741eb8043037a0c3c0a580310739020610680d5086a020404782ad008e05c4390408b8116029c00e416f85420b1a053c3750265022e053800d0ac2007406a808b02de0dd42b482a108ee0a3c0a683050482082c21d827d09ae0b841da833d0d5505be06a83750187011c1608363047e15a2053c0a7018600740b7809b017e0f4c2da85630a1a03b433183af0acd05be04d80bd073e05bc1d785150b0a0d6416b40bf8b6e0b44046816f060a02fa0b7c2d1086904ce2ee838505920bca061c0a7015b105c2b040a7803a15dc052c6b70bf20af41ba826080bb0dd4160802d06c6090c02e8652803b0074279409181721bd200ec57f0122007417f80ad04be174c099820d000a026c06a80a5027a17441568183097a146c0618347086a05bc2c581eb014e0d5424b40a58122007417f80ad04be174c09980050136077c05284af097a0d0c08841df8686083428a851b01da060c06c82ad08d5029610680d5018605c41a180470442084422783e1083e161405285628187101c1a38081005a00e4197832b01860b6c0fc83430d39060e1a3840b0756177a052c0a50e5504ce002800d01aa097c17f86990ba2174c156809b0962143c2b9808d086a101c1e480bf065a04ca056c25f0d3102861e486f707720c541e1401d803a024400280ad0aee037c1a380a1031215940c184b7097617242514183813608cc11d870b046200b2050c18301aa077c05084bc83bf0354050870506ee12ea0c1c0d5014212ba09fc1bd0825037e006856e815b04fc048408b868615a200ec091003a04fc002809b015a037c04584b881bf04441a383c901aa060c34e81330756124420540ad803a024409f83c901aa02ec1a681df074e04cc1b6826107820a141db408b868e08ec11986c5081e086c0e481c5011606d406f80ad05cd08c632182a504aa0bca09fc00d032502ee0068568803b024400e8091001a00142b780d50aee12e4050c09b04661b1410d802d04ca00e409b82de803b0014004800d068615a426e84b1046200742fc80390cf502462bf8091086e0f4c1d280a1058a1402050c3d9081a0f74212841b0002119417f82890a0603b41cf841f0cfa16f406684fb02e605d40948153027e1ba423c81f501420ac405d43a580021194221847906860ab427f83c90d120e94282444385fe0a2427b4437812200041e9844f08b210dc12f85ff00d20bfc110824d049e092c14a82030b120364076820b0b3d10de048800108b2097c03482ff049a092c1018193868615ba048c0910afd06361cf857c82b310940c9401d811a063400e8158812310dc2bb80910886160407685bd08c70d1c399444387ba10940c985808123110c1ee8425013616042b7856501da01d4332851701221622221c3d90b960f7421281930b3e1a2437d443787b2172c2bb843707b2172c2b786890df1035e33c80d6886f11e41568626847b16842c986ed0a5104ee11e86b70ca61b6409d43f18d420fc43514037806e0f3a214c1770e350bee14b843e83e3122c0f885e8834f03b40d3867905f5064e0768462814b064c0524427884a036c0b884198292053c3914041801a03ac372822700810e5e15d82d686cb0ab414a85ea858b03b406c4037806e034209dc02102760d92049c2c50126020a193c0ed035b00341cb416582be))) (q (q (ReplayFast.packedGroup 6 0x64258808d012e011a00cc0ed039e08a407982ad0d26006203dc037002615f2036c05900da01ec325850c80f701642b0806d8a2e192c00a80850026002420b40598afe00de00a8037001200f201bc0370082015600a803f01da16f41ee815102a6106c21280cd0cfa036c0948175023a10ac0fa403d804e139201bc063000a002402c8037002a0d1c03d8085004e0054009806d01da139c01e802b00aa14ec1fb80d908b901ee013849f046609ba036c02709c5018e2b2805b873e010202cc56500da01060098580806f018c02d80370082005401384db0012022c07682ff051201641e9406380b600dc03d80418026005406a804101da0e7c004800500de009c1a3849f09ce011c11081e102220152020c013002a145401380ad09c6002414481110b0900de031855f00b600dc020853a806f003417f803680f7004c2b1406380b6018c036c01500da0e7a031c01300c600342b64063802615b400a80ad011600de01b80830ba9016e009801501aa018c004800500f6023c013806f00b6127a047c06300120054042c02709bd01ee042806380c6158400a802b00f614ea031c08f002602ec031839f0a29018e1cf8015004e004c06a805b096e1c8c048814f0232018c0a440bb8026105a04bc221012e173a056c2ff0115023e047855f00260e7c2b64097829e195c36380ce811f005404b808f0a1a1c542b0408f812e004c1938575011e145204bc0ad012e1592056c565002a00ac0568013002a03542bb802700de127c27484e3026e059407682210732139a056c0150056094429d82ff0d5a12e401780d502ca161a04bc0eb0359023e0dd8448811700ac29d40698592074202cc0d90acd004e009804180560052009c343002a01b400940218012009c2704013868615bc03480130042011425c8015004e0f74219834f0aca13941288341087e1bec14a846103b2145a010c0690026011425c8069002a009c272830707a210fc0a68221052a0a44181815f077a105417a802100b218ba009c0150aee01a4047808b0082004c25c404181160102048c0eb07ba1c8c21280d68083010425c408f853a18ec0d2406980d215fa045c0150e3215da042c06d0029020e000844508b2113c17f820f040901ee24982ad0d1501a600a807b00d1020601384da80f70d0c036406f804e134a036c02705d901a629d82730325015601384e8806f092c2dd4015802a003c03d853a802b005402a800f07ba10cc1a3858702aa188c06885bd02e603a401b4053868e162a00ac4f3001e14ec0148014806f05040a181750385005600a84e4806b097c1d0800100d21ad422c82030ca900560078055002a15bc00084450a760944343843f01060f3c1f583dd083615dc01a84b90d42160201ac251087e0a5400084450d0e088406a8037026e00d4392814f00e201bc10d821d0162025c19482f2806b03b406487110a2900562b7800f079e0fcc1f58001088a0944343843f052a020c04080eb00a61c8c00a8035029e01b2041c2e50002116412f86b50446093418f82870616119c1804081801e14ec128843f052a19b404084b5052e0d0425d4081801e14ec128843f052a19b402a80370afe10fc14a8001088a1a1c110829701021c4406483da810302042de814f00e201bc058808d012e144413086b68103039c30f83410a310156007853b00aa01ee01480778012139202ac0550aca003c29d848b029e17a40b886750b0101761e481dd014101562b284f3001e14ec03381cb00aa0d0c2bf85ef02be02842c3856f0b120acc1894055801e14ec24585e90352072c06a8577068219641e683c90342066c0f884b9005204ea022c227000a000423d8445055a197c17b404181d60f74213403d85761712008c1a70cc21882007c4f3001e0044012c00509710076150863504a61912008c00f003a00041e9844f07da16d4008803d004a0114020825f08d2100415683e30c921c8c0aa85a0808b0f4c2da8001089e0f642188469055a0a3c1f1864904c601140bc84cf0116131a022c41f0c46133201ec01107a616d4007801d007a0114075866500aa192c02e86ed0c7205c4133853880bb184414782ad059e10a429a405587a616d4075866506ea015433e8639023205c42d783c905ce123c36e8373059609e417440558b5a0214060404587a616d402287050cca0ebc25e404587a616d426480ed0dda199406d84a5021a132a01ec011001e009625c813d0682004e399872280230f4c2da83ed0002113c007801d0022009412f846904220ab43248013008200c6200856c8027083400984be804b0f4c2da83ed0002113c1a184b901d6010406d817108321642008c3d30b6a00740078025006200f42b080eb0c96158c31c801102e2099a01ec025073e02b43258723029e05240a58171037a11b428a4031803a003c0128013095d009625c85650aee179c391814f0292052c0b881bd08da145a009c39f096d00462b386630a19003e00e809b00620dd4008800d001e004c12f8081004a00f41508477051e0bf418282ad03d6186201ec25f007a02e40bb8405055a0a3c1f182630b4617242d3403d84be0dd4292852b01da00f415682cb057e175c19f811900870f2416182e6807b0a3c1f18262804b097c106838d0122143c1508477051e18c417e82ad0461004e00e80310022003c004800d007a) (ReplayFast.packedGroup 6 0x15bc128800b008e0bec37e4047820a08ec063870b05e6011c387404b816201c2023c0b1008d00f601e800f011500f602c8553001e14ec014856f0096139400581050dfa082423e86fd06fe00642c485810e1e1b0401e807a80970414007853b0ade1074063802909ca002c0258295009a028c28c83d90b160adc031404d82d2178c034816d015e01c2025c02909ca002c1d0401b87ca1bac0cc801b04b50126177833900bd00de00c8233043a00dc33d8039015500de1198019043a086c194803705be013402480e500fa0ff2023c2a90bc601c40b4816d00d1003e02c800f05fe08cc10e821b055a0974194828d0c86117c22b824d054a068a007c00f00b209bc2498221055a11e422d85bf0ade009c272802f80161a92007c56500b200bc007804b009e01d41a480470a2d013e27f82ff0ab6026c00c8349008e103c09f852680970164017800f0ade154c03a809b069216241a2858102f2161c28b81ab050500f60a78114805f003c07d80e3005e06140c3807a805f19cc07d80e303d2026c034802d022605ac30d400f807a003c017804f0a96026c03a804b0a0d013e2a1802f805e00442ac804f001e00bc008803d013601d4025850a809f00bc008855a805f041401e809b0476006438582f3081e0f041db83110906074c059400f803200bc082854d0032003c2ae402f805e00f411d809b00320044385840f05e60f041db82fd06220c5c2ae81bd0136006402780550b1e13e428e800d0e11015604d804f037a006402a800d09e21c242894055837a006429184fd017205140b8813100e100f601e81050aa6003c2a4403d8a9200f40088552807b00f402c856f01361b8c0ca806903fa01541f383cb05e61594371819500d200b400680b50106102414a84948107199c0a7860680e70234373403d807a01cc04182ff0a2e16642a582b70ced020e00c859480e7016403a851680b300642bf403d8b2200f417f84ef0a4e0c942d2403d803215aa017c0190a8d0076013802e8033192c1d780190536007200cc059007a006401380728033020c0428059070a006414f82eb0c6d0216052808383be00f2037c2a3075a0e2a01ec5650b12145c041803d00b2124c00c82ad0c7a09a411c862f00de19140de8318810702242a9403d807a143401e80890a9e158c2b3817d02de157c04780a7095d01be0bb84810c1a0f5201ec089033e016424982ad04de0884134816f007a154c041850f0a32146c28a867103da128c037844100160212041c5810b1205dc008805904de0ea40b78269004e095c37e83a30936092424c403d80b205bc24982c9057a09bc1348349053a0cfc13f802706de00f408c8553002217dc283401d803a020a047c6390c2a1092044c35300b102161108237040e0a54322406d81f201b2039c15d02c605340a48073022e03dc09780e1034101660b7805881070dd426182a108ee0a3c0b083bd057a1b340fd809880b3029c02c407f818a01fc0fb81ee80b315bc39b8058810312c4002854280f312b403c407b80f603ec33980e303d2067420881b7007501ee07d80890ce619a407140798952150202cc05909e501ce0b1849d029101661d7805901aa192c0398067029a135c0de853b0b1201e428b407380e601642c4834b0c960d24063807b0a3e149c28485370ce2029c253407b82fa0f74212848700f60374331811901ce0e1409c82ad042e19ac30b407b82fa0d14212807b0b2e18e4262407b86ea109433180e701ba0464243817d0692191c38881bd029e034c30083bb07720f141ca82ad051e0a64130862f06de09fc10c407982fa11b2039c05900b700442a4405980b2154c1c282bd00b6056c14e832080b7154c02c81e302fe062c02d816f069a01b6307838e80d3080408f862c80b30ebc02d805909e61594039834902de0e143258517055a0f74243807900da01a203cc571091a1692034c0690b1101ce325816f070a0ab42cf85310b6205ec036871b0a7901662a9805b09e61594039837f070a177414e82c905e60e14156864b0a2e162437e805900d101ce1c285dd02560d32036c66d00520a5439384e480d305ec38d853a80c705ec03c405b868a154c031805b09e601a429d8565070a078c15681710e3501a6033856480b7016c031c5e70a2d016e2a48105075e0d04398823509a20d9c2d9405989720d9c260858680af002c1f84055866a024a023c3230311010613881da807b0bb42e64037867a015a017c30d035d008600386a28023031c0084019857a01a200ac0b90179004e38384788023010402c801300120034008813d002a0084017801905420d1c0ec806e805f0024002872c8043002400685c900320d1c01384e68027010402a8011802a0044031800901010046017801100260054010806700b60034004820d00e600640138477060a0a841478375054e057c1de80b705ea01c417081b5028e0282010c015006e008401b8013031900be2b2803d002a00bc0048085004e05bc176402f873e00ba01ec015005e00dc01384e100120e7a017c07b002a004c2ba802709c60024017816f0ad900be12883d1044209ba008c5650a2e01b402c8015002200f200cc02709b9004602080ed00ce0d74009802f0012056422683ef0022057c1538375016e0064150828f00e21254156814f039e12ec08584bc803303b406a85730ae2)) (q (ReplayFast.packedGroup 6 0x7542f9805d03390026082801b001e178c036400580b6002400c8011002e058c2ed815f00ce0d140a481c902e2002c2bb856f0a76160400284b9004e041c27981570302097c2c480150a2d001600380050c71002e00b80090bb607240b18149068a019c0af8375003200442e780b7022e0bd42e08201052a15dc2b784e5001616041128047085a18bc1da825d06f60daa00bc0090056159401283450692002406380170b02089437e801d0043009c279401d8032035401f821100520074225844f0a761624218848507c205e41d186650b8e17f41c880f101de07040df82b9078d005e0128021002d00262bf8031004a00242ed81c902c605240af802d004e045c100813502420142016c163029205c41a285db0392122c0af8581011e058c25c802d020e059c0d98109007500c62bb8009068a009406385810dfa089414b82130db6145c29f8588801315942bf8009004a04f400d84b9000e00be1d083490e19005e1a2858080130d242bb8345002e00942bf858100121622012c0110add005e2bb8017068a009c008856f0b02008618e84e4802f15dc1a2813d01aa005c00ec01d024e028401481cc803b0f240218373075609ac194837c802f00442b7857f09e613940058034802300441a5854880270074000400f86a60002006c013000100260bc8351088e10bc22e844b0062171a002c3e1001d00062a484f300120644004800100ce0024006853b000a005c15d8588802f02e412f82ab0809003601580018afe13cc000800903221622000c001001200160c785168003002400082b7001a078c0b8871b0a76072c245814f001a1b3c2de82fd01ce010408f80e080030004012801f001100062bf84f3000200240c7825f056a145a000c001002e0024002801f0965005e0048001002e020400fc5e103c605fc0294017800200240c8800509720d0c32182750796078c0bf85e1031e007c1198069005219ec0fe81c506720c2402040018aee00242f081e302fe0004080804e8003002400b818f0ad6143c000848903c605c40c8834d02b6047c30583c5006e15ca00bc0090322063c321827507961ac428b857f068e06441ee8017083614ec24581cb029e196406783690c09005e17f86cf0b11003e222844f0cb500262a484f30aca008406f800f002e002401c820d005d00e603b8020805f0d1c150847703e60e6c147830500720b82004c02101be003c1068009005e097c2bf80290b1217ec29d4009801e08340178021002e0d0c00783470012012426986e30012138427484e309ce01cc0aa806a8093138427484e30712139a010c02109e500c624281bd009500862b28031001e00842b783dd083610cc36f86fb069e08941a683b308f500c600780210afe00d42b740218aca0f7420d84330dbe008200bc031072600c4276800f006212bc00b855f0002012200bc031001e12bc12f8401002d00c601284f3001e01340008031009212e2018c25f068e0d0401884b0809b003c000804d048e012425d404d848e15c425d825f08020d0c2c14037856e0e52017c34707920d0c043818306660b740eb86a907561b42007c00f0ac9005e1a18562801f15240078577003600841b384b8801f005c2bb8059003613942b780290a7601d400740178aee01342b78059083a005c00483cf0b7e00bc1a084b90456160200bc4bb09ea00dc37d400f8a2e005c007404d803615da00bc35f002d00ae00c8576803b0074092804d0c0500762b2805700260064092833b0c061bc40b880e7003a009c34d854509be0024341814f02aa01542bc401d8026180c073833b02e204943788057003200ac00e85450d06053c0aa85790682015602a860a80af0cec301817101ce009c2a484e500121a0c0aa86fb08c600f604f856e803b004c092801d068e0d0c013810f03fa07fc1ba803c80ab10f41d8806e80270d4c009405382be01a2027c15f0401004e2bf85770a9204943018013009b0f241ad860a80270cec0b88125005614ec026869b0c160f142c482b300260e52026c2ff09720014144858880970acc21c4023836e1acc0818023012a0bc41224049889e111418d4033800600ca023c29106ca0a4a01ec0b70b8500ce114847a802f0f9416c819905f1003e00880330aae003c019801706ce014a007c033027a003c25e4033808e00cc00b834302aa00f41c38550808f00cc00b83470aa900ce01e83670df600f4002805901ea00cc0aa83830dc206f4232847308fe195c1c08221077e08741568625077500ce00b8021868e161a00bc0110ade04f4007802100f2005c02c834107be1552010c0590ade107437c80178aa600f40028629083610cc238856f06c2054c00283cf07d600042228581000a03d411586090042005c1ab803307f604b201ec13d001e12e201bc25100ad006e2b2800f807a0d2c02d803d0696003c29d801b0aa5007e11980190d8a011c10d401b807a08cc10e821b0652007c11d801b042a0b54105401b803600ac119821d04360ca41a1803700c20a94058804b0bc61acc062806903a602a201bc01b047600ac119821d04360ca41a38343045e09ec2f683fd0d7203fc0dc806500fe065c0e380a8803f00f41a3801f006d00f62b7803d00920164008804d013a0e82026c02905150126007853a808f0ca433d833d009100f602c803d0aa6003c29d802909ca) (q (ReplayFast.packedGroup 2 0x13cc1a985770012003400985490322063c2c48517057600cc02281930b01001e0028001004100160028552800300fc000800b007e00040048007001e19742bb400f803200bc2bf400b869615ba004c0050aa612e4004801f00250026004834b068a008c339812300da0d2407d80e30dde01a40b5861b0226) (ReplayFast.packedGroup 1 0x24002800109e60d4c2bb8603000e1394001800b01fa16041a5803c8017001c27280050002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12518 : (runProg 5 (evenMask 217) (s12518,get4 s12518 0) p12518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h73 h74 h85 h101 h114 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u54 := (R u53 (R u49 (R u37 Z2687 37) 49) 53)
  have u55 := (R u53 (R u49 (R u37 Z2693 37) 49) 53)
  have u61 := (R u53 (R u49 (R u37 Z2698 37) 49) 53)
  have u16 := (R (R (R (R Z6473 u21 21) u54 54) u85 85) u118 118)
  have u80 := (R (R (R (R Z6474 u21 21) u54 54) u85 85) u118 118)
  have u64 := (R (R (R (R Z6475 u21 21) u54 54) u85 85) u118 118)
  have u128 := (R (R (R (R Z6476 u21 21) u54 54) u85 85) u118 118)
  have u119 := (R (R (R (R (R Z7678 u21 21) u54 54) u55 55) u85 85) u118 118)
  have u125 := (R (R (R (R (R Z7681 u21 21) u54 54) u61 61) u85 85) u118 118)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have good : Claims4 f s12518 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3424,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z559 u67 67) u73 73),(R u112 Z2074 112),Z3852,(R (R Z559 u67 67) u73 73)⟩,⟨Z1022,(R Z2318 u61 61),(R (R Z7158 u54 54) u118 118),Z1022⟩,⟨Z1389,(R (R Z2968 u50 50) u57 57),(R (R (R (R Z7673 u21 21) u54 54) u85 85) u118 118),Z1389⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1818,Z3501,(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z644 u5 5) u9 9),(R u74 Z2171 74),Z6721,(R (R Z644 u5 5) u9 9)⟩,⟨(R u119 Z1184 119),(R u48 Z2409 48),Z7353,(R u119 Z1184 119)⟩,⟨Z1411,Z3052,Z7756,Z1411⟩⟩,⟨⟨Z310,Z1859,Z3633,Z310⟩,⟨(R Z773 u80 80),Z2219,Z6830,(R Z773 u80 80)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u114 (R u113 Z2550 113) 114),Z7491,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1478,(R u125 Z3190 125),Z1478,Z1478⟩⟩,⟨⟨(R Z403 u80 80),(R u119 Z2009 119),Z3703,(R Z403 u80 80)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z2240,(R (R Z6975 u21 21) u85 85),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1340,(R u114 Z2670 114),(R (R Z7634 u21 21) u85 85),Z1340⟩,⟨(R u32 Z1579 32),Z3328,(R u32 Z1579 32),(R u32 Z1579 32)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1737 u33 33) u50 50),Z3439,(R u1 Z41 1)⟩,⟨Z565,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3857,Z565⟩,⟨Z1029,(R Z2343 u101 101),(R (R Z7315 u54 54) u118 118),Z1029⟩,⟨Z1396,(R u114 Z2990 114),(R (R (R (R Z7680 u21 21) u54 54) u85 85) u118 118),Z1396⟩⟩,⟨⟨(R u69 (R u65 Z225 65) 69),Z1828,Z3528,(R u69 (R u65 Z225 65) 69)⟩,⟨(R Z667 u73 73),(R u74 Z2181 74),Z6793,(R Z667 u73 73)⟩,⟨(R u32 Z1203 32),(R u112 Z2432 112),Z7359,(R u32 Z1203 32)⟩,⟨(R u96 Z1440 96),(R Z3099 u128 128),(R (R Z7782 u54 54) u118 118),(R u96 Z1440 96)⟩⟩,⟨⟨(R u69 Z330 69),(R u53 (R u37 Z1874 37) 53),Z3644,(R u69 Z330 69)⟩,⟨Z894,Z2226,Z6850,Z894⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R u114 (R u113 Z2557 113) 114),(R (R (R (R Z7507 u21 21) u54 54) u85 85) u118 118),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u125 Z1505 125),(R u125 (R u119 Z3248 119) 125),(R u125 Z1505 125),(R u125 Z1505 125)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R u119 Z2022 119),Z3756,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z990,(R u112 Z2269 112),(R (R Z6980 u21 21) u85 85),Z990⟩,⟨(R u74 Z1349 74),(R u119 Z2833 119),(R (R Z7643 u21 21) u85 85),(R u74 Z1349 74)⟩,⟨(R u96 Z1603 96),Z3339,(R u96 Z1603 96),(R u96 Z1603 96)⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3455,Z158⟩,⟨(R u74 Z595 74),(R (R (R Z2134 u73 73) u97 97) u121 121),Z3880,(R u74 Z595 74)⟩,⟨(R (R Z1119 u21 21) u54 54),(R u112 Z2375 112),(R (R Z7334 u21 21) u85 85),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1401,(R (R Z3021 u51 51) u57 57),(R (R Z7692 u54 54) u118 118),Z1401⟩⟩,⟨⟨Z261,Z1847,Z3559,Z261⟩,⟨(R u74 Z704 74),Z2200,(R (R Z6819 u21 21) u85 85),(R u74 Z704 74)⟩,⟨(R u96 Z1232 96),(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z7383 u54 54) u118 118),(R u96 Z1232 96)⟩,⟨(R u96 Z1450 96),(R u125 Z3134 125),(R (R Z7835 u54 54) u118 118),(R u96 Z1450 96)⟩⟩,⟨⟨(R Z351 u67 67),(R u37 Z1931 37),Z3660,(R Z351 u67 67)⟩,⟨(R (R Z908 u17 17) u50 50),Z2230,(R (R Z6876 u54 54) u118 118),(R (R Z908 u17 17) u50 50)⟩,⟨Z1309,Z2648,(R (R Z7572 u21 21) u85 85),Z1309⟩,⟨(R u32 Z1533 32),Z3318,(R u32 Z1533 32),(R u32 Z1533 32)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R u48 Z2048 48),Z3799,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z998,(R u112 Z2279 112),(R (R Z7111 u21 21) u85 85),Z998⟩,⟨Z1360,(R u119 (R Z2838 u115 115) 119),(R (R Z7649 u21 21) u85 85),Z1360⟩,⟨(R u96 Z1607 96),Z3359,(R u96 Z1607 96),(R u96 Z1607 96)⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),(R (R Z1812 u97 97) u115 115),Z3493,(R Z165 u3 3)⟩,⟨(R Z616 u80 80),(R u74 Z2166 74),Z5677,(R Z616 u80 80)⟩,⟨Z1148,(R u112 Z2386 112),(R (R Z7340 u21 21) u85 85),Z1148⟩,⟨Z1406,(R (R Z3046 u115 115) u121 121),(R (R Z7725 u54 54) u118 118),Z1406⟩⟩,⟨⟨(R u69 Z275 69),Z1852,Z3613,(R u69 Z275 69)⟩,⟨Z735,Z2206,(R (R (R (R Z6824 u21 21) u54 54) u85 85) u118 118),Z735⟩,⟨(R u96 Z1245 96),(R u112 Z2477 112),(R (R Z7390 u54 54) u118 118),(R u96 Z1245 96)⟩,⟨(R u96 Z1457 96),(R u125 (R (R Z3153 u117 117) u121 121) 125),(R u96 Z1457 96),(R u96 Z1457 96)⟩⟩,⟨⟨Z386,(R (R Z1974 u101 101) u118 118),Z3670,Z386⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2235,Z6949,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u74 Z1336 74),(R (R Z2652 u50 50) u51 51),(R (R Z7583 u54 54) u118 118),(R u74 Z1336 74)⟩,⟨(R u96 Z1557 96),Z3323,(R u96 Z1557 96),(R u96 Z1557 96)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R u112 Z2064 112),Z3842,(R (R Z536 u3 3) u9 9)⟩,⟨Z1017,(R u112 Z2286 112),Z7121,Z1017⟩,⟨Z1375,(R u119 Z2872 119),(R (R Z7657 u21 21) u85 85),Z1375⟩,⟨(R u96 Z1644 96),Z3388,(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1723,Z3427,(R u1 Z36 1)⟩,⟨(R (R Z560 u67 67) u73 73),(R u112 Z2076 112),Z3854,(R (R Z560 u67 67) u73 73)⟩,⟨Z1023,(R u125 Z2327 125),Z7161,Z1023⟩,⟨Z1390,(R (R Z2970 u50 50) u57 57),(R (R Z7675 u21 21) u85 85),Z1390⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1819,Z3503,(R (R Z191 u66 66) u67 67)⟩,⟨(R u69 Z646 69),(R u74 Z2172 74),(R (R Z6767 u21 21) u85 85),(R u69 Z646 69)⟩,⟨(R u119 Z1192 119),(R u112 Z2428 112),Z7355,(R u119 Z1192 119)⟩,⟨Z1412,Z3054,Z7757,Z1412⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z1863,Z3639,(R (R Z322 u3 3) u5 5)⟩,⟨(R Z774 u80 80),Z2223,Z6833,(R Z774 u80 80)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u114 (R u113 Z2551 113) 114),(R (R Z7502 u21 21) u85 85),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z1490 u21 21) u61 61),(R (R Z3210 u118 118) u128 128),(R (R Z1490 u21 21) u61 61),(R (R Z1490 u21 21) u61 61)⟩⟩,⟨⟨(R Z405 u80 80),Z2010,Z3704,(R Z405 u80 80)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u48 Z2247 48),(R (R Z6976 u21 21) u85 85),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u74 Z1341 74),Z2673,(R (R Z7637 u21 21) u85 85),(R u74 Z1341 74)⟩,⟨(R u96 Z1599 96),Z3333,(R u96 Z1599 96),(R u96 Z1599 96)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1760 u66 66) u97 97),Z3445,(R u1 Z42 1)⟩,⟨(R (R Z591 u10 10) u16 16),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3866,(R (R Z591 u10 10) u16 16)⟩,⟨Z1034,(R u48 Z2349 48),(R (R Z7327 u54 54) u118 118),Z1034⟩,⟨Z1397,(R Z2995 u121 121),(R (R Z7685 u21 21) u85 85),Z1397⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1834,Z3536,(R u69 (R u65 Z231 65) 69)⟩,⟨Z671,Z2183,Z6796,Z671⟩,⟨(R u32 Z1215 32),(R u112 Z2434 112),Z7360,(R u32 Z1215 32)⟩,⟨(R u96 Z1444 96),(R Z3101 u128 128),Z7784,(R u96 Z1444 96)⟩⟩,⟨⟨(R u69 Z341 69),(R u53 (R u37 Z1879 37) 53),Z3647,(R u69 Z341 69)⟩,⟨Z897,Z2227,Z6854,Z897⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R u114 (R u113 Z2558 113) 114),(R (R Z7517 u54 54) u118 118),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u125 Z1511 125),(R u125 (R u119 Z3251 119) 125),(R u125 Z1511 125),(R u125 Z1511 125)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z2025 u101 101),Z3758,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z992,(R u112 Z2273 112),(R (R Z7083 u21 21) u85 85),Z992⟩,⟨(R u74 Z1350 74),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R (R Z7645 u21 21) u85 85),(R u74 Z1350 74)⟩,⟨(R u96 Z1604 96),Z3351,(R u96 Z1604 96),(R u96 Z1604 96)⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3460,Z159⟩,⟨Z600,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3881,Z600⟩,⟨Z1133,(R u112 Z2376 112),(R (R Z7336 u21 21) u85 85),Z1133⟩,⟨Z1402,(R (R Z3023 u51 51) u57 57),Z7694,Z1402⟩⟩,⟨⟨Z263,Z1848,Z3560,Z263⟩,⟨(R u74 Z716 74),Z2203,(R (R Z6820 u21 21) u85 85),(R u74 Z716 74)⟩,⟨(R u96 Z1236 96),(R u112 Z2472 112),Z7385,(R u96 Z1236 96)⟩,⟨(R u96 Z1451 96),(R u125 Z3141 125),(R (R Z7846 u54 54) u118 118),(R u96 Z1451 96)⟩⟩,⟨⟨Z354,Z1963,Z3661,Z354⟩,⟨(R (R Z930 u66 66) u81 81),Z2231,(R (R Z6920 u21 21) u85 85),(R (R Z930 u66 66) u81 81)⟩,⟨Z1312,(R (R Z2649 u50 50) u51 51),(R (R (R (R Z7573 u21 21) u54 54) u85 85) u118 118),Z1312⟩,⟨(R u96 Z1546 96),Z3319,(R u96 Z1546 96),(R u96 Z1546 96)⟩⟩,⟨⟨Z512,(R u48 Z2050 48),Z3800,Z512⟩,⟨Z999,(R u112 Z2280 112),(R (R (R (R Z7113 u21 21) u54 54) u85 85) u118 118),Z999⟩,⟨Z1362,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z7650 u21 21) u85 85),Z1362⟩,⟨(R u96 Z1608 96),Z3372,(R u96 Z1608 96),(R u96 Z1608 96)⟩⟩⟩,⟨⟨⟨Z187,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3495,Z187⟩,⟨Z618,Z2167,Z5684,Z618⟩,⟨Z1154,(R u112 Z2387 112),(R (R Z7341 u21 21) u85 85),Z1154⟩,⟨Z1408,(R (R Z3047 u115 115) u121 121),Z7735,Z1408⟩⟩,⟨⟨(R u69 Z276 69),Z1853,Z3614,(R u69 Z276 69)⟩,⟨(R Z749 u16 16),Z2209,(R (R Z6826 u21 21) u85 85),(R Z749 u16 16)⟩,⟨(R u96 Z1247 96),(R u112 Z2478 112),(R (R (R (R Z7429 u21 21) u54 54) u85 85) u118 118),(R u96 Z1247 96)⟩,⟨(R u96 Z1458 96),(R u125 (R (R Z3156 u117 117) u121 121) 125),(R u96 Z1458 96),(R u96 Z1458 96)⟩⟩,⟨⟨Z391,(R (R Z1975 u101 101) u118 118),Z3697,Z391⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z2236,(R (R Z6971 u21 21) u85 85),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1337,(R u114 Z2667 114),(R (R Z7592 u54 54) u118 118),Z1337⟩,⟨(R u96 Z1558 96),Z3325,(R u96 Z1558 96),(R u96 Z1558 96)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R u112 Z2065 112),Z3847,(R (R Z538 u3 3) u9 9)⟩,⟨Z1018,(R u112 Z2287 112),Z7126,Z1018⟩,⟨Z1376,(R u119 Z2876 119),(R (R Z7658 u21 21) u85 85),Z1376⟩,⟨(R u96 Z1648 96),Z3394,(R u96 Z1648 96),(R u96 Z1648 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z1735 u33 33) u50 50),Z3430,(R u1 Z38 1)⟩,⟨(R (R Z562 u67 67) u73 73),Z2083,Z3855,(R (R Z562 u67 67) u73 73)⟩,⟨Z1025,(R u125 Z2333 125),(R (R Z7164 u54 54) u118 118),Z1025⟩,⟨Z1394,(R u114 Z2986 114),(R (R Z7676 u21 21) u85 85),Z1394⟩⟩,⟨⟨(R Z192 u67 67),Z1821,Z3505,(R Z192 u67 67)⟩,⟨(R u69 Z658 69),(R u74 Z2177 74),Z6770,(R u69 Z658 69)⟩,⟨(R u119 Z1193 119),(R u112 Z2429 112),Z7356,(R u119 Z1193 119)⟩,⟨(R u32 Z1425 32),Z3080,(R (R Z7761 u54 54) u118 118),(R u32 Z1425 32)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z1865,Z3641,(R (R Z326 u3 3) u5 5)⟩,⟨(R Z775 u80 80),Z2224,(R (R Z6834 u54 54) u118 118),(R Z775 u80 80)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u114 (R u113 Z2552 113) 114),(R (R Z7503 u21 21) u85 85),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u125 Z1499 125),Z3211,(R u125 Z1499 125),(R u125 Z1499 125)⟩⟩,⟨⟨(R u74 Z498 74),(R u119 Z2020 119),Z3706,(R u74 Z498 74)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u48 Z2253 48),(R (R (R (R Z6977 u21 21) u54 54) u85 85) u118 118),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u74 Z1343 74),(R Z2679 u115 115),(R (R (R (R Z7638 u21 21) u54 54) u85 85) u118 118),(R u74 Z1343 74)⟩,⟨(R u96 Z1600 96),Z3335,(R u96 Z1600 96),(R u96 Z1600 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1765,Z3446,(R u1 Z45 1)⟩,⟨(R u74 Z593 74),(R (R (R Z2109 u9 9) u33 33) u57 57),Z3868,(R u74 Z593 74)⟩,⟨Z1037,(R u48 Z2360 48),(R (R Z7332 u21 21) u85 85),Z1037⟩,⟨Z1398,Z2999,Z7688,Z1398⟩⟩,⟨⟨(R (R (R u69 Z244 69) u85 85) u101 101),Z1844,Z3553,(R (R (R u69 Z244 69) u85 85) u101 101)⟩,⟨(R (R Z697 u10 10) u16 16),Z2189,Z6808,(R (R Z697 u10 10) u16 16)⟩,⟨(R u32 Z1221 32),(R u112 Z2436 112),Z7364,(R u32 Z1221 32)⟩,⟨(R u96 Z1445 96),(R Z3103 u128 128),Z7785,(R u96 Z1445 96)⟩⟩,⟨⟨(R u69 Z342 69),(R u37 (R (R Z1893 u5 5) u33 33) 37),Z3649,(R u69 Z342 69)⟩,⟨(R (R Z906 u17 17) u50 50),Z2228,Z6871,(R (R Z906 u17 17) u50 50)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R u114 Z2574 114) u118 118),(R (R Z7547 u54 54) u118 118),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R Z1513 u85 85),(R u125 (R u119 Z3252 119) 125),(R Z1513 u85 85),(R Z1513 u85 85)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z2030,Z3762,(R u74 (R Z508 u73 73) 74)⟩,⟨Z993,(R u112 Z2274 112),(R (R Z7107 u21 21) u85 85),Z993⟩,⟨(R u74 Z1352 74),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R Z7646 u21 21) u85 85),(R u74 Z1352 74)⟩,⟨(R u96 Z1605 96),Z3352,(R u96 Z1605 96),(R u96 Z1605 96)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R (R Z1791 u3 3) u33 33) u51 51),Z3488,(R Z162 u3 3)⟩,⟨(R u74 Z605 74),Z2136,Z3885,(R u74 Z605 74)⟩,⟨Z1138,(R u112 Z2377 112),(R (R Z7337 u21 21) u85 85),Z1138⟩,⟨Z1403,(R (R Z3025 u51 51) u57 57),(R (R Z7713 u54 54) u118 118),Z1403⟩⟩,⟨⟨(R Z269 u5 5),Z1850,Z3561,(R Z269 u5 5)⟩,⟨Z717,Z2204,(R (R Z6822 u21 21) u85 85),Z717⟩,⟨(R u96 Z1241 96),(R u112 Z2473 112),Z7386,(R u96 Z1241 96)⟩,⟨(R u96 Z1452 96),(R u125 Z3147 125),(R u96 Z1452 96),(R u96 Z1452 96)⟩⟩,⟨⟨(R Z379 u16 16),Z1968,Z3663,(R Z379 u16 16)⟩,⟨Z936,Z2232,Z6923,Z936⟩,⟨Z1316,(R (R Z2650 u50 50) u51 51),(R (R Z7575 u21 21) u85 85),Z1316⟩,⟨(R u96 Z1547 96),Z3320,(R u96 Z1547 96),(R u96 Z1547 96)⟩⟩,⟨⟨Z531,(R u112 Z2058 112),Z3823,Z531⟩,⟨Z1005,(R u112 Z2281 112),(R (R Z7115 u21 21) u85 85),Z1005⟩,⟨Z1371,Z2840,(R (R Z7654 u21 21) u85 85),Z1371⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z3384,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R Z1815 u67 67) u97 97) u115 115),Z3496,(R (R Z188 u66 66) u67 67)⟩,⟨Z634,Z2168,Z6717,Z634⟩,⟨(R (R Z1172 u21 21) u55 55),(R u112 Z2388 112),Z7346,(R (R Z1172 u21 21) u55 55)⟩,⟨Z1409,(R (R Z3049 u115 115) u121 121),Z7738,Z1409⟩⟩,⟨⟨Z288,Z1854,Z3620,Z288⟩,⟨(R Z771 u80 80),Z2217,(R (R Z6827 u21 21) u85 85),(R Z771 u80 80)⟩,⟨Z1254,(R u112 Z2481 112),(R (R Z7474 u54 54) u118 118),Z1254⟩,⟨Z1466,(R u125 (R (R Z3157 u117 117) u121 121) 125),Z1466,Z1466⟩⟩,⟨⟨Z392,Z1977,Z3699,Z392⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z2237,(R (R Z6972 u21 21) u85 85),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1338,(R u114 Z2668 114),(R (R Z7613 u54 54) u118 118),Z1338⟩,⟨(R u96 Z1560 96),Z3326,(R u96 Z1560 96),(R u96 Z1560 96)⟩⟩,⟨⟨Z548,(R u112 Z2070 112),Z3848,Z548⟩,⟨Z1019,Z2295,Z7130,Z1019⟩,⟨Z1380,(R (R Z2892 u118 118) u128 128),(R (R Z7667 u21 21) u85 85),Z1380⟩,⟨(R u96 Z1649 96),Z3395,(R u96 Z1649 96),(R u96 Z1649 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z1736 u33 33) u50 50),Z3434,(R u1 Z39 1)⟩,⟨(R (R Z564 u67 67) u73 73),Z2084,Z3856,(R (R Z564 u67 67) u73 73)⟩,⟨Z1027,(R u125 Z2340 125),(R (R Z7308 u21 21) u85 85),Z1027⟩,⟨Z1395,(R u114 Z2987 114),(R (R (R (R Z7679 u21 21) u54 54) u85 85) u118 118),Z1395⟩⟩,⟨⟨(R u69 (R u65 Z221 65) 69),Z1822,Z3506,(R u69 (R u65 Z221 65) 69)⟩,⟨(R u69 Z659 69),(R u74 Z2180 74),(R (R Z6774 u54 54) u118 118),(R u69 Z659 69)⟩,⟨(R Z1195 u85 85),(R u112 Z2431 112),(R (R Z7357 u54 54) u118 118),(R Z1195 u85 85)⟩,⟨(R u32 Z1430 32),Z3081,Z7766,(R u32 Z1430 32)⟩⟩,⟨⟨(R u69 Z328 69),Z1870,Z3642,(R u69 Z328 69)⟩,⟨Z883,Z2225,Z6846,Z883⟩,⟨Z1281,(R u114 (R u113 Z2556 113) 114),(R (R Z7505 u21 21) u85 85),Z1281⟩,⟨(R u125 Z1502 125),(R (R (R Z3235 u55 55) u61 61) u64 64),(R u125 Z1502 125),(R u125 Z1502 125)⟩⟩,⟨⟨(R u74 Z504 74),Z2021,Z3733,(R u74 Z504 74)⟩,⟨Z989,(R u48 Z2260 48),(R (R Z6979 u21 21) u85 85),Z989⟩,⟨(R u74 Z1347 74),(R u119 Z2823 119),(R (R Z7641 u21 21) u85 85),(R u74 Z1347 74)⟩,⟨(R u96 Z1601 96),Z3337,(R u96 Z1601 96),(R u96 Z1601 96)⟩⟩⟩,⟨⟨⟨Z141,Z1770,Z3447,Z141⟩,⟨(R u74 Z594 74),(R (R (R Z2133 u73 73) u97 97) u121 121),Z3875,(R u74 Z594 74)⟩,⟨Z1041,(R u48 Z2363 48),(R (R Z7333 u21 21) u85 85),Z1041⟩,⟨Z1400,(R (R Z3020 u51 51) u57 57),Z7690,Z1400⟩⟩,⟨⟨Z247,Z1845,Z3555,Z247⟩,⟨(R u74 Z703 74),Z2198,(R (R Z6818 u21 21) u85 85),(R u74 Z703 74)⟩,⟨(R u96 Z1229 96),(R u112 Z2437 112),Z7368,(R u96 Z1229 96)⟩,⟨(R u96 Z1446 96),(R Z3104 u128 128),(R (R Z7789 u54 54) u118 118),(R u96 Z1446 96)⟩⟩,⟨⟨Z346,Z1924,Z3651,Z346⟩,⟨(R (R Z907 u17 17) u50 50),Z2229,Z6872,(R (R Z907 u17 17) u50 50)⟩,⟨Z1307,Z2628,(R (R Z7567 u21 21) u85 85),Z1307⟩,⟨(R u32 Z1521 32),Z3317,(R u32 Z1521 32),(R u32 Z1521 32)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R u48 Z2047 48),Z3794,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z996,(R u112 Z2275 112),(R (R Z7108 u21 21) u85 85),Z996⟩,⟨Z1355,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R (R (R (R Z7647 u21 21) u54 54) u85 85) u118 118),Z1355⟩,⟨(R u96 Z1606 96),Z3357,(R u96 Z1606 96),(R u96 Z1606 96)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z1796,Z3489,(R Z164 u3 3)⟩,⟨(R u74 Z606 74),Z2144,Z5627,(R u74 Z606 74)⟩,⟨(R (R Z1145 u85 85) u118 118),(R u112 Z2378 112),(R (R (R (R Z7338 u21 21) u54 54) u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1404,Z3035,(R (R Z7718 u54 54) u118 118),Z1404⟩⟩,⟨⟨(R Z272 u5 5),Z1851,Z3589,(R Z272 u5 5)⟩,⟨(R Z721 u80 80),Z2205,(R (R Z6823 u21 21) u85 85),(R Z721 u80 80)⟩,⟨(R u96 Z1244 96),(R u112 Z2474 112),(R (R Z7389 u54 54) u118 118),(R u96 Z1244 96)⟩,⟨(R u96 Z1456 96),(R u125 (R (R Z3152 u117 117) u121 121) 125),(R u96 Z1456 96),(R u96 Z1456 96)⟩⟩,⟨⟨Z380,(R (R Z1973 u101 101) u118 118),Z3665,Z380⟩,⟨(R (R Z958 u17 17) u51 51),Z2233,(R (R Z6947 u21 21) u85 85),(R (R Z958 u17 17) u51 51)⟩,⟨Z1335,(R (R Z2651 u50 50) u51 51),(R (R Z7576 u21 21) u85 85),Z1335⟩,⟨(R u96 Z1549 96),Z3321,(R u96 Z1549 96),(R u96 Z1549 96)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R u112 Z2061 112),Z3827,(R (R Z533 u3 3) u9 9)⟩,⟨Z1016,(R u112 Z2285 112),(R (R Z7116 u21 21) u85 85),Z1016⟩,⟨Z1374,(R (R (R Z2864 u54 54) u55 55) u64 64),(R (R (R (R Z7655 u21 21) u54 54) u85 85) u118 118),Z1374⟩,⟨(R u96 Z1643 96),Z3385,(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R (R Z1817 u67 67) u97 97) u115 115),Z3500,(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z640 u5 5) u9 9),(R u74 Z2169 74),(R (R Z6719 u21 21) u85 85),(R (R Z640 u5 5) u9 9)⟩,⟨(R u119 Z1181 119),(R u48 Z2402 48),(R (R Z7348 u54 54) u118 118),(R u119 Z1181 119)⟩,⟨Z1410,(R (R Z3051 u115 115) u121 121),(R (R Z7754 u54 54) u118 118),Z1410⟩⟩,⟨⟨Z300,Z1857,Z3632,Z300⟩,⟨(R Z772 u80 80),Z2218,Z6829,(R Z772 u80 80)⟩,⟨Z1255,(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z7489 u21 21) u85 85),Z1255⟩,⟨Z1472,Z3158,Z1472,Z1472⟩⟩,⟨⟨(R Z401 u80 80),(R u37 Z1990 37),Z3701,(R Z401 u80 80)⟩,⟨Z967,Z2238,(R (R Z6973 u21 21) u85 85),Z967⟩,⟨(R u74 Z1339 74),(R u114 Z2669 114),(R (R Z7633 u21 21) u85 85),(R u74 Z1339 74)⟩,⟨(R u96 Z1561 96),Z3327,(R u96 Z1561 96),(R u96 Z1561 96)⟩⟩,⟨⟨Z557,(R u112 Z2073 112),Z3849,Z557⟩,⟨Z1021,(R u37 Z2313 37),(R (R Z7132 u54 54) u118 118),Z1021⟩,⟨Z1388,Z2946,(R (R (R (R Z7668 u21 21) u54 54) u85 85) u118 118),Z1388⟩,⟨(R u96 Z1652 96),Z3399,(R u96 Z1652 96),(R u96 Z1652 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12518 ok12518)
