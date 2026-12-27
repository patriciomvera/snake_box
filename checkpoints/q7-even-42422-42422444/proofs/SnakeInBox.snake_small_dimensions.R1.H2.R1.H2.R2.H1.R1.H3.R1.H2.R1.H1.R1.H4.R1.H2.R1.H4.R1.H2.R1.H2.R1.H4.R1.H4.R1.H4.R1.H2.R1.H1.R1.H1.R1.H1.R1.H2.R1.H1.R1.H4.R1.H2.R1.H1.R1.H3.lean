import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s24987 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1116978477548462108) (lf 286731) (lf 286731)) (node (lf 1499191) (lf 819749698637578284) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 1126035157578367094) (lf 5973286937) (lf 5973286937)) (node (lf 139104664527037) (lf 111063962533924) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 47832447049751) (lf 1117010363385823267) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091061) (lf 1117002667207360584) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 1044950569250865160) (lf 8523603999) (lf 8523603999)) (node (lf 3162395) (lf 1044950575827714130) (lf 3162395) (lf 3162395))) (node (node (lf 52228882915351) (lf 9297969744653746339864) (lf 52228882915351) (lf 52228882915351)) (node (lf 126458200178887) (lf 134151224066060) (lf 126458200178887) (lf 126458200178887)) (node (lf 8255283307) (lf 1108013059601661964) (lf 8255283307) (lf 8255283307)) (lf 3490127)) (node (node (lf 1523886) (lf 7895963155152276619294) (lf 1523886) (lf 1523886)) (node (lf 14027432137) (lf 1107974029354909722) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 111063962533908) (lf 2023543) (lf 2023543)) (lf 3473789))) (node (node (node (lf 42334217707533) (lf 981877083783626787) (lf 42334217707533) (lf 42334217707533)) (node (lf 1515577) (lf 1080962875072053300) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 111060203978760) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105597) (lf 1126015363751493668) (lf 2105597) (lf 2105597))) (node (node (lf 84628054252200188107210772) (lf 136347898544195) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292319) (lf 1135026961321525338) (lf 12819292319) (lf 12819292319)) (node (lf 1827033) (lf 111060203978764) (lf 1827033) (lf 1827033)) (lf 3162407)) (node (node (lf 270365) (lf 8855148809891132719132) (lf 270365) (lf 270365)) (node (lf 119860593524939) (lf 1157540562485264398) (lf 119860593524939) (lf 119860593524939)) (node (lf 1135039063399170220) (lf 9076491716680959082510) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3440993)) (node (node (lf 11879702671) (lf 7896044219945569435678) (lf 11879702671) (lf 11879702671)) (node (lf 133055538446547) (lf 1157533967026012198) (lf 133055538446547) (lf 133055538446547)) (node (lf 9150697582724241866934) (lf 1107967979624366102) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 783705504496336912))) (node (node (node (lf 113811198828687) (lf 918829986596020270) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622745) (lf 8855337977568157040698) (lf 12416622745) (lf 12416622745)) (node (lf 9224362949183415074970) (lf 891797393312530440) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3547567) (lf 1107996570148585510) (lf 3547567) (lf 3547567))) (node (node (lf 50029859659787) (lf 8043483056850111528976) (lf 50029859659787) (lf 50029859659787)) (node (lf 1548473) (lf 91270269943816) (lf 1548473) (lf 1548473)) (node (lf 194620672196642) (lf 1044919782924828684) (lf 194620672196642) (lf 194620672196642)) (lf 3424565)) (node (node (lf 1324087979945549858) (lf 9297969746852769595420) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1695823) (lf 129753177489428) (lf 1695823) (lf 1695823)) (node (lf 16175177937) (lf 9002758783581515202574) (lf 16175177937) (lf 16175177937)) (lf 3244397)) (node (node (lf 3288703017) (lf 1080950780444147742) (lf 3288703017) (lf 3288703017)) (node (lf 47834326425623) (lf 141300801781830) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854496202495295672) (lf 111061009465370) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 756688304778575896))) (node (node (node (lf 96767761850510) (lf 981894675969933347) (lf 96767761850510) (lf 96767761850510)) (node (lf 4094124085) (lf 9298276008120105762874) (lf 4094124085) (lf 4094124085)) (node (lf 14832853149) (lf 1062940778772611080) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 1044946177512767558) (lf 3490065) (lf 3490065))) (node (node (lf 15944730714125) (lf 1134986279391297552) (lf 15944730714125) (lf 15944730714125)) (node (lf 1745101) (lf 137447611514888) (lf 1745101) (lf 1745101)) (node (lf 62129453998121) (lf 1098969576328445964) (lf 62129453998121) (lf 62129453998121)) (lf 3162439)) (node (node (lf 89462576903014139050622984) (lf 918820094346887196) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 13893165199) (lf 1107974029086474262) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867061) (lf 111060740915220) (lf 68727597867061) (lf 68727597867061)) (lf 3309943)) (node (node (lf 12550856885) (lf 900812292907139112) (lf 12550856885) (lf 12550856885)) (node (lf 122609976533143) (lf 141303083516012) (lf 122609976533143) (lf 122609976533143)) (node (lf 138555311407322) (lf 1062960573069492250) (lf 138555311407322) (lf 138555311407322)) (lf 711654505380560924)))) (node (node (node (node (lf 40133852274697) (lf 819741997224189982) (lf 40133852274697) (lf 40133852274697)) (node (lf 11437512784544570728486) (lf 1135001672554086444) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16711885015) (lf 2416017416) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513899808129212) (lf 1098987168514752548) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118209782161559) (lf 1080983764853276707) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341815) (lf 9150666037728258162766) (lf 4228341815) (lf 4228341815)) (node (lf 14967038159) (lf 1062977062656868360) (lf 14967038159) (lf 14967038159)) (node (lf 3293467) (lf 1126015369120530514) (lf 3293467) (lf 3293467))) (node (node (lf 86441664369572614550765582) (lf 918817895323631640) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729259986953) (lf 725162012908371982) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930605) (lf 111060204027918) (lf 68727060930605) (lf 68727060930605)) (lf 3277139)) (node (node (lf 11068532865974057410596) (lf 6862972508620426952734) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14027399313) (lf 91262015537185) (lf 14027399313) (lf 14027399313)) (node (lf 69826975031351) (lf 1126008766681628692) (lf 69826975031351) (lf 69826975031351)) (lf 3383707))) (node (node (node (lf 9887797121270329483274) (lf 900814488306475052) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8120639543) (lf 9150485880549023481910) (lf 8120639543) (lf 8120639543)) (node (lf 122610245066955) (lf 1098956382188716040) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 1126034055449444388) (lf 3195139) (lf 3195139))) (node (node (lf 101165808427158) (lf 5829855753602429288464) (lf 101165808427158) (lf 101165808427158)) (node (lf 516145) (lf 1135043453995942008) (lf 516145) (lf 516145)) (node (lf 1810649) (lf 1107963581577674764) (lf 1810649) (lf 1810649)) (lf 3309863)) (node (node (lf 1319069) (lf 6641584557038233780252) (lf 1319069) (lf 1319069)) (node (lf 1679437) (lf 1107974028549603342) (lf 1679437) (lf 1679437)) (node (lf 16174932143) (lf 111060204158990) (lf 16174932143) (lf 16174932143)) (lf 3539297)) (node (node (lf 11745419407) (lf 9297996769550045495326) (lf 11745419407) (lf 11745419407)) (node (lf 102762974726248130400632852) (lf 1157540564095877158) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440393833) (lf 909835986446893078) (lf 66528440393833) (lf 66528440393833)) (lf 900799095143686160))) (node (node (node (lf 927837191354318991) (lf 1080959575597277230) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622809) (lf 8043699252721969889338) (lf 16711622809) (lf 16711622809)) (node (lf 6241869901) (lf 1062934181702746120) (lf 6241869901) (lf 6241869901)) (node (lf 3326217) (lf 9002956955159259398182) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897477251082) (lf 7895918111459421437968) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515697) (lf 13557309448) (lf 1515697) (lf 1515697)) (node (lf 16577798375) (lf 91262015537164) (lf 16577798375) (lf 16577798375)) (lf 3473719)) (node (node (lf 100067236446375) (lf 7379535384781250838556) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912858300615) (lf 725164212468531222) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577896691) (lf 7748524301755060109326) (lf 16577896691) (lf 16577896691)) (lf 3441009)) (node (node (lf 7583703081) (lf 8855256902879259574312) (lf 7583703081) (lf 7583703081)) (node (lf 119311441748167) (lf 1157552660871446598) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979451) (lf 1107970178647621658) (lf 69827377979451) (lf 69827377979451)) (lf 819738699561877528))) (node (node (node (lf 114361021759633) (lf 981896874993221667) (lf 114361021759633) (lf 114361021759633)) (node (lf 4094074925) (lf 9150512912042392404040) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 111063962533896) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 1126010970805583942) (lf 3277077) (lf 3277077))) (node (node (lf 51129237069837) (lf 7379400274593406222360) (lf 51129237069837) (lf 51129237069837)) (node (lf 12027664488512367419458) (lf 17247141900) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1621361843598065704) (lf 945864778902454284) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3342663)) (node (node (lf 128105521160359) (lf 8043744272225569259548) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436465225) (lf 88521021095962) (lf 5436465225) (lf 5436465225)) (node (lf 1675407239156768820) (lf 108856349065236) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3449251)) (node (node (lf 12483739828) (lf 8043744278822639026216) (lf 12483739828) (lf 12483739828)) (node (lf 9076798002144061571222) (lf 141304023040122) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 138004951417018) (lf 8560235090792355086362) (lf 138004951417018) (lf 138004951417018)) (lf 783712101566103580)))) (node (node (node (node (lf 1188989886728896521) (lf 981871586225446942) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16577405111) (lf 9150485876150976970798) (lf 16577405111) (lf 16577405111)) (node (lf 14564368537) (lf 115454223941640) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634616894) (lf 127556905664548) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 963870386419859607) (lf 1135026961187029059) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341879) (lf 9298140915524447191126) (lf 8523341879) (lf 8523341879)) (node (lf 778329) (lf 1099008059235991560) (lf 778329) (lf 778329)) (node (lf 3490077) (lf 1126027463748436072) (lf 3490077) (lf 3490077))) (node (node (lf 122606218043535) (lf 6420178592157042720796) (lf 122606218043535) (lf 122606218043535)) (node (lf 14027399367) (lf 88520215789582) (lf 14027399367) (lf 14027399367)) (node (lf 13429788191944845393964) (lf 7748308128972945932302) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3424597)) (node (node (lf 129754989985965) (lf 8043591150937750011934) (lf 129754989985965) (lf 129754989985965)) (node (lf 1522266157712302146) (lf 141300532297764) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 136905775538359) (lf 134153975529492) (lf 136905775538359) (lf 136905775538359)) (lf 3506559))) (node (node (node (lf 43432789811215) (lf 954857684640227372) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825541145) (lf 8855401025763917086774) (lf 3825541145) (lf 3825541145)) (node (lf 138003407855819) (lf 91262015406088) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293443) (lf 8560181054193896308774) (lf 3293443) (lf 3293443))) (node (node (lf 118759605141657) (lf 684626316653428752) (lf 118759605141657) (lf 118759605141657)) (node (lf 1056825) (lf 10804625416) (lf 1056825) (lf 1056825)) (node (lf 1777873) (lf 891795194289242124) (lf 1777873) (lf 1777873)) (lf 3522857)) (node (node (lf 319523) (lf 6862963500321660567580) (lf 319523) (lf 319523)) (node (lf 14027432139) (lf 88520752545812) (lf 14027432139) (lf 14027432139)) (node (lf 131956832059566) (lf 1098956382188896270) (lf 131956832059566) (lf 131956832059566)) (lf 3260771)) (node (node (lf 1433743) (lf 8043699237328807100446) (lf 1433743) (lf 1433743)) (node (lf 14832804051) (lf 1098969579348983846) (lf 14832804051) (lf 14832804051)) (node (lf 136905775456473) (lf 1098989369820086294) (lf 136905775456473) (lf 136905775456473)) (lf 981863889644052496))) (node (node (node (lf 26939175854093) (lf 981883680853491747) (lf 26939175854093) (lf 26939175854093)) (node (lf 1414197357364871227) (lf 9298122885732774887482) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 8389369941) (lf 115454224138248) (lf 8389369941) (lf 8389369941)) (node (lf 3293453) (lf 9076843010646034153510) (lf 3293453) (lf 3293453))) (node (node (lf 120407194837147) (lf 7822230214356251344912) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105521) (lf 141302814277640) (lf 2105521) (lf 2105521)) (node (lf 1892551) (lf 129749620129804) (lf 1892551) (lf 1892551)) (lf 3350935)) (node (node (lf 126456052433063) (lf 8043618171436002656284) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912858267791) (lf 891801246972297238) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846348531) (lf 945866981952339982) (lf 16846348531) (lf 16846348531)) (lf 3539313)) (node (node (lf 11879702673) (lf 8043618178033072422952) (lf 11879702673) (lf 11879702673)) (node (lf 119311441649815) (lf 1157559257941311558) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827243630683) (lf 9002758790178584969242) (lf 69827243630683) (lf 69827243630683)) (lf 927825091357073432))) (node (node (node (lf 46732801187861) (lf 1135019264605519907) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107757) (lf 9298122893429356281928) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 1098987168514752520) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 9076743949046417866822) (lf 3277079) (lf 3277079))) (node (node (lf 103364831715482) (lf 7895918115857467949080) (lf 103364831715482) (lf 103364831715482)) (node (lf 118211393167559) (lf 10804822028) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803241) (lf 1126008766681628684) (lf 136905372803241) (lf 136905372803241)) (lf 3375437)) (node (node (lf 127555698237606) (lf 9150566931048665137180) (lf 127555698237606) (lf 127555698237606)) (node (lf 5436448785) (lf 1157533966220705818) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576181) (lf 135247849357332) (lf 139104664576181) (lf 139104664576181)) (lf 3219847)) (node (node (lf 1482805) (lf 8855419032465845207080) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1157562557281550418) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 891803990382395428) (lf 68727329366077) (lf 68727329366077)) (lf 900805692213452828)))) (node (node (node (node (lf 1812062219) (lf 86869874597918) (lf 1812062219) (lf 1812062219)) (node (lf 16577388711) (lf 9150539922645040398388) (lf 16577388711) (lf 16577388711)) (node (lf 1794139) (lf 693632409685573640) (lf 1794139) (lf 1794139)) (node (lf 1056895) (lf 137452510461988) (lf 1056895) (lf 1056895))) (node (node (lf 13745439023113) (lf 1135039055815114819) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325111) (lf 1117010363788755030) (lf 12819325111) (lf 12819325111)) (node (lf 1056857) (lf 1126034055449444360) (lf 1056857) (lf 1056857)) (node (lf 3227941) (lf 9003074085033454960744) (lf 3227941) (lf 3227941))) (node (node (lf 8191210140627843104910) (lf 7526983236581629083676) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15638077641) (lf 891801246435426318) (lf 15638077641) (lf 15638077641)) (node (lf 139104127393965) (lf 909811796653850638) (lf 139104127393965) (lf 139104127393965)) (lf 3473755)) (node (node (lf 1360113478899384334) (lf 7379535385880762466334) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 133605361377491) (lf 141302814277668) (lf 133605361377491) (lf 133605361377491)) (node (lf 135805189939383) (lf 909811797190721558) (lf 135805189939383) (lf 135805189939383)) (lf 711647908310794256))) (node (node (node (lf 9961593097067841052682) (lf 1116987273641484332) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12416639145) (lf 1116992771602710582) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675210) (lf 129749619998728) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3416479) (lf 945866983562952742) (lf 3416479) (lf 3416479))) (node (node (lf 50029859676187) (lf 6862891436130552741904) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564857) (lf 17247141896) (lf 1564857) (lf 1564857)) (node (lf 1712289) (lf 747682203089190924) (lf 1712289) (lf 1712289)) (lf 3440943)) (node (node (lf 1315079681179164706) (lf 8043564128240474112028) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 130306960629963) (lf 91270269943828) (lf 130306960629963) (lf 130306960629963)) (node (lf 13577380161132188794928) (lf 909818393723715598) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3211625)) (node (node (lf 1450033) (lf 8855419026968287068190) (lf 1450033) (lf 1450033)) (node (lf 16443482325) (lf 1157562554328760358) (lf 16443482325) (lf 16443482325)) (node (lf 9445854497302812360920) (lf 9224416954439885979670) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1134986279256612880))) (node (node (node (lf 82209907356971112272592904) (lf 918836583665786938) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1564859) (lf 9298140900131284402234) (lf 1564859) (lf 1564859)) (node (lf 8389369885) (lf 137447141048328) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 9076897053841562697766) (lf 3375377) (lf 3375377))) (node (node (lf 119857371906203) (lf 9150485859658302554128) (lf 119857371906203) (lf 119857371906203)) (node (lf 680003) (lf 135250735710216) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 891803990382395404) (lf 15503777959) (lf 15503777959)) (lf 3473729)) (node (node (lf 26940786663433) (lf 837755301054070812) (lf 26940786663433) (lf 26940786663433)) (node (lf 122609439694991) (lf 1157540563022135318) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056435) (lf 1126010967047487502) (lf 2056435) (lf 2056435)) (lf 3342709)) (node (node (lf 16174686381) (lf 7896107275837910876200) (lf 16174686381) (lf 16174686381)) (node (lf 135804116164807) (lf 1157562556476244038) (lf 135804116164807) (lf 135804116164807)) (node (lf 13946297033705294348346) (lf 8707755000186771390490) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 1080947480969371672))) (node (node (node (lf 1237015) (lf 1135020364117164099) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 981894678385999944) (lf 12685107357) (lf 12685107357)) (node (lf 6376087583) (lf 129755928952840) (lf 6376087583) (lf 6376087583)) (node (lf 3424537) (lf 9224416980828165046342) (lf 3424537) (lf 3424537))) (node (node (lf 120958896832669) (lf 7895963151853741735960) (lf 120958896832669) (lf 120958896832669)) (node (lf 1035945575865450695) (lf 115459526115340) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1117024664621465768) (lf 134153975529484) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3490125)) (node (node (lf 12483674284) (lf 9298275991627431346204) (lf 12483674284) (lf 12483674284)) (node (lf 14027448525) (lf 1044923634571608090) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982863572) (lf 1062940778772611092) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3375485)) (node (node (lf 11363716797751741415444) (lf 1080956278002286632) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 5973385289) (lf 1157562558757945448) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672121417788) (lf 1062940778772611108) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 981870486713819164))))) (node (node (node (node (node (lf 548875) (lf 1134992876326379548) (lf 548875) (lf 548875)) (node (lf 65425170161687) (lf 8043618180232095678508) (lf 65425170161687) (lf 65425170161687)) (node (lf 8120901657) (lf 1157562559697469558) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513900345131228) (lf 945864778902454308) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1252047977422454807) (lf 1135024762163740707) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12684992669) (lf 1135017065716875336) (lf 12684992669) (lf 12684992669)) (node (lf 14967070935) (lf 1062964968028782600) (lf 14967070935) (lf 14967070935)) (node (lf 3195163) (lf 1062964974337228882) (lf 3195163) (lf 3195163))) (node (node (lf 34636696870927) (lf 819738703521300504) (lf 34636696870927) (lf 34636696870927)) (node (lf 1646665) (lf 141303619682316) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 78067741655054) (lf 1941613) (lf 1941613)) (lf 3162451)) (node (node (lf 1417261) (lf 8043537107742221467678) (lf 1417261) (lf 1417261)) (node (lf 16174948557) (lf 1157560354500165658) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511255) (lf 945864778902454292) (lf 69827109511255) (lf 69827109511255)) (lf 3506557))) (node (node (node (lf 42334217805837) (lf 1080956277062393896) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655861) (lf 1135006070600597556) (lf 3825655861) (lf 3825655861)) (node (lf 138003542139091) (lf 945833992576417800) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105593) (lf 1126027458379579428) (lf 2105593) (lf 2105593))) (node (node (lf 84628054252200188107210760) (lf 138546921832483) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819226783) (lf 9298276037806919712880) (lf 12819226783) (lf 12819226783)) (node (lf 1827025) (lf 945833992576417804) (lf 1827025) (lf 1827025)) (lf 3211559)) (node (node (lf 270361) (lf 9150296715071022415900) (lf 270361) (lf 270361)) (node (lf 13826097355) (lf 1157552657113350158) (lf 13826097355) (lf 13826097355)) (node (lf 138554371571884) (lf 9224065669270903930894) (lf 138554371571884) (lf 138554371571884)) (lf 3473761)) (node (node (lf 1450159) (lf 8043618172535514284062) (lf 1450159) (lf 1450159)) (node (lf 1744981) (lf 111061815795750) (lf 1744981) (lf 1744981)) (node (lf 1117028512710705334) (lf 909818394260586518) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 810727102260609040))) (node (node (node (lf 95668115996815) (lf 927837185984806947) (lf 95668115996815) (lf 95668115996815)) (node (lf 16711622837) (lf 9150485882748046737466) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956382669815962) (lf 111061009383432) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 1126010968658100262) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 702640715162943504) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548465) (lf 141298384551944) (lf 1548465) (lf 1548465)) (node (lf 1990887) (lf 1062934181702746124) (lf 1990887) (lf 1990887)) (lf 3359031)) (node (node (lf 1324087980348203042) (lf 6863008536317934354460) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1504253957957607494) (lf 141303619682324) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 16175177905) (lf 9076545759876487626766) (lf 16175177905) (lf 16175177905)) (lf 3260781)) (node (node (lf 3288702993) (lf 7822230227550390878248) (lf 3288702993) (lf 3288702993)) (node (lf 65426781003799) (lf 945864778902454305) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056315) (lf 945840589646364698) (lf 2056315) (lf 2056315)) (lf 774702703288090648))) (node (node (node (lf 114359947894926) (lf 1080973869248479299) (lf 114359947894926) (lf 114359947894926)) (node (lf 4094124077) (lf 1135009369135480890) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 1098969576328445960) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 1062960576022282310) (lf 3522833) (lf 3522833))) (node (node (lf 33537051025429) (lf 5829873772398985314328) (lf 33537051025429) (lf 33537051025429)) (node (lf 14228750536) (lf 141304022384648) (lf 14228750536) (lf 14228750536)) (node (lf 66527500509225) (lf 1107976775717404684) (lf 66527500509225) (lf 66527500509225)) (lf 3211591)) (node (node (lf 89464347826477860678582308) (lf 8043708243428550230044) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8191291231262545068174) (lf 1157560354231730198) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528305913909) (lf 1125982378402168852) (lf 66528305913909) (lf 66528305913909)) (lf 3342711)) (node (node (lf 16308953269) (lf 918826691416653864) (lf 16308953269) (lf 16308953269)) (node (lf 135804116066455) (lf 141303620386932) (lf 135804116066455) (lf 135804116066455)) (node (lf 138555311407290) (lf 1098989370088521754) (lf 138555311407290) (lf 138555311407290)) (lf 711654507528044572)))) (node (node (node (node (lf 40134926016521) (lf 837756396606275614) (lf 40134926016521) (lf 40134926016521)) (node (lf 11437512784544503480342) (lf 8043618181331607306286) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564384921) (lf 91262015340552) (lf 14564384921) (lf 14564384921)) (node (lf 9445872510601273245884) (lf 1107994367903711268) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 118209782210711) (lf 1117012562409111587) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341791) (lf 1080980467258097748) (lf 4228341791) (lf 4228341791)) (node (lf 14967038111) (lf 1099005860212703240) (lf 14967038111) (lf 14967038111)) (node (lf 3391773) (lf 1062977068965134440) (lf 3391773) (lf 3391773))) (node (node (lf 87421577519247) (lf 1080947481909264408) (lf 87421577519247) (lf 87421577519247)) (node (lf 12101532535098593321030) (lf 1157507577135939598) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 62129722466349) (lf 1107963581577723918) (lf 62129722466349) (lf 62129722466349)) (lf 3293523)) (node (node (lf 11068532865974057410572) (lf 8043564129339985739806) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16174948497) (lf 91270269943844) (lf 16174948497) (lf 16174948497)) (node (lf 1684415537923154006) (lf 115462277578772) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3408255))) (node (node (node (lf 9887797121271134789642) (lf 918828887084204067) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3825639465) (lf 900819989488533558) (lf 3825639465) (lf 3825639465)) (node (lf 138003676356819) (lf 1125977980355592200) (lf 138003676356819) (lf 138003676356819)) (node (lf 3219847) (lf 1126035154961088548) (lf 3219847) (lf 3219847))) (node (node (lf 118757994471574) (lf 6862873421732043227152) (lf 118757994471574) (lf 118757994471574)) (node (lf 499769) (lf 10805583884) (lf 499769) (lf 499769)) (node (lf 1810641) (lf 1125977980355592204) (lf 1810641) (lf 1810641)) (lf 3326247)) (node (node (lf 1319065) (lf 6862945485923151052828) (lf 1319065) (lf 1319065)) (node (lf 1495254456089575501) (lf 1157560353694859278) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 15503843503) (lf 945833992576598030) (lf 15503843503) (lf 15503843503)) (lf 3162467)) (node (node (lf 1433767) (lf 837756400565698590) (lf 1433767) (lf 1433767)) (node (lf 12544308438262711230484) (lf 1044926383820439590) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 66528440393817) (lf 945866982489210902) (lf 66528440393817) (lf 66528440393817)) (lf 918813493921603600))) (node (node (node (lf 113261375897743) (lf 1116988373153112110) (lf 113261375897743) (lf 113261375897743)) (node (lf 1531963) (lf 8043708259921224646714) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 1098962979258581000) (lf 8389369947) (lf 8389369947)) (node (lf 3178765) (lf 9224317884044176670758) (lf 3178765) (lf 3178765))) (node (node (lf 10404369013426366930954) (lf 8043492064049366286352) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1515681) (lf 13557047304) (lf 1515681) (lf 1515681)) (node (lf 15638257863) (lf 108856349065228) (lf 15638257863) (lf 15638257863)) (lf 3522871)) (node (node (lf 1035927981531660455) (lf 7527109337371195686940) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14027448523) (lf 1157509776696098838) (lf 14027448523) (lf 14027448523)) (node (lf 16846332147) (lf 8560181040999756775438) (lf 16846332147) (lf 16846332147)) (lf 3457393)) (node (node (lf 7583703057) (lf 9150404808059149271080) (lf 7583703057) (lf 7583703057)) (node (lf 135804250415315) (lf 1062958370958917665) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732002907) (lf 1125984577425539098) (lf 68727732002907) (lf 68727732002907)) (lf 837753098071392280))) (node (node (node (lf 29139004497941) (lf 1080976068271767587) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074909) (lf 8043744296414825070664) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 945864778902454280) (lf 14832738461) (lf 14832738461)) (node (lf 3293461) (lf 8560235114981610897478) (lf 3293461) (lf 3293461))) (node (node (lf 33537050976269) (lf 8043483061248158040088) (lf 33537050976269) (lf 33537050976269)) (node (lf 1468216364308684866) (lf 88520752545804) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 132506789404873) (lf 1044943972181000204) (lf 132506789404873) (lf 132506789404873)) (lf 3424585)) (node (node (lf 101166882300070) (lf 9298122869240100470812) (lf 101166882300070) (lf 101166882300070)) (node (lf 7583965263) (lf 747686059164614682) (lf 7583965263) (lf 7583965263)) (node (lf 1675405039931916340) (lf 13556285460) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3506553)) (node (node (lf 16241836212) (lf 8855401018067335692328) (lf 16241836212) (lf 16241836212)) (node (lf 9076770979996205891734) (lf 1157552661676752978) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 8707908122574102265882) (lf 2072701) (lf 2072701)) (lf 810733699330375708)))) (node (node (node (node (lf 1188989886728962057) (lf 1116979577059827742) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 101717107859607) (lf 819754096684089396) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 127550328242184) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893577273406) (lf 129755928952868) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 117659959230615) (lf 119855223881763) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228243487) (lf 981902374967394390) (lf 4228243487) (lf 4228243487)) (node (lf 778321) (lf 1108015258624950280) (lf 778321) (lf 778321)) (node (lf 3440927) (lf 1108015264262176876) (lf 3440927) (lf 3440927))) (node (node (lf 7010483411371519295630) (lf 6641539521041959993372) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14564270279) (lf 141296773922830) (lf 14564270279) (lf 14564270279)) (node (lf 139104396091597) (lf 693632410356760590) (lf 139104396091597) (lf 139104396091597)) (lf 3539285)) (node (node (lf 1433647) (lf 6863008537417445982238) (lf 1433647) (lf 1433647)) (node (lf 1522266157846519874) (lf 17248632868) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905775440055) (lf 135253487173652) (lf 136905775440055) (lf 136905775440055)) (lf 3539327))) (node (node (node (lf 43433863553039) (lf 981879282806915107) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639529) (lf 9150548930943806783542) (lf 8120639529) (lf 8120639529)) (node (lf 120410684874907) (lf 13556154376) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 8707755006783841157158) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 5829873768000938803216) (lf 1269787) (lf 1269787)) (node (lf 1056817) (lf 17247076360) (lf 1056817) (lf 1056817)) (node (lf 2105561) (lf 111060740915212) (lf 2105561) (lf 2105561)) (lf 3391789)) (node (node (lf 29140078370853) (lf 8043555121041219354652) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323595) (lf 88521021014036) (lf 130306155323595) (lf 130306155323595)) (node (lf 16107815086) (lf 1107963581577854990) (lf 16107815086) (lf 16107815086)) (lf 3309923)) (node (node (lf 12819226791) (lf 8043708244528061857822) (lf 12819226791) (lf 12819226791)) (node (lf 134705007206611) (lf 1157559255793827878) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641238745) (lf 1107996569074843670) (lf 136905641238745) (lf 136905641238745)) (lf 981863889644314640))) (node (node (node (lf 26939175837705) (lf 1135006070465912884) (lf 26939175837705) (lf 26939175837705)) (node (lf 1548475) (lf 963872583295090746) (lf 1548475) (lf 1548475)) (node (lf 6241820701) (lf 129749620129800) (lf 6241820701) (lf 6241820701)) (node (lf 3162383) (lf 9003074048749571244070) (lf 3162383) (lf 3162383))) (node (node (lf 120409073885339) (lf 819734305474789392) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105505) (lf 129749620105224) (lf 2105505) (lf 2105505)) (node (lf 1892519) (lf 134148203511820) (lf 1892519) (lf 1892519)) (lf 3375425)) (node (node (lf 1384489) (lf 8855274910680699322396) (lf 1384489) (lf 1384489)) (node (lf 13893198023) (lf 1157533965952270358) (lf 13893198023) (lf 13893198023)) (node (lf 16577880275) (lf 1044946173754671118) (lf 16577880275) (lf 16577880275)) (lf 3178869)) (node (node (lf 16174686383) (lf 8855274917277769089064) (lf 16174686383) (lf 16174686383)) (node (lf 122609976631495) (lf 1107994370789785670) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243630651) (lf 9224119719063502241818) (lf 69827243630651) (lf 69827243630651)) (lf 954846689523949592))) (node (node (node (lf 1243039678521868309) (lf 1135019264605519939) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8389107741) (lf 963880279876485192) (lf 8389107741) (lf 8389107741)) (node (lf 6376087639) (lf 1126008766681628680) (lf 6376087639) (lf 6376087639)) (node (lf 3326231) (lf 9224317901636362715206) (lf 3326231) (lf 3326231))) (node (node (lf 120957017759898) (lf 8043492068447412797464) (lf 120957017759898) (lf 120957017759898)) (node (lf 127007486189767) (lf 17247272972) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789159081) (lf 115462277578764) (lf 132506789159081) (lf 132506789159081)) (lf 3391821)) (node (node (lf 1044936280432255142) (lf 9298140883638609985564) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 7583965257) (lf 111061480194074) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028053) (lf 137447141048340) (lf 139104933028053) (lf 139104933028053)) (lf 3244411)) (node (node (lf 33538661720085) (lf 9150566937645734903848) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401685) (lf 1157554862176436328) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419804) (lf 111061814788132) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 918820090991370268)))) (node (node (node (node (lf 15944059559947) (lf 774711499381112872) (lf 15944059559947) (lf 15944059559947)) (node (lf 16577388695) (lf 9298113875234985246772) (lf 16577388695) (lf 16577388695)) (node (lf 67626072694811) (lf 78067741605896) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056893) (lf 1044950569250865188) (lf 1056893) (lf 1056893))) (node (node (lf 31337759285257) (lf 1135043453861691427) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819325103) (lf 9150666044325327929434) (lf 12819325103) (lf 12819325103)) (node (lf 1056849) (lf 1126035154961088520) (lf 1056849) (lf 1056849)) (node (lf 3260709) (lf 9076861061328427384936) (lf 3260709) (lf 3260709))) (node (node (lf 8191210140627843072142) (lf 7600770212876601507868) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15638143177) (lf 1157533965415399438) (lf 15638143177) (lf 15638143177)) (node (lf 138554573168844) (lf 7748326143371455447054) (lf 138554573168844) (lf 138554573168844)) (lf 3318163)) (node (node (lf 1360121175547961358) (lf 7527109338470707314718) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 119861130461395) (lf 134151224066084) (lf 119861130461395) (lf 119861130461395)) (node (lf 1117028513516142806) (lf 747680004066017302) (lf 1117028513516142806) (lf 1117028513516142806)) (lf 756683906732064784))) (node (node (node (lf 9961593105863934074890) (lf 1135001672419213347) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12416639129) (lf 1135007170112225334) (lf 12416639129) (lf 12416639129)) (node (lf 8191345281055680184474) (lf 137447140917256) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3449251) (lf 1044946175365283878) (lf 3449251) (lf 3449251))) (node (node (lf 50029725442059) (lf 7379400270195359711248) (lf 50029725442059) (lf 50029725442059)) (node (lf 1564849) (lf 88520752545800) (lf 1564849) (lf 1564849)) (node (lf 9445732885817342951584) (lf 891797393312530444) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3457327)) (node (node (lf 1315079681447600162) (lf 6862999529118679597084) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 15906513101) (lf 108862456250388) (lf 15906513101) (lf 15906513101)) (node (lf 13577380161131920359472) (lf 7748380186566983991310) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3309929)) (node (node (lf 3288719401) (lf 9150566932148176764958) (lf 3288719401) (lf 3288719401)) (node (lf 1098999269854716114) (lf 111063962533921) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9445854497302812360888) (lf 9224480004834669281302) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 79173293465616))) (node (node (node (lf 82209907429036952849072140) (lf 963872580610506787) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1532059) (lf 981886981804605498) (lf 1532059) (lf 1532059)) (node (lf 14832853205) (lf 891803990382395400) (lf 14832853205) (lf 14832853205)) (node (lf 3408145) (lf 9224471006431507546150) (lf 3408145) (lf 3408145))) (node (node (lf 981886983952629915) (lf 918813497277120528) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14295867593) (lf 141303753916424) (lf 14295867593) (lf 14295867593)) (node (lf 1908841) (lf 111061814788108) (lf 1908841) (lf 1908841)) (lf 3506497)) (node (node (lf 31338833174537) (lf 7822320292945868685340) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893197967) (lf 1044923634303172630) (lf 13893197967) (lf 13893197967)) (node (lf 1990867) (lf 8560235084195285319694) (lf 1990867) (lf 1990867)) (lf 3211639)) (node (node (lf 11879653521) (lf 8043681228427855724584) (lf 11879653521) (lf 11879653521)) (node (lf 118211661586583) (lf 115462278226002) (lf 118211661586583) (lf 118211661586583)) (node (lf 13946306040904549089338) (lf 9224263834251578359834) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 1116976278525206552))) (node (node (node (lf 30238650343447) (lf 1117009263874179139) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091067) (lf 9298239987019668127816) (lf 16980091067) (lf 16980091067)) (node (lf 6376054863) (lf 134153975529480) (lf 6376054863) (lf 6376054863)) (node (lf 3473689) (lf 9003074066341757288518) (lf 3473689) (lf 3473689))) (node (node (lf 1302559) (lf 8043537104443686584344) (lf 1302559) (lf 1302559)) (node (lf 117661570236615) (lf 141301337702412) (lf 117661570236615) (lf 117661570236615)) (node (lf 1080992019110232232) (lf 135253487173644) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3539277)) (node (node (lf 12483674284) (lf 1134992876461064220) (lf 12483674284) (lf 12483674284)) (node (lf 14027448521) (lf 1062938033081122842) (lf 14027448521) (lf 14027448521)) (node (lf 1135043461982863540) (lf 1098969576328445972) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3391869)) (node (node (lf 16443187381) (lf 9298275998224501112872) (lf 16443187381) (lf 16443187381)) (node (lf 8120901717) (lf 1157559260491448428) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792886373586534460) (lf 1098969576328445988) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 981870486714081308))))) (node (node (node (node (node (lf 141841429446666) (lf 85770363232284) (lf 141841429446666) (lf 141841429446666)) (node (lf 65424633159703) (lf 918828890439909420) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384981) (lf 78066265194504) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513900345131196) (lf 1044943972181000228) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1252047979033067543) (lf 1135024762163740739) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091053) (lf 1080976069211586636) (lf 16980091053) (lf 16980091053)) (node (lf 14967070927) (lf 1098993765584617480) (lf 14967070927) (lf 14967070927)) (node (lf 3244315) (lf 1098993771356258386) (lf 3244315) (lf 3244315))) (node (node (lf 52228882915343) (lf 8043618169236979400728) (lf 52228882915343) (lf 52228882915343)) (node (lf 44535120453641) (lf 135250735710220) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792478765) (lf 747675606019375118) (lf 68726792478765) (lf 68726792478765)) (lf 3195219)) (node (node (lf 59926403915789) (lf 6862963501421172195358) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432081) (lf 1125988427864424474) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511223) (lf 1044943972181000212) (lf 69827109511223) (lf 69827109511223)) (lf 3539325))) (node (node (node (lf 9887652997286160605194) (lf 1116985074618228776) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3825655849) (lf 8043618185729653817398) (lf 3825655849) (lf 3825655849)) (node (lf 138003542139083) (lf 1044913185854963720) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105585) (lf 1099008059235991588) (lf 2105585) (lf 2105585))) (node (node (lf 84628054252200188107194376) (lf 138546921832515) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516157) (lf 1117024657439916144) (lf 516157) (lf 516157)) (node (lf 2105567) (lf 1044913185854963724) (lf 2105567) (lf 2105567)) (lf 3227943)) (node (node (lf 270353) (lf 9297870667660967264284) (lf 270353) (lf 270353)) (node (lf 14631403723) (lf 1157554856136638478) (lf 14631403723) (lf 14631403723)) (node (lf 16175128783) (lf 747675606019506190) (lf 16175128783) (lf 16175128783)) (lf 3490145)) (node (node (lf 11879702695) (lf 8855274911780210950174) (lf 11879702695) (lf 11879702695)) (node (lf 64327135158293) (lf 141300801519654) (lf 64327135158293) (lf 64327135158293)) (node (lf 1112522164304265398) (lf 8707610882799672016918) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 819734301515366416))) (node (node (node (lf 113260302041231) (lf 954858784151855150) (lf 113260302041231) (lf 113260302041231)) (node (lf 12416524441) (lf 9298059835337991585850) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 945840589646282760) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 8560235097389424853030) (lf 3211529) (lf 3211529))) (node (node (lf 10404224882845128286218) (lf 6198817656675055681552) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1548449) (lf 108862456250376) (lf 1548449) (lf 1548449)) (node (lf 1982694) (lf 1107970178647539724) (lf 1982694) (lf 1982694)) (lf 3408183)) (node (node (lf 100617059377319) (lf 8043600157037493141532) (lf 100617059377319) (lf 100617059377319)) (node (lf 12322848423588720590862) (lf 135250735710228) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 132507057856721) (lf 9224119712466432475150) (lf 132507057856721) (lf 132507057856721)) (lf 3285391)) (node (node (lf 7583703085) (lf 7379517376979811090472) (lf 7583703085) (lf 7583703085)) (node (lf 65426780905495) (lf 945864782056669254) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827377979499) (lf 1044919782924910618) (lf 69827377979499) (lf 69827377979499)) (lf 783709902542848024))) (node (node (node (lf 936845490254913678) (lf 1117002666804314179) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4094124061) (lf 7896134315027861192776) (lf 4094124061) (lf 4094124061)) (node (lf 16980353237) (lf 1107976775717404680) (lf 16980353237) (lf 16980353237)) (node (lf 3178773) (lf 1098989373041311814) (lf 3178773) (lf 3178773))) (node (node (lf 51129237069845) (lf 6198808653873847435288) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630279) (lf 88520215609356) (lf 1630279) (lf 1630279)) (node (lf 1621361844068098088) (lf 1125991174495322124) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3260743)) (node (node (lf 89464347826477860678565896) (lf 7896161312436369653788) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1712209) (lf 1125988427595989014) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 111061009383444) (lf 68727329169461) (lf 68727329169461)) (lf 3408249)) (node (node (lf 16308986037) (lf 8855364989270316662824) (lf 16308986037) (lf 16308986037)) (node (lf 9076798002144061571270) (lf 141303754604662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138555311210682) (lf 1107996569343279130) (lf 138555311210682) (lf 138555311210682)) (lf 756690503801831452)))) (node (node (node (node (lf 40134926082057) (lf 927828389891694622) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639143) (lf 9297996778346138517550) (lf 12416639143) (lf 12416639143)) (node (lf 14564368585) (lf 108856348868616) (lf 14564368585) (lf 14564368585)) (node (lf 14093889002893577470046) (lf 1126008766681628708) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 100066162573463) (lf 1117012562409111619) (lf 100066162573463) (lf 100066162573463)) (node (lf 8523341883) (lf 1135023662786642004) (lf 8523341883) (lf 8523341883)) (node (lf 14966972575) (lf 1108013059601661960) (lf 14966972575) (lf 14966972575)) (node (lf 3440925) (lf 1099005865984163944) (lf 3440925) (lf 3440925))) (node (node (lf 122606218076311) (lf 1134990677437808664) (lf 122606218076311) (lf 122606218076311)) (node (lf 99135754527527676485877768) (lf 725164211931660302) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68726792233005) (lf 1125977980355641358) (lf 68726792233005) (lf 68726792233005)) (lf 3342675)) (node (node (lf 15906250925) (lf 6862999530218191224862) (lf 15906250925) (lf 15906250925)) (node (lf 1728595) (lf 91268122460196) (lf 1728595) (lf 1728595)) (node (lf 1684412239320891446) (lf 127556905664532) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3441023))) (node (node (node (lf 1171471) (lf 918828887084392492) (lf 1171471) (lf 1171471)) (node (lf 3825639449) (lf 918834387998048310) (lf 3825639449) (lf 3825639449)) (node (lf 122610245066907) (lf 84664140333064) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 909835987520634918) (lf 3227907) (lf 3227907))) (node (node (lf 972878685320454294) (lf 7822104113566684741648) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 499761) (lf 134151224172660) (lf 499761) (lf 499761)) (node (lf 2105565) (lf 108856348934156) (lf 2105565) (lf 2105565)) (lf 3424553)) (node (node (lf 1319057) (lf 7379454319987958022172) (lf 1319057) (lf 1319057)) (node (lf 12249124504285802504204) (lf 1125988427059118094) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16108011726) (lf 1044913185855143950) (lf 16108011726) (lf 16108011726)) (lf 3195235)) (node (node (lf 12819226767) (lf 8043681222930297585694) (lf 12819226767) (lf 12819226767)) (node (lf 14564368595) (lf 1157552658723962918) (lf 14564368595) (lf 14564368595)) (node (lf 113643749955258445950812216) (lf 1044946174291542038) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 927820693310300176))) (node (node (node (lf 1187857) (lf 1135002771931029550) (lf 1187857) (lf 1187857)) (node (lf 67624059232283) (lf 8043735281518988918842) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241869853) (lf 108856349065224) (lf 6241869853) (lf 6241869853)) (node (lf 3244301) (lf 8707908129171172032550) (lf 3244301) (lf 3244301))) (node (node (lf 10404369013426501148682) (lf 6862945479326081286160) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2105529) (lf 115459526115336) (lf 2105529) (lf 2105529)) (node (lf 15638257831) (lf 13556285452) (lf 15638257831) (lf 15638257831)) (lf 3359035)) (node (node (lf 126455515512999) (lf 7600896313666168111132) (lf 126455515512999) (lf 126455515512999)) (node (lf 114912858300559) (lf 88520752660502) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662547) (lf 8707754993589701623822) (lf 16443662547) (lf 16443662547)) (lf 3482023)) (node (node (lf 11879702701) (lf 819747499614322728) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748119) (lf 1062958374515998790) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732002875) (lf 909818394529021978) (lf 68727732002875) (lf 68727732002875)) (lf 900803493190197272))) (node (node (node (lf 46731190542357) (lf 1080976068271767619) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107765) (lf 8855401035659521736776) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 1044943972181000200) (lf 16980353181) (lf 16980353181)) (node (lf 3326229) (lf 8707809067571555745862) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736280084) (lf 6198817661073102192664) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1468220762355195970) (lf 88521021014028) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 128108608430249) (lf 1062958370958917644) (lf 128108608430249) (lf 128108608430249)) (lf 3457353)) (node (node (lf 1044936280432255142) (lf 963856090620674076) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 5436465169) (lf 1157516374034399258) (lf 5436465169) (lf 5436465169)) (node (lf 1675407238955171892) (lf 127550328438804) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3539321)) (node (node (lf 16241868980) (lf 9150548923247225389096) (lf 16241868980) (lf 16241868980)) (node (lf 9076798002144061472918) (lf 1108000967859552338) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084845) (lf 9076843004048964386842) (lf 68727732084845) (lf 68727732084845)) (lf 819740898585133084)))) (node (node (node (node (lf 1006739467) (lf 1116979577060089886) (lf 1006739467) (lf 1006739467)) (node (lf 12819292327) (lf 8043618184630142189620) (lf 12819292327) (lf 12819292327)) (node (lf 14564270233) (lf 129749619933192) (lf 14564270233) (lf 14564270233)) (node (lf 14093889002893308837950) (lf 134153975529508) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 117659959279767) (lf 1117024657037197379) (lf 117659959279767) (lf 117659959279767)) (node (lf 8523341871) (lf 9150666042126304673878) (lf 8523341871) (lf 8523341871)) (node (lf 761945) (lf 1126029657402867720) (lf 761945) (lf 761945)) (node (lf 3178789) (lf 1108019662308687988) (lf 3178789) (lf 3178789))) (node (node (lf 8191075032088930599054) (lf 6862900449926877265948) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15638012103) (lf 747686058359308302) (lf 15638012103) (lf 15638012103)) (node (lf 139104396091565) (lf 6125012664882062114830) (lf 139104396091565) (lf 139104396091565)) (lf 3473751)) (node (node (lf 11142112670088899641358) (lf 7896026205547059920926) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 120410953392339) (lf 141301337702436) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775308983) (lf 137452510461972) (lf 136905775308983) (lf 136905775308983)) (lf 684626312694005776))) (node (node (node (lf 43433863667727) (lf 1080958476085461027) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639513) (lf 9150666024534118629430) (lf 8120639513) (lf 8120639513)) (node (lf 138003407855771) (lf 115454224007176) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326211) (lf 9002902911963730853926) (lf 3326211) (lf 3326211))) (node (node (lf 17044376608779) (lf 6198808649475800924176) (lf 17044376608779) (lf 17044376608779)) (node (lf 96718788214909369626001440) (lf 88520215609352) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 945838390622994444) (lf 1777825) (lf 1777825)) (lf 3359023)) (node (node (lf 10773132750418941878306) (lf 9297933718055750565916) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 14832738507) (lf 141297579147284) (lf 14832738507) (lf 14832738507)) (node (lf 15436726446) (lf 1125977980355772430) (lf 15436726446) (lf 15436726446)) (lf 3342691)) (node (node (lf 11745419407) (lf 8043735266125826129950) (lf 11745419407) (lf 11745419407)) (node (lf 16443416787) (lf 1107976778603741222) (lf 16443416787) (lf 16443416787)) (node (lf 136905641238713) (lf 1126010967584358422) (lf 136905641238713) (lf 136905641238713)) (lf 1080943082922860560))) (node (node (node (lf 44531361882121) (lf 981884780365135907) (lf 44531361882121) (lf 44531361882121)) (node (lf 16845873339) (lf 8855419042361449857082) (lf 16845873339) (lf 16845873339)) (node (lf 8389369933) (lf 134148203511816) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 9076861025044543668262) (lf 3211535) (lf 3211535))) (node (node (lf 120409073901723) (lf 8043618164838932889616) (lf 120409073901723) (lf 120409073901723)) (node (lf 9445588753034933305504) (lf 141303082745864) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16577781959) (lf 135247849357324) (lf 16577781959) (lf 16577781959)) (lf 3408193)) (node (node (lf 22542605918217) (lf 9150422815860589019164) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813078204559) (lf 111061480161302) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023667) (lf 1062960572264185870) (lf 2023667) (lf 2023667)) (lf 3277173)) (node (node (lf 11879686313) (lf 9150422822457658785832) (lf 11879686313) (lf 11879686313)) (node (lf 135804653068499) (lf 1157560357452955718) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243499579) (lf 909835986715328538) (lf 69827243499579) (lf 69827243499579)) (lf 981868287690563608))) (node (node (node (lf 1243039680132481045) (lf 981897974504865827) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12685107381) (lf 8855419050058031251528) (lf 12685107381) (lf 12685107381)) (node (lf 6376087631) (lf 115462277578760) (lf 6376087631) (lf 6376087631)) (node (lf 3375385) (lf 8707908146763358076998) (lf 3375385) (lf 3375385))) (node (node (lf 990895282853224602) (lf 6641584554839210524696) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 127008023060679) (lf 91270269943820) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835670185) (lf 127556905664524) (lf 136904835670185) (lf 136904835670185)) (lf 3440973)) (node (node (lf 127555698294953) (lf 981870489130188828) (lf 127555698294953) (lf 127555698294953)) (node (lf 5436416017) (lf 141300801421338) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028021) (lf 111061814788116) (lf 139104933028021) (lf 139104933028021)) (lf 3277179)) (node (node (lf 64324987297813) (lf 9298140890235679752232) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401673) (lf 1157559260223012968) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658419772) (lf 945847186716147748) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 927827290380328988)))) (node (node (node (node (lf 24740957921293) (lf 783718698635870248) (lf 24740957921293) (lf 24740957921293)) (node (lf 135801968320663) (lf 954862085505450036) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696389844770185298) (lf 747675606019325960) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1056889) (lf 1062964968028782628) (lf 1056889) (lf 1056889))) (node (node (lf 48929945329673) (lf 1135043453861691459) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819325087) (lf 9298239996915272777818) (lf 12819325087) (lf 12819325087)) (node (lf 106390194915959185433296928) (lf 747675606019325964) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309861) (lf 9224480049914646020200) (lf 3309861) (lf 3309861))) (node (node (lf 1318945) (lf 7822131141761518780444) (lf 1318945) (lf 1318945)) (node (lf 1044953874766045382) (lf 111061480095758) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 138554573168812) (lf 8559982882616152113166) (lf 138554573168812) (lf 138554573168812)) (lf 3375457)) (node (node (lf 1360121175480778766) (lf 7600896314765679738910) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 133055269994707) (lf 141303753916452) (lf 133055269994707) (lf 133055269994707)) (node (lf 1117028513516142774) (lf 891795194289356822) (lf 1117028513516142774) (lf 1117028513516142774)) (lf 774698305241579536))) (node (node (node (lf 96217938927759) (lf 1135001672419401772) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622839) (lf 7896107285733515526202) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 84664811470856) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 1062960573874798630) (lf 3482023) (lf 3482023))) (node (node (lf 50031738724379) (lf 7600761199080276983824) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564833) (lf 88521021014024) (lf 1564833) (lf 1564833)) (node (lf 876611) (lf 111061009383436) (lf 876611) (lf 876611)) (lf 3506479)) (node (node (lf 1368103) (lf 8043591149838238384156) (lf 1368103) (lf 1368103)) (node (lf 15906611405) (lf 115459526115348) (lf 15906611405) (lf 15906611405)) (node (lf 111225898279994892218925104) (lf 8560036925811680657422) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3342697)) (node (node (lf 3288719377) (lf 9298140884738121613342) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 111063963279430) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812229816) (lf 747682203089272858) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 702645109250031640))) (node (node (node (lf 82209907429036952849072136) (lf 981886979388424227) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2056379) (lf 9150666026733141884986) (lf 2056379) (lf 2056379)) (node (lf 14832853197) (lf 111061814788104) (lf 14832853197) (lf 14832853197)) (node (lf 3440913) (lf 9224480013630762303526) (lf 3440913) (lf 3440913))) (node (node (lf 119859250954395) (lf 8043744265628499492880) (lf 119859250954395) (lf 119859250954395)) (node (lf 1679561) (lf 137447141023752) (lf 1679561) (lf 1679561)) (node (lf 66528037642313) (lf 945847186716147724) (lf 66528037642313) (lf 66528037642313)) (lf 3522881)) (node (node (lf 57727112241161) (lf 8043681221830785957916) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972615) (lf 1157552657650221078) (lf 14966972615) (lf 14966972615)) (node (lf 2007157) (lf 9076842997451894620174) (lf 2007157) (lf 2007157)) (lf 3252619)) (node (node (lf 16174686377) (lf 9150485872852442087464) (lf 16174686377) (lf 16174686377)) (node (lf 135804116164759) (lf 141301338685522) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067229403) (lf 945866982757646362) (lf 139105067229403) (lf 139105067229403)) (lf 1134990677303123992))) (node (node (node (lf 47830836387863) (lf 1135023662652096579) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058221) (lf 1080973870188331080) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 135253487173640) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 9224434995226674561094) (lf 3490073) (lf 3490073))) (node (node (lf 17044242358287) (lf 7822230218754297856024) (lf 17044242358287) (lf 17044242358287)) (node (lf 126457663258823) (lf 129753177489420) (lf 126457663258823) (lf 126457663258823)) (node (lf 1117020816129196200) (lf 137452510461964) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3359055)) (node (node (lf 1425580) (lf 6715371534432717832222) (lf 1425580) (lf 1425580)) (node (lf 16174948559) (lf 1098966830100152346) (lf 16174948559) (lf 16174948559)) (node (lf 1117027414004367540) (lf 1107976775717404692) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 3416479)) (node (node (lf 16443220149) (lf 1116985075021316136) (lf 16443220149) (lf 16443220149)) (node (lf 5973385241) (lf 1157560360003092588) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245805) (lf 1107976775717404708) (lf 139105067245805) (lf 139105067245805)) (lf 1080949679992627228))))) (node (node (node (node (node (lf 22541666230281) (lf 783713199668355102) (lf 22541666230281) (lf 22541666230281)) (node (lf 11437260579666835849238) (lf 1080958477025542188) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14564384969) (lf 84664140267528) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345000124) (lf 1062958370958917668) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1252047979033116695) (lf 117656200593443) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091037) (lf 1135019264740130892) (lf 16980091037) (lf 16980091037)) (node (lf 14967070879) (lf 1126015363751493640) (lf 14967070879) (lf 14967070879)) (node (lf 3277083) (lf 1108000970611015762) (lf 3277083) (lf 3277083))) (node (node (lf 52231030431771) (lf 7822320290746845429784) (lf 52231030431771) (lf 52231030431771)) (node (lf 48933166964745) (lf 137449758998540) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930637) (lf 891790796242714638) (lf 68727060930637) (lf 68727060930637)) (lf 3227987)) (node (node (lf 11068316686594672459788) (lf 8043555122140730982430) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16174948553) (lf 1157562553523453978) (lf 16174948553) (lf 16174948553)) (node (lf 66528440148023) (lf 1062958370958917652) (lf 66528440148023) (lf 66528440148023)) (lf 3359103))) (node (node (node (lf 9887797112474236461066) (lf 1134999473396146216) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3825655833) (lf 8855337975369133785142) (lf 3825655833) (lf 3825655833)) (node (lf 121510733373595) (lf 1062927584632881160) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 1108015258624950308) (lf 3162371) (lf 3162371))) (node (node (lf 119309428007063) (lf 5756068777307456864272) (lf 119309428007063) (lf 119309428007063)) (node (lf 516153) (lf 1135039055949430896) (lf 516153) (lf 516153)) (node (lf 1826977) (lf 1062927584632881164) (lf 1826977) (lf 1826977)) (lf 3260711)) (node (node (lf 1319071) (lf 711654511487467548) (lf 1319071) (lf 1319071)) (node (lf 14631420107) (lf 1157559254183215118) (lf 14631420107) (lf 14631420107)) (node (lf 16175128751) (lf 891790796242845710) (lf 16175128751) (lf 16175128751)) (lf 3514795)) (node (node (lf 12819226791) (lf 9150422816960100646942) (lf 12819226791) (lf 12819226791)) (node (lf 12544200349672429731860) (lf 945847192018108454) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2039929) (lf 9224119716864478986262) (lf 2039929) (lf 2039929)) (lf 837748700024881168))) (node (node (node (lf 113261375783055) (lf 981880382318559267) (lf 113261375783055) (lf 113261375783055)) (node (lf 16711622825) (lf 900822188511789114) (lf 16711622825) (lf 16711622825)) (node (lf 6241869909) (lf 1044919782924828680) (lf 6241869909) (lf 6241869909)) (node (lf 3293449) (lf 8707809049979369701414) (lf 3293449) (lf 3293449))) (node (node (lf 10404368998033204142090) (lf 6862900443329807499280) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 2105533) (lf 13556260872) (lf 2105533) (lf 2105533)) (node (lf 1908967) (lf 1125984577425457164) (lf 1908967) (lf 1908967)) (lf 3424567)) (node (node (lf 127005875314855) (lf 819740902544556060) (lf 127005875314855) (lf 127005875314855)) (node (lf 12322848423588720590862) (lf 137449758998548) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 9445818463007429755056) (lf 909835985910022158) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3375473)) (node (node (lf 3288670225) (lf 7896026211044618059816) (lf 3288670225) (lf 3288670225)) (node (lf 103366625961301253300994070) (lf 1157540566243360838) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69827377979483) (lf 1062934181702828058) (lf 69827377979483) (lf 69827377979483)) (lf 810731500307120152))) (node (node (node (lf 936845490254913678) (lf 1135017065582231619) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8389107771) (lf 8855365006862502707272) (lf 8389107771) (lf 8389107771)) (node (lf 14832803997) (lf 1125991174495322120) (lf 14832803997) (lf 14832803997)) (node (lf 3195157) (lf 1107996572296069190) (lf 3195157) (lf 3195157))) (node (node (lf 33537051025421) (lf 6862891440528599253016) (lf 33537051025421) (lf 33537051025421)) (node (lf 47834058006599) (lf 10804690956) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621357445551554600) (lf 111063962533900) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3293511)) (node (node (lf 128104984289447) (lf 8043735265026314502172) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436465229) (lf 1157562553255018518) (lf 5436465229) (lf 5436465229)) (node (lf 1675407239156768852) (lf 91262015537172) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3424633)) (node (node (lf 16308986039) (lf 9150512894450206359592) (lf 16308986039) (lf 16308986039)) (node (lf 8191327264458147414166) (lf 137452510781562) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135045111048782010) (lf 1126010967852793882) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 774704902311346204)))) (node (node (node (node (lf 1188972293469110281) (lf 963857187447529502) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12416639127) (lf 837765196658720814) (lf 12416639127) (lf 12416639127)) (node (lf 16711885013) (lf 13556088840) (lf 16711885013) (lf 16711885013)) (node (lf 14093889002893577470014) (lf 115462277578788) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 117658348617879) (lf 1135026961187029027) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228309039) (lf 9150566962934502342742) (lf 4228309039) (lf 4228309039)) (node (lf 778333) (lf 1126027458379579400) (lf 778333) (lf 778333)) (node (lf 3473693) (lf 1108013065238921320) (lf 3473693) (lf 3473693))) (node (node (lf 122606218076303) (lf 6346391615862070296604) (lf 122606218076303) (lf 122606218076303)) (node (lf 12101532535098593320968) (lf 1157509776159227918) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 13429734148749316948012) (lf 7305586271203111387150) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3391829)) (node (node (lf 15906349229) (lf 7822230222052832739358) (lf 15906349229) (lf 15906349229)) (node (lf 1522263958689046594) (lf 108862456250404) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 136905775538391) (lf 129755928952852) (lf 136905775538391) (lf 136905775538391)) (lf 3473791))) (node (node (node (lf 25840603766799) (lf 927836086473351212) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639541) (lf 954863185017077814) (lf 8120639541) (lf 8120639541)) (node (lf 122610245001371) (lf 2416082952) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260675) (lf 7748524314949199642662) (lf 3260675) (lf 3260675))) (node (node (lf 972878685320454294) (lf 8043465042451602014224) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 466993) (lf 137449759055994) (lf 466993) (lf 466993)) (node (lf 1810593) (lf 13556154380) (lf 1810593) (lf 1810593)) (lf 3506473)) (node (node (lf 303139) (lf 8043537106642709839900) (lf 303139) (lf 303139)) (node (lf 12249124504285802504204) (lf 1157562552718147598) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16108011694) (lf 1062927584633061390) (lf 16108011694) (lf 16108011694)) (lf 3228003)) (node (node (lf 1564847) (lf 9150485867354883948574) (lf 1564847) (lf 1564847)) (node (lf 134704738771155) (lf 1157554857747251238) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955257345633878072) (lf 1062960572801056790) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 954842291477438480))) (node (node (node (lf 9346855575561) (lf 963869282075574307) (lf 9346855575561) (lf 9346855575561)) (node (lf 1414164371881811994) (lf 8043744288718243676218) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 6241820749) (lf 13556285448) (lf 6241820749) (lf 6241820749)) (node (lf 3260685) (lf 9003056034351061729318) (lf 3260685) (lf 3260685))) (node (node (lf 102815008792731) (lf 8043537100045640073232) (lf 102815008792731) (lf 102815008792731)) (node (lf 1450145) (lf 127554154201096) (lf 1450145) (lf 1450145)) (node (lf 2023655) (lf 115454224138252) (lf 2023655) (lf 2023655)) (lf 3391803)) (node (node (lf 126456052383911) (lf 7822257242551085383708) (lf 126456052383911) (lf 126456052383911)) (node (lf 14027448519) (lf 747686058896179222) (lf 14027448519) (lf 14027448519)) (node (lf 2007283) (lf 9224263827654508593166) (lf 2007283) (lf 2007283)) (lf 3506545)) (node (node (lf 11879702697) (lf 7379535391378320605224) (lf 11879702697) (lf 11879702697)) (node (lf 135804250415303) (lf 1098987171535028294) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727731871803) (lf 8707610884998695272474) (lf 68727731871803) (lf 68727731871803)) (lf 918817891968114712))) (node (node (node (lf 46732801155093) (lf 1117004865827602499) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009373) (lf 9150548940839411433544) (lf 4094009373) (lf 4094009373)) (node (lf 9298154428528259072156) (lf 1062958370958917640) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3211543) (lf 9002956972751445442630) (lf 3211543) (lf 3211543))) (node (node (lf 85837127663781805736230924) (lf 6862900447727854010392) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468220762757849154) (lf 141297579147276) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 136905372803273) (lf 1098987168514752524) (lf 136905372803273) (lf 136905372803273)) (lf 3539273)) (node (node (lf 127555161366694) (lf 8855419025868775440412) (lf 127555161366694) (lf 127555161366694)) (node (lf 7583965261) (lf 891801247240732698) (lf 7583965261) (lf 7583965261)) (node (lf 139104664576213) (lf 129749620129812) (lf 139104664576213) (lf 139104664576213)) (lf 3187075)) (node (node (lf 16241868982) (lf 963862687690440744) (lf 16241868982) (lf 16241868982)) (node (lf 9076798001593970114710) (lf 1157560358258262098) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 9224416956638909235226) (lf 68727329366109) (lf 68727329366109)) (lf 837755297094647836)))) (node (node (node (node (lf 1812045835) (lf 1134993975838007326) (lf 1812045835) (lf 1812045835)) (node (lf 12282290327) (lf 7822320306140008218676) (lf 12282290327) (lf 12282290327)) (node (lf 16711884953) (lf 137447140851720) (lf 16711884953) (lf 16711884953)) (node (lf 2105473) (lf 135253487173668) (lf 2105473) (lf 2105473))) (node (node (lf 1253401) (lf 1135039055815114787) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 1080981566769725526) (lf 8523341855) (lf 8523341855)) (node (lf 761937) (lf 1108019656671526920) (lf 761937) (lf 761937)) (node (lf 3195173) (lf 1126035160329830518) (lf 3195173) (lf 3195173))) (node (node (lf 8191210140627843104918) (lf 7379409283991684235292) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107668906183) (lf 1157516373229092878) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057627309) (lf 7305604285601620901902) (lf 132507057627309) (lf 132507057627309)) (lf 3359067)) (node (node (lf 1360121175547961382) (lf 8043600158137004769310) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 133605092925651) (lf 127554154201124) (lf 133605092925651) (lf 133605092925651)) (node (lf 135805995245751) (lf 1044950569250865172) (lf 135805995245751) (lf 135805995245751)) (lf 702640711203520528))) (node (node (node (lf 9961448981879765196810) (lf 1080958476085649452) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12416639157) (lf 1080963974583681078) (lf 12416639157) (lf 12416639157)) (node (lf 138003407790235) (lf 127550328307720) (lf 138003407790235) (lf 138003407790235)) (node (lf 3350935) (lf 9224263840848648126502) (lf 3350935) (lf 3350935))) (node (node (lf 32437673631771) (lf 6641530507245635469328) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564861) (lf 141296773742600) (lf 1564861) (lf 1564861)) (node (lf 2105553) (lf 84664811470860) (lf 2105553) (lf 2105553)) (lf 3408175)) (node (node (lf 1315075283132653602) (lf 6862972507520915324956) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 15906480331) (lf 10804822036) (lf 15906480331) (lf 15906480331)) (node (lf 1974385) (lf 7305658328797149446158) (lf 1974385) (lf 1974385)) (lf 3178857)) (node (node (lf 12819226767) (lf 8043744273325080887326) (lf 12819226767) (lf 12819226767)) (node (lf 16443449557) (lf 1157560355305472038) (lf 16443449557) (lf 16443449557)) (node (lf 136905641107641) (lf 8707809041183276679190) (lf 136905641107641) (lf 136905641107641)) (lf 1116971880478695440))) (node (node (node (lf 44533509398537) (lf 1116992771199516707) (lf 44533509398537) (lf 44533509398537)) (node (lf 12685107355) (lf 9150566947541339553850) (lf 12685107355) (lf 12685107355)) (node (lf 6241755165) (lf 135247849357320) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 9224434977634488516646) (lf 3244303) (lf 3244303))) (node (node (lf 102265185861787) (lf 7896107262643771342864) (lf 102265185861787) (lf 102265185861787)) (node (lf 581699) (lf 134151224066056) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 137447141048332) (lf 16577781927) (lf 16577781927)) (lf 3440961)) (node (node (lf 57727112241189) (lf 9297996768450533867548) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966972619) (lf 945844442500841494) (lf 14966972619) (lf 14966972619)) (node (lf 16846315731) (lf 1098989369283215374) (lf 16846315731) (lf 16846315731)) (lf 3309941)) (node (node (lf 11879686289) (lf 7600959370658021179432) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631447) (lf 1126008769299300422) (lf 122609976631447) (lf 122609976631447)) (node (lf 67627146502203) (lf 7748524308352129875994) (lf 67627146502203) (lf 67627146502203)) (lf 981868287690825752))) (node (node (node (lf 1243039680132513813) (lf 1117005965339246659) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12685107373) (lf 9298140907827865796680) (lf 12685107373) (lf 12685107373)) (node (lf 8523604059) (lf 127556905664520) (lf 8523604059) (lf 8523604059)) (node (lf 3408153) (lf 9003056051943247773766) (lf 3408153) (lf 3408153))) (node (node (lf 990895282853224602) (lf 6715371531134182948888) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 127008023109831) (lf 108862456250380) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465800) (lf 129755928952844) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3457357)) (node (node (lf 12550791341) (lf 1080949680932519964) (lf 12550791341) (lf 12550791341)) (node (lf 7583965201) (lf 945844442769276954) (lf 7583965201) (lf 7583965201)) (node (lf 136905641074869) (lf 1044926379994693652) (lf 136905641074869) (lf 136905641074869)) (lf 3309947)) (node (node (lf 11363716799950966136868) (lf 9298239969427482083368) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5973401625) (lf 1157560359734657128) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 1044926379994693668) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 963856087936163868)))) (node (node (node (node (lf 42333143965709) (lf 900812289283219496) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651826838) (lf 8855419039062914973748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287955625000986) (lf 891790796242665480) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1056881) (lf 1108000964973576228) (lf 1056881) (lf 1056881))) (node (node (lf 84626873552489231146975240) (lf 136347898544163) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819292335) (lf 1080983765792981082) (lf 12819292335) (lf 12819292335)) (node (lf 1827037) (lf 891790796242665484) (lf 1827037) (lf 1827037)) (lf 3326245)) (node (node (lf 270367) (lf 8043492070646436053020) (lf 270367) (lf 270367)) (node (lf 120410416455883) (lf 945844441963970574) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957301805228) (lf 8707556835206096961550) (lf 131957301805228) (lf 131957301805228)) (lf 3408225)) (node (node (lf 11879702695) (lf 7822257243650597011486) (lf 11879702695) (lf 11879702695)) (node (lf 133055538430163) (lf 141304022384676) (lf 133055538430163) (lf 133055538430163)) (node (lf 1117028513516011702) (lf 111060741029910) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 783705503086960656))) (node (node (node (lf 113811198713999) (lf 810743594935025710) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622761) (lf 8043681238323460374586) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029609626) (lf 747682203089190920) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 1098989370893828134) (lf 3514795) (lf 3514795))) (node (node (lf 32437673615371) (lf 7822122127965194256400) (lf 32437673615371) (lf 32437673615371)) (node (lf 2105535) (lf 10804822024) (lf 2105535) (lf 2105535)) (node (lf 876579) (lf 945840589646282764) (lf 876579) (lf 876579)) (lf 3391797)) (node (node (lf 1324083581899038754) (lf 9150395794262824747036) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1062970472298815690) (lf 127554154201108) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16175177961) (lf 8707610878401625505806) (lf 16175177961) (lf 16175177961)) (lf 3178861)) (node (node (lf 7583703087) (lf 981871588641816606) (lf 7583703087) (lf 7583703087)) (node (lf 65426781003847) (lf 111063963017286) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302006923448) (lf 891797393312612378) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 711652308504789016))) (node (node (node (lf 82209907429036952849055752) (lf 981886979388497978) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16845856923) (lf 1080966173606936634) (lf 16845856923) (lf 16845856923)) (node (lf 16980353243) (lf 945847186716147720) (lf 16980353243) (lf 16980353243)) (node (lf 3457297) (lf 945866985710436422) (lf 3457297) (lf 3457297))) (node (node (lf 119859250970779) (lf 1080943083862753296) (lf 119859250970779) (lf 119859250970779)) (node (lf 1745097) (lf 137449758998536) (lf 1745097) (lf 1745097)) (node (lf 66528037642281) (lf 1062940778772611084) (lf 66528037642281) (lf 66528037642281)) (lf 3547567)) (node (node (lf 57727112224777) (lf 8043699236229295472668) (lf 57727112224777) (lf 57727112224777)) (node (lf 122609439662223) (lf 1098966829831716886) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727597867093) (lf 9224416950041839468558) (lf 68727597867093) (lf 68727597867093)) (lf 3277175)) (node (node (lf 16174686353) (lf 9298059825442386935848) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068487) (lf 141302815080552) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067032763) (lf 1044946174559977498) (lf 139105067032763) (lf 139105067032763)) (lf 83571339976728))) (node (node (node (lf 47832447000599) (lf 981902372551442467) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058205) (lf 9298276015816687157320) (lf 12685058205) (lf 12685058205)) (node (lf 8523604047) (lf 137452510461960) (lf 8523604047) (lf 8523604047)) (node (lf 3522841) (lf 9224471024023693590598) (lf 3522841) (lf 3522841))) (node (node (lf 34636696870935) (lf 9150395792063801491480) (lf 34636696870935) (lf 34636696870935)) (node (lf 126458200129735) (lf 141303082745868) (lf 126458200129735) (lf 126458200129735)) (node (lf 1117024664621220008) (lf 1044950569250865164) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3457359)) (node (node (lf 1523884) (lf 6862945487022662680606) (lf 1523884) (lf 1523884)) (node (lf 14027448465) (lf 1157559254988521498) (lf 14027448465) (lf 14027448465)) (node (lf 1135041812513849524) (lf 1125991174495322132) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 3441021)) (node (node (lf 134153036562613) (lf 1134999473530830888) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901705) (lf 1126029660020228204) (lf 8120901705) (lf 8120901705)) (node (lf 139104664527069) (lf 1125991174495322148) (lf 139104664527069) (lf 139104664527069)) (lf 1116978477548199964))))))
set_option maxRecDepth 524288 in
private def p24987 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18944848a7c928f127432fc6790ed21c8231ec63d0cbd236e052894701dd1d6e3b8875a8d7f189431086bf11b62a9a4e6c06911bd258627189f89213137c4f048db8a16282235fc6250a0e143450340cf9e9218845438625150a0b4416380cf032228142848ad48cc7190433140f78a9e1312067c2cd05a21afc4f1816b1e9218845438625150a12dc25682d3058e06440348a0511b6142457f801d009e258459280f7035205e406780428d7f12dc25982d305a20b34034890885d30ba475784c083ef18e435f81f68e571cac260490991b6001c48449478d161df433b474b8c7a1d2a484c0b11211240e2ae81fe91a7096c0f746ed8e9a1bb23a4c7490c761bac18747678dd61da43a446b185a20b340b643ff8c821ac20e2cb031dd607143128a370c4628e4581862114760b341638a010a12284c5fd41c58c4a28dc3118a3911a628ac26e83ff06e6188451d86170aba3de450081c50a1214f43a4863b0ece3dbc2d748d3920628b425b82d305a201a44a388d29207240c4e68f7709660b4c1668f6c945f188c3108f609207188451d8f7b0c4628e430b84b3095a0b4c16682c705b628bc2af83fb08a23dfc26d85af0eca18e438783ab0162240c0368b7e9eff12dc25982d1059a0c740b98f7d89b23d6e0d58150928f189451b86211476141c5818aff003e3d6c4a34f7b8c4628e47b7c4b305a60b347b74f778c4228ec3128a371eee14245008f7996063baa7bbcb0315a93dd625982d3059a02c2581c62314721894310851b16060fec1ff8a2f05b628aa7b4c1cb06ee14f2767c26d0bf52c0e7b484ad05a60b1c7678b7f1606140c3118a390c4228ec30b84b305a60b347ba8f6f846a3dba767c6231472188451d84b3095a15742af8ece9eeb09cc22c85af0bf63dce3b28f718efa1dea7b4c6250c422c0c2818623147228dc51d8617095a0b4c1638f69139a08cc0e48f711ee616bc3b287670c7218ec3bd87490a7a125c2fd827316fd3dce3118a3909660b4c16684031edd3dc63108623147228ec16682c70aba284e2b08a129edb3db446980071edf02c44814f6d896e0b4c16880689ed318843118f691ed7153475c4f699ed20b341638f6b142707fc5094f6b8c4628e43128621160628ec2b08ed917e93da67b184ed1ecf156c2624f6385a20b340ba4b038c4a28dc3118a3909ba28ac3108f630a360b6c3108a3b0c4628e4517855f16053d96320867e9ec71894310851b146e188c51c84dd14560b6c7b0c54f0af13d7e3b7872a9ebb1894310851c96070b341638b0303fe3d627adc4ad05a60b1c07c4b7f81f2251a581cb7f160612b416382d301ee251c0708b429eb3096c0f44f57899e14b27aac6250c4214b426185e29ea713441804f5182160362321c76f0c853d3e75f81429dbb1aac76e82ec9e9b0f6c1804f4b83ea04ea7a4c6250c42146a7a3c4f10b813d160ea816a926b3d14133826312693d16498827112ad3d0e15f84a502313d0609480f49e7f127430887870e393ce609484611e713cf6793843a9e77152c2624f39890a12ea2a3c625070e151a79bc4a5094e0b5279ac6250a8d3cce18f83629e631b5415a4f2787360e742ab843e8b473c9c15a459f8b3e130c2d14f2f8aaa07b2796c6410e513cae31d87668d671df43594f29825211ac07b47258efa1c3a31fc63f0e4a127237cc7270df13c9e36987878f121e1a792c31f08753c8e341866f8ee219ba790c0cd1e3f1c1c342c75d0d092bce27a85c095e32bcc57882d49e3b04ac78684b305a93c6e27a85788d831da43604f19899a131278bc27d03aa0b52054c12b0151044e09381129e2b11a43054f13824e04ac4764f1189a61312787c559098902be0958415015d3c3609580ae9e17049c14e81129e13134426246a5899e131232bc6a50eba195a366c7890d993c1e12e81808c2b186423f86149e0b186430a4f038c36116415a80ef0daa1df43454f018c3e14ec77fc2b50e961d3436c47738eba1dca77ec31505f13bee2aa84c49df315542d04ef78e8e1bf63c486fc8e7f1dbc39f4ef59d7e04fa779c72d09813bc626785a09ddf1a9c338c7450ce13bb620d8ed49dd70b4416381909dd312dc16982d100c9274e3108ee90b9a174c2eb8aa0939f189431189d5139e13744e94ee98c423b9e7738a5b14c7172c5314ee78ba2171452c4ecd8c423b32772c71b0dcd18de35583930c6e1c32771ceb50d413b5e31286231dad3b8631b86aa9dbf1aac1778edd8c6e1ba2769c2d91da519563b886549db7057456d4ed9898e13da317c62f000928d6312862309c2138c51a4ed585b23b5276bc4e109c62a5276ac3bf1da70bbc1c98ed18dc61dc438246278c4e0012767c3bb145d1a7e31b869e9d9b1564765c25d0bc53b2631286211d790e4616c83909d8f005c7584eb3800a3acc09d46658ede1992762c01701c2032a761c71b0e151cc626083910e621c263a287089d830c5427b4ebf89821a8c3b8872c9d7b0cdc28d4ebb81c201da75cc3b50af13ade39884c09d6b1dbc34a464b8ede192a5c9cb9302ae2f7a316c62d000918ce26087330c6318cc31880049d671a543b786269d630384015462b85de1b8c31586298c520012757c72d1d5b1dc4371472f8e5e1302755c59b04360f9a754c7710d453a9e3128ea5835614ba751c2d717813a8609881429d3f0dcc0e484e10a75) (q (ReplayFast.packedGroup 6 0xbbc37187710e5a2f7c02989f50ba213024facbdf00a604c426086210b8a2e4c4fa490b899e2c6c4858b2116560efc5408b1693fb188453d8a4e92172a4458b81311636130c311862105a6131c59189fd04b63d0c519820103c22a0c53a857b0282242c35586d10e7a13a2519c131012a28ca4fec4c716462cac58b862314822a2c5468a8314ea27f44eec58313b92a465958b1b162e0ef4540c2d70262188c2638a8d16462a0c53a89751516014c2c289dc94eb0c2455b4a418262130c0c081ef03260804520814293e318943118a751536138c4f84a5d85ae04c47a74a2989be290a513c9eb14522f524f5ca2713d5290635586d10ec62cac2c68a3b121528c63128623152a16145184a35944e28a65e383c316a5289e1df83c516b12426312890893ef014c312862313de17244e78a5d09c629024f7c6250c4618844fb49eb97de0f045b1490993d63b5c53640538c46014c48489fd09c22a024e5c62300a62a6426f89ee9393042c06f462b85ae18aa3bdc5cd0ba61dea4e2c6250c46271451a8a2709be28a231bc6370285271631286231392272c26e89c4951b13442638a2e9517134c26386b094672c6c16b8b2b0c4a188c25984a516160fb410283c5146628c426f84dd12e92a1e75f81409507055c58949e5938e137c51949d793ca279c26e89d693fb188c48489fc94fb042c02549ed89ba27b253dca910b922a4a52fc7350981296e26183bd077e0e845ee49f7954627dc2718a7a945f12dc259831c944717542e7877a8ddf04c477a467f824201b411880a4861b029418686ef0cfd288600481c3003a28122b7c56f0989281e14180f89403187c0e484e10a79019e1c581df00cd27fe143860893f30de479949e18702117425d453b8c3e14ea4e6c621048615d42de40f9825203e24e0c2730bf125ee044823b015925de24f84a3067d2436203848906f612ea470c12104de0074077465f846a100c24e865f014102b620580ac8ef71dec310862315520b4c25b84b3095a0b4416682c701f201a40ff80b112f62384511890d00d62d0c55c856300122a3416f8a8292eb3b740a0495983520602493c6250c46132c760490b964e2c8c2d48b2a8ddf1b7c3774903898e14b2330c7270cc1237e0e5837700b51dee3bd82df145d1dee31182cd0ef6189416884ff09ee13340b5477b8c421dec54180530c42188c55484dd05a612cc16882cd01622b44486800d02ea27fa3bdc4b7096618e418e470f8a921b5626484c48d7f13b4262468b88b2278434585fa8d230f6c047468b8f0618ee39386908c73153c78440ed81da25d44ac80c3124d185e1a9832681db03b44d580b914b516b61a983228b2f137c11981c59dfe14f2076c0bd016e26fa067c4d10a59014e31284ad05a60b1c02980f912ed014e3128053016603b40678a8a81db188c3128aa505a20afc16382cd0d7e01e478e890b08061884553827308b204842af806d01da1a3431d87110755033e31282d1057e0b1c16686bf00f23c7448584b705a601a446f82df14fa0024559801f0e1e033a029c6bf00f2189431084a505a60afc08b89c100a62a7c05c847915de1dec485807b038a165c0358a210b5a2e1c0f085e48b5b18843128aa70b9e078452f45978c461894552823508061884553827308b2048430b84b705a60b44076868b0c7219dc38f80a5093a01544e640538d7e01e431284b305a60b3436a80530c4a0afc25286bf00f20b4c08b89c10c4212cc256807d00f62a5c0e285ad12062a2c1ca843d07d2165c2f145ad8c4a014c2d68a8b120701b459a477b8d7e01e450046d5815a242a2d6c625057e129435f807905a6045c4e08621154e188c5528617096612b4201823500fa01ec54b81c5072a0fa421e85810b8616b42b081e1144116b613984590bee3dcc2d640538c4a0afc25286bf00f20b4c08b89c1016e297c07f86d500a62a2a36ac625057e129403c82d3022e270425984ad059a02b4485807d152e0e541fdc25d0879014e3118625154a0b4c16686bf00f212cc056890b046a12dc168806911be188455382730242185c1fd8a870c722ba455c86d500a60ad2387c62505ba0b8453e8a8b150e1c3a35fc6210c4a2a9c13984590c462a9430b82cd058e27e431c877b0d7e140c4b085fb1206288235fc6bf13f218e43128a0707f62c0c54582db14f9281e31282c705a2064450384b705a600744e646bf8c4a0b4416380cf1e92064450386bf00462bfa5bfc43d06492c961ad83228e1f189425b82d105a601a446f84b3059a02c455c800912150fee312870f0c422a9c22c8623154a157c1fd83ab150f189425982d3059a01b45434b038c4a12dc16882d300d2237c25982cd15660024543c0b1121527e631281210c462a9425b82d305a219dc3b28a8714423dd44858403046a028c03488df000e27e430b82d1059a0b1c0ff81750aba136c2d74a878c4618945528677150e3dd44854a87845e0484201806b01412a16091845900d6278207ac4ad05a60b1c07a48db8246236a51dc6230c423daa51cc2b501461b5c33cc7690cf128de36b82b4945b1894515c4d10a5d284e1b08532941318943118ed8940b048c052805f0d9719e43b4865c8c83190436546c38f121b0a500c2d3059a12cc056467d8e4e19f24f1c0891e19278613980ee92c3158476749098c4a242426e89609213) (ReplayFast.packedGroup 6 0x50c5f78c031706106c5fb8bb7096e12cc16882cd02e60c7456d815d0d61050e0c9836b096612941f2809502861a8c5d0414384021294256843d0af6064c09d813102861aa4355871b0da21b9c385873502da235c262857b03ce274c260436b896612941f284ad087a289c1b58bef18062d8c5c180fd13b518de58d8b0f16422cbc7768b2a86d7289c16682bf043e12cc25283e706d618dc351ca4117710dae5b88b5306d603f44ca463794a218dc4f6457b85ae0b645e3416d85de2f1c5ec8b7108360e4a09dca8b09a6242c01689f1098e04ec5d6852b02da188c31082d313d22a345dc805313ae2e944f98f430d4627142bd89f71dd21dec27084dd0e591dee4fb80530c4618844e5457b93d22ee454684c7175a133c5db84d11742130c31286230c4205dc0f0851d0af62ebc5d985ed158616a41848a7e8d4705b44f8852b0276131c5d68a8d174a0c9c2678bb700a608042c48909072a284209dc16d1d9a242c01689f1099e04ec60184d117aa131c5fb81310a56064c26186230c420b4c546805313ae2f944f98f430ef6060c0bb8ee903de07b44fb820103e2050c35187710d2e26bc4e5c8d91396137c2e489de935f13844fa477b85ae3b3460181310c4a188428e8edb0ef62ff2396c9d913a904ee09889f109a2131c0c984c3135e2f24396817f03de07b40c1820103e2050c35187710d2e04ec5cc472d9d9a2fe416b81310326189431081770a3a279c39687710d4604fc5688155173126be0b682bf13e2134426784c70a56130c25682cd058e26bc12d89f303de087c51789d713ca242404580f901ad27960298ecd0b062f04311862105ce2fa452185c914fd26be26189af03da05b416682c7147607fa4d7c9af077a27c4295816d1d9a134409884c70326130c31286230c4205dc28e89e5064e0e542bc8a110402050c35486ab0e361b4437387350ec6287c5e88a298b52163250fc2d705da0c2456a8a5315c5284631184c30c4215e416682c703fe07aa4f2cea31d9a04c45f48be10a02130439687710d462e4c09f49af921600b44f8852b02da2a3402989d708fe133c26889e500f20b4c7a1838d0c4624242c18ee911b20b9c1b483f506860f1c37f874d0e2923664d7803111b1275e31289d71422138c26f8a66942318943118a8909c229a24f2c0530966129416682bf07da087c4f2890893eb04d45ce49f388660c9a4f8c4d114f51d7e3a2875e93d704bc09d47758e8a1dd24f3ca5317e527962c489c493bb0d8c7648eea82db13440b649db883626da0b6c4d302d9275e312862313ad272e3118a29139d235e5ec8a9118051dee09f85011d7d1ac631189e482db133c0b689e918062edc0988bd505ae12cc25283e50c4618842638bf7139627ac54686b100a627740c988d704023a8435586d10e6a276c4fb84c10ef617144e784df14c1276e5fb89e918062fbc26186230c4212b4252825b03c210f45c18edb0af6106c4ed8a1e93cb276c4f849dd898e2fdc4f48c0317de242c016862305a612b4252818104b610f47a18b8308363ba44f889db09be138450849db93e613744ed49cb82da131c5fb84b3094a0f9454686b11213188c4848a7491af242c01684c305a607bc12d8f43012918de1028b591dda2d2a1b5cba1040a2d4a0b6c4b3094a0f9426186230c4212b416882cd14f6131c295816d06d605fc12e825b087a0c9c31b81e1151a15ec46b8a5b17422f245ec8b9117a229ac0ab85a913e5235e46b890917bd235e25284ad087a28cc5f4463785a6242c0168f43094a0b4416684c702da12cc1f28095146a2f7c31189cb1462279425284ad087a188c4f6858514d62a3a1b5c2d1059a242c0168a7b098e05b42958193096612941f286230c4205dc7aa8a8104022a344fa84191dd20dac31b88d717422f245ec8b9100a6055c2c189cf13b317244fd48d785a20b340b6862305ce0efc5f88beb17522e544fb815709ba279a31bc2d1059a05b44848bc9175a2fac16b81310c6d0dae16882cd02da188c1b589d9077e2e845e488d71721276616882cd02da188c5f58ba9172a235e029815713b90dae31286230c4229945398a6d14e229bc4ec8a3d11ae0dac26f823303920a3413381251e0127d625682c7064e27d44fec0f901b927d616882cd02da188c4fa89fd14b62e845e48bd91722014c53581570b0627ca4fec9fd12122fe24fac2d1059a05b45418a5b17422f245ec8b9114d627d2548c3bf17e12a0e4fe8be89503130c0f749ed977208145b349098c46242476b89ec942326bc508802f11b129ee0be84a5121600b431284b705a20b1c29983631d920642485c4d312150bae16b82ea94eb242453784df13b11a5609d84c11ebe1a52485c4d1121529ae5ee841b16e9242e48589e989861884765490b9216133c4f44a538a02130250fc6250c46188454e89f1143e2a6c2b08bf494a30b5c76f8ea0946718845398a6b0b8e29c24fec62113fa288c52985c714a127a60d88a330302096c25284b307ca18942638533145e0d041ad8ea317821294256843d17d227a452d8be493eb055c4ed49e98d62188c4fa8bad17522db4484841b151e137c4f44a4197523bb45b64a33898628cc1d08625095a12940d8853303020d6c12d843e94670ef431284c703622a34299818106820d6c12d8ea3178212b4252843f0d622fa45d289f58262))) (q (ReplayFast.packedGroup 6 0x23de3c4839080a72a5402946dd86820baa312c481052e3cfa310c481052e1b4a25bc7870c2512b64af89b1016e2922252c90f130e02f44c242c78e521d6c27489d50b190afe0988a868277057409f40f592fa271c03e88f680a71b7407a81b100a503d60a180530c4a284a029cba502763d9c76684ad094a0b1c21c8a9d13fa2a742568ecd094a10e45f4805317c2188415f811916ea29ac25b80f5153e17b454d8be2953f296405b8972953b3b345f48bdd05b2014c5f085010496096c5358a9b17c617b42ec87730e5d2a6e09d80f6896f014c5f086250c4212dc25689b9137a141c19f89b09533096c0bf4a97842e0232511c19302f9282607e8019019a3c8c04349fb84b6037a4fbc433064926ae4d0899300fe23ba493c5c713550ba62c182e88e7f0a5c30946e38b021842311c33f05c50b4639f851080a7189431086e3152e249c1818a0917be3b345f4851d02ee3d8c029862313ee172416849ef82ae04fa311c3030c4618844f784e109ba27ea504c92706062822493ca23124e050a53cc1f50271288e5118a9717bd29461a08a5094473b345118f5d03061b8c0c986dd173e2ee453bc157026e3b8c09f4a47840229160f881ea9447288c16e8f489447050c37186250c42291428e8177144529162e18a970dc604ec3128621095a1294262851d02ee291c21c839905fd288e51186211489291e3108a3f14f2172453b4a45948e171c5224a97952a050a540ca810a71276e4ed83268b1716a42c54a95827618941a9852c952700643184a919ee21b6a397c1310e5d270600a89c08ee300543b84a8f826e2a3634b8a8b9d520502544c72909d12a0e32486e895031d2c3c74a7f847a16fa53dc1250e3e1c7431e867900ba0abc0524a7588b610fa539c18106460104538c2a3023129be206840505f129b62d484e494d3012c0228a6783a201a2532cb5d16b60b52530c40b0161296e102814094a7131c2624435886a27e2521c3410a69290613e81cd05a928f626882fc94772bec57c82d4946b16a42b446a78ebe1a9a519c3bf05d928c61be82fc8b47168c3094a2f83be011a516c4cb05f9289e1a789f08bc317a42f0827b0c15288611e85bc943f05740a04a11861e1bb438f442b884610ac25d473f8e7e1caa500ceb513d127fe1da839c93f3155c1d049f586060b8a4f9c3a5071d27c618882fc93db132c18a82fc93d3055409b49e787461c241c749df8996277a4f2c6ff0e3d277e18a82fe93bb10242de49db88320e4a4ecc7690c25275e18482ec93ab08040a9814e93a716a42b547558eaa13024e7c3a305da272e768838e938b11b414380f89383013c01449af83e215f24cac3bf078636724bdc37d03ba3cd24b0c15f026d1e26761869c8efb06d40a64771809e18b432680288edf1d2c29c47698c7e1e423aec2d900091d56761838e8ea715640f7474d8a721d2c38f430d88020c322cbc1c90b2d1a2e1ba8a208cbf048c32f412182421a2a3a2c1211e0519fe1fe867e8e83186c4e047398c3a2582393c6231e8d1c6e11f8f168e03188c57945af8c3a16ba077c12101dd184630c86108c271864309460d8c321832307c6190c1d016609280588beb186c2fa4137825e04da176c2d705d904e60978138826b04bc09a405f824a017a02dc12500b514f630f853c814b048c05240a18246028204fc123013d028e09180a28bef186c2fb45fb8c3617ea2f9c61b0be517e630d85f88a73187c29c46d18e4e1c02002c6d1000919ce36886728cdb1b4433646498da21922344c71b0d1119ae38d866a8ca31c6c32846478e36191a37fc74d0dfd1bde3a686f68d771d3435d47118ed21c42375c7690dd51b1e3b486c68de71df437946cf8efa1b3a38bc7890e2d1cde3a287548d0f1d1434346698e8a19a2399c75d0e8119363ae864c8e531dc439c46458ee21912391c76f0ea51c863b7873689831ccc260449d8e52127238fc72309391c76390849c8db71c7c24e46d98e3a127215ac6db056918d636c82b4800b18d4002438f85b20e3a1c9c2d907250176092805c828304c40a0413f826204fa177c2d705dd042608f810892eb0dcc500490b890a27e2484c62113fd02b609580ac91bf049446f48d78c3e3da23bdc12f1e951cd611f8f448e5b188478a4069825a01a2031c12d00c50186096806080cb04b403240f3825203ca078c12901e1046e093811a822f049c08b470b8c3e3a7a058c12b016102ae09580aa8c17188430545c18c4617022dfc6230b7d16f631185bc8b77188c2dd45b98c4616e208ac1270229046609381188c13188430446078c42181a302c6210c09180e310860280cf04b403346e7825625ea371ca2d02851b7e1418f288dbb134c75346d7856a1b5c356c7690d591b4e15a849d1e5a1b7235ac6d305691ac615a86df0db91aae08580448d4713441b083008c6f0b5c31b46958f121ad2341cead0d2d18de098897485a70b4c0c0457b819a1b8c3b886828967096c0c0436b864e035402542d384b610f2168c4e1139d050e09d86250a5a14bc0d8814304b605fc25b84a513b9050e0a1855b02761312166c12f0d2905b61e282ee828704ec31184b3094a050c2aa8eab0b39050e25b813b0c4a14b4252852f03620d8c2568ecd087a0c94311814305ba13da0a1c13b1d4e189429683410a5e0b4c0d88f431d9a18dc25284ad087a) (q (ReplayFast.packedGroup 6 0x293e46f80e1014125f64b880b7137523ce05b845913790ba60938129025623cc05b88ea80b312bc16285c30c1204b4093811d025212e4167812b01da18647758ee91346235452c8951120a120422c82e90396071c0de8a5513a225f479a84f109e614a452b8a3f1496100c004837500621c7c53d863d01c20162174c12912a212bc16285c30c12296422c8273024e268c24082970256241409688d50c32047425c82cf1dfa0ad435887930eda3c142c08eff14aa3cd426d82e914ae13bc51f837508021b4a174c12912a212bc16285c30c12296422c85c5024e268c240812b120a04b446a885f0c321f8408e85830806293c31f85af06ea0db42f68a3f05d2292c1788bcc9dff047435887510256241409688d5096a0b2c1bb86cb0da6136c20185bf14ad3bf609389a309020a5c0958905025a235430c84b5059604741188227046a08b44e88a2514ae285477a8a5506ee3bf42df8ecb0b0216545268f05149e0fcc3b44efd89b613d429d8a3f0e9e100431f4ef589720b3c2788f349dd7049c09485d50b922502774c1270252171c4abc95713513b8e2aa8f109dbf08dc10f4edd877e27ca76dceab0dd20baa76cc1cd03213b5e129817e818f1a140634ecf8482104405840d181a211847a04ecd8116122c08b4ecb848615dc2e04ec983ae01a21dcc01900090ede1db83b909753afe19b83249d5f3d4c5958a3c9d5704c40024ea78aa217a2751cba908363c8274fc32506f20c9a601c54b0bfa179a5fec45d067d2fee394869697f3153c2bf4bf7835a068416a4bf583da08dc0f74ac386f2155c4ea855713f22b0c1cf4897802a013c01d889700492fce191852b03012fc650d848506491cc616c873097c3132c18a84fa97bb2f8425784a717ba0e34579843a97d3061409b4aed93d63b8c7504ae595ca005400c8aec95cb2b9400b8b0c97c301245f48be08a63134c0d5853097df153c5294beb877a023a5f4c01517d12f86572801717c12fa600c8af315d92f962658efc97c32bcc5864b61877e0f045b04bdf89923bea5eecbdd17ca2f7c00a804917c12f965ee8019002e2b94024c12d024e06c41ad804897c704b4093835500892f8658f843316192f7e16582c5059e0af451d843315d92f765ec8b1d00322bcc5b94bd9825a049c0d880428d23049c095869097ab06c40c04bd1899e154c26242d18bda0b425e4c679146d2f1e13985f6978312d425384d709b20fb25dcc54f03d52ede0178b109767001c5584baf8ab209542f1403f86fe00fa5d6c23f046e053a5d4c41b07252e9606b846101f11b2e0e583770a750fbe11a840301461b2c02e43eb87de12841f54ba18472073c0a28172973f156c5cf81ef173b3c2c14e811907ae2e725cfc55b05422c6c08c8b9d890e0e825ccc41b072129ae206840505fd28c61f4855b14d5151e2a38a311e6925ee20485b89087190c008480d87820e3a403c23700a51eb622f86088f3f134c4bd47998f3e203440387988f3f210c3cf80350f59210e017880710852e56304857e90d711a4435403f83a200fc03245498a921a925c9c5c90baa223a5c8c5e5170f17a42a5860a90d7284c4358608970714b429a8b7583a63cd25b8c323064e0bf41808b2b89062caa5b6c48b14e1201e0198031100d2d9e54885f696c713442984b5d82fe05f414d81cf05a9227e23580f88eaf1d5c4e948978c96194a0dac4d3036a0542438c3e3012521ae13d817e907706ac5a9483584ea05fa415c83510d620ac2848870906b20d42858507107520d641a850d112d22063638a3690af215c4408589113d2d6e26c815096b302640094b238352134c591895896a7060413b817c9697067c0ec817c968706ac0be4b3984ae2cde06b8b35850605fa36bc12f0262001c11886d702c12cbe26985349657101c4e34601831e180428e4b2794fe16442624b2189b22c82591c14d02fa0a6411c8b0e9643053411c818105322c4e589818096370a84045848b0235084e0d584d316362b4414e811b02fa05440a68213161d2c6e2468534962f069c0c04b1382fa2c3e0ea827705a92c2e0d48b0389a6053257fc39115f719b4386436385e20d8a578cb6b01c22ce23f0c12f15e62da459b813117160b2c0938129058a0b3c15e8aef16222a5c5a680fd0fc203845784a97824e04ac54b4af3824e04a412d80d695df04b40938ae98352010a500c155027e28043504ae38ab60e7256dcee50e752b5626c82fc95a306ac0c0411589160452561c4051573122425d497b8a5e14d44bd814c956f3ab43228ea905da004c0a083bd012e08040494ab38ab207b2554c29d090e035408b4aa783ae0642552cea91d5a0bb42c38140954701a40e8817c953b28842c8859309892a6e2ca8a20952b10242df4a87898e3cea535c27d04ee07b2520c3dd0aa60e72380c2470e01062e359818a94370cdc1914a13850a14643044a0f882e09240584a0d83be01a24e1c407082a024a494c4171e1913ae79a860909d63cec30548f591ea270c036892893fb0c6c27e49e188620c924eac45d08c60e7a029c053148110ae029842a938f014c4f0490d80a624324c3c0531e711c6e029871a8977014c25d42d580a60b520a1c18d02f9014e029814292832a7c4de490194362404036894092af02e44ab4985802a18c24beca0d141e171c505490f8ada0e443abcec30ead) (ReplayFast.packedGroup 6 0x8d478a8127025217c448a844d025a231c02c811d01da11dc31f849d0f22198c7b282a50c260aa45c3878d1332001c5e4897e854b179c47383f714f6100c08e8127025217c448a844d1e2a03b423b863f0e9e1e0c3c8812d118e016416284af134a1b2c4a686130c1a182415285a90bee255a3c6cf650cc625ca1fbcf15024e17c42f38129149e0fdc3c6874588ee03b21fbc1270be204a448a85e711ce12d416583fd07ee10044cf89a1133203b44d48efd153e2d9c2df85c11d9616542b9898d1326255c136806b045a0a443a24b6793523bf409389a5149e04b446384db09ea25fc003805f0cc21d3c29d4a9f824e04b44638129122a007c16d899a935312e416789a8949f049c09688c709720b3c1bb8375134a26644d4c4ef1e691e362f38127025217c448a844d025a231c473811d09720b3c31f86db093a1e0c39286631eca1e344d28f351dea13bc4bf8999038e08c45c3478d8bce049c09485f1122a11344738059058a12bc3c6855d0c16255c3a08509094a0b1416781908f1b049c0948915058a12bc5e389a90c1615cc307cf05133d17c609681290bce02e445c85f112a60ddc0e5812701da1864307847911ce016425a82cb023a0b1425786130f1e1e443a5853b09b625343048957089618fc2018a7b0f1a17024a6c2c5095e2e423c6c55d0f163dc43c8811d0252112c2fb863f04da0ff449d8577129d17c6093812901da1864307812d0bce02e445c847911ce016425c82cf1e6a136c543861312ae17943c687910f26112c5ff8f2b0be229ec77a8eff125517c609681291172047411a84030b5e18fc2f8836d0d6225340de8529126d183e09481271e2d179e09381290bce268c78b81290bce254409389a309720b3c5278a551e6a2a1c54f827308b204ac482860f14ae100c11a8f15025a235402c811d01da120430987910f2618fc358836d037a282e525852914151cfe240873e950f0b142578609150e182a527c12b0bce24143078a57080608d478a812912a204b446a812713460b2c08e82c5095e0b3c0e583770cbe2a7c304860b0a963c74083826b04de038c0738a151406281400389d10e6a3c640ba4107820e0ddc0e586d3056a039407486610cfa237c07e80a0820f072c083465f8396100c11a82730cbe041e083810502020ad4330867d149d197e139845906ee072c20182350da6127408180ff0cc6237c070865e8c1f3c542f3812b120a04a44a8812d11aa049c4d18059096a0b2c08e82c5095e3c043078231045a274450a8ef514aa03b41bb848116ce182c2de8701153e160451f8459080218925b3c12b120a04a44a88127134604742ae85770aea293454f845307fa2d9a78ac1270252260e30c80ec8c1f179c78e8f010c1e04ac482812912a204b446a81271346016425a82cb023a0b1425782cf056a3cc433e89bb1ee228fc78a89d1000e19fc52689830c16170454f84ef08b21d0452a85090322280a78ac5e71e3a3c04307812d11aa016477a8f1506ee295278ec127134604a478bc29701d93c0609485e712a2049c4d182c5095e09ac1398a151e022a7a78ac12b120a04a44a8812d11aa049c4d184b5023a0ad4798867d1ee226ec51f87011306293422983fd00da1b4c08080a0937719f43308401170d260e2ae8573153e11642fb460f825a23540e381cb13a23bd452a45e780b204b4093811d02520ba42f380b704ca232c3078491093212541fe8401080626d44d689bb0ed203b44b8898b0d62071c0e58983179226e24c5c4b5024e08c41168983132215dc3804971896a0b2c09387930f0a18442c085bd0aba15cc78a4769824e04a44c5460f824e179c05b805902521da44c180ed05d208c40968127016e232c0e3800704ca047430c828d0c1e1ac415a80e10f26198402f84930c251da609385e7016e04b446582e900b2047409482c5095e25c43b482a7044e08d411689971376264477a89b906ee03b44d985810b2a26dc23e86110f2218fc4798f018aea182a4d9c127016e04b44658265096a0b2c4e685bf144223cc4de84db0aba17dc3c0874b0d951da609381290ed2262e14680ec8ed3179c05b8971025a049c4658059023a04a416284af1e0206f40e5898b13722f2429489ad136603b45c8837508fe182430988f30ed13c562fb89bc9e03179c05b811d12e2099435a86cd1e013c1603683aa9e03179c132805904a12f2625c82cf09e63cd25c3c00906ea25ce05280e100bd25c6093861f0c3a26e477a89ba8c1f001c0e38bc90149179e09485e712e612bc1628b870c11179e0938129123e0a2c17482670c1e25c411a84031e0217ac2ac85e69e03186c094812d1182049c48f8059023a12e41678bff01da120478084db1e6a25bc0e585a29e03049c094891f0902186c09688c1023a3c044b781cb06ee1ac4369876d0bde16ba780c1270252247c240861b025a230408e86130f1a1e443c98f2b0d6216bc0de85ef127218fc294836d12c5183e133861b0bd6049c094891f051604b446082e900b212d4165811d09720b3c2f280ed1e023cd42df85c112de16042ae81cb0c1e1e2c3c98f710d6217dc1168451127a3c0e2bb89669e030164094812d11822b7c004800712ba13d44974eff800e2b7a77ec12d024e231c0e589a494f7049c09489a7017225524abc1270252255a473c127025204ac47380b911dd)))) (q (q (ReplayFast.packedGroup 6 0x3a608e80db024e268c09688d50256241409a85f10c3a100c09080e7025201640768297020e295424080ff0a060db401880e90386280c28a86cb08b218fc3c185fa81d318d4369863d01d2016a077c12b120a04d42f884030c3a0484073812d11aa049c4d180db023a04a40778a551e2e041a077c0ff025a2354077865f1406007458042b188b217ea077c12b120a04d42f884030c3a03fc073812d11aa049c4d180db00b2140c08e81290386280c07785170d96292407684590bf60dc42408a90826b048407f80e7025a2354095890501b6016428184b50596047478e8135155a170426d81c514aa1c9c4e8800715ad04d606d8f1d024203fc073812d11aa04ac482812713460164281811d025203b430c878b14aa072c08386b1092a0ff43c28a4d0bf615cc52c412181fe039c09688d50256241409389a301b60164281811d02520ac411a822d0be228540768481026a15d42bb86cb149a11641fe806d0bf604843c1801d003e18fc50184ad06ee145c52a41358256241411a85f1044e179c25a8a9c81ff04ac48284b50aba03fc11382350bce2a742f840ff858a12bc2ae813514b2181c0958905096a03fc0368a4d0776155c2f440ff825a23543478a030386039c06d811d01fe126424a88e10c763c7415a40ff825a23543478a030256241406d812702521a2c51f80ff08ae114c25682db149903fe09688d5025624143478a030d1628fc00e81c30aba039c09389a301b612d408e88e111b61a3431d80070cf22744050870101fe17c430e82b484d7157413541358aba04b446a868f1406070c09a8a55003a04ac48284b5059615c42f88727176627422b8c55d05960b142b8468f8aba04b446a84b505960b1407786cb0cbe071c0e589d114aa1c9c2f885718ac215c232fc0ef0d9604b446a81271346016409a8a550a2e29241b8801f0cbe18f402d802f0062282a32fc12d11aa016407786cb026a295428b8a49003e04ac48282cb058a1a3c542857183fe285209ac4590c3604b446a812b120a049c4d180db00b2140c25a82cb023a04a432f83770be2170478e84db11ae1d3c3a8874b0cc21d344e88701147e03b420084810e3d03be073812d11aa04ac48280590a2a146452a8a49003e115c09a868f01de09ac0358a1484d70b2c16281fe826b04b446a837703960164281876e81cf036c09389a3016a04b446a812b120a016416582c5095e0b3c15582ad04de039c13580e304e6280c50a8a590a2a29542b88007001204d44e88a3f0aba181c0ba85590d7d15c609688d506ee04ac48280590a0612d402f8a050cc20ff4201874f149a17c429e84db1d9504d650a812d11aa04ac482885f0fc20b2c16780070012274451f86310d3a05d409a86bf0ae22e6a493c5fb06e22a420e2c1cb06ee071248ec129025a23044a880db00b2070c0e589330a2a1e4248dc5131dd10cb61b8801f0db61bcc1964713824e04a406d80591806244c2f980b901da11dc30c812d118e1134473855d023a15cc2ba899f131a0ff4036822d0e2517ce06d891311ce0164601855d0a0604b4093811d025222e448a847901da18642f985730aea253c49d844707fa08b40378713968e106c1d487130e4a2b9c7b286db00aa02922f9c1270252245414b847912ae3ba4225891b0be5244e02c8c030aba036c2818127025202f406180ed0baa11dc1468913124a099c2fa891b896e1de2489c127025604a447185730aea2474489891180de2d1a3c8c127025225bc05b89b88f17152438e474d800e08c402f80e70d611c7625a82cb0b7e14fc02c45f181b617c452b46cb81b6049c09489408c1b0a3430845f79d76199431345f1824e04a44be45e781b6049c0948a25132602e44a145d78e4615b229dc1270256023a06dc1270252036c29d8b72858f16a4163453b864a016429d817f0a3217922e6ca5316f114ee093812901b62b445b581270252036c5b981270252036c5c28059064e06040bf8325032614641a98b6916de14ec2e88ee70b9a174c55045d18bae174453145cf899e3bea29dc2d70dde055455e44eb8a7e131c297449386b60c9a1fbc1cb06ee1d32168c1ef098a0e8410b8bc080b3049c09480db00b22dcc192832902fe060c0c08327024e04a406d805916f614ac1a9894d16de2e14262850105ae1f842a782d116f90a9615285cf0b9226fa152c9271345016625a82cb025a049c08e8129058a12bc09580590bce0a9406180bd11c622cc1fb89210c3e072c1bb849301da253414686090c2624943c5878f0f0e112c1338f710e961b642fb853b0806157426d85c11245124e09485e7024e1d121fbc5e7024e04a43a285e7054a030c05e849307ee049c09484b9059e3cd4543892504ce112c30d84db025a22cc09588e300b2047431f871d0f061bac2fb84eb122e002418744eb8aba049c09484b9059e3cd4543892505960b144d489230ac207fc4894493824e04ac09488e30802100c48b89a912450fde15281270bce030c05e812909720b3c79a8a87124a099c30d812d116604ac4718059023a124c1b683751236245c29489a901da2444491828d037a08d42d142a58bce01640968127023a04a416284b9095e0b3c47385f1122a231c78a83f714f608d4152849306ee0db41ba89a5133a266429484eb01da26244ab8295037a09cc2d142a58bce239c1fb8a7b0806) (q (ReplayFast.packedGroup 6 0x3f4081853f12a6187c46b81c50e9e1d4433e83ff013e05940f9810783fe24ea082c12d025222e44958007038e0b2c25a85c109b6197433086eb0e9e14f44a984ef12920406200830e81d30b2c25a80bf0be6170426d80e90b02036c02c81270252030c08081050a7e2482082c1270252036c05f80c3025a22cc02c850311ae1d1c3c380ed0baa1832073c0db017e03fc16584b50be6170426d80590a06039c3808107025a04a447388b912a604144a44107859612d405f85f30b82136c06d80590a0604b409381290256030c45988e31242245c082c37711ae10040048748820302fc06d812702521d1207fc127025229ec061892281d302fc25a82cb0be616f2073c0bf096a0b2c09480e712aa17cc39340e7817e036c25a82cb024e04a4061892312261c9a05fc0db096a0b2c096812901ce254446080bf038e072c497879101d217c439384f10a9216fa074c05901ce02fc06d812912a204b446081cb0f2203a448e86cb038624cc28b895f08aa0dc40e3892f037a24e415782b3024e247c09588eb0a060b2c08e82bd080603fc051807900f601f4080894512d218fc0a28783043e1ce449e81e30b32131207fc0e7017e24743658129025a23040e1893300b2036c4a881cb0f22145c4af8455055a140c33b8f71024217e2077c0fd020a251c05140e9825204b446081c7125e04ac47582cb059e00244ae84f302e902fe093812901ce247c09588eb025a23044a880db05960b1416780e901fe03f408382ab04c224f407785f1080602fc0518007001224bc4ae817503fe153c35f40bf8252039c07f8127123e254406d80ed017e041414584b70ce9041e093812901b6039c07480ff123e03b430c80bf020a03f44a8828b025623ac25a82cb023a041c0c585f1026a1ad451b87870cf21844051858107fa16f42b989668317100c11a8a38820f02fc09480e7024e247c09688c101d22544145812b11d604740038009125e257408385f10c3a08d40c540bf8252039c093891f01b6254405f87fb0fc20ba207fc12901ce254406d8127123e02fc3fd87e101fe0ba607685d30c6503fe09480e712a2036c093891f017e04ac475812d11821fec3f080ff000e24bc318869d05d2098c1308933026e24f439a895916210ba6095812901ce23ac074812d118203fc003892f0012257408385f1046a18744a88127123e0a2c08e818b8d6a1e1c0c542d189b2131215ac5590bd1062e09480e712a2049c48f828b01b603b42408612820f04ac09480e711d6016425a8701180615d42b9893d1222259a07fc0e901fe04a40738951024e247c145812d1182016425a82cb023a01743308107031617c42de8135139a300c49e8aaf04c20ad20c5c129025a039c46080ff00ba19844a88127123e0a2c09588eb096a129c165811d057a187411a83ef056a01e403d807d04c225144b4893d043e0fa40f182d0820f04a409680e7118203fc02e86590f0e19844a88127123e0a2c09588eb01b6160408385f107de040430880ec820f03a409480e712a2049c48f828b023a04d40c582b504c2041a0c5c12901b6049c4c14135825604a407388eb045a041e077893c81d303fc09480e712a2036c093891f051604b446086cb01d2123c22a8451095a259c09080ed026a041c02e865903161e1c3714107825604a4475812d020e23020c5c1210252039c4a886cb04ce186c093891f051604ac47580590a0612d4165811d0cb619847b882b50bea08d42ae85bd0be104d60738129024e247c09688c10062258c017893901b603b409080ff12a2016428185290e7e2a043c8410780120b6c4ae40e98252039c4a886cb024e036c07481068243049c09480db0d96039c0748950820f04a4073895104ce186c07f8127123e0a2c09588eb01b6016428184b5059604742fc87790f061e143c386b1046a08b42f8893d01da1204308863f0b020ff478185bc81ff04a40738951024e247c145812b11d604b446080db00b2140c25a811d0936125c1b8837706da12b43c889630a2e144c365893501fe17e43c286b10462089c11a892f128a17c42788525164d03fe06d8127025203a62e480ec81cf036c07380ff020e1da40744107825a049c06d80e7016e232c02c861f0c361e444de85131362007c55540ff825a049c06d80e7016e232c0e5879100b204a40e184a50a2e26c400f85150d9617941528b0681d3049c06d80e7016e0994174811d02520b1425780e9092212541fe8403080226d42f889ad131603b435889710b863bac2b9860681d3049c06d80e7016e0ba402c8503025203a41138235045a265c2f8899101da03bc36588f31dd61d043c187790f0e03fc23e89b70b2a1c744d9879081ff04b409380db01ce02dc465811d0c7e0ddc30887910b021c72077c4b5058a12bc4e685751d4e181a074c12d024e036c07380b711960994174811d025218d43588f31056a1bdc3a58785137626b407480ef0da6115c22984ad05b626d2077c0db01ce02dc093826500b2140c24785390f2203bc36582a50bf103be096812701b6039c05b88cb00b2140c09485150a2612944d8801d065d03a6096812701b6039c05b88cb04ca0164281812906e20ddc25687910a2e129400e818a81cf036c0968127023a04a409589a3120a23540738121026a17c430e840301de03b414b810714aa03a4525852501ed) (ReplayFast.packedGroup 6 0xa84766421d8506227a0f9c40f1d95078e26c82fe8397102454d41c5871628320d2c2491251062e2348a1282cb156c0f741478ab607b209ac467140d04862368908820f2a94274410594660efc4e541018a7e13e207fc25317ed03b6221849f088103a61d2873081cf06940a840db878a0bb2061c4d7043a0542060c555043607aa05fc54f0af9027e22f860680bf0dec191405985960b3c276814702e5015e093812901b603b402f80db017e015c05e8127025604a406188e3046a100c09688b30c3a0164281811d0baa11dc146809f124a112c13385f90f061e1431f86b106e20ddc0e189191242145c252409f80ae0a3405f84770baa017c06d80bd024e04ac09480c311c608d409688b30c3a016408e809f089224642898519124212940e582630b45027e02c80db017e015c05e80c3013e0a3423b85d500be049c095812911c6100c30e811d13b1027e094812d024e22cc1b883771232144c490405780be187405f80db00b2140c0968127023a04a44738403046a027c2ae80570172113446380ed08ee0304004837501d2039c31f82ad03861e0c2fd84a50a2a255a060c0bf024e04a406d805900ae02e40768477025a231c226805f11ce100c30e8503023a0cb405f80db00ae02e409389990252016404f80ed08ee02ec226855d00be239c281899b018203fa073c127025a231c08e89a51dfa0ddc07340ff824e036c04f80bf00ae02e4226855d00be239c11a840301fe0b6c4cf40ff80da02941d580ef8e4a19da060c12713362664405812d118e100c3f080070c6203fc3b282db0e4a183a02bc0db017e239c0968129117203bc004894900ae1124223894b05b6253a02bc0bf01b6049c09489150fc204b445c88e701de03043f786310012001c02c809f01da0a5c23c855d00be08d4201861d0a06047402b80ff0ed61db431f86b106e20ddc4a589530a2e144c49a40ff8e7608d4201861d023a16bc1fb84e680af04a409688b901b602fc47380ef00122524003892b024e2454076829708f2017c201861d023a072c0de805712a624dc36c84f30d86041a077c1270252036c02c809f01da02fc48a8479025a22e42ae805f11ce08d4201861d0a06047407f810112a603bc15681c31262145c28a894b124e255a077c129023a239c09688b9024e245423c810112a60a5c0778371020a246c4a5410183960ddc07740ff8252036c02c80bf089611244ab894b0a3205fa04fc129017e036c08080b911ce027c2248447129e04d402c80db017e027c08080b9025211244a58447129e04b445c80ff12a60ddc0e5805f11ce08d42018503024203f4051876f0cf504d6094813512950486096812911720ddc0e5805d0cc21d3c46b84dd024104d6096812911720024090c2db1291027e0968129017e036c08080b9117203fc4a9847900be239c201861d013e0162083c0bf01b6017c473823505960b3c0b98ba1027a179c03d820681ff04a405f80db020202e423c805f11ce100c30e80590a06049c08e812101fe1c7c31f86f70f06041c498818b1296144c0b2813512ad041e09081290a060b2c162851512ae1ce4083418b825a04a445c8021065d059609085030252145c28989350bf2255a07fc0bf01b6040405c8129025a22e402f88e7046a187402c812706e2252c28b8931038603b414b80ff020904d62e380ec824304a4225844912ae144c4a540ef81de1274331805c820b04b409488b90a06047424b83711296145c289893512ae1ac43c285f88203036c05f8059025a049c09488c7122a03b408080ff06e20ddc4cd89a50a2e144c25285e5003a2c1a080c0db017e049c09480ed01fe11dc48a844d00be239c201861d00b2140c08e82c5095e18fc3c1874112ae0ad430340ff858a12bc2e186071dd103a6004837501cf1e3424e409f8a0604741fb405f817e036c02c8503096a0b2c0968127023a04a4095809f0172113405e88c711de269c02f80e90e021704393899909b6039c4d284010c3e235c3a787450c7d03a605f80db013e02e409380bd134e113402c85030252157438980ed12ae11dc77482730bf61de43c380e90552184a074c55d013e036c05f80bd0172049c4d3871312ae09cc22680590a0617ec3c0874b0ef21e1c09480ed1dd211dc02f812d118e12d416580e9054e18442c085bf09b613c4073853d134903a62ae809f01b602fc05e80b9024e269c389895704e6113402c85030bf61e143c1812901da186402f811d0d6203a414885e681d3049c09588ef025a231c25a82cb1376266427a85bf0b262c9a02fc0bf01b6027c05c8127017a269c09588ef025a231c22680590a0604a44bf800700be1574601871301da255c77482730bf61dfc33c867f133e15dc4c6806b168d017e06d80bf013e02f40958127017223bc09688c7000e071c4d380590a0612d416581290b7a170426480e701d2017c00e801f094a266c28c84c512ae16442c78551054a26ac0488b6481d3049c09688c7059612d42e080e709b604ac4778007038e197433086eb0e9e14f44d284ef02022662073c37706ea26942778998813f02fc06d80590a0612d4165812d025203fc2f985c101ce03a447388b9013e04141bb837512a613bc4a44105825a04a445c892b000e071c082805c813f04b409488b91256001c0e38231024e245416584b50b82136c281811d058a))) (q (ReplayFast.packedGroup 6 0x186c13386b50442069416a420b850605ea0d2c847032e0744408813102f21ec401781950d6e1b3c42e81870ff21ae4363869513f6049415b829510aa082c42e82bb111e186c13386b50452089c44581a50fa90aee2368f40852b211c0cb81790f620744408802f025e04c410a8d2483a3211c0cb81790f6207440c0420b90aa04c403c8207041607bc11482270b02153c44587d5082e16f2149c131057208840898079041e1b420e8c197023e1f84098825b04a6096478582d5023201e4110820f091a215443a820700661b2435d8194832f0a544494179908e04c40bc81968313047c48441799e0e1a543a3811f02fa05e40324187816e0994127417989560d941c2838b10d2222429c85030a0e198c447411f83720b0c0d182bb0f62077c0eb81db1042047c40881d1091a14ca08fc179108e04c408f8293032e222430f8833025e1adc34a86b3068e1fe413786b5030e062411582330046140c2848851111621a444785750e590d1e419812f1e8211ac236888f105609c40c442bb8346211c16181b902620aec41081d503ba20cc0bc8889068e20440178293032a1af433088df003a00843fc8f2910d10aee15d878f10c2046c1b6889290c30b243c780af0346211c0978811005e306a057c007015e1f523c7c153034604bc098878f1a4a068c423802f102212cc1a3478f842e05221a3c1a3108e0aec5cf8119112611c4246848b10ea0d1c43f40af801602bc43046d1840e21521b6c471091a122c43a817110fe0d1c0d18846868f0db40dc812f026200cc14a81970d7a1aec368878f068e18541df8d2a922b244c6fa41d1857607440eb811902f3096c0bc4213864e128409882130916224c43f8e410b02160c2c4888b10aa28845f78a7e9223097412d824b025e0004098891101f62e7c1098df50a6a1da46ff8ea3099e13446fe8913877e1c4a38ec25904a61f845a5871d101924460be82630f33076409781311a4a1e64484c38b00c924162a6839e92070a7c0e982d491e7104c2dc48ef8a7e23ae28f851b050a119430348e78986238e192839f0742118c470c4050b21236e22d8405090612ea46bcb2b066a243419348d588361c02465c25b1532231e10e80d69173341c00a8cac90bf0b5c318483585ae3b6a159c1c705650abe30c82ae8b67132c2d9475d82621d72406c4d31eb512de2a984b6893b132c24e41b595de06d218bc317138d202e0d58b028f23068c16a478d83ba151a3c5c35314791bde26886f68f0f17f42bc47858bd61e060c185228eff131c7874779877e0e3a2e9c5010ba51dbe29f89028edb117c21e44559d523ad422a476b826204bc6fc4769826204bc6de4257831e095c0bf47658a7e13ea3aacf1f1d891d4604c80848e9b00646a8474b88be146a3a4c0fd01991d1619c84270649143e28781368e833b8434f8454810f006407e80870c5d16ce18b85b309ed1c0600c80fd0e0218ba338c5a7135d021e33880868e7f15fc2bc873b84862a5233fc1310cfd1ce60c181788e6b026403a472787b20c021afc35f06a212ea392c437064911560ab84548e3f005c650471d841a0b52389c131025e37c2380c68701991bde1aa8be316e11bae184809902ba004a371c3a507211b6611e85c08c3b05dc29744e58c3e187427246138c26011a36bc019197d17de00b812f03ea17da365c1850ef51afe3078ed1101903c6078827916691266391849886d72f540d8835b06d51a9e00b82a68d1f076479a468d83aa064233ec1310cf910c621883268d172a3409c467f803218ca12fc43704bd19f633b867b85ae2a4a33bc1570d3a1aa422ac13708aa27ba1dcc2d7077102960418087044e02922f4c6e90e1a123a12fc25f0bd1168e0a68151047205d2287c5a30a1d198e14286088cbf057c24dc2ab093519763c48a788cb71a7c53c4659881602aa324c25d02fd18fe04c83a503ea203457d80748c7b179c53c463b82ae057c62f46358612057c5ac4625836205f2310c0bb00ed184e02282a3022d18460d88f068c1f0f04176460d9a7e14046a243e7893e12a41f345fb89120c9a2fcc2d51e6e12d41f345f5890a29d22f9c303077a078a2f8c3270646120c22e843c8bcf191c34e45e58646121421e45d584fa20d2186c11f0619174e2f685d88b5f27ac28885a38e661a622ccc29f00a5165e37482ec8b2b09e47a045938bbe09ec3034591864e3a7c55c458f84763c322bbc2a3023515c60e8806489db1cdc2b5428b83560a2a25bc21903d512b61a983271d5e0c8a252c12f14be1a7c0aa89e908aa1bba174c3bf05d110962128324893b0c5c1e882fe89371a7409c44998b4e15aa24bc45b08c60c9224ac15709290ffe1ff89d2892b08140a086a714511246324873c891f0bbc1a089da88fb09740a3447984ba07b222cc15513d204fc22ac1831445114e21889e115860c9a226c25b03d9112e52182ee88870ffc2b64441854e297a1ffc7370d350fde6ac85011aa90fbe6a785011a990eae0c98534865f128421e432d88320ca4192430f834605f2186c6190c410ba616c87548567049436b42af823e1892091c12306190ab630e8596855704bc3184101898e0402154c54d13fd0a9e16b8eaa854b0cdc5f842a19d922a8a145cb2116b505b616b816c82e3156c1d0416f82e20b240b741b5964606d2109c1270425098e0d58b2e8463) (q (ReplayFast.packedGroup 6 0x96c3b48077023e0804125812f0262083c108823d1b3637f408181b11a49040e50480fd1032160c4094051807a00bc242848702ee0144299804b0f31014601e817700ba01dc08f802f04b2094c3f0820d00a20b5203bc03d005e1214241805d04b2094c0f0807702ee098c2ad87e1025e04c429981d905aa090c0fd859f020501de0178483007a01dc02e855b090a098c0f082430b3e07ec0978131020737ec6fe88570b52294c6fb4077807a096412987e1061e0b5202ec02f00ba1214131405d826204bc6fa803d04ba096c3b4802f01da121c242805d1b3601dc69280fd0b9e058a03bc1b1009501760178483090e00f43f084ad0e2601740f0809480bb04c4097803d04ba37fc5c68b89005e120c243825904a6092c3f084bf018237f41df8393101e221c42787050e0e0a5c3ad87730bb20254100820f0b1a0b5411781b9020500f601787e1025e04c40c0805d17aa2b440b081a3035e045c03b82d502f2086c6fe803d090a120c2ea814703da37d40bf84c3050a0c044898196807b00bc0c0805d17aa2b44098812f02c2045c0d781a30fc201dc16a8179043637f459b803d1bea17540a3403d8ed2170c1c680ed0baa00f41a083531dda1c4a03bc02f030201745ea8ad102c2045c0d7807702fd045e0d781a30b8604bc0988d250fc2366c0c480fd1b7a2cdc06b817f05aa118408b8bf51bfa061c2a78df5013e0f0c0cb8439032a0fac1a988cb0645065e24181959106221c2e4885a831304bc0988d9b035e170c0bf81171bfa061c6fa83c3101e062424183e9095210e20c4c163030f059476f8146822f1f842aa81171e5d058e098812f1bea366c3f08dfd0786203c25683ea82c304bc0988ad11bfe06042ac87e1034606bc0f78ab3046e0b541408bae82930a1476b412588b60cbc1dd4117900e07ba089c20f0482023202ecbd500b900f60a38ab3007a02be21e808b88ba0c8a02ec181054600bc24387e1025e04c4538811b00ba068c0bf807705aa014c142818f028e07a42268ab31e5e1dac6fa8b1b0a9e37fc6fe8dfb0bda220c4518583077e226c6f885bb093a288203bc7e1025e04c45fa820f0a9e15542ac855b03d237ec6fe8dff1bea07c438d82431ace0e9448783910bda1c0c6fc87230202274c6fb405d8fc2085c0cf81ef03d2130c5d6811280a307642428532807b051c55980ec805f00bc0d8803d00a20784428825904a600bc01687e100ee086c10882d502fa06e43f0812f02622c3c0eb81d910421ec4444822b015e0ddc0b0805d0cc21aba03bc847007a01440f0885104b2094c03b802f005a1f8409781311bfa05f408b82d5043e075c021808b02e221fc3518914822f04bc0988221041e08f411d82391b36222c3ea88210376066435c86ad0d8205840b180990b5207e203bc1b5005d00f601781b5007a047c42a8077108e0a3c0178f0710a2088c09781311bfe37d40a48555096606046fe87690496049435c86c7040e01e408b4149807a07aa08bc3c3022e21fa08fc55b03d5045e000838d1d460fac07d8361009501de0d8802e807b2154017812f026205240d48b89171a045c42e8165051237d403b823f007a208203bc149005e1f842ea8bf6807b04bc098802f03522e340f8824103f61f546fd8d67074a243c1c882670e060acc33287b100ee00f44fd8811016e1da208bc02f0fc2094c12e811f01fe05dc110824103f608fc41987d51042045c0e086c30d6a09c4137888f03121fe20a4c02f029208fc3f0818104b22c4a0a4c855108e0a3c016812f026220840dd8225032a1ae435686c702c2081c0a481970482061a0cbc079025e04c405481879ace02643ea4125805e00b409881b1033a211a08fc02f051e06c4423411784b2096c09881a5040e204403c807f022e122c43f405197aa00be017812f026201440d58d24820704bc136856103ee3cc2028c10300a1044e2ea82d4820706ac0174051824a00bc08f87e100a22044081885502260b540c3825b16da29c443f848d112621d41488589052618543208792830f2154097813103de07a42aa8243030e37f20bcc5d503d1044e129810302fe094c1608125005e1f8402981e88207049408f87e1025e04c458d817110fe37d408982d504a62cd40814113825e04c410782111b360f0c6fe410381ba00bc0898a71043612341094051824a047c3f0812f026203ec4fd876901fa040c6cd8051041e0b54129885d016e1fe413f82871566223c6ff85c91125014607d89fb0ed204bc0988b8d17120494028802f023e1f8442a817904a609740bb82d5106608840d286c30d6a09a4138826f10a2223c3fc81fb031311b4303417990aa04bc0988b8d17121f8442e81e90ea602dc6ff87f9049a09fc16a82211102081a092c02f025e04c415b825905460a7c0d3885d13f620443b48893016e1fe43a982bb172637fa028c02f035e04943d881c7104200bc0e1883302ee1f8409781310e3607a40a28d2500a23322092c11f00c100be423802f037e06f444481890f6100be4238197023e1f84097813102f21ec40e88811005e065435c86ad0d8e0494129825905aa08840d28855047208ec41087d5000e05820d2c2210262081c104807b0faa09240c3c88b0b0a224a092c8470262065c0bc87b103a2204401781950d6e1b3c34a89fb024a047c3f0885d030e1fe410582bb111e) (ReplayFast.packedGroup 6 0x16045d4841904222cb20e0c21505d9026e093812b05da0234100808f077a0ddc3488a9715e600b4572809b16d62ddc5c08b330eba1604386876308320e3c2c6805707460e942d381e703c215f45be409b95e600b4572812b024e0bb404783bd0d22026c59e85810832106c02b825d168d026e579802d15ca049c09582ed011a080404783bd0d222a5c16582c5059e0af404d8a3b15ea05e42c086a91d42106c0c98f07160d026e106812702560234047869115e6129c0968129095e013c07087971166229c45d82630136027417886430c9622f40088025004e0d9c0e08329064610ec02b88c103c21124461844104d20c32176c2ed15ee2cec1bb85bb05da2bcc5b780e10ab62a5c1768a5306d916ee25a84a7024e04ac2dd43b3803205e2106c2ed158a2bcc093812b0d22023c1de821515ca2bcc55e8acd0b02106420d820d00ad0856093812b011a023c348821505ee2f8c15b83b285db049c09586150c162a5c1768ba70ab60ddc5da861b096a0b2c096812717b22c5400c828707721ba41de82eb15c60d045d1832305b60aa45298bb10b7a2eac2d488d885db187c176432f87462b8a176c6270c6e055419782ed162118ae2ad8a53167d189e3138a97024e04ac55a8ac10c532fac197462785da187e1de853a85db0bb437482870c372bcc55e812702562fac30d8af3152e2dac17686e91dc2182c5bb855b143e173230dc12702561852197c12702560cbc30ac2010119182e1bb82e5096a129c093812b071a16ee1f2808e8b130b5c2c4813e8b3f2dbc2cecb3b01c22bda105c59d04162eaa2cec15502ba2e5a2ccc6871d89165e75d866504c516260e886a88b030b642c0432f825a049c021832f0089160622d83928af73b1434282548aeb049c09480d887730b5c1dc456185c20e7a01dc03b0cae04fa29cc24b0ba514d60aa849a8983140413742af8b060aba25fca8b04cd127600b8178891b0e445ee845b800a1c32220c12d0252013c07088b6884724fc03688fe877300142cb43b3894e049c09484af00ae035c21d4377824e04ac1bb438b87820f145f64377843602321b6c4b5059604b409484b9059e04ac0b9831d158a22ec474800712590d1e514875f04550cbe0c98a50861f0bac00286e885d3134478742d1896a12e416884cd06390b0e16b8bbc8577074434e42b783ce1312000c001130905e60008178856b000417442b380021102043c001010d0a560008eb28527000433d428780020ee2138c00110bd03a600080e884df0004319426d80021cc2133c0010c51098e000862684ab0004316424d800218ba117c00114bd08ae0008eb684530004395422780021302112c0011de500160008004844700043154215825a049c022421380021c02108c25d00ad083612e8ade8417057c0ae8b8a841300043b841f9800223520fbc18703af135477d41d1800218c20e3c4190496015a0e1c55503d502b612280ac8157104405541bf8d9e1b120ddc30909d22b6c17641b989ae3be20dac48301a1069e302860b0846119406841a58b7e2a54207839c834718143d681890c11067e120811e80d3076c034419d880a119425d419984aa2aca0cbc27f01f106261d9890482f708ec4f1417985b218c20b0c3a515fe3aea0a5c2370c921664783413189961312097c0190e9101de0d78790800301dc000841904ba0ad203bc0010fc204bc0b08077029606540bd811f02ca09640c4817902610626269807682f704bc0008161029606542ad8419074201dc10c8217042a083406884050fc205e4131818909120b541298a3102f506262698188832b37040b6ce190836383a0a5c07709a601dc0b6800108323a7c19287e1032a065c16a820d035614bc0be814b0a2e05a479a4197907601da0cac19f03132d2c2974179835601da0b6c259162d04c60a5871b02f901de0b0800108321f8409781310ed237fc20d8df300ee37d20b0c25b0002106406e812f026205fc10e832515a237ca089c3b101a1040e71c8e4308363732068c55b073d01de2ad88e280bb125c470405188ba0c7c21f403d8422047a017c45d087d0006017803d04b609740288001015e156c12c80770232017409781311a4a1da4129824b0fc20344081816103460b54107811303d505864888532820704c40978dfd1b3603f440c81610402087c11e810282c307ac40485890b0a203c409824308122a545f785bc81a3156c3f084cf1eae14d40e982d5042205840f5400180ba04bc098802f007a092c028825b0ed209746ff80771a4a034400085cf1bf9058e10d85a4822f29041ee821b01823b3c04840d1825e04c46f9400186821f84097800102620d4c1a587131dda37d421084bb01a2366c07e857b02d903462ad83cd075a0e7203bc1b100ed02be05780ec80ef034402e804b025e04c403b40d1826204bc01e805d04b2094c01787e11552034410782d501fe045c0be40d1807a097412d802f00a206c4068811f01da10f41ad808a82c3090c2ce40d183e204c4097803d04ba01746ff824b097e096c3b4800101f6033434487770bb21a04332825904a600bc3f0817d02c20b5412181fb1bf6359c0688cc901c23aec2af87fe82c304c4097805d022f075c023807786b637ca02ec1ab007a134c38e852e80a300bc242826300a200f412c82530fc205f43c8803d005e121c02e805102fa))))) (q (q (q (ReplayFast.packedGroup 6 0x24425383ed095e3cf203fc07b16de167c02c8b1880f7173c04884b5094e0b2c16781e107d207dc0b5807f01ea01ec00341f7894e024425a85cf03c20fa416784d913be07da03fc4a7012212d41f482cb059e0af410f816b00fe03d64ef820b159e2afc0ab8ac080ff001c093812b01e901ee03d808100fe3c4a03dc007024e04ac47c807b130107860f0855b0b9e12d425382cb058a12bc09885bf03f207fc15483b5098a0e7c2bc82f7087e286c3d641f98ab604c42e7809105960b3c15e811f043e13640fbc1ab0b45078610885cf05960b140f08f3b03cf07fc23e41e1896a0b2c2ad81310b7e024416282bd09b207dc10f85df023e3ae40ff41c78c222b920e0c00707820c9c583834108363b4a0b9c2cb058a0b3c15e8a3a8213153c78840c78ab6294a024c04915c9006e00383c1025a04a418f858112d2006c46e40c58a02089a02cc007049a1a1c07e80c5038e0162035cbdb000e07e45f3405981fa031c12a400781222d54048817302120e8c0038b5705b22bac035832903821c9402c81f108f107060b9800703810426003806b06520b8c08481c195e60702084c303021201ac19480911e1e0c8c168834105e62d3c41a8b50838301ac1948117894e12bc5bf40078122001c5af806b065212d425383b505520b8c26282f5022e0fb20bcc39105d60e8c4fa41738122001c2a78b5e82132f74035832901220c945aa406b81222d54575806b002a04220adc3230a52147a035c09116aa01ac084c049161101ae0488abb012201ac084809115d60b2c16282cf057a0b5c104818302fa064c26984c7169e29940ae858880d70244598809115d6013c0ad8b5705b2098c325806b004d056e048800716be05662a684c4821313445a8405981222d2400b8058800f09ac00340a381c21e5a035c0e115e62d2202cc09102122cc2003c09115d602440ac8b57000e005c5aa80a31691001e579809102f22cc402c8b0900d6001c1d181098b2e2d22051c4330ae901ae04882d716a22f8c5aa405981222cc40b9802d00d6001c1d18091166204a45758af316923aec07086690fd60932003c09102b22d5c5988059000d01ae0488b09002a2baa02cc55d0252051c08f8ae301a2072c02c806b0ac601c42b2897880d704a409589010abe108a02cc2c5095e177c303400781222cc40948179025623f4093898f02b601ac0ac8b570aba156c08f8ae30396287450c8481052e08d420181090d2619e40518007001223d450b8059098905e60488b3102e707d45a6415b81222bac0488b3100d6013c55d415981222cc42ae84b5095e0e341d283bb02b201ac55d8091009e2baa035c12d025204ac46888bf00d622b20acc4af0aba12d41c683bb01222cc41d282d9024e04a458481591692036420c848c82b302441c682d9059604a416282cf057a05645f18aeb16a217e40ad801701c200144b2870d16c22e642648f0f16c9056e16782bd059602441628a65157612d409484b902562d4418e830912b6285c035890682b302445aa411d82f219da08bc4b509721b5418e40bb8682088a05ac25d02c9026e0488b49078a2e02048c0b515e6129c09384af0256026c10d81170aaa21c404881ef159a2b141de8abd04ba10f456f841b023a3b4a04dc0bb016a056404d825d0ea6080455981f10c923c1c0c1819315da2afa0acc2d905ae02d456286911599026e04d853a823b0d041938ac881370ef405a8ad9013602d455840e59d6a29e204dc1270256023410080bb016a026c5798abd15be005c0e88267000a1aa43b08ead0e1a0504750858d1752064c2718acd159e1a44263844b1589038e00b81d0817702d454b8ac0816b026c54b8af3025a04a409580b501c6002c00680bb114d038e04d82cf152e0b2c0b5815915e602d405dcaf115e902d657980b501c602ec0aa8b6881c7026c579855b0d222dbc18485cc817702d404d8af3024e04ac0718b6f06122de4072808d15e62ddc100821b02822e0435483bf1d8602ea072c127025610640f0805681c72bcc04d83030f162dca05dcaf307262dda05ac09b024e04ac05d8691011a0804071811d02b2039400488ed0f8202d425f4159825a04a409588b50012239208ec127025602343488a9715e6129c16584af059e0472072c0bb0d22038c093812b011a080454b8af3094e0b2c09684af059e0394462811d82e6132c787843d056e015a072caf3094e04b425780b5017202dc0a086a903a21e9c1fd87b281c7026c57984a7025a049c09484af0256002c00688a7115202e405b88af07f622aa05dc09b15e6129c0968127025212bc09580bb0382002c0ad800d02ba056445388a9017202dc45788ab04ba10f44588481052e2e3c30c809b023a0c1c182862b01ca038c36941c1952e0b2c167816b0381078604681e714a5070605d809b15e6129c0968127025212bc0e088b5118a02dc05c88cd119e097421e855b171e0c245298b968383026c09381290256002447288ed016a2e3c2c481e1176d02ee04d8a97059604a4167812b02aa05ac0e08bdd041a002447280bb11f508365ee812d025222d405d88ce8383026c0aa82cf152e0b2c0b5812d041a00243cd81c0841b04ac3e081c183a207020f0c127025618a20e0c12702561aa430a814081372a5c579812702560bb4348808f077a026c0e08ae5163e2c3458a875d0e1a) (q (ReplayFast.packedGroup 6 0x10aa050c3fd014109ae23d826a80af128c02b4505874a14120b1c55502c512e62688a2680a31214028428b84720a2a23fc361147909ee13d84b8878b11741e24269881a09a2228c45f0b250ace16b82b285230b5c51489d30b5229b451a858b09d20dcc228829107f20bbc114847f0b8a27620b4c4cd02d216d427c43058612057418289d6871f0b641c74597881201f2144c38900c505d60ba816f04722d6a130c37309c225d43b3830a849f134417f4207870a0cfa0dfc28904c2081c0df824e8b2302941c3851e8a7b27142914211880e0e2403e4087810e27e208cc487053a035408c420d839214f2077c20d01de08422c4c45d090601f22bdc45d090a3c9226ac4d507b20be225bc42d00f9039e25b821909ae039a23ec11f0ab62b8c77885a5099207ca0a5c48307da12a421f40b5816a052c23e457583f607f403d456589aa1c9a29dc41b0eaa2e6221dc43b0f0a141647b877a89ef1554260c25b03ed09560d8817d04aa011a25fc4a3097d053626c814c8753132c18a84f70b6616c415840ef82aa057c6bb40a180de08b41d480ef014112fe1ab8b82841b30dc1068c2e897737ec631815f1c9d12e62ef87ac896b09fc44f44af88ba10e45fe854b0f0d12b60fa89d302ae196c3ac44a79d7615b43368758891b0d4418882fa89030cc403e447982ae1a2a207c40f03e629fc0f5445b85b208a2073c0e702c9114e21482ca88970ed4482415185ae089a035c34900d5039e0738151175a0942220c3d3076201f221dc3a503ea243a218c0170af510ae26882f904d20c8a211c4c30af90d761a6832284f30ed42a6856105c503e67a889c904f203e2105c35d0415100e33987628803120c21f41b9843206e21fdc55714a5022e24383fb087a03b4020808a87f7121c53843e9802e0b5c2bd43778ab20dda10dc4d507c6086c2d08a0f10e10f16242837900f90ede20985bc871f116c1c7438b8a0208ac3ba85d286ef09740fbc1ed03ee07ba1b6c553073e0e7421083cb00f90d7e06f80d904f2227a18bc5a9151208920fbc237030207dc0bf414f89b2053a0edc1db00c10c3626882fd06020c4c1f0807c860f0c244b0804f0bce0042182ca830025087e021821f00950bce0c285ae85db2fec27442e78a02320a16ac2d11b660f6c73342d187b20f746d442cf83561e7a165c17100ba0342162c21716b50b0e0f68bf500a5088e20382f104450af6122816a8293052430242b7802e32ba158cec117c2091c4ee89de840717fc101429b863a0b8a14cc40700f90a2e14c809084eb09cc158426b85ce0d12134c46304cb0e0403e4255870a3b22128c275053601ea11ac3ad00f9088e1bd831c843f0dfc0344215898e1d92109c41306f601f2108cd6702ba35b2106c1571861082e1a7807c840714fc28d41f98e221bd20fbc29f00a5079e04780950057104401541e18216023a03bc39d0bea0e82003c00700ed0676003819c838f001c481405d800e01720e0c0070b2105ce00388e68297001c0a5412d800e236a095c00711ad04a60038316824f001c1454117800e0d7a087c00708a503fe00383b681eb001c07f40bb800e2fda052c0071655026e0038b5c8123001c5874053800e014a043c007085501fe003890c80fb001c25d407b800e0b52035c3310645016600384ac80af043c5344049811e00ae11d80b080370b5c03f400795e6001c5b9800700f60b0c25384af00b210fc2e784b501220fb402b8171049601ac5ec8b1c800f173c0968007160a2e0400d8b4501c2005c03d8bd305ae078412a8685096a024425383ed0596049c15e8ae9043e05c40b284190496032a00dc5cf000e2c1403d8bd31702016460084b50122129c1f684af087a2fb408b83270836006a003c02b0092173c25a8091094e01ec1f68007024e04a4095859f0f7a1f8c03e87f68093012403d802b15ee005c0e8808700b22f5c04d84c11799026e02c85cf096a0244253807b07da12bc75f82a90879021e34e807b00b200ac5eb82c5095e181c5e780c5179a0cdc2918183171e1dec59d402b800e01241e2808704460d0416b81d100b20c9c1918a1b08320ca404d8059095e0b1430482550c9a07442e784b50122129c03d83ed025202945a38bff01c200ac4b58505044d029602c84af058a18240e880a5018a2d02052c4a70b9e12d4048807b07da04a4070857b12da17244b5409b960e031457e408780b2173c25a8091094e01ec1f68bdd002e07040b88af8809301242e7807b16de026c16b8059170a07441118341018a286c5bd40598b9e01ec07a81c700b22dbc04d8087017610c2043c0f50b9e016403d8b6f01360b5c0e38b7700ff00142f440598c2204a407a81c70b9e12d404884a700f60fb4003812703ce03f40fb805900fe16743f1407f8b9e12d404884a700f60fb407a81c703ce07dc03f8059800e03f42e1812702560b5c14383c500b2099c38682230772021c478866f0682080c21883270832084c05280e100da0e3c0b940a584ca049c09688c9025623c40048401000e029433a86cd04a107de0e385cf00f62f4c16b81e083cf001c07a81c70b9e01ec58c8b2905ae0f140028223068210c42f48b1e83c32c145948b4501c2016207ac1e101ea0ed416582c503cd07860e380f5074601ec5de85cf000e0e2c03d82c3049a1c241c78bda81eb084403d85cf096a) (ReplayFast.packedGroup 6 0x67631c8012817b007c16f80bc826b32bc6668cf519b633ec2568cf8817b28f40094085826a14f200fc01305e20b8c042837d017a0dfc1b284ab05ee140c0ce87ab0f2e115c19586f90f06007a059c0990f29007e13080b3003e0eea0cec01305e20b8c042835105ee016406c801f872e131200ec19d003a007c416419d8fe600843f340d985b233cc63a804f1aa102ce2ae850304ea15bc3dc408580260bc417183a309120d0402c826105b204b407f807d033a0ec42338cf31c1e31d46c58e8503ea02143c0877a810b000c16c86970d3a195433587351d7636ac6ee80d91ea203ec6a8804f0071004e13082d905ae004c72f833701660f9467480851bae3afc50d842700fa01fc02f835d06fa0dfc63583bb1a923af4027870f0ae61ed43d487b709ba39aa059c48309120c82042c0b305ae0b640098e5f04c20a941f28d8301e233a4070855504c2004c1f282d705b2380c26286d509ae39ac717815702de1f92009c085002502c642c87a7003e1fba04ec51b0a4a1312042c261066e021417c83210912044c03e4085866e017c1ca805c80bf017c171401380261b9c13080b1023d004e16b8d81010a004c2a683b5013a112c16b833b05c60c647308e01070e12ac03f84c50a6616442698193030629dc716409d876a098403e833d04060a6a009c08500260b5c1308e65013a083403e833d05360b8c1e7876e841b0b5c19d82e318d20c0c18c8e01013239840af81f50b160b5405cc5a905d9027616b8e65010a004c13083a307620e541cb807d06ca0cec6348099013a0b5416880b90a8a380478c851f0a3607d471681830bd6110c4f440b985ae39945dd8bbf04c2140c73085a90b722234437844906561bcc36d84771141021600982d707ae36a46c0809918d1004e16b8d8105ae098416c83bd0422169c009833d067601f42c483d506a60f5c6d48085040a38b42ad80d11e32103a042c08508061632009c2110b4e0b5c28187cf01721f4c171844f0606380463483cf0fa20d9c19586f90e9e0834730815f09d21244009420d89b613d427787c1041a1f621e7c07f0446044c1cc8a5281731f3c13083b101721f4424484f300fa12fc3de40bd826a271429040b986ce140c16c82d707620e541cb87d7089211d419586f10dfa1c5c1a2841f005a02cc05c80f30f7902e605980b9017a1efc5ce87ca84230b5c5dd8bbf0a060b643ed82111cca0f3c1d883950fae10ac3e78449095e13cc3e8847506ce0cac37886fd0e2e0d1420f802d016602e45cf87be89e70b5c130848900fa339c1bf801f0f2912be3e783950fae0ec41d182610a0601cc3de86670cde12bc3e8848900fa12fe09a89c506fa1482257c44905b20b5c1de847506ce0cac37886f30dfa1c5c36d8345083e16ac16a80fd010510ae3ed821105c20f3e16b8e650fa6157c2b187dd0f8e07be14081ff0ab6034411b845103dd084616b854d076a15e42ff83cf05c60e7c3e784830422339c4e28795003e1ef21e7c2610676162422542618a060b6416b84b107e2101c204840508160b8c19b83cf19ce31a46c08e5f079a0f2c6d48e6701321f4c3e6842b0a9a15e42898519138a1f643e187bd04c200743e080690f2910ae3ed82d705b2397c73285a90abe158c73087dd0f8e144c14084ff047207fa1e7c405080e0b8c19b840b0812128425884a905b20f241e883cf1b1631d47438dab01321f4c3ed84bf09e610e42578e850b52157c740842b0fb913ce07d82d90fae0d7c6ee80f301721ef225fc40908160b64203840505c60cdc1e48d8b07a236ac63a80990fb60f3c74387bf0fbe16143e4847f163510ae2ee8130882310cc16543539d0e0f4c7334347874607c4038806f0afa15fc50789c511c90ce61e181f5074a1d5c4f94301843a05fa132c0150b01046e279878c819f046c067835309a229bc1938429072a10aa067c35304ca033c191426584ca185a17cc4290b250996214842105f1046e1a9832302360d4c268806b068e2e0a08dc11b06a61344281833908220c041e882648237046c19b85ac866716241934129867204a217cc07d07922b8a094c33300f9046e08d835306460d4c26884bf05f20e04193842902522e0a25fc35307920c9c2c480cf8706033a08dc353064e16b425f842f00f21bdc12d817f030206bc08d88c6897f16b422e837709a210f41a384be88230cdc6db426585fa0c041f08264868f0d4c4f641cb839608f41db82fe862f0c5c2f9834684a3104404941ad964a124c1ad845d14fa012c088843c834306840d6805304a1168e28085a28c37006464e461983e2080408f46158852108411a8ae28c23162c305c68313ad0cbe1de832e8377057c0dd460584a6050c03d41a780f6001c0a14199834e0a040cc45f984b62f521c7c3bf074a0e3a2fac3bf0bd1179e1008a450271177e34e86a908b10aee15d89e88ba7102c2c44241850a146476c40b1848202c211cc239047e047a0a2c239028917361c280628b8b07c40fa80bf1cdd16f674f8325067201f22ddc35900f916d618186dc8b670d5c03e45b194f21e244f94425866a10922d1c2d904dd0946128817e8b3f1974371459d849a19a439a4593884201f2083c30902ba1ca4083457b88ba25dc21f436389120d8a134c48504d215ec22e831f1e4d05160e7814502d5162e0af8138861f0b5c187442b86a6))) (q (ReplayFast.packedGroup 6 0x1a2026c2d905ae013403780671c5d01be16b82d9002633a473681531c062fa434b8ea9027e064c034c17d16a61a32033c04d05ae0b646748d49002639b403c8153000604f4033816718d6076c701804f17d206143ce86970d3a064432286550ca217545a98277001e00943d18193028a1e9c11680370f4a02dc0df406780260b3a010c55b004207da026c1ef0011008611c825304b2024404d40098026002425484b1080e0bca004c009010611fc16e8067009a0ec404183d9062a0d3c17882f5060612ac0378153077a0084034816f1b1a35ac6c98caf1b222fa416386968107019c026849f00de054c00982d71cc631a46d483ed19ce38045f486970c8a154c1d882d71b022d6418189d505c5013603782d700ce002405680b31b5231a40098e6302a60ef46738e0117d21a5c322866f036a01f46c0809916b2003c0418303009a03ec1718379008902ce1e9811700fa27b44f884d902dd02b603780670406004c1da80ab09721102055c2d7015636a2037c00900ce080c00982d707b639a4731806f076a0e541d88e650c0636042f68ce701f23754079824680df02cc25582d70026019c1ed8e63040639a4056811b1cca180c2f687dd10fa3604036806f1006065c429411b8012019c1eb80ad0406112c21f810b011a051410f40b385ae019c1ed8c69040639a41ee83d7002601f46c080b31cca15341a7844b13aa117c78d82e281670b5c731815319ce38045f486990e661a5c3228185097a17b40fa851106520b8c1818011016607540c8828505bd02ce00e846d107902b61228a608013048403383c90236110418883db015a004c10183b50762180c1cb80b303b60d1413a835306ba00241a88099026225ec17b87db0b523a5c2f68e9280131f74004886686bb04c4130c20318fe004c63c85ed18fa25ec1308c7686a71ee43ca8351013231fc2f68c7886a336bc2f68db4868b355c63d8cf9068a013c3ca42ed814a034213acd8f1b2a32bc6198d090bda0bb208dc12104ea0c5400982f50236088c298816e869f153439f845f089509d6090806705c60f2413a89ed078a034213ac27502410d166d88c7b0132364217bce911d1617b4746423f85ae004c73182031cd217ac2f68e650a9a1cfa090c2f705ae339c6a380131cc6080c73480b300ce31a40ed804f0f5e04843dc85ed1cca15342bf85791b021cec50784f50f2a0b8c03684b50f2d04863d7820300260b5c09087971b0201c403687a30f2a08fc53042f785ae339c6a380131cc6080c7348067076a0ec473286030bda31a40ed82ed809e1ee2174c1f50b5d0b7e13e8852848f038440140b385ae019c1ec8ce71a8e0b441ee8c6903b6013c0598d8081570b5c6348e631cd239942f683b10156180c1238d80858b0b5c7308e670026398c1018e6912f639942f685a9113a180c232846905c509862d4889c848f02643ee406785b20b5c72f82df18ea0c5423f806707c60ba2033c2d905ae397c16f831509960bf416b82d91cbe0b7c18a847f048e019c2788e8718ea004c74181530a5203643dd8e0f19e609843db8585030a2a3c1628e38848f0b6416b8e5f05be0c5423f84cb07523b04507824713ba362c1768489069e03fc0ed80d900fa0b8c3ca87af08d601b43cb42f3880a188a176c2d905ae0bf472f42e983b6036413042df85b20b5c72f8275824e05ba130c2d91b56362c059c0ad0165084679a8b7503ba0532101c2e90255067e0cf889510ca1384412419f833e207c26e8822833f138c26f8862833b0c44171837913e104ae05a819d00260b6416b8e5f1cda39bc6748d831c06061436581f50d3a1a24108812b083210dc6eb80f301c23b143f587e70496067a095c2d705b2004c736819d1cde084472f85e1064a01742a8812b04060faa108c2d705b2109472f420d9d62360a101c2d705b2380c72f800305c633a419481851b0631ac365869d0ca23ac44e08dd71a9210dc07c419f84fa067a0fcc2d71baa360467380f301c21f8a0f7c2d9019d067605a819c833f3b640c0419d8a960b6416b819f00b233a479d80bd099e06741f2419f85b20b5c72f84d11e75067624185fa817b0b5c16c80131cda12f42038409080a0b8c2bc8423065217ac0f882f31c0502e625e818502ae143a02ac3350901007e2c7819f1e19004e009826105b20b5c1de8059003e0cf419d858900fa11c41ef848909160d4c1e983e119e636ac0ce8e85017a0bd418a82db1d0223cc63a85a910ee223440a80b910f60eac223884b083a299c38c87b70dfe01540188344817b0b6456a8e39145a3a0424a8e0e8173223445085c7113a144c296401f802601641308503003e02f417183150622080c1ed83d307b201f4034854d0bfe1cfa034c4450cb20b8c16c88f3004236446c98d8d0b5221dc437887b0fb60d9c1fe832b03f20e9a010c2e311e61964181802100d202e40af8e8d1b5a07d404c87d30fb61f1c2af81ef0fb901a663e8c7b18ee16a443d87db00da200423080d0804300846278c7d18f601a463b4021804202e670a8e111b3e385c2d480990fb5008610680211b6236b4034c0b914f1008604c8b590f9e1f0432280690d2e1e5409b8a79004233e2106c2d705aa3a5431e8b588407004c05e82e3062a0c0c02c82d918ea3a046c58e0f02be06747428a790d2e19143948b5909d236ac2d483e31d0d) (q (ReplayFast.packedGroup 6 0xb84571400d80720b5c006845d0026029403483850171003601c82d70ab611740158d4700620aa4009804d014a339c19f8207096231a402787a90f3600343ca817b11a500c6037817100de00cc033803901a6121c015890b08ba00e416b8d811baa00ac6a38ce701e607e407087f5006200d43cb85710fd1034e22e80d31e7900ce033803905ae339c1c28379094612ac6ea802b1a8e360407980e10fea1e5c018803303f229c43f4406f80720b5c0338013040601bc03484ab09460e1421f844b017303f4634406f85b60bb2033c06f00ce0e0418a809080cf00ac01c806700de04541ec83d3009a080c009806909560e0c21f8be104f225ec301819f1aa6377c6d682f701710206015803906f20d8c034406f8102093a033c3db00ce3d3417d84c305b60e72033c3db049e0b6c134839a80570b84033802b06f201bc571806681a7118c11a4067805600e416c82d706c2397a015c02b05ba00e416c82d71cbe27b417d803905b20b5c0338e5e817b130c02a85bf0582090c5ca40558986108c02a8578815f1174231839a80cf12e4048404581321f02015c0bd0ab6034c05783810056123456a856507b6011c0228561054603540c3402b81a602bc19d803900ce2b8c154843500560784055406781a602bc01c82d719ce0cec7318c69070212c405e855b13aa03f42258d81008e011470082a3021603540c28da9003e0b0c03340fd85ae080c734804d1cc6399430185ed01f9034e05780bd005a0d9419d83810236048409582a901a50486251855b13aa00e421f85608237128c24683db0c2503f63dc88670017002c41340d380720b5c7318ce71cca37545df8bbb0ab627540b8857b033203cc6c080e10fea1fdc3f8880308f60fd413585ef13c902f61c280ae816f05c4571842d046902be2ad89d500720cfc17080ad80262b8a015c55b15c63b3c01581ea8153156c0fb408185b62b8a01cc2d9019e00e2038c3ad05f101561408608807300e40568055066218541934055866e0b6416b8e6d19d202a416c82d700aa0cdc040843710d639cc73680ad065212f46c180af04b613dc73881f70a9e39bc2f68511110a229440187430b061cdc2b380710ad102be069830081030b6416b8dd700aa106419b8e6d066a00e419484bd0102170c057886b090e02f4288883d102e1d0c36f8775100602dc2ec40bd85b20b5c6eb8ce90006360c07980e11d62201432785c90b31020616b82d906ee39ca02ac32700730d5c0f780ad063e0cdc02a80bd05b20b5c01c8e6b19d239b41948c6b1c060b6416b818512c21a7432889c106b6352201cc0ad063e07bc19b8055017a0b6416b8ce91cda0d041948c6b010203ec01484931a9100a600182d905ae013c01c86530c9600a4054c1851c05020602a80ad063e07bc19a80bd01fa0d7c16c82d718d6360c04c807919d2375c07980e10fee1f8c3de8081015208ec3f6411781c2360a07ec2d705b233a41f884db0636360c1af8dd701e603843fb87fb0fe211cc1e387150dda0c2c1b983750ffa07143cb40c98f6a1ea426e87b6817b0eb41cd40b981fa205a059c2d7104e21e443383431dee1c2a056c331066a01a403f80a5064d024603480a501220cd403f8326812301a404882d705b6029416c80d11cbd026e0af8e0e812301a417882f50107004c5c1406985c20ca4101801305b20b5c048806901060cfc4f68bfd19ce360423584691cbe38047348e63030a026c0c485ed1cc9020e03480910652004c0418ad517fa02b41cf84c305f902b616c8e0f1d063a0471c8cf30172061429b8a7703262d8a041c06905ae0b6472f8013067e2ff44ea81890aa60b12034c0ad01220c9c17c840909060db42e9839908660cd4059806906520134101801301e602f40c5873f010502f616b80bd02fa2dd40cf8e0519d6061473a40bd85ae20bc40d8831105220e43e187e706d208cc271800d00da048a059c0b305f20702056c09106520134101801305b20b5c25e80ad13da360c7398e6d1c0633a40c28333081227f42e284c3017a16bc2f68e6e815b02441948333009a004c16c82d7081207bc73680c91c05024616c82d700de024405680cf1c0502b62448055081202b4194804d00260b6405980cf01930b6416b84bd19d239ac0c2819f0a6e1a3c287882909c620e2059c409009a131c4fe40ad80260b6416b80cf1cd9024603783290026000c16c82d71c1e397c7418091067e33cc2348185015a27ac34e8651005211fc06c40ad83e22fe204dc4bd100621f403885ae812301bc16c80131d06080c7448e0f1d0a17b419482d9097a33cc0c285af03ea362a037c06f08ba0342037c01300de0cfa041c2d7097a060c347819f1cf239d46c28e771c0a17b4174406f863e0b2a026c021009901ae283883680d30f241e9805500d20f4c1e4805506920bc422082e280d301ac17c8320809b002416c80cf0099019e04c87c2809b002416b82d902a6380c0098e6d009a0fac1f38203000613dc6eb85f1091210f4192832919d22fa40c2869d0ca20832026c00900260b6416b804d00ce01a473682d705b2380c717806f1bae042c10f81cf028a0af4046406f82a6000c16c82d719d2360c5f4818501c21a5c34e8ea90ca21a2409f8eb103260ca40c0821f064a092c07d8419019101a6026800907a20f841aa80550645019e02680130352) (ReplayFast.packedGroup 6 0xdc005809b006600442948be08017000c01b8029001a207401f800a806f000c16c82d71cbe13447a984b913da020a014c00305b20b5c72f801d86c206c425c82a1008d000e004807f000600740518ebc803b027c03f817703de007416b82d91cda000c0e68ce900120c8c1a08529007e064414180371bae035c63580fb0082352402780290f72141c3da4037800607bc00e82d705b239b403f8009064614a404f81cd03220a0c01b811719d100de00487f30ffa141c401400380fe027c0e68285032207bc00e82d905ae000c6eb8009013e27142f5818300fe33a400980370b8617f4737832302ee0a9401f8e0314e6360c070877b03ea20143f987970fc61fdc34d84a706e21cdc22783f3055e15a201bc01d0006002419282a50ed9000e004801d05ae0b640f7809f050a271403f81cd030633a45e28bc3001a000c39280ad0a06286c28a8d83068200fc7018177016202bc6a480d718d603ec151804f112e00dc03d87ab0f6a1eec22b80eb0ca608841b7828d06563ad437d813703921ac2057ca1b0082035a056c2850f5a0c9204fc01d03de0b5c16c8ce9013e008c4e2801d03de0b5c16c807f0012148c73680a5014714a419140238012008a04fc07f001200fc191407f82fa0024006807f0f42002400e82d705b207bc6748c6b009e2c946a4407f813e3b2200ec1ef003901c62a9836d08520e7a033c34b0b650076033800906460c9400e801300e2018c1be861480e3002419183250842008200ec009064a1084191801d00430ed4154807f05c500760048325064600741be82f90a5205f4347831b00e20b8a00ec06702920024192842113ee0c8c16b802102fa05fc2ca803f014a37646768d87003a028a052c00900d60294284850d10d9029600488730a162262010c067029200244fb82d7030602947038bcb1cf639f46ec8d8703ea1dec34e86990d121dcc00483250832003400184bd004202a4125817704ee033406585d90bb62104424881d107e0a5c139836f055a07fc121884a814b002400680a902ee210442685071091018e75e8ebf00c6147a04fc37f0645024613e81ff05920642037c34d0b7501ae004883d00d620b2034c51f0a36018e142809e808b05540224023803a1eac3cb80230f3900e61eb811103cd00d62068038801b00240068035164a01bc03182e300be0c8c19280690552101c17c4069890a0a2416c82d71a9231ac7018d8319d2013c048898700fa1e5c213806881231ebc16c82d71b0612a420984150b8a1e543d1806d032e1e5a031c00d006a01bc0c98063015a00241918b5302fa06440ec852f098e0b8c1118ae280c70024592819305b20b5c6a48c6b1cde380c031817d16a62a9c67481911b06013c16481f503fe1e8a031c00905b20b5c7018e6f18d62c946a481931b06018c67483231d7e07d402787a30302002422881e50139018e031837f143501be004806f01030c8c1928485069603fa037c1931e0e00240c98323064a12cc1a58071024901a60708dd680cf00244f040658842044a024c323064a0d2c17c4035801a0b5c0c9800918d200d470080491cc20b8c0af82d905ae397c1d183b51b0239940fa8a790d3a1a6c33587370e6a274c2b58da91cce0b542d38553099e1684061820108f238b2024c2d70012380416c8e5f05c60fec6c083a3076a39a44778e6519ce398c0fa85ed08861b2a01ac00d006a0b5c16c80c71cbd00d6006803503260c741bd83870a6500d616c82d71cbe0eb401a8039880e2b8a01ac2d905ae397c1d6800905c500360c9800d145500ce16c80cf1d010036015800c8063012404a402b8ab63c22006c193002207bc0c9802b05b23a0425c80310a8601940ba82d9001900c625c82d9032600ac2688e810a8e08440ee81df1c1e18ec005402b89a20d8435189f1002628bc79a401180120b6418a84cb05c627b44ef8a6b009a2f840a681c506fa110406782d918ea383c71c836102aa002e06c879a80130b6416b80390012397c01889df00720b640048c751d0200c416b8e5f0056173406c800b02a600cc29b80110606078c0b7401189ce1244008400b80720b64004800a80670b7401585cd001200e406c87b505b23a0401882d71cbe078c3d484e102de1e6a018c03905b20b5c0048e5f005601340198383070a2f84740800d98ea0364005c09b0f350026018800d00120e0418a809100690026004800d005600e40338013040601341ec83c900660e0c1c28be100d2355c67c897b001501a625583b5017a0672033c00d00620b84034400b9d1a31ec02780c88013003401880390016002401a806706f20bea034c035073a130c17f4035815e0e0416d8313096e0e6a005c0350062002c057855d016e003401c84b106f20cec1c0838317ca13542dc819f1d15002e2ae800d0072004c10183d90066002c1c0838317c225ec0cf82f6806b157400680390a0601a401a820307b200cc1c0838317c225ec0374035801a00e401a406f833e3a42034c503001a00e42e185ed001600d6170803480cf00c405780b6806b02bc1ce84c3033a0cfa005c55d001a00e41ec803309560e041c183850c06219c5f087b900160982019c091062a01a2006c03905ae00342258e650066004c101804d0102398c73485ed0ab603444ea82db0c0601a4448887906ca0e0c23a80b3113100ce0b8800d801a)))) (q (q (ReplayFast.packedGroup 6 0x286c20c834102f103ee75f8a1b08320d0476a40f5850e17d2079c5591e1e09743248f0717e609042f140eb802e006465240d581aa0e42073c0d30281038e00c806c81bf01b433b4053809a014c0a340d98b52057c27440d783ea02c206ac709013d034e03686a8819f061405840cd81121154049400380060aea065c00309350326001865e818b000c2ce40c3800610c205cc003071502de00180c4816b000c071400180060002059c0030cfd02c60018294815f000c2fb40ad80061cba055c003055502960018eaa8147000c13340a18006098a04fc0030499026e001822e812f000c1154093800608a2047c003044d02260018224800b000c002408780060822042c003059900be1da827905520b8c241802e81070efc2c0407f876a0aa4225834f080101ee00185348047000c117869f02aa179c011407980061292036c00303a100fe0ab803e8047055401f401f80da008c269801e804701ec10c806c803f01b400f8ddf1bca01ec03f8de31b82008c10b8d990672359200fcf0f00da133403c801e80ff0424036407b901a01b203ccde70a02378429f8ea4808b02345b68092803f01b47718dc10046379400f8de300f2377c2d4807b1baa0114621407b800637946e0801f1bc601e46ef806d00f6080418b815f188501ee7be806c80f3370400f8de30046379403c8dd502a23b0c76e8d6480f301b42668de30046277c18a83bd1aca16c40a9814f039613f200fc0030046379403c8dd5077e007c6ef82271dca275c621401f8006370403684cd00f63784117826f0d3e32f45f4801502a6007a03dc0791baa01b46f28023077e32f429f816900fe059c300807b036613aa03fc06d1616085468c8303002a0ee203cc06d09b203da036cdc10046310c03c8d9900fe377c0418de300da375418483c10d7e06ec2b1861080db075c0364083988637340118d650c72375401bc3c1006d01fe5ef806c80f337046218dcd02aa01b42aa80c103e2086c6ea86d51bbe162c1848ab70d2d01d609c86970d363ad475687290eb61cdc148406d9b9a310c6f280231b8205546b2806d1bc6008c2a78bef1bbe18e46ea83bf0612273c019406d874a07d453c85b10d161a6c2c384ec80d70f0c10287511dde296a029c1a10301013607a82590c0901161df81ba807f000c15f4029890e079a011c5cf007e37946e08c43008a378c6ee802315c60e8c6b281f50052377c1ff858a807f37046f2803f1b9901166ee8023055100fe6218155008a05043508eb50046377457183b5007d01160118ddd040208146cc8ae3023e3b3c049402380463774020c55b1e2100ce0dd86710c2100a66ee855b1e31008e6e083bd1b9a008c6ef8033005100fe6f18a791ac900a60148dd502ae18dc1848c42806f02641824033877a008c6ef82011b9a37040ab8ddd023e07c40148dd50272182c6214023898e008a014c4d100473d9c6ee401f8efa3462009c4830b2d00462418298801b000c377400b974a037a004c26f000700cc00882d70006002c00683b51cca36041d683b10746007c73380090052398c0098e01010a339c6348023030627ac34e869b006e19ac39b8dd500ea1cd44e98435012e36a473088eb011e1514086807c8047002428f81c5004500de008800305ae00cc0068d8107461a743358ebb19cd00a6019801105ae000c0148e69016a002a019c01105ae000c005800d076a399401f8d808053002c00683b500220b5c0018e650bda0e8c2b687590d3e380400882d70006002c00683b51cca36043658ce6801b002c0148ae301a2004c019800d05021eb2006c0330022000c16b800b15c6004c73180291cd200340208165046e0a7c02980a503a6071c2ba827f1cca360437385ed0fba21f40368802801b0044001800b15c6156c00f800d006e2132020c01100060b5c0058ae30026398c06884830ab600a412d8177087e029425581d314a63cd2019c03300162b8c00980d10ab60044001801f03da09ec01b88528067004400182d700162b8c0098e6301a2120c2ad80291cd2007c00682d903e2047c0f6827b089a00cc0a5843f108a213403c8089088a17b405087c48067002c0688ae30026156c0f881ed04f6047c019801100060b5c70081331cc600a400f844d04a605dc0a5806b041e071a019c01100060b5c0058ae300260344026855b1c02007c006881d006607c40f6827b104e00de529823e8067000c00682d702721a5c75481ab027e38b2014c011001604ac2ab839c803f000c00882d7006638b4005802907960b441ee804d1b02007c700804518d100ce073800a8053002c23e800300220b5c005855305520e741d680290066135c7168e611b0239941008037007f07d4700403780060b5c23c8e008067166c36c85a48053004400580290aa60e741d68087055213240b180030016002447780aa8053002c2a9839d00520e8c00882d70006002c6c082a91cca003418c84c91c02339c0fa803302a629e434b869b1d521cdc09f856b1c5a169c0dc403383ea000c16b84fd09f6169c2a2856b1cc61d6434f86ca805312c400582a90022000c16b8e6118d200a400882d70006002c6c082a91cca00340dc8e2d02ba04ec3508eb514f23802014c5c103e608f40e140118056002e16c800305ae397c005804d13be05bc00182d905ae049c72f400b80060b6463a82d71cbe) (q (ReplayFast.packedGroup 6 0x18c008406580aa34a40308d311a0634d428080e9021a106c69984f71a25018608880558356018402a8df100b237ca030c1ab00c2019431c806180aa02dc03080f31c0102de2688f0f00c302f46668e1900aa38040ec81db0d5202dc70985cf189e013c0928c4f035638440b7813b02ba064c2598143032a03b403088ce817b016402a81ab0022332c00a8e0d00da02dc0318e0680ab01540d5809185ca01965f7801080ab06ac02a82e50efe004202ac05503560b945ef801080bf0d5c29f8101042a104c10981290e9616f202ac1d9035601546fa8dfb1bfa041c1c78d6680ab06ac17281d900aa0044031805f1c3e38ac66a8e27002a168a02fc1d903560b9402a801100c6017c032810d012214046b9817b19ad02466b7817b19a101960cb8cd280bf388470e8ccf0a0202dc04d80b51dc2370c12d84b31532064c0488ea1040207a202ac1d91c1e385470b80bd1ad5004e010854d076a112c262805f00ca015400982a880c714fc03141db800233320ecc1ab03af00ac063801083ab294c0084111822234a2051c3b3011d00ee0518ead0076027a0e9ce190a02384a0e8cc150a02305a00dc3c10035073e2a0807c839730ac2808c2683930b9c64341c79936140464940cf802a033a06cc30901b101c60878070838b346c00b8ca281ff19ac76180fe838715dc59c405d8866153402e8904835706ac5a1880d10160a2c0c041c18002303a08dc0150235058e00a818502c506fe105830c8237013c08d41bb802a006465d41b9802a1b5a0dac419026506ce04b80ad011105960b2858a80af121402b419f867a0b8a0a5c14b09f5067621e84a306b229a2018c49f09520f94018410589861302041c01901c2013c762832d004d01be15c810480a70b2c214842100de020c029407180e200840ce819e83530dfc150419f85ca0ed42a6844b05520194262842907da102402a419d876a112c154806500be10a41e6807c820b0b241078104833300142fa4197877e005400d419189663b6454c418b8a9e13020c4c2a10d5504be00a8270820f349400a8cc880bb01741d041058aea2ee205cc385078a1aaa056cead00771c2407e4021866e01940564011802200847008df101e63834280803b1c0d020e2ad80b88077381419b8ebf14362c9420c8d690682332c6938015189a0574027803b03260604259824b018636fa010c02101060ddc70c40838042020c70785cf1c2e35ac1df8105003e2ea4384817919990416260825b0a9e2f5470a8d29017b05ec66640839be6156c2608e110b9e385c666801f002e028c0838c4e8043004404180211bea03cc6ff85011bf23afc50d85cf08320d0476a8dfc81730ebc0fd85b70af900862ad82cb06ee10846ff85011bf20cdc2628a1b004205d2041c01101e604bc0418e210172153c07985491c560efc66b84c10bd21a9c6e540b981e635cc0798e291c4203cc71180b90b9e38aa05cc3a501e604141848c58810704bc05c854f0a0203cc2a484c1017a371c70e8e2719a2106c00b8082830f08047ac417b802a0e3a05cc12f01e602e40318a1b017a14a425940b98a0238747128d6f0a020e9405c8b990e1233440bcc017013d02e66e384f704b602e45ea8d2e825f05e40c38501076a0aa4225812f00ca05ea024c129009105e60bc8187882203cc6e580a90596092c20c8cd707d235ca0bcc55b01e6140409784c502eb0cdc19181698a4a018a097c4111b8e02a4165824b083233441f48d6e817b0cdc75f82a5087a12a425580a5892e0a6a008c0111c02173c0528d691c0a03cc7068e03011e3b0c705812f1c12153c2628ccb0002349c2498b2508320cd419b826d07260e8c1de8995017a0154250841703c210f2097c45b0e4616a407483a50ace10642f68ebf1c0d02962088dbf011e02d466540118022029208ac4c1003d029605285cf1c2d02966f98e1102d2313a008c0a50022173c0868dfc814b029400840b98172389a052c0a5021a173c0898d3281730efc2f480fb022a3342052c08f0136042400080a5196e13dc66a40a580320292008c0111c3637dc05c81131a59047e1258419018502e620880b31b8900460088df5011e10446de80b5199102b60108a1a8023044c0088d2b1836156c0b486a51a6500460bc801118a2047c667401181e6156c05482cb049610640c380110aba02b422880890d0a04bc05c81690b9e05d205ccc5901720624629417598ae3684184815d156d00460c382cb084202a4129855b01e6173c0ba818b076a0aa439f805f00221eb419b82e2831705a462a4189866e027450d41758152092c0ba4187987a173c0b48dc882f70cdc02f801105c505d616584191ae20fa40ba4179882213dc70f816918a101c61da805f00e105d6604816919a901be0378129064505c605a815082d3041c0444167802a037a0b2ceb508b5058e036869d12c1058600b801e829f33f42808cf6829b140404d414b876e13e20a2c64b0141047e00a811e80c70cdc031414189960ac202fc33100bd04e61c482a082670e9421d4131802e303a007c099001d04ae03685de824f16a40dd40d381a6296a092c4cb0a7e0ac2091c1f502c1048600c871e823f013c184815d0237210c050411782aa2a3a08ac0150009044e1ad82551649044602c8d26821b0544084cec31dca0efc24740ff8c421b8a07ec3371d7e) (ReplayFast.packedGroup 6 0xac2ad8055184231a433e80f880eb0ddc0028c7f0ab6153c63a8c7b0836048c61940698356001462e40639b4e14046d240499af214046bf403b9ba614046e74005835600ec0028c5f009206ac0028c0b00b2044c62d8107183901260d580050091015e71b85011c6501261bb8c610a02319a01dc2cb083202a41258411000a010461f8c0b018630c2019c4b30a5201a2002c0330102015402b8677000a308c0008c10800b020402a805702ae01643a0873d09ca0014280837700762b4c6378bd1002630e40e38c9103ea01d201dc4530102015402b86771dca012401d8a1b0b6a0cdc1d682e28077015c040805500b200ec33b40578066020402a813d00ae32046128c130ab602a41658411002a092c20c80cb188e030c077405780660ddc0638057039100ee6068001183d00ce019808100b20014280805506ee00ec6138c6f191219dc3a085f50526071c27b8c48807700cc1c6803101020164002805506ee03dc01d82570e8a2a6412d84b309ee181c0c181930ba229dc6468c6d184a304c1df8264807702040198055007630946028c19093a19da01dc08100b200cc03180550076301c0b38c468077006401d406380aa307c63681bb023900ce1bb8057006600142808c38806702041bb803300ae072a019c033071a00c407b8bdf00b20014280837700c631bc648838f192500ce1bb801500ae0ddc0e8400586ee01646398ae115ba020402a808b000a321c5e88013193632640fa80c7191e00cc03ac4ad065e01d2002c37700b231cc0408c2b182e041c002408b86ee30ea002c38d010201641bb808b1a1a362400a801b000a358a045c38d006202041bb8055000a022c04e8015002e348c04184b30386064204ec3770036037c0cc8db917be36ea045c08100b20ddc02a8e7d1a9e061400a80d701ee39fa002c08100b20ddc02a8c2b192a07446398c87002a033c00281f10bea030464d40818226020203bc52f016e130c018823100ed02060408501035631746278c7917aa06c412d8c0f003e005c06f84eb18ed02061bb8c7e80d73afc19b81b4809b01340c081a103d901860fa859f14f2172c221403382ae05546474031837200cc03580610062133c26384c306ee130400f8e8f1d220efc09d8581002e33d2019c06b0066018401884cf0986130406f87410dd20204519801f061204c2040c01f002e33ea035c06b00c200cc01884cf0986044c33b81090982020405a80011a4102066548293198901ae26384cf00c200c4261806b1a02044c26080eb033101ae030806b098e133c01884c30102044c2608d5d1bda041c143814d1d35020603080310332005c00a84c70986044c2608d1c80d7131c267806100620ddc2618e9d036e13046f74031806600c426884c71b0a35a46c081131172037a018c4d1010231a426184c709a2018401980810116133c73380fb013a01ac1bb8da919ce032c018816081f702746a380fb19cd02760ab81c08117134470040818066018426884cf098e03cc04080551c163814626808b02ba01ac6ce408189a200cc07984c70986027408981271a9631b46758e7502aa0cdc0ba811b010227d2093c67701be049c64f84c10375049e05a84c1031103ee00a80ca813b00cc26880f3098e044c04e8c0d19e2140403c409d813a352c63680150255027628187410cee056404d403389a2131c269809d01f600cc0938e311c66336462d8163022634da093c0330226049c01980fb09a6131c03084cf098605e40cc818f021a14040e2825f1a89071600a825f19c905e67288d4319c6058c63241278066134c04e8061099e395466f8199002a044c69f403389a613440198e2c81f7134c0d68df2813b0ddc26884d301f638b419b84c306460c94152852b013a117c16940fb80c2133c2698033066e2c9407d8ce31a86041e00a803a8067018426784c709a6130c7208e3b1be60efc62e812713ae38fc37289e70065020e1ab842f064d018604180610106134c71c84d3010633742638e4509a238bc0898d3b020e060c0c2817d03b2391a083cc5f0c760c1a041c083035a0712041c083038a044c26180df0982041a041c4c3098e07146cb8cff0982044c6f48d5b020e05e405086870c9607dc640824b010507662958a1a838b383c2638e810986130433b801f016a33ca0e0c15518d906e626884c709a600420dbc11301ea357a0d7c25304b2069a0d6c11300a906a672385011c950676125853a832f179419240ab802a02aa097ccdd025e34ea0c7c18f1a2a005465c418f802e186a0c4ccbb0002345a085c1850289039e75a803e8197039c52380ca81f3294c63b405794a6153c031403f82ae179c01f4043836e0a740214031821600c407c8057087104a60fa812880f701ec30c80e681d703ac660417b8216012a07fc3a501fd056600083ee828b005c0a28ec680db044403641438a0232aa05bc1eb03d2130c30e408b816e124c59281ad08ba022c0ce413b8836007a094c5ed0a02175c04940b786b62c9424980b703110496263815882430d6c3b741118242007a025c04b0352010a083c1b9038902f60e08c20817312cc12d819302fe060c500408799de021c63840b7896202e2030c1ab1be9015602a806103b234aa048c1af031e069a032c2cb0152106429c406186ee06ac032809100c1019602a8d290356018417280651a5e))) (q (ReplayFast.packedGroup 6 0x199475a807317d2026471e8da3008e01bc02640578002014471d816518b901466ba84cb062a277c1de805101ee38fc1d285b113e6054c381849909f901466ba81f501ee38fa027c00101350116000854f011e011408a404b809e38fc1d2804a809f00142a780170229012e00082b517be3902023c007002a0012022c0b519b5010e00082b2801b00040064041832600f60008a5c80771d34002402d80020222003cd390002001c69d802d1a7e01640d98d36805b341402a83771a8a001c69d802d00730e940944037831e0012019ceb5005f0004049402d800e003c014c54f00621312013c001011d009600080788027031c009401b804200ba009c55b0082001c00080550046024c0738c24801f00040d580551a8201e4614400980020212003c0550ab600240038d40801334e41bb8012800f00040158d3717a2350c0498721183a294c06c8d3c800b0024000c377000a009c0008005006203dc19b8ebf008a00cc50d4005801e00140d58d74800b003c00380050356368c6f9801b1c5a00ac268801d01ee38e469c8e3f074a07d401d80c48037003c0038da3000a006c71d80c7098e38e407b863f1c7d006e003800f1b46001400083090c6a191432186970dc2162c30780db03e201d471c803d1c81003e007801b004a001c6b0800502aa02742e7801f1b260adc069401b804a027401480050bbe3b941bb800114360d0417583030036009e2ad80268053044c012805700b2003c45c4025835a35ac007c13d001e075c00780550226383c0078055036200740028113000e00046cf8e01006e13ac708400f800e00140078059022600042ef8ec31dca00940148057005a03f46888015196900b66878015196100960078029000a05541bb809d0bbe191c5ac83030037000475f82a5066e10f424b82e2801f00a4002815506ee001c00d800f1b6a00c401c80f71b61003e0028155008e00b42ef864716b2003c1ba86250306018c012828f037a066c35e866100b602d4021404780ae0274088401b8052015c00d8043813a007a01cc3a500c100a6014802b000a0554003809d003e01ec00b85df0c8e031c6738cf50dd632ca014c55b06ee009e0008a1b002605a4262401b802e33ca003c377000200a400d8007004e2f540d8862504aa012c28b805100ee0b840f2852f073e00c2013c0270036001c02a811100ad009e0d580290652006c66d8d75004e006c003801e804f005c002814501c202840c1864b0c4a009c0278d3880530ddc01481ab0036001c00082e30606001409c80f10086015403380391aea34e404f8709008e38b401584b9062a0c4c0768e39020606fc23786e30bfe338425d811a808f006c014800105c604e40218067000a06ac02a80391a720c0c1878cdb0682046c0af876f1c75010e1718bd50362007431282770086011c0d3837b041e270c275831c8073001401482e30272006c003801f0606177c7728057002e019c0d8801d008e1b74673402986ee00a41d1801b000e007c0d58e4300d238e4081803917aa336c0ce8d7480d300a400d81ab1be60ddc003801f074600041da8bd11aea23bc71f80af026900e603380d480530ddc01c803100020ed447583ad076200e426180010a8201f41eb8029074100e60028069000213142ab83b1075a153447580710bbe006c00380010a8201f401c806c80e3000402a8039039d01a626285590036001c00f83a301ee01a403880571c1d01c606a805702d901a600b801b000e000467e8cf3056e333467c813b0265019e00d80070221018e50080048037018c00d404580b2000419b8a1b008a065c1a5853f0952125c18e819e80c70004107807480af04ac002404580020c943a58196803700040898059000e006c0c08069008a029c122824902020cdc50d834b014a019a00dc0010036063408980590356018c1a58057064a04640468095057a102c096805f0535018e0bb83230a2e14ca00dc01b02f9001e003800100ea083c0244057866e0002024ca1b066e3afc1a5842700ce270c171812d04a1009608b8004800f001c04e8024800f001c012c02500a9001e0d58a990306000412b84b304b6001c0d8820f1a7207a40f880b10077005466d4025836205ea00dc001066e056a000c3770116000400d81ab0076016402b811308222a6412d818b09ee06a40c1814900aa009402485050102174472e40258356000472d85011ca5006e000808b000a016408981ab004a015c30685011bf20a1c00d81a900e22f447298e550e7a03642ad8a531c99006e002808b0356009428080011bf2044c306801900b2015c07a801b1caa018c0608bdf03e2032472640258002022c00281130356395c6a2801900923394050804f01c2192c02a81850049000604580f3022600040488019002e050c6534091800a04ac04840018116044c048809d000a022c04885df016e140468f8001198502de0798d230002331a04ec0b9000902460d6808b86ee06ac045800503a605542ef8091032606c409f83f70d423ad44f481831532038c00f40918356022c00281d30bbe12cc00f80b5029d022e72185011c7902063bd87891db901d60d7806982fe02440c04005800a01d400f84b303262a640c18069010201540028c21181e02f400a86a901623a840f8818680eb022c01884c50102001402a8075181d022e0348081000a) (q (ReplayFast.packedGroup 5 0x11c00a800318e5003e1bb8329066e003c01180351bb5008e19b81130086003c0dd8004801f0ca4089801704b6062c54c8183043a037420c8505010e003a00bc001000e380c00b815518d5005e0008e031b0600c401780f71cdd004e00380130226000463a40138226005c6348acb158e313c01380670025005e0898c7c80270efc7728ec314660bbc3bc839307f20da423a84471421002602c8d08800300040d680010152092c16584190ab613040038a53009e006c3a08c13186e030c6234001800e04f4015855b03aa001c2ad80010012004c0ab80f8802700bc6194009802e001a000c0070002156c0118c7a8003001c2ad804f0d3e000401381250012004c02d8114801333d400480b504b6007a004c55b028e2fd40f881fd01761ce4004404d800e006c02d8c40808b011402a40479cfa0614678404582263802020c007009e1a7c77084590082301a021c0271a9a004c6a48039001e062c64f80b51a2d00de00385d504a62d4c01b81e8807b080401e404198961b2c624403f800e019c0258043004a009c64984f717be3a646f581f501fd00de100804080670ecc685401b804a001a00bc55b0045001e0d5800700890046019877a800f06ac01b801b008e01443ba81ab000e043c00b8011082201946e740378356006c023802700a21dd40d58007021e005c00880b500ca337a00dc01b000f001c0d58cdd03560132008c0070356004401f8007035600440308113025d00460d5801100ba014c01b401180d206ac0238011009e1a7c3bd813701de01a40d5804f0d3e004409b815300be1dba008c02b00aa0484008406983063d9c0bf817d02e61144293851c800f06ac02c800719b201360d6802701560132003c1ad071a044c01880070096131477d854f19c635f402381f500d6033c72a4017808a33940028015002e001c1b58dd2805f0394017403f80b238ba01acd891cfa042c678402180b6003a00dc377024a15242a683b500562b8c06884830e7e006c1f6806f034a02fc0fe81a30042130403f401b876a2b8c2a68035081202fc0fe81a30982006a000c001007d019e00080cc8047000401140638002116a030c00102a1016e00080b280af000407440518002025a023c047008901360898006808f011c02c8e34808f00040238e490226001c0868e5909ee028c6e8404b80020432023cce108220b2c0548d7b023e3742022c0451c72156c2628001008a38e40158e2d19b604140b8801e808b37cc6ba80471c5a011471d804b19b501160008d75008a38fc0fa809b0d3e162c62e40479aea014471d805703e207d471f854f19b631740b7844d02be007c1a380e1005e) (ReplayFast.packedGroup 4 0x618e4000800509ee12cc00381410a5227b2003c01d0c72001425981931532060c0038055027a018c00d802d1d6a3aa400689ef01de1dec6454005803a01641bb801f001200640024009800e016409d801f003a18e4005805b0011002e02b80208003000c02c800b003e007431c805500022a640c1801b004630d2005c003003a000401d4003802a00040098003002e003c0138c33001630b40088c34801700dc003825b1532020c25981931db2002c01e80490aed004602585cf0065003e0008003000e015401281f5001e009c027801103062a6400f805b054e03fc6a8400f8002000c012805506ee00a46118c2b001e00e401f402980aa000c0128001000e016c0088183153231140078040804b000463d8c850096173c64b40238022321200bc0170027004c00a85f90002044c1bb801b1c1e38546b5819500ad004e2e78012803300646ac401780360152007c051015a00b2001c04500063604001811311720012001c003000e00946344003802e003c1928419002a000c099801b18e1000e000800f002a0c9420c8323000e00c400b813d000613dc54c84b30322060c0c981cd0a520b042828a7702d6052c73b4015800200a2001c04d0006044c021400382260ddc6a7800719e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24987 : (runProg 6 (evenMask 217) (s24987,get4 s24987 0) p24987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 53] [15] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 60] [15] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 60] [63] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h66 h69 h74 h85 h89 h98 h114 h117 h119 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s24987 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4179,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1360,(R Z5453 u127 127),Z1360,Z1360⟩,⟨(R u48 Z2260 48),Z6710,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3202,(R (R Z7531 u37 37) u82 82),Z3202,Z3202⟩⟩,⟨⟨Z531,Z4681,Z531,Z531⟩,⟨(R u96 Z1558 96),(R Z5787 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2411 48),(R Z6863 u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3441,(R Z7797 u37 37),Z3441,Z3441⟩⟩,⟨⟨Z737,Z4989,Z737,Z737⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z6090 u70 70),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u49 Z2686 49),(R Z7025 u70 70),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3686⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5202,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2067 112),Z6342,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2999,(R (R Z7257 u37 37) u74 74),Z2999,Z2999⟩,Z3877⟩⟩,⟨⟨⟨Z263,Z4293,Z263,Z263⟩,⟨Z1413,(R Z5649 u127 127),Z1413,Z1413⟩,⟨Z2326,(R (R Z6740 u37 37) u68 68),Z2326,Z2326⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7551 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z588,(R Z4727 u127 127),Z588,Z588⟩,⟨(R u96 Z1604 96),(R Z5868 u127 127),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2473 112),(R (R Z6893 u37 37) u70 70),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3498⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5069,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6144,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2784 u117 117),Z7080,(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3760⟩,⟨⟨(R u85 Z1177 85),Z5262,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6416,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3049,(R Z7318 u82 82),Z3049,Z3049⟩,Z3995⟩⟩,⟨⟨⟨Z346,Z4387,Z346,Z346⟩,⟨(R u96 Z1451 96),Z5713,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2346,(R Z6784 u68 68),Z2346,Z2346⟩,⟨Z3339,(R Z7610 u37 37),Z3339,Z3339⟩⟩,⟨⟨Z633,Z4763,Z633,Z633⟩,⟨(R u96 Z1648 96),(R Z5978 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6940 u70 70),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3566⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5125,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1977,(R Z6214 u74 74),Z1977,Z1977⟩,⟨(R u119 Z2869 119),Z7104,(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z3813⟩,⟨⟨(R u32 Z1212 32),(R Z5309 u127 127),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2204,(R Z6572 u37 37),Z2204,Z2204⟩,⟨Z3104,(R (R Z7403 u37 37) u82 82),Z3104,Z3104⟩,Z4059⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u70 70),Z4569,(R (R Z400 u68 68) u70 70),(R (R Z400 u68 68) u70 70)⟩,⟨(R u32 Z1520 32),Z5750,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2378 112),(R Z6813 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3397,(R Z7770 u37 37),Z3397,Z3397⟩⟩,⟨⟨Z676,(R Z4903 u127 127),Z676,Z676⟩,⟨(R u98 (R u66 Z1756 66) 98),(R Z6027 u68 68),(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,⟨Z2647,(R Z6968 u70 70),Z2647,Z2647⟩,Z3642⟩,⟨⟨Z1010,(R Z5164 u127 127),Z1010,Z1010⟩,⟨(R u119 Z2022 119),Z6286,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2959,(R (R Z7180 u37 37) u74 74),Z2959,Z2959⟩,Z3856⟩,⟨⟨(R u89 Z1281 89),(R Z5381 u127 127),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2233,(R Z6612 u37 37),Z2233,Z2233⟩,⟨(R (R Z3152 u117 117) u127 127),(R Z7463 u37 37),(R (R Z3152 u117 117) u127 127),(R (R Z3152 u117 117) u127 127)⟩,Z4121⟩⟩⟩,⟨⟨⟨⟨Z159,Z4205,Z159,Z159⟩,⟨(R Z1382 u25 25),(R Z5508 u127 127),(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u112 Z2274 112),(R (R (R Z6717 u68 68) u70 70) u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3208,(R Z7536 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z548,Z4693,Z548,Z548⟩,⟨(R u32 Z1573 32),Z5832,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2432 112),(R Z6869 u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3447,(R Z7802 u37 37),Z3447,Z3447⟩⟩,⟨⟨Z749,(R Z5028 u127 127),Z749,Z749⟩,⟨Z1828,Z6106,Z1828,Z1828⟩,⟨Z2749,(R (R Z7045 u37 37) u74 74),Z2749,Z2749⟩,Z3703⟩,⟨⟨(R Z1117 u21 21),Z5224,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u112 Z2074 112),(R Z6349 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3018,(R Z7264 u74 74),Z3018,Z3018⟩,Z3881⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4331,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1420 32),Z5669,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2332,(R Z6745 u68 68),Z2332,Z2332⟩,⟨Z3319,(R Z7565 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4734,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u32 Z1629 32),(R Z5872 u127 127),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2477 112),(R Z6899 u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3505⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5075,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1924,Z6162,Z1924,Z1924⟩,⟨(R u119 Z2823 119),(R (R Z7087 u37 37) u82 82),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3764⟩,⟨⟨(R u85 Z1186 85),Z5266,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2159,Z6424,Z2159,Z2159⟩,⟨Z3054,(R Z7362 u37 37),Z3054,Z3054⟩,Z4011⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4407,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1458 96),Z5720,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2350 48),(R Z6788 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3359,Z7615,Z3359,Z3359⟩⟩,⟨⟨Z642,Z4778,Z642,Z642⟩,⟨(R u96 Z1652 96),(R (R Z5998 u37 37) u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2603 113),(R (R Z6946 u70 70) u82 82),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3577⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5138,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z2004,Z6234,Z2004,Z2004⟩,⟨(R u113 Z2921 113),Z7138,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3828⟩,⟨⟨(R u32 Z1219 32),Z5359,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2217,Z6580,Z2217,Z2217⟩,⟨Z3109,(R Z7409 u82 82),Z3109,Z3109⟩,Z4075⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z4601,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u32 Z1530 32),Z5765,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2388 112),(R (R Z6848 u37 37) u68 68),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3417,(R Z7775 u37 37),Z3417,Z3417⟩⟩,⟨⟨Z680,Z4911,Z680,Z680⟩,⟨(R Z1786 u51 51),(R (R Z6036 u70 70) u74 74),(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7002 u70 70),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3651⟩,⟨⟨Z1024,Z5178,Z1024,Z1024⟩,⟨(R u48 Z2035 48),(R Z6294 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7206 u74 74) u82 82),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3861⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5403,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2238,(R Z6628 u37 37),Z2238,Z2238⟩,⟨(R (R Z3157 u117 117) u127 127),Z7468,(R (R Z3157 u117 117) u127 127),(R (R Z3157 u117 117) u127 127)⟩,Z4135⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4233,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u89 Z1390 89),Z5548,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2281 112),(R (R Z6724 u68 68) u70 70),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3234,(R (R Z7540 u37 37) u82 82),Z3234,Z3234⟩⟩,⟨⟨(R Z561 u73 73),Z4703,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1579 32),Z5855,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2457 48),(R Z6875 u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3456,(R Z7807 u37 37),Z3456,Z3456⟩⟩,⟨⟨Z768,Z5059,Z768,Z768⟩,⟨(R u98 Z1845 98),(R Z6114 u82 82),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2759 u50 50),Z7061,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3710⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5242,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6368 u82 82),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3029,(R (R Z7269 u37 37) u74 74),Z3029,Z3029⟩,Z3885⟩⟩,⟨⟨⟨Z309,Z4343,Z309,Z309⟩,⟨(R u32 Z1430 32),Z5694,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2338,(R (R Z6751 u68 68) u74 74),Z2338,Z2338⟩,⟨Z3325,Z7599,Z3325,Z3325⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),(R Z4750 u127 127),(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u32 Z1638 32),(R (R Z5954 u68 68) u70 70),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2481 112),(R Z6923 u70 70),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3515⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5091,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 Z1951 98),(R Z6170 u74 74),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z7092 u82 82),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩,Z3771⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),Z5280,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u98 Z2167 98),Z6438,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3086,(R Z7374 u37 37),Z3086,Z3086⟩,Z4029⟩⟩,⟨⟨⟨Z356,Z4449,Z356,Z356⟩,⟨(R (R Z1488 u21 21) u25 25),Z5741,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u48 Z2360 48),(R (R Z6799 u68 68) u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3378,Z7621,Z3378,Z3378⟩⟩,⟨⟨Z648,Z4831,Z648,Z648⟩,⟨(R u96 Z1656 96),(R Z6008 u68 68),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R Z6954 u70 70) u82 82),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3613⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5143,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z2010,Z6258,Z2010,Z2010⟩,⟨(R u113 Z2930 113),(R Z7145 u37 37),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3832⟩,⟨⟨(R u96 Z1235 96),Z5368,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2224,Z6592,Z2224,Z2224⟩,⟨Z3119,Z7420,Z3119,Z3119⟩,Z4091⟩⟩,⟨⟨⟨Z478,Z4613,Z478,Z478⟩,⟨(R u32 Z1534 32),Z5777,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2401,(R Z6853 u68 68),Z2401,Z2401⟩,⟨Z3427,Z7780,Z3427,Z3427⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4931,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1796,(R (R Z6046 u70 70) u82 82),Z1796,Z1796⟩,⟨Z2672,(R Z7008 u70 70),Z2672,Z2672⟩,Z3671⟩,⟨⟨(R (R Z1039 u68 68) u82 82),Z5184,(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,⟨(R u48 Z2045 48),Z6316,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2979,(R (R Z7213 u74 74) u82 82),Z2979,Z2979⟩,Z3868⟩,⟨⟨Z1307,Z5408,Z1307,Z1307⟩,⟨Z2242,Z6652,Z2242,Z2242⟩,⟨Z3176,(R Z7492 u82 82),Z3176,Z3176⟩,Z4151⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),(R Z4249 u127 127),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u89 Z1401 89),Z5635,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2295,(R Z6733 u68 68),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7545 u37 37) u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z567,Z4715,Z567,Z567⟩,⟨(R u96 Z1599 96),(R Z5861 u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2466 48),(R Z6882 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3491,Z7834,Z3491,Z3491⟩⟩,⟨⟨Z774,Z5064,Z774,Z774⟩,⟨(R u98 Z1856 98),Z6134,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2780,(R Z7074 u37 37),Z2780,Z2780⟩,Z3738⟩,⟨⟨(R (R Z1171 u21 21) u55 55),Z5258,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨Z2121,(R Z6380 u82 82),Z2121,Z2121⟩,⟨Z3045,(R Z7299 u37 37),Z3045,Z3045⟩,Z3981⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4359,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1444 96),(R Z5706 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2342,(R (R Z6759 u68 68) u74 74),Z2342,Z2342⟩,⟨Z3331,(R Z7605 u37 37),Z3331,Z3331⟩⟩,⟨⟨Z622,Z4757,Z622,Z622⟩,⟨(R u96 Z1644 96),(R (R Z5964 u68 68) u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2485 112),(R Z6933 u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3539⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5110,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1958,(R Z6182 u74 74),Z1958,Z1958⟩,⟨(R Z2864 u55 55),(R Z7099 u37 37),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3794⟩,⟨⟨Z1201,Z5303,Z1201,Z1201⟩,⟨(R u98 Z2179 98),Z6448,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3099,Z7387,Z3099,Z3099⟩,Z4043⟩⟩,⟨⟨⟨Z375,Z4519,Z375,Z375⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5745,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u48 Z2364 48),(R (R Z6805 u68 68) u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3392,Z7630,Z3392,Z3392⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4865,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6022 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2617 113),(R Z6962 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3617⟩,⟨⟨Z995,(R Z5147 u127 127),Z995,Z995⟩,⟨Z2018,Z6268,Z2018,Z2018⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z7151 u37 37),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,Z3849⟩,⟨⟨(R u96 Z1242 96),Z5376,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2229,Z6600,Z2229,Z2229⟩,⟨(R Z3130 u57 57),Z7456,(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4107⟩⟩,⟨⟨⟨Z512,Z4643,Z512,Z512⟩,⟨(R u96 Z1548 96),(R Z5782 u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2405 48),(R (R Z6858 u37 37) u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3434,Z7786,Z3434,Z3434⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4946,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R Z1812 u97 97),(R Z6074 u70 70),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2676 u114 114),(R (R Z7013 u37 37) u70 70),(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3677⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5190,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u112 Z2058 112),Z6326,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2993 u114 114),(R Z7222 u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3873⟩,⟨⟨(R Z1331 u25 25),(R Z5414 u127 127),(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u48 Z2253 48),Z6672,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3182,(R Z7496 u82 82),Z3182,Z3182⟩,Z4169⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4183,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1379,Z5459,Z1379,Z1379⟩,⟨(R u48 Z2261 48),Z6712,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3205,(R Z7532 u82 82),Z3205,Z3205⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4685,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),(R Z5788 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2428 112),(R Z6864 u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3443,(R Z7798 u37 37),Z3443,Z3443⟩⟩,⟨⟨Z738,(R Z5001 u127 127),Z738,Z738⟩,⟨Z1818,(R Z6092 u70 70),Z1818,Z1818⟩,⟨Z2734,(R (R Z7039 u74 74) u82 82),Z2734,Z2734⟩,Z3697⟩,⟨⟨Z1095,Z5203,Z1095,Z1095⟩,⟨(R u112 Z2070 112),Z6344,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3005,(R Z7258 u74 74),Z3005,Z3005⟩,Z3878⟩⟩,⟨⟨⟨Z267,Z4299,Z267,Z267⟩,⟨(R u32 Z1414 32),(R Z5652 u127 127),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2327,(R Z6741 u68 68),Z2327,Z2327⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7556 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z590,(R Z4729 u127 127),Z590,Z590⟩,⟨(R u96 Z1606 96),Z5869,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2474 112),(R Z6894 u70 70),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3500⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5070,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6148,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2785 u114 114) u117 117),Z7081,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3761⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z5263,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z2136,(R Z6418 u37 37),Z2136,Z2136⟩,⟨(R Z3050 u127 127),(R Z7324 u37 37),(R Z3050 u127 127),(R Z3050 u127 127)⟩,Z3999⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4389,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1452 96),Z5714,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2347,(R (R Z6785 u37 37) u68 68),Z2347,Z2347⟩,⟨Z3351,(R Z7611 u37 37),Z3351,Z3351⟩⟩,⟨⟨Z634,(R Z4767 u127 127),Z634,Z634⟩,⟨(R u96 Z1649 96),(R Z5980 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2512 113),(R Z6941 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3572⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5127,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1998 u37 37) u55 55),(R Z6224 u74 74),(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨(R u119 Z2870 119),Z7105,(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z3814⟩,⟨⟨(R u32 Z1215 32),Z5345,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2205,Z6573,Z2205,Z2205⟩,⟨Z3105,(R Z7404 u82 82),Z3105,Z3105⟩,Z4063⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z4575,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨(R u32 Z1521 32),(R Z5752 u127 127),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2385 112),(R Z6815 u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3399,(R Z7771 u37 37),Z3399,Z3399⟩⟩,⟨⟨Z677,Z4904,Z677,Z677⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z6028 u68 68),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨Z2648,(R Z6969 u70 70),Z2648,Z2648⟩,Z3644⟩,⟨⟨Z1011,Z5167,Z1011,Z1011⟩,⟨Z2025,Z6288,Z2025,Z2025⟩,⟨Z2962,(R Z7187 u74 74),Z2962,Z2962⟩,Z3857⟩,⟨⟨(R u89 Z1284 89),(R Z5389 u127 127),(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2235,(R Z6620 u37 37),Z2235,Z2235⟩,⟨(R (R Z3153 u117 117) u127 127),(R Z7465 u37 37),(R (R Z3153 u117 117) u127 127),(R (R Z3153 u117 117) u127 127)⟩,Z4123⟩⟩⟩,⟨⟨⟨⟨Z160,Z4211,Z160,Z160⟩,⟨(R Z1386 u25 25),Z5537,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨(R u112 Z2275 112),(R (R Z6718 u68 68) u70 70),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3210,(R Z7537 u82 82),Z3210,Z3210⟩⟩,⟨⟨Z557,Z4697,Z557,Z557⟩,⟨(R u32 Z1575 32),(R Z5849 u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2434 112),(R Z6871 u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3452,(R Z7803 u37 37),Z3452,Z3452⟩⟩,⟨⟨Z761,(R Z5053 u127 127),Z761,Z761⟩,⟨(R Z1839 u34 34),Z6108,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2750,(R Z7051 u74 74),Z2750,Z2750⟩,Z3704⟩,⟨⟨(R Z1119 u21 21),Z5230,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u112 Z2076 112),(R Z6350 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7265 u37 37) u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3882⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4333,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1424 32),(R Z5671 u127 127),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2333,(R Z6747 u68 68),Z2333,Z2333⟩,⟨Z3320,(R Z7566 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z4740,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u32 Z1632 32),(R Z5879 u70 70),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2478 112),(R Z6900 u70 70),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3506⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5077,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1945 u34 34) u37 37),Z6164,(R (R Z1945 u34 34) u37 37),(R (R Z1945 u34 34) u37 37)⟩,⟨(R u119 Z2832 119),(R Z7088 u82 82),(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3765⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),(R Z5267 u127 127),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R Z2162 u34 34),Z6426,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3055,(R Z7370 u37 37),Z3055,Z3055⟩,Z4015⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4411,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1466,Z5727,Z1466,Z1466⟩,⟨(R u48 Z2351 48),(R Z6790 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3372,Z7617,Z3372,Z3372⟩⟩,⟨⟨(R Z643 u9 9),Z4779,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1653 96),(R (R Z5999 u37 37) u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2604 113),(R (R Z6950 u70 70) u82 82),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3579⟩,⟨⟨(R Z984 u81 81),Z5139,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u119 Z2006 119),Z6236,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u113 Z2924 113),Z7139,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3829⟩,⟨⟨(R u32 Z1221 32),Z5360,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2218,Z6581,Z2218,Z2218⟩,⟨Z3113,(R Z7410 u82 82),Z3113,Z3113⟩,Z4079⟩⟩,⟨⟨⟨Z471,Z4605,Z471,Z471⟩,⟨(R u32 Z1531 32),Z5774,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2389 112),(R Z6849 u68 68),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3418,Z7776,Z3418,Z3418⟩⟩,⟨⟨Z688,Z4916,Z688,Z688⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6038 u70 70),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2660,(R Z7003 u70 70),Z2660,Z2660⟩,Z3654⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5181,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u48 Z2038 48),Z6298,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7207 u37 37) u74 74) u82 82),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3863⟩,⟨⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5404,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨Z2239,Z6632,Z2239,Z2239⟩,⟨Z3158,Z7474,Z3158,Z3158⟩,Z4139⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4241,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1394,(R Z5597 u127 127),Z1394,Z1394⟩,⟨(R u112 Z2285 112),(R (R Z6725 u68 68) u70 70),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3235 u55 55),(R (R Z7541 u37 37) u82 82),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z4705 u127 127),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1580 32),(R Z5856 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2458 48),(R Z6876 u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3463,(R Z7810 u37 37),Z3463,Z3463⟩⟩,⟨⟨Z771,Z5060,Z771,Z771⟩,⟨(R u98 Z1846 98),(R Z6116 u82 82),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2774,(R Z7068 u82 82),Z2774,Z2774⟩,Z3715⟩,⟨⟨Z1148,Z5247,Z1148,Z1148⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6372 u37 37) u82 82),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3034,(R (R Z7270 u37 37) u74 74),Z3034,Z3034⟩,Z3886⟩⟩,⟨⟨⟨Z310,Z4349,Z310,Z310⟩,⟨(R u32 Z1431 32),Z5695,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2339,(R (R (R Z6756 u37 37) u68 68) u74 74),Z2339,Z2339⟩,⟨Z3326,Z7600,Z3326,Z3326⟩⟩,⟨⟨Z618,Z4751,Z618,Z618⟩,⟨(R u32 Z1640 32),(R (R Z5956 u68 68) u70 70),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2482 112),(R (R Z6924 u37 37) u70 70),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3528⟩,⟨⟨Z894,Z5097,Z894,Z894⟩,⟨Z1953,(R Z6174 u74 74),Z1953,Z1953⟩,⟨(R (R u119 (R Z2837 u117 117) 119) u127 127),(R Z7093 u82 82),(R (R u119 (R Z2837 u117 117) 119) u127 127),(R (R u119 (R Z2837 u117 117) 119) u127 127)⟩,Z3773⟩,⟨⟨(R u119 Z1192 119),Z5287,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2168,Z6440,Z2168,Z2168⟩,⟨Z3092,(R Z7375 u37 37),Z3092,Z3092⟩,Z4031⟩⟩,⟨⟨⟨Z365,Z4463,Z365,Z365⟩,⟨(R u89 (R u85 Z1497 85) 89),(R Z5742 u127 127),(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u48 Z2361 48),(R (R Z6801 u68 68) u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3382,Z7624,Z3382,Z3382⟩⟩,⟨⟨Z654,(R Z4848 u127 127),Z654,Z654⟩,⟨(R u96 Z1657 96),(R Z6009 u68 68),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R Z6956 u70 70) u82 82),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3614⟩,⟨⟨Z989,Z5144,Z989,Z989⟩,⟨(R u119 Z2015 119),Z6260,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u113 Z2933 113),(R Z7146 u37 37),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3842⟩,⟨⟨(R u96 Z1236 96),Z5369,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2226,Z6594,Z2226,Z2226⟩,⟨Z3120,Z7422,Z3120,Z3120⟩,Z4095⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z4615,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1535 32),(R Z5778 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2402 48),(R Z6855 u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3430,Z7781,Z3430,Z3430⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4932,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1797,(R (R Z6048 u70 70) u82 82),Z1797,Z1797⟩,⟨Z2673,(R (R Z7009 u37 37) u70 70),Z2673,Z2673⟩,Z3672⟩,⟨⟨(R Z1040 u68 68),Z5185,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u48 Z2047 48),(R Z6318 u37 37),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2984,(R (R Z7214 u74 74) u82 82),Z2984,Z2984⟩,Z3869⟩,⟨⟨Z1324,Z5409,Z1324,Z1324⟩,⟨(R u48 Z2243 48),Z6656,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3179,(R (R Z7493 u37 37) u82 82),Z3179,Z3179⟩,Z4155⟩⟩⟩,⟨⟨⟨⟨Z249,Z4255,Z249,Z249⟩,⟨(R u89 Z1402 89),Z5636,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2314,(R (R Z6734 u68 68) u82 82),Z2314,Z2314⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7546 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z579,Z4721,Z579,Z579⟩,⟨(R u96 Z1600 96),Z5863,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2468 48),(R Z6883 u68 68),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3493,Z7835,Z3493,Z3493⟩⟩,⟨⟨Z775,Z5065,Z775,Z775⟩,⟨(R u98 Z1858 98),Z6136,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R (R Z2781 u114 114) u117 117),Z7075,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3756⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5259,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6390 u82 82),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z3046 u127 127),(R Z7307 u82 82),(R Z3046 u127 127),(R Z3046 u127 127)⟩,Z3987⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4361,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1445 96),(R Z5707 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2343,(R (R Z6763 u68 68) u74 74),Z2343,Z2343⟩,⟨Z3333,(R Z7606 u37 37),Z3333,Z3333⟩⟩,⟨⟨Z627,Z4758,Z627,Z627⟩,⟨(R u96 Z1645 96),(R Z5966 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2487 112),(R Z6937 u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3540⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5116,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u98 Z1962 98),(R Z6198 u74 74),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R Z2865 u55 55),Z7100,(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3799⟩,⟨⟨(R u32 Z1206 32),Z5304,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2185 u74 74),(R Z6569 u37 37),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3100,Z7397,Z3100,Z3100⟩,(R Z4047 u127 127)⟩⟩,⟨⟨⟨Z377,Z4529,Z377,Z377⟩,⟨(R u89 (R u85 Z1509 85) 89),(R Z5746 u127 127),(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u112 Z2375 112),(R Z6809 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3393,Z7631,Z3393,Z3393⟩⟩,⟨⟨(R Z668 u69 69),(R Z4875 u127 127),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u98 Z1749 98),(R Z6024 u68 68),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2628,(R (R Z6963 u37 37) u70 70),Z2628,Z2628⟩,Z3618⟩,⟨⟨Z997,Z5150,Z997,Z997⟩,⟨(R u119 Z2019 119),Z6270,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7152,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩,Z3852⟩,⟨⟨(R u96 Z1244 96),Z5377,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2230,(R Z6602 u37 37),Z2230,Z2230⟩,⟨(R Z3131 u57 57),Z7460,(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4111⟩⟩,⟨⟨⟨Z518,Z4663,Z518,Z518⟩,⟨(R u96 Z1549 96),Z5784,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2406 48),(R (R Z6860 u37 37) u68 68),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3436,Z7788,Z3436,Z3436⟩⟩,⟨⟨Z724,Z4947,Z724,Z724⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6076 u70 70),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R Z2677 u114 114),(R (R Z7014 u37 37) u70 70),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3679⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R Z5192 u127 127),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u112 Z2061 112),Z6330,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2994 u114 114),(R Z7224 u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3874⟩,⟨⟨(R u89 Z1337 89),Z5415,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2254 48),Z6680,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3184,(R Z7498 u82 82),Z3184,Z3184⟩,Z4171⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R Z4187 u127 127),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1380,(R Z5480 u127 127),Z1380,Z1380⟩,⟨(R u112 Z2269 112),(R (R Z6713 u68 68) u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3206,(R Z7533 u82 82),Z3206,Z3206⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4687,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),(R Z5813 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2429 112),(R Z6866 u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3445,(R Z7800 u37 37),Z3445,Z3445⟩⟩,⟨⟨Z739,Z5007,Z739,Z739⟩,⟨Z1825,(R Z6094 u70 70),Z1825,Z1825⟩,⟨Z2743,(R Z7040 u74 74),Z2743,Z2743⟩,Z3699⟩,⟨⟨Z1114,Z5211,Z1114,Z1114⟩,⟨(R u112 Z2071 112),Z6346,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3006,(R Z7259 u74 74),Z3006,Z3006⟩,Z3879⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4303,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1418 32),Z5658,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2329,(R Z6742 u68 68),Z2329,Z2329⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7558 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z591,(R Z4731 u127 127),Z591,Z591⟩,⟨(R u32 Z1627 32),(R Z5870 u127 127),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2475 112),(R Z6895 u70 70),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3501⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5071,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6152,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u119 Z2819 119),(R Z7082 u82 82),(R u119 Z2819 119),(R u119 Z2819 119)⟩,Z3762⟩,⟨⟨(R u119 Z1181 119),Z5264,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2146,(R Z6420 u37 37),Z2146,Z2146⟩,⟨(R Z3051 u127 127),Z7327,(R Z3051 u127 127),(R Z3051 u127 127)⟩,Z4003⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4395,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1456 96),Z5715,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2348,(R Z6786 u68 68),Z2348,Z2348⟩,⟨Z3352,Z7612,Z3352,Z3352⟩⟩,⟨⟨(R Z639 u9 9),Z4768,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1650 96),(R Z5994 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R Z6944 u70 70),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,Z3574⟩,⟨⟨Z967,Z5133,Z967,Z967⟩,⟨(R Z1999 u37 37),(R Z6226 u74 74),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2878,Z7106,Z2878,Z2878⟩,Z3823⟩,⟨⟨(R u32 Z1216 32),Z5353,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2209,Z6575,Z2209,Z2209⟩,⟨Z3107,(R Z7405 u82 82),Z3107,Z3107⟩,Z4067⟩⟩,⟨⟨⟨(R Z403 u70 70),Z4579,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1522 32),Z5762,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2386 112),(R Z6816 u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3412,(R Z7773 u37 37),Z3412,Z3412⟩⟩,⟨⟨Z678,Z4905,Z678,Z678⟩,⟨Z1765,(R Z6030 u70 70),Z1765,Z1765⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6970 u70 70),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3647⟩,⟨⟨Z1015,Z5172,Z1015,Z1015⟩,⟨Z2030,Z6290,Z2030,Z2030⟩,⟨Z2965,(R (R Z7194 u37 37) u74 74),Z2965,Z2965⟩,Z3859⟩,⟨⟨(R u89 Z1287 89),Z5393,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2236,(R Z6624 u37 37),Z2236,Z2236⟩,⟨(R (R Z3155 u117 117) u127 127),(R Z7466 u37 37),(R (R Z3155 u117 117) u127 127),(R (R Z3155 u117 117) u127 127)⟩,Z4127⟩⟩⟩,⟨⟨⟨⟨Z161,Z4221,Z161,Z161⟩,⟨(R u89 Z1388 89),Z5540,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2279 112),(R (R Z6722 u68 68) u70 70),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3232 u55 55),(R Z7538 u82 82),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4699,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1576 32),(R Z5852 u127 127),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2436 112),(R Z6872 u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3454,(R Z7805 u37 37),Z3454,Z3454⟩⟩,⟨⟨Z763,(R Z5056 u127 127),Z763,Z763⟩,⟨Z1843,Z6110,Z1843,Z1843⟩,⟨Z2754,(R Z7052 u74 74),Z2754,Z2754⟩,Z3706⟩,⟨⟨(R u85 Z1125 85),Z5236,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2083,(R Z6351 u82 82),Z2083,Z2083⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7266 u37 37) u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3883⟩⟩,⟨⟨⟨Z300,Z4335,Z300,Z300⟩,⟨(R u32 Z1425 32),(R Z5679 u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2334,(R (R Z6749 u68 68) u74 74),Z2334,Z2334⟩,⟨Z3321,(R Z7597 u37 37),Z3321,Z3321⟩⟩,⟨⟨(R Z614 u74 74),Z4744,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1633 32),Z5943,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2479 112),(R (R Z6908 u70 70) u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3510⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5078,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1948 u37 37),Z6166,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R (R u119 (R Z2834 u117 117) 119) u127 127),(R Z7089 u82 82),(R (R u119 (R Z2834 u117 117) 119) u127 127),(R (R u119 (R Z2834 u117 117) 119) u127 127)⟩,Z3767⟩,⟨⟨(R u85 Z1188 85),Z5272,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u98 Z2164 98),Z6428,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3075,(R Z7371 u37 37),Z3075,Z3075⟩,Z4017⟩⟩,⟨⟨⟨Z353,Z4415,Z353,Z353⟩,⟨Z1476,Z5733,Z1476,Z1476⟩,⟨(R u48 Z2352 48),(R (R Z6797 u68 68) u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3375,Z7618,Z3375,Z3375⟩⟩,⟨⟨(R Z644 u9 9),Z4788,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1654 96),(R Z6002 u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2605 113),(R (R (R Z6951 u37 37) u70 70) u82 82),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3589⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5140,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z2007,(R Z6238 u82 82),Z2007,Z2007⟩,⟨(R u113 Z2927 113),Z7140,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3830⟩,⟨⟨(R u96 Z1229 96),(R Z5362 u127 127),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2219,Z6582,Z2219,Z2219⟩,⟨Z3114,(R Z7415 u37 37),Z3114,Z3114⟩,Z4083⟩⟩,⟨⟨⟨Z472,Z4607,Z472,Z472⟩,⟨(R u32 Z1532 32),Z5775,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2390 112),(R Z6850 u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3420,Z7777,Z3420,Z3420⟩⟩,⟨⟨Z694,Z4921,Z694,Z694⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6042 u70 70),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2664,(R Z7004 u70 70),Z2664,Z2664⟩,Z3656⟩,⟨⟨(R Z1037 u82 82),(R Z5182 u127 127),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u48 Z2039 48),Z6300,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7209 u74 74) u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3864⟩,⟨⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5405,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z2240,Z6646,Z2240,Z2240⟩,⟨Z3163,Z7477,Z3163,Z3163⟩,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4243,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u89 Z1397 89),Z5603,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2286 112),(R (R Z6726 u68 68) u70 70),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3236 u55 55),(R (R Z7543 u37 37) u82 82),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4711,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1581 32),Z5857,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2461 48),(R Z6877 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3488,(R Z7815 u37 37),Z3488,Z3488⟩⟩,⟨⟨Z772,Z5062,Z772,Z772⟩,⟨(R u98 Z1847 98),Z6118,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2775,Z7069,Z2775,Z2775⟩,Z3721⟩,⟨⟨(R Z1169 u21 21),Z5252,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2110,(R Z6376 u82 82),Z2110,Z2110⟩,⟨Z3035,(R (R Z7271 u37 37) u74 74),Z3035,Z3035⟩,Z3975⟩⟩,⟨⟨⟨Z320,Z4353,Z320,Z320⟩,⟨(R u32 Z1432 32),Z5702,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2340,(R (R Z6757 u68 68) u74 74),Z2340,Z2340⟩,⟨Z3327,Z7602,Z3327,Z3327⟩⟩,⟨⟨Z620,Z4752,Z620,Z620⟩,⟨(R u32 Z1642 32),(R Z5958 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),(R Z6925 u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3536⟩,⟨⟨(R Z905 u50 50),Z5100,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u98 Z1955 98),(R Z6176 u74 74),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R u119 (R Z2839 u117 117) 119) u127 127),(R Z7094 u82 82),(R (R u119 (R Z2839 u117 117) 119) u127 127),(R (R u119 (R Z2839 u117 117) 119) u127 127)⟩,Z3774⟩,⟨⟨(R u119 Z1193 119),Z5293,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u98 Z2170 98),Z6442,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3093,(R Z7376 u37 37),Z3093,Z3093⟩,Z4035⟩⟩,⟨⟨⟨Z366,Z4493,Z366,Z366⟩,⟨(R u89 Z1499 89),Z5743,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2362 48),(R (R Z6803 u68 68) u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3384,Z7625,Z3384,Z3384⟩⟩,⟨⟨Z660,Z4854,Z660,Z660⟩,⟨(R u96 Z1658 96),(R Z6012 u68 68),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2615 113),(R (R Z6957 u70 70) u82 82),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3615⟩,⟨⟨Z992,Z5145,Z992,Z992⟩,⟨Z2016,(R Z6262 u37 37),Z2016,Z2016⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z7147 u37 37),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,Z3847⟩,⟨⟨(R u96 Z1238 96),Z5370,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2227,Z6596,Z2227,Z2227⟩,⟨Z3121,(R Z7453 u37 37),Z3121,Z3121⟩,Z4101⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z4629,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1546 96),Z5779,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2403 48),(R (R Z6856 u37 37) u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3432,Z7782,Z3432,Z3432⟩⟩,⟨⟨(R Z720 u74 74),Z4939,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1799,(R Z6050 u70 70),Z1799,Z1799⟩,⟨Z2674,(R (R Z7010 u37 37) u70 70),Z2674,Z2674⟩,Z3674⟩,⟨⟨(R (R Z1041 u68 68) u82 82),(R Z5186 u127 127),(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R u48 Z2048 48),(R Z6320 u37 37),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2985,(R (R Z7219 u37 37) u74 74),Z2985,Z2985⟩,Z3870⟩,⟨⟨Z1327,Z5410,Z1327,Z1327⟩,⟨(R u48 Z2247 48),Z6664,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3180,(R Z7494 u82 82),Z3180,Z3180⟩,Z4159⟩⟩⟩,⟨⟨⟨⟨Z261,Z4259,Z261,Z261⟩,⟨Z1406,(R Z5637 u127 127),Z1406,Z1406⟩,⟨(R Z2316 u37 37),(R Z6735 u68 68),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7547 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z580,Z4723,Z580,Z580⟩,⟨(R u96 Z1601 96),Z5864,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2471 48),(R Z6888 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3495,Z7842,Z3495,Z3495⟩⟩,⟨⟨Z777,Z5066,Z777,Z777⟩,⟨(R Z1869 u68 68),(R Z6138 u37 37),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2782 u114 114) u117 117),Z7076,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3758⟩,⟨⟨(R (R Z1174 u21 21) u55 55),Z5260,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6396 u82 82),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z3047 u127 127),(R Z7311 u82 82),(R Z3047 u127 127),(R Z3047 u127 127)⟩,Z3991⟩⟩,⟨⟨⟨Z334,Z4363,Z334,Z334⟩,⟨(R u96 Z1446 96),Z5711,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2344,(R (R Z6779 u68 68) u82 82),Z2344,Z2344⟩,⟨Z3335,(R Z7607 u37 37),Z3335,Z3335⟩⟩,⟨⟨Z628,Z4760,Z628,Z628⟩,⟨(R u96 Z1646 96),(R Z5970 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u49 Z2500 49),(R (R Z6938 u37 37) u70 70),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3542⟩,⟨⟨Z936,Z5122,Z936,Z936⟩,⟨(R u98 Z1967 98),(R Z6206 u74 74),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2866,Z7101,Z2866,Z2866⟩,Z3800⟩,⟨⟨(R u32 Z1209 32),Z5305,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2189,(R Z6570 u37 37),Z2189,Z2189⟩,⟨Z3101,(R Z7398 u82 82),Z3101,Z3101⟩,Z4051⟩⟩,⟨⟨⟨Z378,Z4533,Z378,Z378⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5747,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2376 112),(R (R Z6810 u37 37) u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3394,Z7632,Z3394,Z3394⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4889,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u98 (R u66 Z1751 66) 98),(R Z6025 u68 68),(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,⟨Z2645,(R Z6964 u70 70),Z2645,Z2645⟩,Z3619⟩,⟨⟨Z999,Z5152,Z999,Z999⟩,⟨(R u119 Z2020 119),Z6272,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2946,Z7161,Z2946,Z2946⟩,Z3854⟩,⟨⟨(R u96 Z1245 96),Z5379,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2231,(R Z6604 u37 37),Z2231,Z2231⟩,⟨Z3137,(R Z7461 u37 37),Z3137,Z3137⟩,Z4115⟩⟩,⟨⟨⟨Z519,Z4667,Z519,Z519⟩,⟨(R u96 Z1556 96),(R Z5785 u127 127),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2407 48),(R (R Z6861 u37 37) u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3437,Z7790,Z3437,Z3437⟩⟩,⟨⟨Z735,Z4984,Z735,Z735⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z6082 u70 70),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R Z2678 u114 114),(R (R Z7015 u37 37) u70 70),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3680⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5196,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2064 112),Z6338,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2996 u114 114),(R Z7225 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3875⟩,⟨⟨(R u89 Z1340 89),(R Z5416 u127 127),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2255 48),Z6684,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3189,(R Z7499 u82 82),Z3189,Z3189⟩,Z4175⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4197,Z158,Z158⟩,⟨(R Z1381 u25 25),(R Z5505 u127 127),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2273 112),(R (R Z6716 u68 68) u70 70),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3207,(R Z7534 u82 82),Z3207,Z3207⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z4689 u127 127),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),(R Z5816 u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2431 112),(R Z6868 u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3446,(R Z7801 u37 37),Z3446,Z3446⟩⟩,⟨⟨Z740,Z5014,Z740,Z740⟩,⟨Z1827,(R Z6098 u70 70),Z1827,Z1827⟩,⟨Z2748,(R Z7044 u74 74),Z2748,Z2748⟩,Z3701⟩,⟨⟨(R Z1116 u21 21),Z5217,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 Z2073 112),Z6348,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3009,(R Z7260 u74 74),Z3009,Z3009⟩,Z3880⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4307,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1419 32),Z5668,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2330,(R Z6743 u68 68),Z2330,Z2330⟩,⟨Z3317,(R Z7559 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z601,Z4733,Z601,Z601⟩,⟨(R u32 Z1628 32),(R Z5871 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2476 112),(R Z6896 u70 70),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3503⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5072 u127 127),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6160,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u119 Z2820 119),(R Z7086 u82 82),(R u119 Z2820 119),(R u119 Z2820 119)⟩,Z3763⟩,⟨⟨(R u85 Z1185 85),Z5265,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2158 u34 34),Z6422,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3052,Z7331,Z3052,Z3052⟩,Z4007⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4401,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1457 96),(R Z5716 u127 127),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2349 48),(R Z6787 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3357,Z7613,Z3357,Z3357⟩⟩,⟨⟨(R Z640 u9 9),Z4773,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1651 96),(R (R Z5997 u37 37) u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z6945 u70 70),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3575⟩,⟨⟨Z971,(R Z5137 u127 127),Z971,Z971⟩,⟨(R Z2002 u55 55),(R Z6230 u74 74),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2892,(R Z7137 u37 37),Z2892,Z2892⟩,Z3826⟩,⟨⟨(R u32 Z1218 32),Z5357,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2211,Z6576,Z2211,Z2211⟩,⟨Z3108,(R Z7406 u82 82),Z3108,Z3108⟩,Z4071⟩⟩,⟨⟨⟨(R Z404 u68 68),Z4583,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1523 32),Z5764,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2387 112),(R Z6817 u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3413,(R Z7774 u37 37),Z3413,Z3413⟩⟩,⟨⟨Z679,Z4910,Z679,Z679⟩,⟨Z1770,(R (R Z6034 u70 70) u74 74),Z1770,Z1770⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7001 u37 37) u70 70),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3649⟩,⟨⟨Z1022,Z5173,Z1022,Z1022⟩,⟨(R u48 Z2032 48),Z6292,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7202 u74 74) u82 82),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3860⟩,⟨⟨(R u89 Z1293 89),Z5394,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2237,(R Z6626 u37 37),Z2237,Z2237⟩,⟨(R Z3156 u117 117),(R Z7467 u37 37),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4131⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4229,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u89 Z1389 89),(R Z5541 u127 127),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2280 112),(R (R (R Z6723 u37 37) u68 68) u70 70),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3233 u55 55),(R (R Z7539 u37 37) u82 82),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4701,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1577 32),Z5854,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2456 48),(R Z6873 u68 68),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3455,(R Z7806 u37 37),Z3455,Z3455⟩⟩,⟨⟨Z765,Z5058,Z765,Z765⟩,⟨(R Z1844 u34 34),Z6112,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R Z2757 u50 50),Z7059,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3708⟩,⟨⟨(R u85 Z1130 85),Z5240,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6366 u82 82),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3028,(R (R Z7267 u37 37) u74 74),Z3028,Z3028⟩,Z3884⟩⟩,⟨⟨⟨Z308,Z4339,Z308,Z308⟩,⟨(R u32 Z1426 32),(R Z5692 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2336,(R (R (R Z6750 u68 68) u74 74) u82 82),Z2336,Z2336⟩,⟨Z3323,Z7598,Z3323,Z3323⟩⟩,⟨⟨(R Z616 u68 68),Z4746,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u32 Z1636 32),Z5951,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2480 112),(R (R (R Z6909 u37 37) u70 70) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3514⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5083,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1950 u34 34),Z6168,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R u119 (R Z2835 u117 117) 119) u127 127),(R Z7090 u82 82),(R (R u119 (R Z2835 u117 117) 119) u127 127),(R (R u119 (R Z2835 u117 117) 119) u127 127)⟩,Z3769⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),Z5274,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z2165,Z6432,Z2165,Z2165⟩,⟨Z3078,(R Z7372 u37 37),Z3078,Z3078⟩,Z4023⟩⟩,⟨⟨⟨Z354,Z4445,Z354,Z354⟩,⟨(R (R Z1487 u21 21) u25 25),Z5738,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u48 Z2359 48),(R (R (R Z6798 u37 37) u68 68) u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3376,Z7620,Z3376,Z3376⟩⟩,⟨⟨Z647,Z4794,Z647,Z647⟩,⟨(R u96 Z1655 96),(R Z6006 u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z6952 u70 70) u82 82),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3591⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5141,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u119 Z2009 119),Z6242,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7144,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,Z3831⟩,⟨⟨(R u96 Z1232 96),Z5363,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2223,Z6590,Z2223,Z2223⟩,⟨Z3115,Z7418,Z3115,Z3115⟩,Z4087⟩⟩,⟨⟨⟨Z475,Z4611,Z475,Z475⟩,⟨(R u32 Z1533 32),Z5776,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2399,(R Z6851 u68 68),Z2399,Z2399⟩,⟨Z3424,Z7779,Z3424,Z3424⟩⟩,⟨⟨Z697,Z4926,Z697,Z697⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6044 u70 70),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2671,(R Z7006 u70 70),Z2671,Z2671⟩,Z3660⟩,⟨⟨(R (R Z1038 u68 68) u82 82),Z5183,(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,⟨(R u48 Z2044 48),Z6314,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2978,(R (R Z7210 u74 74) u82 82),Z2978,Z2978⟩,Z3866⟩,⟨⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),(R Z5407 u127 127),(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z2241,Z6648,Z2241,Z2241⟩,⟨Z3175,Z7478,Z3175,Z3175⟩,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z4247,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u89 Z1400 89),Z5610,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2287 112),(R (R Z6730 u68 68) u70 70),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3264,(R (R Z7544 u37 37) u82 82),Z3264,Z3264⟩⟩,⟨⟨Z565,Z4713,Z565,Z565⟩,⟨(R u32 Z1582 32),(R Z5859 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2462 48),(R Z6881 u68 68),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3489,(R Z7817 u37 37),Z3489,Z3489⟩⟩,⟨⟨Z773,Z5063,Z773,Z773⟩,⟨Z1852,Z6120,Z1852,Z1852⟩,⟨Z2776,Z7073,Z2776,Z2776⟩,Z3733⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z5253,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z2112,(R Z6378 u82 82),Z2112,Z2112⟩,⟨Z3041,(R Z7272 u74 74),Z3041,Z3041⟩,Z3979⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4355,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1440 96),(R Z5704 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2341,(R (R Z6758 u68 68) u74 74),Z2341,Z2341⟩,⟨Z3328,Z7604,Z3328,Z3328⟩⟩,⟨⟨Z621,Z4755,Z621,Z621⟩,⟨(R u96 Z1643 96),(R Z5960 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2484 112),(R (R Z6932 u70 70) u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3538⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5104,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u98 Z1956 98),(R (R Z6178 u74 74) u82 82),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2840,Z7098,Z2840,Z2840⟩,Z3793⟩,⟨⟨(R u119 Z1194 119),Z5298,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u98 Z2176 98),Z6444,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3094,Z7378,Z3094,Z3094⟩,Z4039⟩⟩,⟨⟨⟨Z372,Z4501,Z372,Z372⟩,⟨(R u85 Z1500 85),Z5744,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2363 48),(R (R Z6804 u68 68) u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3385,Z7626,Z3385,Z3385⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4862,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6018 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z6958 u70 70) u82 82),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3616⟩,⟨⟨Z993,Z5146,Z993,Z993⟩,⟨(R u119 Z2017 119),Z6266,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 Z2936 113),(R Z7149 u37 37),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3848⟩,⟨⟨(R u96 Z1241 96),Z5374,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2228,Z6598,Z2228,Z2228⟩,⟨Z3125,Z7454,Z3125,Z3125⟩,Z4103⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z4639,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1547 96),Z5781,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2404 48),(R (R Z6857 u37 37) u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3433,Z7784,Z3433,Z3433⟩⟩,⟨⟨(R Z721 u70 70),Z4940,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1808,(R Z6066 u70 70),Z1808,Z1808⟩,⟨(R Z2675 u114 114),(R (R Z7011 u37 37) u70 70),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3675⟩,⟨⟨(R u85 Z1070 85),(R Z5189 u127 127),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2050 48),Z6322,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2988,(R Z7221 u74 74),Z2988,Z2988⟩,Z3871⟩,⟨⟨(R Z1329 u25 25),Z5413,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2249 48),Z6668,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3181,(R Z7495 u82 82),Z3181,Z3181⟩,Z4167⟩⟩⟩,⟨⟨⟨⟨Z262,Z4275,Z262,Z262⟩,⟨Z1411,Z5643,Z1411,Z1411⟩,⟨(R Z2317 u37 37),(R Z6739 u68 68),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7550 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z586,(R Z4725 u127 127),Z586,Z586⟩,⟨(R u96 Z1603 96),(R Z5865 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2472 112),(R Z6892 u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3496⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5068,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1899,Z6142,Z1899,Z1899⟩,⟨(R (R Z2783 u114 114) u117 117),Z7077,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3759⟩,⟨⟨(R u85 Z1175 85),Z5261,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6400 u82 82),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z3048 u127 127),(R (R Z7312 u37 37) u82 82),(R Z3048 u127 127),(R Z3048 u127 127)⟩,Z3993⟩⟩,⟨⟨⟨Z336,Z4371,Z336,Z336⟩,⟨(R u96 Z1450 96),Z5712,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2345,(R Z6780 u68 68),Z2345,Z2345⟩,⟨Z3337,(R Z7609 u37 37),Z3337,Z3337⟩⟩,⟨⟨Z632,Z4761,Z632,Z632⟩,⟨(R u96 Z1647 96),(R (R Z5974 u68 68) u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u49 Z2501 49),(R Z6939 u70 70),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3564⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5124,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1974 u70 70),(R Z6210 u74 74),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u119 Z2867 119),Z7102,(R u119 Z2867 119),(R u119 Z2867 119)⟩,Z3810⟩,⟨⟨(R u32 Z1210 32),(R Z5306 u127 127),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2203,(R Z6571 u37 37),Z2203,Z2203⟩,⟨Z3103,(R Z7402 u82 82),Z3103,Z3103⟩,Z4055⟩⟩,⟨⟨⟨Z379,Z4535,Z379,Z379⟩,⟨(R u85 Z1512 85),(R Z5749 u127 127),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2377 112),(R Z6811 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3395,(R Z7769 u37 37),Z3395,Z3395⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z4900 u127 127),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u98 (R u66 Z1753 66) 98),(R Z6026 u68 68),(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,⟨Z2646,(R Z6966 u70 70),Z2646,Z2646⟩,Z3620⟩,⟨⟨Z1005,Z5160,Z1005,Z1005⟩,⟨Z2021,Z6282,Z2021,Z2021⟩,⟨Z2958,Z7162,Z2958,Z2958⟩,Z3855⟩,⟨⟨(R u96 Z1247 96),Z5380,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2232,(R Z6608 u37 37),Z2232,Z2232⟩,⟨Z3141,(R Z7462 u37 37),Z3141,Z3141⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨Z522,Z4673,Z522,Z522⟩,⟨(R u96 Z1557 96),Z5786,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2409 48),(R (R Z6862 u37 37) u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3439,Z7795,Z3439,Z3439⟩⟩,⟨⟨Z736,Z4988,Z736,Z736⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6084 u70 70),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R Z2680 u114 114),(R Z7016 u70 70),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3684⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5197,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2065 112),Z6340,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2997 u114 114),(R Z7226 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3876⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R Z5417 u127 127),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u48 Z2259 48),Z6686,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3201,(R Z7500 u82 82),Z3201,Z3201⟩,Z4177⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24987 ok24987)
