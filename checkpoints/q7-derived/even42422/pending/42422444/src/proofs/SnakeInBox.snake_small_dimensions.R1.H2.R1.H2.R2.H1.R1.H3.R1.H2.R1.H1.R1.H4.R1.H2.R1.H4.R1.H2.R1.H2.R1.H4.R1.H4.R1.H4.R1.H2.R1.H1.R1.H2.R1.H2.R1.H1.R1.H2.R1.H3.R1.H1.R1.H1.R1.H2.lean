import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s22191 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 7379535382582227583000) (lf 2113542) (lf 2113542)) (node (lf 3288719401) (lf 7748263089678137262088) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 1125991174495322138) (lf 1744981) (lf 1744981)) (lf 1056893)) (node (node (lf 7527046280383705464964) (lf 9150566931048665137180) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622809) (lf 82472767504396) (lf 16711622809) (lf 16711622809)) (node (lf 52232909840411) (lf 111061815083046) (lf 52232909840411) (lf 52232909840411)) (lf 3309863)) (node (node (lf 13745439023113) (lf 7896161328929044070458) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515697) (lf 91268994875406) (lf 1515697) (lf 1515697)) (lf 1827037) (lf 3342709)) (node (node (lf 810742502202318980) (lf 88520752578582) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 981896882577490058) (lf 1107996566926999572) (lf 981896882577490058) (lf 981896882577490058)) (lf 139104664330421) (lf 1144026468625399884))) (node (node (node (lf 2617319431) (lf 8043492070646436053020) (lf 2617319431) (lf 2617319431)) (node (lf 12550856885) (lf 1125974681820758024) (lf 12550856885) (lf 12550856885)) (node (lf 1098999269854716100) (lf 1098993765584617498) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3449251)) (node (node (lf 927837190414786698) (lf 6863008537417445982238) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4094009373) (lf 107761535320076) (lf 4094009373) (lf 4094009373)) (node (lf 1126020867820241098) (lf 111063828348996) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3440961)) (node (node (lf 1270064574955225115) (lf 738678858701897736) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 117111747322053) (lf 9002956941965119864846) (lf 117111747322053) (lf 117111747322053)) (lf 2007269) (lf 3539325)) (node (node (lf 12215238823) (lf 141301337702426) (lf 12215238823) (lf 12215238823)) (node (lf 121509793800333) (lf 1098960780235325462) (lf 121509793800333) (lf 121509793800333)) (lf 139654554370230) (lf 6862891436130552741904))) (node (node (node (lf 9740061028098951421958) (lf 7379481341585722294300) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 134702591025317) (lf 7305793433487435923464) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 9002893903664964468772) (lf 118211661586583) (lf 118211661586583)) (lf 3178773)) (node (node (lf 1728659) (lf 8043699237328807100446) (lf 1728659) (lf 1728659)) (node (lf 8523341883) (lf 9224470992137856385036) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 115462009143366) (lf 14832804045) (lf 14832804045)) (lf 3293515)) (node (node (lf 34636696870935) (lf 1098966829160628236) (lf 34636696870935) (lf 34636696870935)) (node (lf 12027664488512367419398) (lf 107756703137812) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 16980418733) (lf 878304192388087836)) (node (node (lf 828759099802173604) (lf 909818394999078950) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14966972615) (lf 7748515298953851863062) (lf 14966972615) (lf 14966972615)) (lf 139105067032763) (lf 7379535378184181071888))) (node (node (node (lf 1155085) (lf 8043618171436002656284) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651826838) (lf 135249057988616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 135250937036836) (lf 5973385241) (lf 5973385241)) (lf 3375389)) (node (node (lf 47830836371463) (lf 7527109346167288709164) (lf 47830836371463) (lf 47830836371463)) (node (lf 9371806279240076607646) (lf 747675606019424270) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587355) (lf 135254024044626) (lf 17114587355) (lf 17114587355)) (lf 3318163)) (node (node (lf 270365) (lf 88520752545812) (lf 270365) (lf 270365)) (node (lf 972891882211819716) (lf 11140382740) (lf 972891882211819716) (lf 972891882211819716)) (lf 1657395039200477232) (lf 954870334661230632)) (node (node (lf 11611185293) (lf 1107994370789785670) (lf 11611185293) (lf 11611185293)) (node (lf 16174948557) (lf 137449020801046) (lf 16174948557) (lf 16174948557)) (lf 16980599005) (lf 7822122132363240767512)))) (node (node (node (node (lf 1204363) (lf 8043681219631762702360) (lf 1204363) (lf 1204363)) (node (lf 3288670225) (lf 5534662808028219293704) (lf 3288670225) (lf 3288670225)) (node (lf 64327135043605) (lf 13153894426) (lf 64327135043605) (lf 64327135043605)) (lf 2105597)) (node (node (lf 1171471) (lf 7379454321087469649950) (lf 1171471) (lf 1171471)) (node (lf 67624193450011) (lf 9395453964) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626072629275) (lf 9002956955159259398182) (lf 67626072629275) (lf 67626072629275)) (lf 3162411)) (node (node (lf 84628054252200188107210760) (lf 9298140900131284402234) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2105521) (lf 7748515294555805351950) (lf 2105521) (lf 2105521)) (lf 1826977) (lf 3473785)) (node (node (lf 1026919682631049348) (lf 891801246972297238) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 51132458688581) (lf 16375513108) (lf 51132458688581) (lf 51132458688581)) (lf 1135041811574325428) (lf 1117009268907638868))) (node (node (node (lf 4764852231) (lf 9371657643955939688476) (lf 4764852231) (lf 4764852231)) (node (lf 12215287954) (lf 7305586267904576503816) (lf 12215287954) (lf 12215287954)) (node (lf 65426781003847) (lf 1108019656671526938) (lf 65426781003847) (lf 65426781003847)) (lf 3178761)) (node (node (lf 82208726765350394861289480) (lf 7527109338470707314718) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685107373) (lf 108861046964236) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 115461874925636) (lf 8389369947) (lf 8389369947)) (lf 3547567)) (node (node (lf 15944730714125) (lf 909815644542287880) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 135249460641806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443547813) (lf 3539327)) (node (node (lf 26940786663433) (lf 134151224066074) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 7305649325995941199894) (lf 1695823) (lf 1695823)) (lf 1153058410315284664) (lf 8043483056850111528976))) (node (node (node (lf 92918464454789) (lf 8043564128240474112028) (lf 92918464454789) (lf 92918464454789)) (node (lf 12416639143) (lf 7453376393276635529224) (lf 12416639143) (lf 12416639143)) (node (lf 135804653068439) (lf 108862657576996) (lf 135804653068439) (lf 135804653068439)) (lf 3211543)) (node (node (lf 46732801187861) (lf 8043744273325080887326) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341871) (lf 891790796242714638) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 137452242026566) (lf 14832738461) (lf 14832738461)) (lf 3539277)) (node (node (lf 52231030431771) (lf 88520215707662) (lf 52231030431771) (lf 52231030431771)) (node (lf 117661167575234) (lf 134148203429908) (lf 117661167575234) (lf 117661167575234)) (lf 138554573095084) (lf 963877533110681628)) (node (node (lf 163831125229612) (lf 891820489163980868) (lf 163831125229612) (lf 163831125229612)) (node (lf 5436465229) (lf 7453376400973216923670) (lf 5436465229) (lf 5436465229)) (lf 1144052860663316666) (lf 7896107262643771342864))) (node (node (node (lf 42334217805837) (lf 9371783744745506291740) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639541) (lf 7453124193896525578252) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 7453367402570055188518) (lf 14564384981) (lf 14564384981)) (lf 3490077)) (node (node (lf 10256777044238889312262) (lf 8043618181331607306286) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 499761) (lf 945833992576516110) (lf 499761) (lf 499761)) (node (lf 14967038111) (lf 9224480056511715786868) (lf 14967038111) (lf 14967038111)) (lf 3473761)) (node (node (lf 1319069) (lf 91270269943828) (lf 1319069) (lf 1319069)) (node (lf 972891882211819656) (lf 945863679390810132) (lf 972891882211819656) (lf 972891882211819656)) (lf 2007157) (lf 954870335063883822)) (node (node (lf 3288719375) (lf 1098989370558283850) (lf 3288719375) (lf 3288719375)) (node (lf 16174948497) (lf 747687700647411738) (lf 16174948497) (lf 16174948497)) (lf 2089087) (lf 6862900447727854010392)))) (node (node (node (node (lf 9463472261) (lf 6346391615862070296604) (lf 9463472261) (lf 9463472261)) (node (lf 11879702673) (lf 675614712372822024) (lf 11879702673) (lf 11879702673)) (node (lf 134705007206611) (lf 945864778902454298) (lf 134705007206611) (lf 134705007206611)) (lf 3195139)) (node (node (lf 43433863553039) (lf 7527046288075924013086) (lf 43433863553039) (lf 43433863553039)) (node (lf 137451705696443) (lf 7231871351402665394188) (lf 137451705696443) (lf 137451705696443)) (node (lf 122610245066955) (lf 135251071254566) (lf 122610245066955) (lf 122610245066955)) (lf 3309867)) (node (node (lf 828750302635278472) (lf 88520216551438) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1663171) (lf 7748524301755060109326) (lf 1663171) (lf 1663171)) (lf 1810593) (lf 3309947)) (node (node (lf 3154452519) (lf 90162369667098) (lf 3154452519) (lf 3154452519)) (node (lf 12249052440094493458444) (lf 1126034055449444372) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 8523800631) (lf 1144031966183538774))) (node (node (node (lf 1122313) (lf 8043537106642709839900) (lf 1122313) (lf 1122313)) (node (lf 64325255864341) (lf 9076473698983914684424) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215052822) (lf 7748380198661611896868) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3211535)) (node (node (lf 79724190736521) (lf 9150422816960100646942) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058205) (lf 111060070252556) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 135253084520516) (lf 6241820701) (lf 6241820701)) (lf 3293509)) (node (node (lf 51129237069837) (lf 1107974028146950152) (lf 51129237069837) (lf 51129237069837)) (node (lf 47834058006599) (lf 738672804676943892) (lf 47834058006599) (lf 47834058006599)) (lf 581671) (lf 878288798956634136)) (node (node (lf 97318121824421) (lf 882795697723179044) (lf 97318121824421) (lf 97318121824421)) (node (lf 12322848423588720590862) (lf 9002749780780306956310) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 2056315) (lf 7526983229984559317008))) (node (node (node (lf 756688309946753156) (lf 7379517370382741323804) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12819292327) (lf 9224263824355973709832) (lf 12819292327) (lf 12819292327)) (node (lf 9076798002144061571222) (lf 111061680865316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3424537)) (node (node (lf 1237015) (lf 9371927861033094037534) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 1098956382188765198) (lf 12819325087) (lf 12819325087)) (node (lf 8523604059) (lf 115462277578826) (lf 8523604059) (lf 8523604059)) (lf 3195219)) (node (node (lf 122608365592727) (lf 1157532865903755278) (lf 122608365592727) (lf 122608365592727)) (node (lf 44535120437257) (lf 909817289648668692) (lf 44535120437257) (lf 44535120437257)) (lf 17114734799) (lf 878300893987373086)) (node (node (lf 1417261) (lf 1107993271278157892) (lf 1417261) (lf 1417261)) (node (lf 5436448785) (lf 7748542320551616135190) (lf 5436448785) (lf 5436448785)) (lf 68727732084829) (lf 9371846788543219826704))) (node (node (node (lf 112709673787531) (lf 8043699236229295472668) (lf 112709673787531) (lf 112709673787531)) (node (lf 12416639145) (lf 747674506507747340) (lf 12416639145) (lf 12416639145)) (node (lf 14564368585) (lf 9076680881059448520742) (lf 14564368585) (lf 14564368585)) (lf 3490079)) (node (node (lf 118209782145171) (lf 9150539922645040398388) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564857) (lf 7231862345302922264590) (lf 1564857) (lf 1564857)) (lf 778333) (lf 3285391)) (node (node (lf 29140078370853) (lf 108862456250388) (lf 29140078370853) (lf 29140078370853)) (node (lf 181424653697099) (lf 909835981346619412) (lf 181424653697099) (lf 181424653697099)) (lf 1675405039931916340) (lf 954870335600754742)) (node (node (lf 11879702695) (lf 16375881844) (lf 11879702695) (lf 11879702695)) (node (lf 185823237144659) (lf 11006148634) (lf 185823237144659) (lf 185823237144659)) (lf 14093889002893308837950) (lf 6641584554839210524696)))) (node (node (node (node (lf 13221601413) (lf 7526983236581629083676) (lf 13221601413) (lf 13221601413)) (node (lf 16174686381) (lf 909801896485748744) (lf 16174686381) (lf 16174686381)) (node (lf 990910679573217476) (lf 1126008766681628698) (lf 990910679573217476) (lf 990910679573217476)) (lf 3293443)) (node (node (lf 9961593105864873598982) (lf 7379508364282998194206) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4094124061) (lf 9076545758776975998988) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675210) (lf 108864805060676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522863)) (node (node (lf 50029859676187) (lf 725157614459142152) (lf 50029859676187) (lf 50029859676187)) (node (lf 1459212463857270853) (lf 111060204470286) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1712289) (lf 3416479)) (node (node (lf 100617059377319) (lf 107762944606234) (lf 100617059377319) (lf 100617059377319)) (node (lf 112713566560397) (lf 882787994900316182) (lf 112713566560397) (lf 112713566560397)) (lf 140204310192311) (lf 7526956208386795044880))) (node (node (node (lf 22541666230281) (lf 7822194192156302082076) (lf 22541666230281) (lf 22541666230281)) (node (lf 16443187381) (lf 90169080578056) (lf 16443187381) (lf 16443187381)) (node (lf 119311441649815) (lf 7305793448880598712356) (lf 119311441649815) (lf 119311441649815)) (lf 3440913)) (node (node (lf 7674638256168252850312) (lf 7896107270340352737310) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091037) (lf 9002956940865608237068) (lf 16980091037) (lf 16980091037)) (node (lf 14832853205) (lf 111063962566726) (lf 14832853205) (lf 14832853205)) (lf 3457353)) (node (node (lf 120958896832669) (lf 882794047046451212) (lf 120958896832669) (lf 120958896832669)) (node (lf 4899528711) (lf 945838390622994452) (lf 4899528711) (lf 4899528711)) (lf 16980517069) (lf 954870333587488792)) (node (node (lf 101716168335497) (lf 17248321572) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858267791) (lf 7748380190965030502422) (lf 114912858267791) (lf 114912858267791)) (lf 69827243499579) (lf 7600833256674315042832))) (node (node (node (lf 9597722763) (lf 7379535384781250838556) (lf 9597722763) (lf 9597722763)) (node (lf 16577388711) (lf 9076707886164538376200) (lf 16577388711) (lf 16577388711)) (node (lf 1777753) (lf 115459727441956) (lf 1777753) (lf 1777753)) (lf 3244315)) (node (node (lf 30238247673863) (lf 7379535391378320605224) (lf 30238247673863) (lf 30238247673863)) (node (lf 17114325175) (lf 7305586271203111387150) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 135253487173706) (lf 6375989279) (lf 6375989279)) (lf 3342675)) (node (node (lf 999903581619609742) (lf 10805690382) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 119310502125765) (lf 882796790993436692) (lf 119310502125765) (lf 119310502125765)) (lf 17047617742) (lf 954870333990141982)) (node (node (lf 11879686309) (lf 13288874054) (lf 11879686309) (lf 11879686309)) (node (lf 14027448521) (lf 115458787917846) (lf 14027448521) (lf 14027448521)) (lf 14020102025499227422780) (lf 6715317487938654404632))) (node (node (node (lf 112711552835717) (lf 8043735265026314502172) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416622745) (lf 675616911664529420) (lf 12416622745) (lf 12416622745)) (node (lf 14564270233) (lf 9002902911963730853926) (lf 14564270233) (lf 14564270233)) (lf 3260709)) (node (node (lf 963870386017198226) (lf 9150566945342316298294) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1548473) (lf 90169483231246) (lf 1548473) (lf 1548473)) (lf 761937) (lf 3539313)) (node (node (lf 160532187676709) (lf 2105364) (lf 160532187676709) (lf 160532187676709)) (node (lf 120410282221707) (lf 1126008766681628692) (lf 120410282221707) (lf 120410282221707)) (lf 139104933028021) (lf 963880284506996808)) (node (node (lf 11745419407) (lf 16778535034) (lf 11745419407) (lf 11745419407)) (node (lf 981902380739748034) (lf 891803990382395418) (lf 981902380739748034) (lf 981902380739748034)) (lf 17114783935) (lf 7527046284777389129752))))) (node (node (node (node (node (lf 1138821) (lf 8043618169236979400728) (lf 1138821) (lf 1138821)) (node (lf 3288719377) (lf 76974940848136) (lf 3288719377) (lf 3288719377)) (node (lf 64327135158341) (lf 891820483057057818) (lf 64327135158341) (lf 64327135158341)) (lf 1056889)) (node (node (lf 7527046286980976582794) (lf 9298140883638609985564) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1531963) (lf 9076473701182937939980) (lf 1531963) (lf 1531963)) (node (lf 67626072694859) (lf 9076707902657212792870) (lf 67626072694859) (lf 67626072694859)) (lf 3424553)) (node (node (lf 48929945346069) (lf 8043735281518988918842) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515681) (lf 9002758783581515202574) (lf 1515681) (lf 1515681)) (lf 1827033) (lf 3252619)) (node (node (lf 1026919682631073957) (lf 738678859641421846) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 981897982089117834) (lf 1126010965704917012) (lf 981897982089117834) (lf 981897982089117834)) (lf 1135043461982748884) (lf 981897981551394894))) (node (node (node (lf 4764803079) (lf 8855148809891132719132) (lf 4764803079) (lf 4764803079)) (node (lf 12282405011) (lf 675614712641273864) (lf 12282405011) (lf 12282405011)) (node (lf 1761367) (lf 16375513114) (lf 1761367) (lf 1761367)) (lf 3482023)) (node (node (lf 927837191354318991) (lf 7379517371482252951582) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107757) (lf 9224254819355742208012) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967331868874) (lf 9002920942854914785348) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3473729)) (node (node (lf 1270064576834273307) (lf 747686057956655112) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 125907840344261) (lf 9076743918260092289038) (lf 125907840344261) (lf 125907840344261)) (lf 1876165) (lf 3359103)) (node (node (lf 1384489) (lf 270362) (lf 1384489) (lf 1384489)) (node (lf 13758931085) (lf 1107967979624284182) (lf 13758931085) (lf 13758931085)) (lf 13872528070710259286072) (lf 7379400270195359711248))) (node (node (node (lf 9740205143287027277830) (lf 7527055294175667142684) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 134702859460773) (lf 7748515291257270468616) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116164759) (lf 9224254832549881741348) (lf 135804116164759) (lf 135804116164759)) (lf 3277077)) (node (node (lf 29139004497941) (lf 8043708244528061857822) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309039) (lf 78067070566414) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 9224317901636362715206) (lf 16980353237) (lf 16980353237)) (lf 3342667)) (node (node (lf 52228882915351) (lf 1125988426924900364) (lf 52228882915351) (lf 52228882915351)) (node (lf 118211393167559) (lf 108856348983316) (lf 118211393167559) (lf 118211393167559)) (lf 15369609389) (lf 900827138327379996)) (node (node (lf 828759099802173576) (lf 11141390374) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 122609439662223) (lf 107762206408726) (lf 122609439662223) (lf 122609439662223)) (lf 140204578660539) (lf 8043618164838932889616))) (node (node (node (lf 24740957921293) (lf 8855274910680699322396) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515577) (lf 137448081276936) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 137449960325156) (lf 8120901705) (lf 8120901705)) (lf 3391773)) (node (node (lf 47832447049751) (lf 8043618180232095678508) (lf 47832447049751) (lf 47832447049751)) (node (lf 516157) (lf 882783596853805070) (lf 516157) (lf 516157)) (node (lf 14967070879) (lf 137453047332946) (lf 14967070879) (lf 14967070879)) (lf 3375457)) (node (node (lf 270361) (lf 10804740116) (lf 270361) (lf 270361)) (node (lf 7969930299079227113608) (lf 1098969576328445972) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1657395039200477232) (lf 963877533915988008)) (node (node (lf 12684992653) (lf 1126008769299300422) (lf 12684992653) (lf 12684992653)) (node (lf 14027432081) (lf 9076897045045469675542) (lf 14027432081) (lf 14027432081)) (lf 16980598973) (lf 7895909108658213191704)))) (node (node (node (node (lf 1597579) (lf 9298059816646293913624) (lf 1597579) (lf 1597579)) (node (lf 7583703057) (lf 6124958618387998687240) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400518164) (lf 1098986069003108378) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2105593)) (node (node (lf 17043571204103) (lf 7895963155152276619294) (lf 17043571204103) (lf 17043571204103)) (node (lf 8254873627) (lf 1107962482066145292) (lf 8254873627) (lf 8254873627)) (node (lf 121510733439179) (lf 9076743931454231822374) (lf 121510733439179) (lf 121510733439179)) (lf 3195179)) (node (node (lf 84628054252200188107194376) (lf 9371927876426256826426) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9445588753034933305504) (lf 107761669537806) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1810649) (lf 3187075)) (node (node (lf 1368103) (lf 10805755926) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 16509747220) (lf 42336231399437) (lf 42336231399437)) (lf 2023543) (lf 1144030866671910996))) (node (node (node (lf 2617434119) (lf 6641584557038233780252) (lf 2617434119) (lf 2617434119)) (node (lf 12483723410) (lf 7748308125674411048968) (lf 12483723410) (lf 12483723410)) (node (lf 47834326425623) (lf 7231871364596804927524) (lf 47834326425623) (lf 47834326425623)) (lf 3211529)) (node (node (lf 82209907429036952849072140) (lf 7600896314765679738910) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107357) (lf 9002902897670079692812) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 9076743947946906239044) (lf 6241869853) (lf 6241869853)) (lf 3178821)) (node (node (lf 33537051025429) (lf 10805641224) (lf 33537051025429) (lf 33537051025429)) (node (lf 8412670170696942895236) (lf 137448483930126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15369543845) (lf 878285499884830736)) (node (node (lf 26940786647049) (lf 135250735710234) (lf 26940786647049) (lf 26940786647049)) (node (lf 52232104534087) (lf 7453223278585886048278) (lf 52232104534087) (lf 52232104534087)) (lf 9445854497302812229816) (lf 6346391609265000529936))) (node (node (node (lf 92919001391241) (lf 6862999529118679597084) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416639127) (lf 108860778528776) (lf 12416639127) (lf 12416639127)) (node (lf 135804116066455) (lf 9002902910864219226148) (lf 135804116066455) (lf 135804116066455)) (lf 3277079)) (node (node (lf 1243022086335823893) (lf 8855419026968287068190) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8523341855) (lf 909805195020632078) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 9076897071433748742214) (lf 16980353181) (lf 16980353181)) (lf 3359055)) (node (node (lf 86441664369572614550798350) (lf 738678859104550926) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117661570228418) (lf 747687700647411732) (lf 117661570228418) (lf 117661570228418)) (lf 131956697825452) (lf 981891931620196380)) (node (node (lf 19998818348) (lf 909834887673495620) (lf 19998818348) (lf 19998818348)) (node (lf 5436465225) (lf 108861718052886) (lf 5436465225) (lf 5436465225)) (lf 138555311210682) (lf 8043681215233716191248))) (node (node (node (lf 1206988891270283277) (lf 7527172387765978988572) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3825541145) (lf 7748272099076415275020) (lf 3825541145) (lf 3825541145)) (node (lf 14564384969) (lf 7748515307749944885286) (lf 14564384969) (lf 14564384969)) (lf 3359007)) (node (node (lf 10256777044239291965446) (lf 7822239241346715402292) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1056825) (lf 9529671694) (lf 1056825) (lf 1056825)) (lf 17114587343) (lf 3490145)) (node (node (lf 1319065) (lf 91268122460180) (lf 1319065) (lf 1319065)) (node (lf 972891882211803272) (lf 13153894420) (lf 972891882211803272) (lf 972891882211803272)) (lf 68727597867061) (lf 963877534318641198)) (node (node (lf 3154436111) (lf 14094180434) (lf 3154436111) (lf 3154436111)) (node (lf 1728595) (lf 891802890870751258) (lf 1728595) (lf 1728595)) (lf 14093889002893577470014) (lf 7379409281792660979736)))) (node (node (node (node (lf 11074084997) (lf 6715326497336932417564) (lf 11074084997) (lf 11074084997)) (node (lf 16174686383) (lf 747672307484491784) (lf 16174686383) (lf 16174686383)) (node (lf 134704470319301) (lf 13288128538) (lf 134704470319301) (lf 134704470319301)) (lf 3227907)) (node (node (lf 43433863667727) (lf 8043555122140730982430) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548349) (lf 7305658327697637818380) (lf 1548349) (lf 1548349)) (node (lf 138003676356819) (lf 137450094542886) (lf 138003676356819) (lf 138003676356819)) (lf 3326251)) (node (node (lf 972878685320454294) (lf 10805583892) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1728707) (lf 108861181181966) (lf 1728707) (lf 1728707)) (lf 1777873) (lf 3342715)) (node (node (lf 2751782919) (lf 90170758299674) (lf 2751782919) (lf 2751782919)) (node (lf 12249052440094493409292) (lf 1126035154961088532) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 140204444672215) (lf 1144052856904466556))) (node (node (node (lf 13745036271623) (lf 6862963500321660567580) (lf 13745036271623) (lf 13745036271623)) (node (lf 64325524299797) (lf 945830694041632776) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441748167) (lf 91270471270436) (lf 119311441748167) (lf 119311441748167)) (lf 3244303)) (node (node (lf 114908697059469) (lf 9297996769550045495326) (lf 114908697059469) (lf 114908697059469)) (node (lf 16980091061) (lf 9076707888363561631756) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 137452107808836) (lf 8389369933) (lf 8389369933)) (lf 3342661)) (node (node (lf 85837127663781805736280076) (lf 725157614727577612) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5302198343) (lf 882787994900283412) (lf 5302198343) (lf 5302198343)) (lf 16980517093) (lf 878297595049787416)) (node (node (lf 101716168335525) (lf 891802896977936420) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027448523) (lf 9076536757075279380502) (lf 14027448523) (lf 14027448523)) (lf 69827377979483) (lf 8043492064049366286352))) (node (node (node (lf 900803498022609028) (lf 7822239228152575868956) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12819292311) (lf 7748542312855034740744) (lf 12819292311) (lf 12819292311)) (node (lf 9076770979996205891734) (lf 9002920925262728740900) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3473689)) (node (node (lf 17044108140551) (lf 7379508369780556333096) (lf 17044108140551) (lf 17044108140551)) (node (lf 17114325179) (lf 675618011176157198) (lf 17114325179) (lf 17114325179)) (node (lf 6376087583) (lf 9076743951245441122378) (lf 6376087583) (lf 6376087583)) (lf 3227987)) (node (node (lf 855771900802154638) (lf 891801246435426318) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 48933166948361) (lf 11006148628) (lf 48933166948361) (lf 48933166948361)) (lf 17114734767) (lf 878304192522305566)) (node (node (lf 3020201997) (lf 1126007669787672644) (lf 3020201997) (lf 3020201997)) (node (lf 5436416017) (lf 111060741341206) (lf 5436416017) (lf 5436416017)) (lf 14020102025499227619420) (lf 7600977371862391160848))) (node (node (node (lf 112711552835723) (lf 9298077833243826683932) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416639129) (lf 891789696731086860) (lf 12416639129) (lf 12416639129)) (node (lf 16711885013) (lf 7453376409769309945894) (lf 16711885013) (lf 16711885013)) (lf 3522847)) (node (node (lf 118209782210711) (lf 9371900851529957670964) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564849) (lf 7305649321597894688782) (lf 1564849) (lf 1564849)) (lf 778329) (lf 3457393)) (node (node (lf 1315079681447624741) (lf 111061479538708) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 181425459003467) (lf 13288128532) (lf 181425459003467) (lf 181425459003467)) (lf 1675407238955171892) (lf 963877534855512118)) (node (node (lf 11879702671) (lf 17248977012) (lf 11879702671) (lf 11879702671)) (node (lf 185823505580115) (lf 1098968476816801818) (lf 185823505580115) (lf 185823505580115)) (lf 17114816759) (lf 6715371531134182948888)))) (node (node (node (node (lf 13221798021) (lf 7600770212876601507868) (lf 13221798021) (lf 13221798021)) (node (lf 11879653521) (lf 945830694041583624) (lf 11879653521) (lf 11879653521)) (node (lf 1098999269854716114) (lf 945866977925742618) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3318163)) (node (node (lf 113811198713999) (lf 7822230222052832739358) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107771) (lf 7305793435686459179020) (lf 8389107771) (lf 8389107771)) (node (lf 999920078253867210) (lf 9076689904751377694788) (lf 999920078253867210) (lf 999920078253867210)) (lf 3350935)) (node (node (lf 50031738724379) (lf 88519813005320) (lf 50031738724379) (lf 50031738724379)) (node (lf 178125984563269) (lf 9002920913168100835342) (lf 178125984563269) (lf 178125984563269)) (lf 9445732885817342951584) (lf 3441021)) (node (node (lf 100067236446375) (lf 108862456250394) (lf 100067236446375) (lf 100067236446375)) (node (lf 14832738507) (lf 891795194289274902) (lf 14832738507) (lf 14832738507)) (lf 139654621749462) (lf 7895891089861657165840))) (node (node (node (lf 40133852274697) (lf 8043555121041219354652) (lf 40133852274697) (lf 40133852274697)) (node (lf 12685058213) (lf 9076536749378697986056) (lf 12685058213) (lf 12685058213)) (node (lf 122609976631495) (lf 7453367401470543560740) (lf 122609976631495) (lf 122609976631495)) (lf 3457297)) (node (node (lf 7674638256168252833928) (lf 8043681222930297585694) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564735) (lf 134149814779916) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 9002920943954426413126) (lf 14832853197) (lf 14832853197)) (lf 3162443)) (node (node (lf 990895282853224588) (lf 891801246301208588) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 5839118407) (lf 10066509844) (lf 5839118407) (lf 5839118407)) (lf 16980517037) (lf 963877532842246168)) (node (node (lf 97318121808009) (lf 1107975679092113444) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893198023) (lf 91269531746326) (lf 13893198023) (lf 13893198023)) (lf 1702428837122097210) (lf 7527055287578597376016))) (node (node (node (lf 13624254603) (lf 7527109337371195686940) (lf 13624254603) (lf 13624254603)) (node (lf 16577388695) (lf 115457848393736) (lf 16577388695) (lf 16577388695)) (node (lf 5973401673) (lf 9076743930354720194596) (lf 5973401673) (lf 5973401673)) (lf 3277083)) (node (node (lf 47830433718279) (lf 8043618178033072422952) (lf 47830433718279) (lf 47830433718279)) (node (lf 12819226783) (lf 82472901722126) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 137452510462026) (lf 8523603999) (lf 8523603999)) (lf 3391829)) (node (node (lf 8191210140627843072142) (lf 1098966829294845966) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 110514274869385) (lf 891803990382395412) (lf 110514274869385) (lf 110514274869385)) (lf 17047617710) (lf 963877533244899358)) (node (node (lf 11879686285) (lf 13288611910) (lf 11879686285) (lf 11879686285)) (node (lf 16174948559) (lf 9224317875248083648534) (lf 16174948559) (lf 16174948559)) (lf 14020102025498824769596) (lf 6862891440528599253016))) (node (node (node (lf 112711552966797) (lf 9298113862040845713436) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622837) (lf 6124994649384040972300) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 9076689888258703278118) (lf 16711884953) (lf 16711884953)) (lf 3309861)) (node (node (lf 963870386419859607) (lf 8043681238323460374586) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1548465) (lf 7305658328797149446158) (lf 1548465) (lf 1548465)) (lf 1056857) (lf 3178869)) (node (node (lf 99517413531813) (lf 134151224066068) (lf 99517413531813) (lf 99517413531813)) (node (lf 120410416439435) (lf 945866977925742612) (lf 120410416439435) (lf 120410416439435)) (lf 136905641205973) (lf 1144024269602144328)) (node (node (lf 12819226767) (lf 17249026170) (lf 12819226767) (lf 12819226767)) (node (lf 963886882651390098) (lf 909818389160312858) (lf 963886882651390098) (lf 963886882651390098)) (lf 140204310257855) (lf 7379508360984463310872))))) (node (node (node (node (node (lf 1204357) (lf 7822320290746845429784) (lf 1204357) (lf 1204357)) (node (lf 3288703017) (lf 9076428662987640897544) (lf 3288703017) (lf 3288703017)) (node (lf 46734814781461) (lf 909834881834975258) (lf 46734814781461) (lf 46734814781461)) (lf 1056881)) (node (node (lf 7527046286980775231620) (lf 9371927859933582409756) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 67624059232283) (lf 891789696731136012) (lf 67624059232283) (lf 67624059232283)) (node (lf 50033349713947) (lf 9224281855247157641254) (lf 50033349713947) (lf 50033349713947)) (lf 3457321)) (node (node (lf 31337759301641) (lf 8855419042361449857082) (lf 31337759301641) (lf 31337759301641)) (node (lf 2105529) (lf 9224119712466432475150) (lf 2105529) (lf 2105529)) (lf 1827025) (lf 3424633)) (node (node (lf 1026915284316102788) (lf 747686058896179222) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1679437) (lf 14093533204) (lf 1679437) (lf 1679437)) (lf 1135043461982748852) (lf 963886881576763476))) (node (node (node (lf 1543626759) (lf 9150296715071022415900) (lf 1543626759) (lf 1543626759)) (node (lf 102266796671122) (lf 6051207670890045292552) (lf 102266796671122) (lf 102266796671122)) (node (lf 48934106587159) (lf 16509747226) (lf 48934106587159) (lf 48934106587159)) (lf 3514795)) (node (node (lf 927837191354310794) (lf 8043600158137004769310) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8389107741) (lf 7453376395475658784780) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 9076707919149887209540) (lf 6241869909) (lf 6241869909)) (lf 3506497)) (node (node (lf 1270064576834289691) (lf 882794046778015752) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8412670172896167502018) (lf 9224317870850037137422) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1876133) (lf 3383707)) (node (node (lf 31338833174565) (lf 1318938) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832738445) (lf 6125057705276382412822) (lf 14832738445) (lf 14832738445)) (lf 13872528070710125068344) (lf 7600761199080276983824))) (node (node (node (lf 9740205152083120300038) (lf 7600842270470639566876) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1098981675520925860) (lf 107761266884616) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804653068487) (lf 7453376408669798318116) (lf 135804653068487) (lf 135804653068487)) (lf 3293461)) (node (node (lf 46731190542357) (lf 7896161313535881281566) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309023) (lf 738668406630416398) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 134153707094086) (lf 14832803997) (lf 14832803997)) (lf 3391821)) (node (node (lf 34636696870927) (lf 88520215658510) (lf 34636696870927) (lf 34636696870927)) (node (lf 963883583378350274) (lf 115454224056340) (lf 963883583378350274) (lf 963883583378350274)) (lf 16980222125) (lf 918841536836894748)) (node (node (lf 828759099802157192) (lf 17248337958) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 13893165199) (lf 9076680872263355498518) (lf 13893165199) (lf 13893165199)) (lf 139654890217690) (lf 7527172381168909221904))) (node (node (node (lf 42333143965709) (lf 9150422815860589019164) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655833) (lf 9224479997138087886856) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 9224471005331995918372) (lf 5973286937) (lf 5973286937)) (lf 3440925)) (node (node (lf 10256632915856673923078) (lf 7527172396562072010796) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 516153) (lf 891790796242763790) (lf 516153) (lf 516153)) (node (lf 14967038159) (lf 135256305746036) (lf 14967038159) (lf 14967038159)) (lf 3408225)) (node (node (lf 270353) (lf 90170758299668) (lf 270353) (lf 270353)) (node (lf 936859236700815496) (lf 891820483057057812) (lf 936859236700815496) (lf 936859236700815496)) (lf 1974481) (lf 954870334929666092)) (node (node (lf 846773498580074636) (lf 13557309514) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16174948553) (lf 9224470997635414523926) (lf 16174948553) (lf 16174948553)) (lf 16980549821) (lf 8043483061248158040088)))) (node (node (node (node (lf 1597587) (lf 9371846792941266337816) (lf 1597587) (lf 1597587)) (node (lf 11879702701) (lf 7305550239107557474312) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530437) (lf 1126007667169984538) (lf 119311307530437) (lf 119311307530437)) (lf 2105585)) (node (node (lf 25840603766799) (lf 8043537107742221467678) (lf 25840603766799) (lf 25840603766799)) (node (lf 16845873339) (lf 7305649320498383061004) (lf 16845873339) (lf 16845873339)) (node (lf 138003542139091) (lf 9224317884044176670758) (lf 138003542139091) (lf 138003542139091)) (lf 3244331)) (node (node (lf 101715094462601) (lf 9298113888429124780108) (lf 101715094462601) (lf 101715094462601)) (node (lf 1614019) (lf 9002893891570336563214) (lf 1614019) (lf 1614019)) (lf 1810641) (lf 3219847)) (node (node (lf 30239724216359) (lf 17248206870) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388872717) (lf 16778215444) (lf 44535388872717) (lf 44535388872717)) (lf 8523817079) (lf 981902379597906006))) (node (node (node (lf 4764917767) (lf 6862945485923151052828) (lf 4764917767) (lf 4764917767)) (node (lf 12483739794) (lf 82472499068936) (lf 12483739794) (lf 12483739794)) (node (lf 65426781003799) (lf 7305658340891777351716) (lf 65426781003799) (lf 65426781003799)) (lf 3178765)) (node (node (lf 82209907429036952849072136) (lf 8043618172535514284062) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091067) (lf 9076689873965052117004) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 9224317900536851087428) (lf 6241820749) (lf 6241820749)) (lf 3227973)) (node (node (lf 51129237069845) (lf 17248092168) (lf 51129237069845) (lf 51129237069845)) (node (lf 8412670172895966150788) (lf 9224470993237368012814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 974919) (lf 963877532305375248)) (node (node (lf 89462576903014139050622984) (lf 137449758998554) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 43435743043599) (lf 7748371183765775745046) (lf 43435743043599) (lf 43435743043599)) (lf 1153058410315055288) (lf 6862900443329807499280))) (node (node (node (lf 110512261177481) (lf 8043591149838238384156) (lf 110512261177481) (lf 110512261177481)) (node (lf 16577405111) (lf 9002902895471056437256) (lf 16577405111) (lf 16577405111)) (node (lf 9076798002144061571270) (lf 9076689887159191650340) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3375385)) (node (node (lf 1243039680132481045) (lf 9150566932148176764958) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819325111) (lf 945833992576466958) (lf 12819325111) (lf 12819325111)) (node (lf 1826911) (lf 9224471024023693590598) (lf 1826911) (lf 1826911)) (lf 3457359)) (node (node (lf 86441664369572614550765582) (lf 747686058359308302) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646665) (lf 882795691481792532) (lf 1646665) (lf 1646665)) (lf 138554572898476) (lf 1144021518205829148)) (node (node (lf 19998916652) (lf 13154656324) (lf 19998916652) (lf 19998916652)) (node (lf 5436465169) (lf 9076689879462610255894) (lf 5436465169) (lf 5436465169)) (lf 139654822838458) (lf 9150485859658302554128))) (node (node (node (lf 1207006483456327693) (lf 8043681221830785957916) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 8120639513) (lf 78074720927756) (lf 8120639513) (lf 8120639513)) (node (lf 16711885015) (lf 107763280150566) (lf 16711885015) (lf 16711885015)) (lf 3408159)) (node (node (lf 100615985504407) (lf 8043618184630142189620) (lf 100615985504407) (lf 100615985504407)) (node (lf 96718788214909369626001440) (lf 1098956382188814350) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 14966972575) (lf 3514795)) (node (node (lf 1319057) (lf 141298384551956) (lf 1319057) (lf 1319057)) (node (lf 1663051) (lf 1107993268392067092) (lf 1663051) (lf 1663051)) (lf 68727329169461) (lf 981891932828155950)) (node (node (lf 11142112670088899641358) (lf 1098993768604794962) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 50033618231379) (lf 909817289648668698) (lf 50033618231379) (lf 50033618231379)) (lf 115457138711704186634616894) (lf 7895918115857467949080)))) (node (node (node (node (lf 13221568645) (lf 6862900449926877265948) (lf 13221568645) (lf 13221568645)) (node (lf 11879686313) (lf 882780298318872584) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771141) (lf 1098987168514752538) (lf 134704738771141) (lf 134704738771141)) (lf 3252619)) (node (node (lf 9961448981879765196806) (lf 6862972508620426952734) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 4094124085) (lf 7748380185467472363532) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356811) (lf 9076897053841562697766) (lf 138003676356811) (lf 138003676356811)) (lf 3457325)) (node (node (lf 972878685320454280) (lf 137449759055994) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1613893) (lf 9002902898769591320590) (lf 1613893) (lf 1613893)) (lf 1777825) (lf 3375485)) (node (node (lf 3154436103) (lf 90168610816026) (lf 3154436103) (lf 3154436103)) (node (lf 14027432139) (lf 738672804676976662) (lf 14027432139) (lf 14027432139)) (lf 140204444672183) (lf 6346364587667236257808))) (node (node (node (lf 22541129293831) (lf 7379472334386467536924) (lf 22541129293831) (lf 22541129293831)) (node (lf 64324987297813) (lf 9127018504) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415315) (lf 9002758795676143108132) (lf 135804250415315) (lf 135804250415315)) (lf 3375377)) (node (node (lf 7674566190327676371080) (lf 9371783745845017919518) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12684992669) (lf 9224281840953506480140) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 9224480030123436720196) (lf 6241755165) (lf 6241755165)) (lf 3211591)) (node (node (lf 85837127663781805736230924) (lf 88520081489932) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 43435608825863) (lf 891795194289242132) (lf 43435608825863) (lf 43435608825863)) (lf 16175112397) (lf 878300893584719896)) (node (node (lf 92919941079177) (lf 909817295487451172) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912858300559) (lf 7231871356900223533078) (lf 114912858300559) (lf 114912858300559)) (lf 69827377979451) (lf 6420241635954756255760))) (node (node (node (lf 900812294115631236) (lf 7896026204447548293148) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16577454263) (lf 111059801817096) (lf 16577454263) (lf 16577454263)) (node (lf 9076798002144061472918) (lf 9076707901557701165092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3490073)) (node (node (lf 30238650343447) (lf 7822230227550390878248) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292335) (lf 6124994650483552600078) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 9224317903835385970762) (lf 6376054863) (lf 6376054863)) (lf 3277139)) (node (node (lf 999887088878010510) (lf 909815644944941070) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12101460473106039095304) (lf 1098968476816801812) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 16174932143) (lf 900827138461597726)) (node (node (lf 11068316686594672459788) (lf 909835981346619425) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7583965201) (lf 9076707893861119770646) (lf 7583965201) (lf 7583965201)) (lf 14020102025499227619388) (lf 5829873772398985314328))) (node (node (node (lf 112709673787525) (lf 8043708243428550230044) (lf 112709673787525) (lf 112709673787525)) (node (lf 16711622839) (lf 945832893064839180) (lf 16711622839) (lf 16711622839)) (node (lf 14564368537) (lf 7748524314949199642662) (lf 14564368537) (lf 14564368537)) (lf 3178789)) (node (node (lf 819742003801809042) (lf 8043618185729653817398) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1564833) (lf 7453223274187839537166) (lf 1564833) (lf 1564833)) (lf 778321) (lf 3482023)) (node (node (lf 160531650773029) (lf 115459526115348) (lf 160531650773029) (lf 160531650773029)) (node (lf 181425459019851) (lf 1098987168514752532) (lf 181425459019851) (lf 181425459019851)) (lf 139104933028069) (lf 954870335869190202)) (node (node (lf 105015105872015) (lf 16510099574) (lf 105015105872015) (lf 105015105872015)) (node (lf 185823505596499) (lf 1125990074983677978) (lf 185823505596499) (lf 185823505596499)) (lf 17114816735) (lf 7379454317788934766616)))) (node (node (node (node (lf 1006706695) (lf 7822131141761518780444) (lf 1006706695) (lf 1006706695)) (node (lf 16174686377) (lf 9126969352) (lf 16174686377) (lf 16174686377)) (node (lf 1098997070630109380) (lf 13556596762) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3326211)) (node (node (lf 783713206245908618) (lf 8043591150937750011934) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4094074909) (lf 7453367388276404027404) (lf 4094074909) (lf 4094074909)) (node (lf 1126021967399051474) (lf 9224263857341322543172) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3375425)) (node (node (lf 50031738740763) (lf 725162012505718792) (lf 50031738740763) (lf 50031738740763)) (node (lf 178126521434181) (lf 9076707889463073259534) (lf 178126521434181) (lf 178126521434181)) (lf 1876163) (lf 3473789)) (node (node (lf 11678318759) (lf 111061479538714) (lf 11678318759) (lf 11678318759)) (node (lf 121509793849485) (lf 945838390623027222) (lf 121509793849485) (lf 121509793849485)) (lf 139654621749430) (lf 5829873768000938803216))) (node (node (node (lf 40134926016521) (lf 9297933718055750565916) (lf 40134926016521) (lf 40134926016521)) (node (lf 16443220149) (lf 91268592222216) (lf 16443220149) (lf 16443220149)) (node (lf 135804653068499) (lf 7748515306650433257508) (lf 135804653068499) (lf 135804653068499)) (lf 3490065)) (node (node (lf 1237139) (lf 9298059819944828796958) (lf 1237139) (lf 1237139)) (node (lf 4228341807) (lf 135249326424076) (lf 4228341807) (lf 4228341807)) (node (lf 16980353243) (lf 9076707920249398837318) (lf 16980353243) (lf 16980353243)) (lf 3244363)) (node (node (lf 1302559) (lf 909815644810723340) (lf 1302559) (lf 1302559)) (node (lf 5302181895) (lf 1098960780235292692) (lf 5302181895) (lf 5302181895)) (lf 16174915757) (lf 981891931351760920)) (node (node (lf 101716168319113) (lf 882796797234806822) (lf 101716168319113) (lf 101716168319113)) (node (lf 113813078204559) (lf 9076545764274534137878) (lf 113813078204559) (lf 113813078204559)) (lf 1702429936633724986) (lf 7379508356586416799760))) (node (node (node (lf 13624270987) (lf 7600896313666168111132) (lf 13624270987) (lf 13624270987)) (node (lf 105015642742935) (lf 9002956938666584981512) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401625) (lf 9224317882944665042980) (lf 5973401625) (lf 5973401625)) (lf 3293467)) (node (node (lf 47832447000599) (lf 7822320299542938452008) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325167) (lf 9076473702282449567758) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 9076897073632771997770) (lf 14967070935) (lf 14967070935)) (lf 3424597)) (node (node (lf 1318945) (lf 1107974028549603342) (lf 1318945) (lf 1318945)) (node (lf 114912455614601) (lf 909818389160312852) (lf 114912455614601) (lf 114912455614601)) (lf 16107815086) (lf 981891931754414110)) (node (node (lf 103915460010125) (lf 17248600134) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448465) (lf 134150485868566) (lf 14027448465) (lf 14027448465)) (lf 16980599029) (lf 7379400274593406222360))) (node (node (node (lf 6346382602072256233604) (lf 8043744272225569259548) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416524441) (lf 7305586270103599759372) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 9224263840848648126502) (lf 1794139) (lf 1794139)) (lf 3326245)) (node (node (lf 963870386419851410) (lf 8043699252721969889338) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548449) (lf 7453232281387094294542) (lf 1548449) (lf 1548449)) (lf 1056849) (lf 3277173)) (node (node (lf 125906229469349) (lf 135250735710228) (lf 125906229469349) (lf 125906229469349)) (node (lf 981897982156300482) (lf 13556596756) (lf 981897982156300482) (lf 981897982156300482)) (lf 136905641205941) (lf 963882483530252364)) (node (node (lf 855780697969049742) (lf 630578715964833800) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 981901281160872082) (lf 945847186716147738) (lf 981901281160872082) (lf 981901281160872082)) (lf 9445881521099733975230) (lf 7822230218754297856024))))) (node (node (node (node (node (lf 1597573) (lf 7896107267041817853976) (lf 1597573) (lf 1597573)) (node (lf 3288702993) (lf 639585915219591176) (lf 3288702993) (lf 3288702993)) (node (lf 64327135158293) (lf 945863679390810138) (lf 64327135158293) (lf 64327135158293)) (lf 2105599)) (node (node (lf 7527046286980976582788) (lf 6715371534432717832222) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 4228341787) (lf 945832893064888332) (lf 4228341787) (lf 4228341787)) (node (lf 67626072694811) (lf 115459861659686) (lf 67626072694811) (lf 67626072694811)) (lf 3506473)) (node (node (lf 84628054252200188107210772) (lf 9150566947541339553850) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1450145) (lf 7305793436785970806798) (lf 1450145) (lf 1450145)) (lf 2105567) (lf 3449251)) (node (node (lf 1026919682362613892) (lf 882794047717539862) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535388921925) (lf 1108000964973576212) (lf 44535388921925) (lf 44535388921925)) (lf 1135043461982617780) (lf 981901280086278228))) (node (node (node (lf 2617368583) (lf 9297870667660967264284) (lf 2617368583) (lf 2617368583)) (node (lf 12483739828) (lf 6124994647185017716744) (lf 12483739828) (lf 12483739828)) (node (lf 52232641470487) (lf 16778215450) (lf 52232641470487) (lf 52232641470487)) (lf 3547567)) (node (node (lf 1187857) (lf 7379535385880762466334) (lf 1187857) (lf 1187857)) (node (lf 12685107381) (lf 7748524300655548481548) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 9224281871739832057924) (lf 6241869901) (lf 6241869901)) (lf 3522881)) (node (node (lf 1286173) (lf 891801246032773128) (lf 1286173) (lf 1286173)) (node (lf 7822338331541218279556) (lf 134149948997646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16443547845) (lf 3473791)) (node (node (lf 22542605918217) (lf 2105370) (lf 22542605918217) (lf 22542605918217)) (node (lf 8117504253868195217548) (lf 7231862349700968775702) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136905775554777) (lf 7822122127965194256400))) (node (node (node (lf 9740205152083657170950) (lf 7822203199355556839452) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1499191) (lf 9076680864566774104072) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 7748524313849688014884) (lf 122609976533143) (lf 122609976533143)) (lf 3326229)) (node (node (lf 46732801155093) (lf 8043735266125826129950) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243487) (lf 882783596853755918) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 135253218738246) (lf 16980353229) (lf 16980353229)) (lf 3457357)) (node (node (lf 52228882915343) (lf 725162012908371982) (lf 52228882915343) (lf 52228882915343)) (node (lf 113263121064130) (lf 213012) (lf 113263121064130) (lf 113263121064130)) (lf 138554573095116) (lf 954870333855924252)) (node (node (lf 3959808045) (lf 1125991177113255974) (lf 3959808045) (lf 3959808045)) (node (lf 8191291231262545068174) (lf 9224254824853300346902) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139654890217658) (lf 7822320286348798918672))) (node (node (node (lf 42334217707533) (lf 9297996768450533867548) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639449) (lf 639588114645499916) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 7305793449980110340134) (lf 8120901657) (lf 8120901657)) (lf 3473693)) (node (node (lf 10256777031044749778950) (lf 7379508373079091216430) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 499769) (lf 909805195020681230) (lf 499769) (lf 499769)) (node (lf 17114587351) (lf 137455463252086) (lf 17114587351) (lf 17114587351)) (lf 3440993)) (node (node (lf 1319071) (lf 141298250317844) (lf 1319071) (lf 1319071)) (node (lf 972888033719779464) (lf 909834881834975252) (lf 972888033719779464) (lf 972888033719779464)) (lf 1974449) (lf 878301994572759086)) (node (node (lf 1433647) (lf 17248632906) (lf 1433647) (lf 1433647)) (node (lf 14027399313) (lf 9224480004834669281302) (lf 14027399313) (lf 14027399313)) (lf 9445872513900345000124) (lf 6198817661073102192664)))) (node (node (node (node (lf 106662426919044) (lf 7896134288639582126104) (lf 106662426919044) (lf 106662426919044)) (node (lf 11879702697) (lf 78074452492296) (lf 11879702697) (lf 11879702697)) (node (lf 121510330785989) (lf 909835981346619418) (lf 121510330785989) (lf 121510330785989)) (lf 3162371)) (node (node (lf 43432789811215) (lf 6862963501421172195358) (lf 43432789811215) (lf 43432789811215)) (node (lf 16845889723) (lf 90169349013516) (lf 16845889723) (lf 16845889723)) (node (lf 138003542139083) (lf 134151559610406) (lf 138003542139083) (lf 138003542139083)) (lf 3260715)) (node (node (lf 119307280507017) (lf 88520082333708) (lf 119307280507017) (lf 119307280507017)) (node (lf 1630403) (lf 9224254820455253835790) (lf 1630403) (lf 1630403)) (lf 2105565) (lf 3244411)) (node (node (lf 25841275035655) (lf 1107974029086474262) (lf 25841275035655) (lf 25841275035655)) (node (lf 51132458639373) (lf 1108019656671526932) (lf 51132458639373) (lf 51132458639373)) (lf 8523800663) (lf 1135024766928781398))) (node (node (node (lf 4765048839) (lf 7379454319987958022172) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 9002686722688942260232) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 7453232293481722200100) (lf 65426780905495) (lf 65426780905495)) (lf 3293453)) (node (node (lf 82209907429036952849055752) (lf 8855274911780210950174) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058221) (lf 9224263826554996965388) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 134153572876356) (lf 8389369941) (lf 8389369941)) (lf 3260741)) (node (node (lf 33537051025421) (lf 1098966828892192776) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630279) (lf 82465117093908) (lf 1630279) (lf 1630279)) (lf 974887) (lf 981891930814890000)) (node (node (lf 10920724719606218145800) (lf 747687708901818404) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 100948774286038799349235726) (lf 90170020102166) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1153058410180837560) (lf 7379409277394614468624))) (node (node (node (lf 110512261243017) (lf 6863008536317934354460) (lf 110512261243017) (lf 110512261243017)) (node (lf 101717107859607) (lf 9076689871766028861448) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 7748542328248197529636) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3408153)) (node (node (lf 1243039680132513813) (lf 9298140884738121613342) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819325103) (lf 9529622542) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 9224480031222948347974) (lf 6376087631) (lf 6376087631)) (lf 3162451)) (node (node (lf 105014031999119) (lf 882794047180668942) (lf 105014031999119) (lf 105014031999119)) (node (lf 40136939708425) (lf 891802890870751252) (lf 40136939708425) (lf 40136939708425)) (lf 138553767592108) (lf 878297595452440606)) (node (node (lf 19998916654) (lf 17248583748) (lf 19998916654) (lf 19998916654)) (node (lf 5436448841) (lf 9224263832052555104278) (lf 5436448841) (lf 5436448841)) (lf 2072701) (lf 9298059812248247402512))) (node (node (node (lf 1207006484530167821) (lf 7822338307344378200092) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416639157) (lf 675616911396077580) (lf 12416639157) (lf 12416639157)) (node (lf 14564384921) (lf 9002893904764476096550) (lf 14564384921) (lf 14564384921)) (lf 3440927)) (node (node (lf 100615985488019) (lf 7822347327737772490804) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 1107963581577773070) (lf 1564861) (lf 1564861)) (lf 17114587295) (lf 3539297)) (node (node (lf 1351717) (lf 107762944606228) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 1126007667169984532) (lf 50033081294923) (lf 50033081294923)) (lf 1675407239156768852) (lf 963877534721294388)) (node (node (lf 97318524477583) (lf 1108000967859552338) (lf 97318524477583) (lf 97318524477583)) (node (lf 1522266157846528083) (lf 945846087204503578) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 14093889002893577273406) (lf 8043492068447412797464)))) (node (node (node (node (lf 11074117765) (lf 7379409283991684235292) (lf 11074117765) (lf 11074117765)) (node (lf 11879686289) (lf 891787497707831304) (lf 11879686289) (lf 11879686289)) (node (lf 134705007206597) (lf 1107994367903711258) (lf 134705007206597) (lf 134705007206597)) (lf 3260675)) (node (node (lf 9961593097067841052678) (lf 8043564129339985739806) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 4094124077) (lf 91268860657676) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855819) (lf 7748524331441874059332) (lf 138003407855819) (lf 138003407855819)) (lf 3359023)) (node (node (lf 32437673631771) (lf 725156514947497992) (lf 32437673631771) (lf 32437673631771)) (node (lf 46734412161093) (lf 9076689875064563744782) (lf 46734412161093) (lf 46734412161093)) (lf 2105553) (lf 3391869)) (node (node (lf 10846928735012546469894) (lf 91270269943834) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 13758980293) (lf 747680004065935382) (lf 13758980293) (lf 13758980293)) (lf 136905775308983) (lf 7379382255796850196496))) (node (node (node (lf 22541666164743) (lf 7527046286976412385308) (lf 22541666164743) (lf 22541666164743)) (node (lf 12416622757) (lf 7305649318299359805448) (lf 12416622757) (lf 12416622757)) (node (lf 135804250415303) (lf 9076545771971115532324) (lf 135804250415303) (lf 135804250415303)) (lf 3408145)) (node (node (lf 7674638256168252850316) (lf 7822320294045380313118) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091053) (lf 115458116829196) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 7748542346939895201862) (lf 8389369885) (lf 8389369885)) (lf 3342663)) (node (node (lf 103364831715468) (lf 747686058225090572) (lf 103364831715468) (lf 103364831715468)) (node (lf 5839069255) (lf 909809593067159572) (lf 5839069255) (lf 5839069255)) (lf 16175112365) (lf 900827138058944536)) (node (node (lf 97318121824393) (lf 11007172644) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027448519) (lf 7305658333195195957270) (lf 14027448519) (lf 14027448519)) (lf 68727731871803) (lf 7379472327789397770256))) (node (node (node (lf 900812294652502148) (lf 8043600157037493141532) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12282290327) (lf 9002920909869565952008) (lf 12282290327) (lf 12282290327)) (node (lf 9076798001593970114710) (lf 9224281854147646013476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522841)) (node (node (lf 47830836387863) (lf 7896026211044618059816) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292319) (lf 7231799294908138962958) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 134153975529546) (lf 8523604055) (lf 8523604055)) (lf 3293523)) (node (node (lf 999903581619609750) (lf 945844441963970574) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 114912455614661) (lf 1107975676205760532) (lf 114912455614661) (lf 114912455614661)) (lf 17114456239) (lf 918841536971112478)) (node (node (lf 97318390243469) (lf 945864784204152902) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448525) (lf 9224281846451064619030) (lf 14027448525) (lf 14027448525)) (lf 114852675792889672658288700) (lf 6346382606463792283672))) (node (node (node (lf 95118293082253) (lf 7896161312436369653788) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416622761) (lf 1107962482066096140) (lf 12416622761) (lf 12416622761)) (node (lf 16711885001) (lf 108862791794726) (lf 16711885001) (lf 16711885001)) (lf 3227941)) (node (node (lf 963857191877664914) (lf 7896107283534492270646) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 2105535) (lf 7748371179367729233934) (lf 2105535) (lf 2105535)) (lf 761945) (lf 3506545)) (node (node (lf 160532187643941) (lf 1318932) (lf 160532187643941) (lf 160532187643941)) (node (lf 120410416455883) (lf 1107994367903711252) (lf 120410416455883) (lf 120410416455883)) (lf 139104933028053) (lf 981891933633462330)) (node (node (lf 12819226791) (lf 17248993398) (lf 12819226791) (lf 12819226791)) (node (lf 120410953392339) (lf 882796790993436698) (lf 120410953392339) (lf 120410953392339)) (lf 17114783967) (lf 7895963151853741735960)))) (node (node (node (node (lf 1543577607) (lf 7895918118056491204636) (lf 1543577607) (lf 1543577607)) (node (lf 16174686353) (lf 1107960283042840584) (lf 16174686353) (lf 16174686353)) (node (lf 1098999269653364932) (lf 14093533210) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3350935)) (node (node (lf 927828394321764490) (lf 9371756724247253647390) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8389107765) (lf 7748515293456293724172) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967399051466) (lf 7748542345840383574084) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3408193)) (node (node (lf 1270046982769180699) (lf 88519813054472) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 178126521466949) (lf 115458251046926) (lf 178126521466949) (lf 178126521466949)) (lf 1867970) (lf 3506557)) (node (node (lf 12215189671) (lf 115459526115354) (lf 12215189671) (lf 12215189671)) (node (lf 13758980237) (lf 10066542614) (lf 13758980237) (lf 13758980237)) (lf 136356019486902) (lf 6420169578360718196752))) (node (node (node (lf 40134926082057) (lf 6862972507520915324956) (lf 40134926082057) (lf 40134926082057)) (node (lf 16443154597) (lf 9002758780282980319240) (lf 16443154597) (lf 16443154597)) (node (lf 135804116164807) (lf 107763145932836) (lf 135804116164807) (lf 135804116164807)) (lf 3522833)) (node (node (lf 14161207443) (lf 7600977379558972555294) (lf 14161207443) (lf 14161207443)) (node (lf 4228341791) (lf 137448349712396) (lf 4228341791) (lf 4228341791)) (node (lf 14832853149) (lf 9224281872839343685702) (lf 14832853149) (lf 14832853149)) (lf 3260747)) (node (node (lf 17044242358287) (lf 10805673996) (lf 17044242358287) (lf 17044242358287)) (node (lf 5839052807) (lf 1107967979624251412) (lf 5839052807) (lf 5839052807)) (lf 16980418765) (lf 878288799225069596)) (node (node (lf 6789194545579406164104) (lf 891803996489564198) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893197967) (lf 7305793441184017317910) (lf 13893197967) (lf 13893197967)) (lf 140204713140443) (lf 7822230214356251344912))) (node (node (node (lf 111060205011083) (lf 7822257242551085383708) (lf 111060205011083) (lf 111060205011083)) (node (lf 135802505322647) (lf 134149546344456) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973385289) (lf 134151425392676) (lf 5973385289) (lf 5973385289)) (lf 3326235)) (node (node (lf 30238650327047) (lf 7527055302971760164908) (lf 30238650327047) (lf 30238650327047)) (node (lf 17114325151) (lf 738668406630465550) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 134154512400466) (lf 14967070927) (lf 14967070927)) (lf 3473751)) (node (node (lf 270367) (lf 1125988427059118094) (lf 270367) (lf 270367)) (node (lf 119310502125705) (lf 945847186716147732) (lf 119310502125705) (lf 119310502125705)) (lf 17047339182) (lf 1135014319085289502)) (node (node (lf 12684992677) (lf 1098987171535028294) (lf 12684992677) (lf 12684992677)) (node (lf 14027432137) (lf 135249997512726) (lf 14027432137) (lf 14027432137)) (lf 139105067245789) (lf 7526974227183351070744))) (node (node (node (lf 7526974222789667537028) (lf 8855419025868775440412) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16711622825) (lf 7748308127873434304524) (lf 16711622825) (lf 16711622825)) (node (lf 52232909905995) (lf 7748542329347709157414) (lf 52232909905995) (lf 52232909905995)) (lf 3211559)) (node (node (lf 1253401) (lf 8043708259921224646714) (lf 1253401) (lf 1253401)) (node (lf 2105533) (lf 7748380186566983991310) (lf 2105533) (lf 2105533)) (lf 106390194915959185433296928) (lf 3309941)) (node (node (lf 99517413499013) (lf 137449758998548) (lf 99517413499013) (lf 99517413499013)) (node (lf 927853687049044106) (lf 1098989367538040852) (lf 927853687049044106) (lf 927853687049044106)) (lf 136905641074869) (lf 981896882039767116)) (node (node (lf 3288719405) (lf 7305541231908302716936) (lf 3288719405) (lf 3288719405)) (node (lf 981902380672499858) (lf 11140382746) (lf 981902380672499858) (lf 981902380672499858)) (lf 1056895) (lf 7379517368183718068248))))))
set_option maxRecDepth 524288 in
private def p22191 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x158234cc6a90d3119c637686708c3b1a6c30e465f8d36197a323c69b0c8d1976370865c8c8b1b84322462f8dc218ba366c6f50d991b1e37a86c68d2b1bd434a46c58e321b12374c6f10df9196e378865a8c871bc4321462b8e1a18aa373c70b0df513fe37784fe8dcb1ba427f46e38dce13fa352c6e509fd1a8e37184fe85db1a94176460f8d460bb2000c60f0001187630e80008c2318440004d0b861a342a0a5c15f029502b60b280ac829b057c0a64dbf8c12370a6ddc16d1b8d36e61898dbe9b5f0c346dd4d57861a36e26aac1651b5d158e302856292cf0c344b3483d88e2355a383c16710791bae1ef8d54817705b405d40b582da02d205cc16d01710ca61868328816f05b405b413782d204da1bfc31106fd056e0b3815a82af059c0ab4327861a0c9a196c30d06590fee18983fa87f30c4c1fc4325861a0c921a4c30f06910d1e187834687fb0c4c1fe43ff86260ffa1bec31106f90e0e1888382822b05ac08a411382d6044a1c0c311070116be30585ae8b5b182c2d645ab8c1616aa2d4c60b0b5105660b381588bfb181c2fe45e78c12179a09dc2b502751a0e38386828d4f0bb427f86eb0d4d1a7634e82ec9b9f0bb435486a69b9b0f1436b472580b202c404046978e4a1a5a30bc61700011b7e36686f50dbd269e4d389e71b9712241ba47d38b7a348c1fa46938d2616f434d87128f771eec3e980930f61225e0478091112d340e09f80250c6702640008d030c65372601d820700c6367a6e3c217016d0d9e273844c86cb0d9428983669b8b0f7c25d851a9b87160426185e69b83182413d85790b5536fe06083fe9b7b0a942ec4dbb8a460ca26dcc5230659364627f8d91029936de0b28065096a04d26dac1610542018c09a4d198002346408f463b84da119c27f863b020d36ce29285469b6307941d3854c8c7b1bb431e4daf84160f540554da9896e364c6d485da9b5b0c3c00a835b065136a638f86698dda19a2485c30f110b148428f48698a4e147a414c90b110a21a408e8828921736a445a8119121536ae187851e99db0c3c1de83828ce70c3c05f8cec8c4f189c3394da98236045c4684da7851607326d2c35b00a50fde1fb84189b47182c30382590b391a1637a86849b1f058c6c746a185da042435086518e0e19426d0c6a105d935963068d649b3f058c08580af1b3b194438386388cab1bb432a4d9b80ba003a6ccc60d0c0e07e42ad4d978c1a181c2ac4d95870a35d26c9c2a5026935f62b58d7c925b24b44e74d918cd61b8a6bbc4ff0c77194438386e68c47188c31d466b8e4a19aa36ecd770db9363e08586630269362e2948584925b362c4964d8d8a52061a6c5c34f13b9362618f8d799af205da31fc6270c7d361e060800e9b0b0c6c6bc81748cc7198c38c864e8de7188c3794709802e091235cc7090dea1ae26c1c1e10a913606008800e82f705ec1224d7f80b6003a2b1c20b07aa158a6bec29f0bb51c5e38c87169af70c7c359867d02f135e633d86b18dc21ac26bbc7070e35195e31386569aeb183430485469ae70fd436ac0010daa1bc430b4d7199de1b4a6b7c1010002011c30786298e1618a26b6c4410dad35ae11a81789ad3120c1f94d678c0e13ac28d483d85a20562151c2a305360a5c41e42a390660a8c4334d5787be355a6b2c6070ab51b6e27f86db0815358e27f8d630bd9358625f8d609ac71c8c3714d618562356a09cc169098a04e26afc20f0332070a6aec2ab1ab705a409c4d5982d20aac166830a9aaf0c841b14d53861a0f6426f89671aa6146c1bb84710659355619084c1074d259e25c84bb065925964b3896506151a7e34f82ec9aa70f646a9851a86570c341954d519aa20bb20aac16702a9354e1ac83c68e0b14bc5b646eb8c4e1bba310c6210e0904ee0b484c900f604ea36dc6e50e321b6a312c6250dd613fa6a8c69d0e471c9439146498e1a192262bcc5d090a315a6a7c3f3024a1c0e36986598e0619626a6c28f04a208b26a5c215055e05ec0f24d49855208aa6a3c17b038935161578215061504460b5811082a7059c0a9496d86420daa4b4c96912da0c2a6a1c4e309353506187800e9a7f091c69ec1e703411af635e86489a77196c378868e9a730dc4680cd01039934de291851e9a6b059c16881529a670dcc698c68d0da52a761868311153934be38186329a5b14ac186851e9a5717cc2af4d298be616821a2c30f0689349e2f985588be317fc2f84d258e32198a691c6d30e1f1c0c3874d218a52147a1a5c00b06951b2e39286ca8daf0c3c1a5461b87e61b5c2b9861b0dfd347e11f822694eb030453a464b8de2192a682cd0506e9347668b81ce8c27184c0004d1b83d6073a68ccd030cb1342e02c8d0a8c3f187c3494d178d221866000861b0c3134561ba8d01039d18c638686308d7b1c34368468d8e061af230ac68d02ea185433b467d8c3e19f2689c6ab0d9d33ce0008cf302f1190638586409a2304a40914d0f8dc21b5a686c6f10da9342e00c800e9a1304a406746758e1619d2316c70b0c59341e1b98d0580021af4681c7030c2533fe67f831a9a031a44360c6e10d8133fe35d86ab8e161aaa67ec0590162028267dc0c1045933e605e800e99ef05dc67ac00119e719d4385860e80df04a40374cf180b2003a35ac70d0d6933be381868c99db11041ff467f8e1a19fa675c1990381) (ReplayFast.packedGroup 6 0x37be07681129b8b139c6e240a38146372627480f305ae055a6e2c2d90b3217f26d9c39706fd20d623d828102291ede41a806500d21eda41ac83500ce1e8a6d1c21f0175235623d81128cc7198c083482b88f616ba3f8c7f111aa03144154d99874638e26cbc4bb09820ff24d0c0250c62192404c8def01d5026e04d89a09b07026c72c44938136124a6bcc09b1b89354e04d8d528bdf026c2f74d598136356228dc09b0a350c2e04d830a9aeb382c18e49e793ce233a433c11910cd359668786fe9ac737741f948e19af20c7240fc1b5033d204e26d82cb1ac517ae16585ea81cb192c072470b88061c2a3f1c81f01aa1f8a3ecc81301ae1f62449c7230bd521c643888c1022e23f241bc8e1106e045c448488f9022224c08d888e9a2b02c40294d0187521a341b849fb86ea0ea417b86d693e70a2c0e749e79212045c44149cf89120a2c68a49c584ae03d2392c0110e4926e6360867a934f12141f949798c421b8a496c34d063922d6201831c8c1b34041b94609870a0212303c3850105145e0f380a48a1f017405245078b6622d2184c05b07320dfa182c58b0bd90bfe0098d9885ef108c1fa409b938a279c6b2809b05fe0ea44e281e70c1a182470d82f70d5a35d429285230a420c144e789b913f627cc4bc831f070a15340e88dc9134d0c1630486070b8a171c23e82831a290bfe716850e8137143c6ba85250a4624b417f80111b2e143c1a689c51aca145c2838309060a0f1c04d8d83038201526ccc1b50309360e4e285170a0e36641e34d759aca079c30686091b2e360c6ba4d95846a05da287cd970752365428785231aca079c30686090d86187c6d981ca9b2b27144f3850f0a4636541b8460b8db23882287cda3138a279c70d86ad0cee273c306860b0c120bfc28789b906360c741c284010a9a07440bc822f12f2161c4f94979881225e270dcd6503ce18343048cef0d1a072c74683709b6707442a44da38752365a6c1c54907520e140e889f79c360dc217bcd650c1a181c18482f703fa0f142ac450f8c1a18242928d8285ff271430686090a2e143c1d38db305fd2776355831c8e4f1c9c2b049c59d2e2774296853113ee368c4e24e978c1a181c1dd85588d271a4c0e74e9588060fba077c0ef02ad3a4e292851e82ff00140bf822a9d1b07447464e918e2e1a92747c1d30cea05d2746c3850a991c9e37987269b6306d40ce42ff8c1a182428b850f06120bfc6d84e8b80b60e7c1bf4e8984ea16b2743c4b9093d3a1616d8158809f013c13e811492a3253c4a8851a9d07084405d4a29804200ac5144e818446060273fc50508a126361a68348931726344c5830a9cfb10b47004e7b8e2e1a7a73ccd17039939de0d98249033d364e6c981cc9ceb00940434e7385063932738c6170cb60482737c15701492686157820d0615267e4d0899f061538be201857296c7100c5b1431986321ab43468371075238bc36b4e6d847637f2735c475022539a61a78a349ccf091c1134e65804218726a8cd510bd5398e34683729cc308fc1144e3b8a5e38ea120c2411b19397e23e83f286330c641a683491c5f108c7174e5d87e2396e1a684230691386e70d86c29baf14b462440878c2638ac3468dd68107021c00180829cb30ff41fd84330925395e1db8e149cab004402b4e5384ea16aa728c0c107f5393e6ef86909c9b03041154e23868e388c1a44e4b86b60d22724c38506e5391e08e80989c8b079c6f94e4388fa0ff42008e419c160c7a71fc6911c7b1ac4360831b1baf375c1b84e319c620ff2249c48d0926146a71dc52d18ed38e600c83289c6f03041fe4e358a5e31b2719c41307f638c6002832c9c5f0fc436986cf0d1a1aac1b88dd7063138b61a683469a6734cc1fa4e2b9c160c6a714c01f0c2d389e1ba8e259a620fca711c3c108a1388620383f09bd712146f54e1f9a620dd270ec6d507e1386e30f81ca9c3300541ad832a9c2f09b43534e1586ae0d1a709c1a702e938460118a269c1f19c41764e0d88fa0fd2705c6ab00013826123822c9c0f11f41b94e0583d6072a701c0b100a93806080801f01d2192c30b4dff8c3a1b0c1b84dfd851a08aa6fdc5f50ab137e614181cc9bef07c40d8819c9beb10a42168ba89be717a42af4df186ea37be21183a90dad37b6242834706920ea42118deb86ea34c437a4de98c26000467786751bcf07340bc8de585061bea6e1ccef0cea370a6f1c0bd04ae08a4116819f054e09dc1224de18da60ea434683749bbf007c30c4ddd9a1e19ea6edc1f9033937661e283468c2b06840cf81e7034618526ebc34d07520d1a30ac6150395177e2ef85ca9bab10143854dd384ae06826e8c0bd04ae08b26e4c6bb0d8619d46e3c61f1b8705d46dec1cb1b53068c0f3819c90d30c344344d9383a206226bec30f1a41351620183f08e3314ac196470d890a34cc37a470b87e2344c18f46fd817a08b237dc22f04551bd624283f48de3158437986e48ddf0f4c6e4463b82c618ea376c1611b511b863008dbc8d53180c6be469b82c2364a2f7c2771a89169630185a48b47180c2d1413382c204ca09ac161026917b62ff85ec8bd717fc2f741658bfe17aa054c1650151175630085d4815f059405740ab82ca02aa085c1630215041e0b181068213058c08445d78c02175a2edc6010bb5174e30085d28bb318042ec45618c0a)) (q (ReplayFast.packedGroup 6 0xbd408b87c1020a1f4426d814d003a032431c826b03560a7408382e38ca236820dfc66d0cde3494328813505ce041a082c5991dbd037e17182e50cc604d206dc16d02ce1ebc0b487a30f9604644b140d9860624fc17e82f5060e005c4b28011123600d4784896f01b2069c4b481a3033a079c0d5816d02ce1ebc0b5879701a6041400280c7122605a43d1815d07ee1f1c25886130c7233bc14e8171026a19a417682bf039103660b681670f5e05ac3cb80d305fa0c0c18382f501922592063c16d02ce1ebc0b5879701ee1f2406b8960806b24fc00880351236031c01c803305fa0c0c00b830705ea2594784896f019305b40b480011c5619d41c280db02e9031e49f8f09006a004448d800502ce05a40b587dd0fd6032408c880901b212c406340d992de059c0b58805063a0fdc35980f70c3a007c4b040c7927e00d4784896f019205ac0b387eb02d21f7408c811710020364404801701be06fc2e080c710161c7c334869a837f05ac0b487dd02ce1fac06481171002038617e82f50521037e18182fd0a2205ac2b48403048a25d43fd84970ada179c40540d982d620240b387eb02d21f742848511093e16c42e185c1101a202c26d82cb0d36224c33040c9806a258a063c5b10b82202c15285d6806b031c784893f02d6059c3f581690fba004400b8005000605b406c80df1002045c48f8993019200d4010801f01161fd44cb898112923c3c07a40df800a005c00880d902d6059c3f581690fba037c4048119123e264c06480050042007c4cb89c51301032631c80010192277206fc0d902d6059c3f581690fba06fc06f80c9100a0fdc40386830fea35d4070803512391a0e18183070389037e181830702d61fec11080df130624740e2816b0fea069c0cf898481bf05ac3ff81670fd6037c4db8639800219d40b681691c5605e41c280db83a2020a06cc9251362036406d81bf130e007c0008629008e068c0d389bd033e091c700842306922724217825913a106fe0b581690fba059c07b80f507ee201406482210ff5036e0b581670fd605a43ee8801022e266206cc16b02ce1fac0b487dd101204644cc40c7927e004400b8f09000a059c0b580c7124a040401c898701ee27144928101130e145418181690a220c1c4de81bf0a6220bc4e480c50882106446e40c78006001449f80170022222442080d9018e001401c893f0022247406d8027138a248a06dc039041209ac05486390d06064c0d740d9927e000c00280170022222440b80c3018a0c74359867d02f20a84420820900723c2428a81670a22031c06980d9004a036c45b8899114602a445c84210b02088431b83f70ad222f44538717117612dc2db85d6902f000c002893f002e004442080391112205c42889c504b6248c2978930902f05a40b38817123a034c063c16d02d218740008e2b0d6619d41c2831d0106031c0e8817890a305a40b3881702d603d442880d512392106444830302ce05a4183816b1e163c3440b882f037e21040cc80f510a2035448e8033000121060b48167102e05b404e8841011a246408089c5128d2226181816d02ce05a4183816b1242040401c898301ea222440b882f037e066404e88d9108122260b58167124204044c180f500720c0c0b68307018622244698899037e066404e88e711b302344a5488982d6059c07a8303060e271411081bf11b2222408b89929e1f066404e4f0d8d5619d418e80c702ed03660b3816b01be03643f54f0b818a030c47043f78a2a14441fb4f09803224fa783c28d0b8d3c1613b826f033d3c0e00b81e103113c0624383f49dff014402b83e71b7537fe01483ad1bfd3bf61378525030d367602b805108d60f9c28d445784da119c0848d9d0159114e22b850308a53bee189830f062213941e3851308993be628c851506c11b8e1c383890dc5357e1388d5e82b713bc0ad4ef3890e0fca73fc47108d20d2221bc4a1093e137c21d86d683bf16842ce84370b5d07761a386d71de611ac73f41d983be076418541d783ae07741854ef787e2344e689831c83eb01640fa809d05ae068277ac05d077a0dfa779c3470dae3bc6235836a9ddf0efc1bf425d84ba0682776c42b07e13bae204831d019a3ba632386b29dcf14ac0c34ee584e6067a771c2df09de0562770c4031b7d3b7e27085c30bf913ae27582d90bf93b761a386d71af313746bc4edb89d23a1276cc4831c4d3b5e00981bd03093b5600981bd030d3b4e23484549da313a40ac4ecf802606d47644ecd83f20682765c4c10a353b260c282af030d3b1e22580f89d8b0a9c0c44ec38b3a1684760c46d0b5d3afe13e80f49d7b04040234ebb885237aa75cc49707fd3ade2e18dc49af311ac6bc4eb584ea3ace44285ae9d6309c475640f385ae03cc274815a9d5f13b4277855e9d5b0854154830a9d57102418e4ea98c8e1b62753c16d02d6004c75349c582ce05ac4e24ea7836a01426dfc31f101f344c1f947ed82da059c04e479b82da059c0b5880f0f36023c3f6471980360acc29c8dbf0e313a962a4854b0566131c2f3415589d20552751c4691d43139428d4e9f8be6166a74ec49707013a6e02c80b100221c9403f8e99856a356a74bc05d07013a3613a85ae9ca7165c7294e5988da16b271cc2af055239342284e2d817e110c1fd4e1b84fe16ba705c4b70e2e34942ec828b0265) (q (ReplayFast.packedGroup 6 0xa2439088e300c62504041853911ea12dc2ed44fb82d6200c174888908ce180c083812b02da1f0c0b388ad134a05740b482070406238c47489090a7a154c47a88fd105212dc2ed83d109b63a42174c515060616bc29082e885d7041c095816d0f8605ac4018167115a26940ae816905d609941368267109e222447688d31052136c27d85790afe23d448184b708c203142ed86ed0e3e018c032862511c621c41ea853d120913ee0b5880304da2224132884f0a2a3a32083c16b100614542b4810704ca09b44278e8d1111041e288856902d6200c3bb8515020e03144818d370841041e0b687c30ad6238c103812b02d6200c4d2815d020e13ec27b84671b6a222433488dd05d9041e0b687c30ad6238c031820702d6200c4d2851502ce05a428c86ef11f6041c27c84b50962367c43889030c7700c44b6410782da1f0c0b588030ad6238c03182070ad204ac0b388ad134a14540ae8db51b1e199433480390ca2236c0838e1b0282222430182ec8ad715a40b687c30a2a0c0c17e890911ea0a2410488db0b5e22242b5817b11d90a2648488f502da1f0c0b388ad0512241429e88fd07a20194333862301560234047863a8ccf05b43e1890911ea0a24482853d11fa14dc095816b1006145428886671b6e0314481896508350a26300816d0f8605ac4018167115a269428a830302ba0a242d7888892131504174c7770a3d04be37985608257269417382e9054204bc14e812b054a238c47689090a7624144e8816d0f860f540b588030a2a367c23084671206105c44449d191c623b40b687c302d6200c1818307006200e46a388da8d8b1b141c84907920e05a43a0c7411109241e4d2816702d2046c08e873f1109232e0b4874b110921fe0b3816910fe045c4654889934a222448348f5934a059c0b489e69143342432080009113059c0b48888909f26940b3816911ea228408c884e9357016c1c049998be617324c2c36100a514fe29f851e930310fc1ff4979877e0e0a4b7c20b0ac11bc610583d50de125a62338e1692cb0c4c28f495180b60e7c1c0494780ba0efc0d549239a2e072a48fc05d02da059c48d48d184b206822dbc1eb13ed141e28385b70b6a2342283c5071159247602c81aa9237079c04e48cd8cae18fc46649138776279247fc5f30b59239e16582c71052154c474463b91fe155447445eb89b617aa0a4c0310072357c46d413182920f5410586a705da04b4098863d0caa355409f81068293082c0a442898416119c13682a50c7605260a4814702860bb431e8655051118ee15284b707aa082c233826d0d4e13fc0a281410c7e3554094863a91bb059c456816905960b1441488d311e9119632a863d08ca0f4a446c51502ce09ac133888d113a15fc70d45d78a2a0c0c0b387290e4217b42c585ab0ad215dc2eb48bd8a2a0c0c2c985ac85c709ac104803905da0b8c31e88bc91b3145418185ac91a7145418185950b59175e2eb88ce87a700ec1e988cd821622f609480ae85c700e410482e3021522de0188368916716342f648998afe21e2441c16702d2047408d85b7104d22060b681670f5a082c457486582ce05a4458811910c920260b3816910111fa60b681670f5a0f541e688af0aa222aa3edc16702d205ac3ed81190fd10a266aa8129020d0a160b6815d02d205ac430888311021ea43f2887f050a0a24300826d04160f546e786f90ac1222644081171199219e08b84b7119d1fbe0b3816902d61fbc08b87e490a3180c136846712f2168a420c0d504ca383c0a6481782ce05a42dc85b513cd20360b381690b66202643388b2900f09642f9859d100e08a4006819f0a3e09fc290880c900f09642f988070b3a34a413d88171012171414784dd101a15f428f83110626126c0d08511105f07c418548178be609642ce8579101b0964405c5f30b3a3b04694480984b21674236822719f6171c2e68dd10af2077c3e64807851a3c1c1598226900b09bc1304801885238823ffc4bb0bbd1fee1a386d7069a108c77b47dd8fba2d542028c408feb12fc74c47eb817a13b40ab82ef05e20b5c1688245044d1f76201840716991f461b583e507be15323e7c1d302e91f3626e844e882f09ec2bf85ae882b105420b851a8f970e5c1c047c9805e18723e3c34907b21b5a3e0c38107ae0e0a3dec5dd0b951ebe00a83268e3307842928f030746152c38c854e8f471b0c1ba4797847e162234dc22b04de08b2341c2cd03123ac46c6467987ae365c1ff8ea307f919be20283f28cdb10fc36b466383a634240bc86430cf119860088cf08c730fcc69185ba8b4b36cc26f83808b03001403f456d93b214c44e143f7847e3632172c4031a263a520dfc52d131106ae0b68167013d04ce0b68167077a027a082c1a300a1037e1dd837e81b70d3c01a40d98a62266a064c5150a1214642888951080a255a063c99b0a5a26aa01ac51502da059c0b4851102d6001478480350f461e5c3d780c7018a030c3e387bd084215fc2c085690f9a1f3c1368467054a12dc06483f70f96046409986650c421692064c16d02ce1ebc0b5879706060bf418382f501ee1f2406b898a818f05b40b3803502d61e5c0b487a3127e004400b8f09000a0c0c17e830705ea246c489896f12ca031c06d83f701b21f1c4b084b108c203d406f81bf12c605b40b387af02d61e5c0b487a302ba) (ReplayFast.packedGroup 6 0x14e42aa888f1012225415085d9059239ea095c9a50066059c0b488290292134440a84ab020e1f6c233860302ba0bf428886250e3e1b84095880882930bf428885b10bce20320a2c03302ce05a440a84ab020e26943ed826d08ce180c0a2816702d220540b687ad0a2a057428c8147115e15443f4855311561a8c27f88950d9618fc32b88cd01220ec41e98031065e0da4453414782ba1bc20a2c167134a00cc3ed810709ea120426788ab0aa222bc0b38169102a05b43d6826d08ce145428c891312de1bdc37c8465119a22dc45341078066269428a830302ce041c08c811b116216bc08389a50066046c08c852102ce04c63a9851e820f00cc4d285150606041c48385ae825b112c1a4410782ce05a4432811d104900ce0838033134a05a4430816d0f52082c43f8207107614dc3a5851e815704fc0a38d77021100ce0b38169020e20840b587e502da1ea443089a506060c1c0198131027e0234047884910ea155c05582e7052e0a5441d884d025a22242338145021200c401c8d47106105160b481070262059c410816d0f520234424808f10ea155c43089a5105205240a382bf11261932055c16702d226940838033026220840b687a9011a212404788750aae20a42ff8149028e04fc43082bf02d61f9428a830302ba05140ea888901561a746d087230ca217b4084858b08c216ac2bb887883ab119c13686a0828b05a4083816d0f5205ac0a287e48293041c01982fd0a220522098c033020e0bf42888131029316c446585e6826305ac0b481070fca05b43d48131028b00e441880310e960c0c1838e93038904c6019814502d2041c430816710420afc0b687a90a2a0c0c0ae80ad0c7a04c40a488890b5602ac6e087bd109a245414a82ec829305a40b681070f520514056863d006621840b38821057e05ac3f285150a120574301826d08ae0bb406880d7052e21f441d84510a822592098c16902da041c3d48145015a18d4391863d10c2059c41082bf02d61f944d2858b0262222422b80d501ae050c42b887d0bda16644144131806605a4083886102ce208415f874b02ba02ac09882ed052e20ec2a0851e826305a408388610e962694302887f0a66147a055c16b02d2041c3f2826504ce215c42688d3025900ce0a28169020e21844d2816710420afc0b687a911ea04c427884b3095e21c443c8149015620a42e481d5006602b431a82850e460c12019c16b02d21f940b687a9007600cc4368e2b0642274a142c14902d2041c43088f5053618040b38821057e05ac3f285150606057431b863d0e2e0bb42ea826d0ad216ac44441d5820e05a40b3882102da1ea40478875011a21244d280ab105205240a288610aaa17ac393887e815705a40b38107104205b43d480ab10ea07540468557109107560838169015621d447a8131095e21e40b389a5096621c42788861053618040a28821057e05ac3f2816d0f520574420885711a62224136860f05da188c33880ad029a00c401d80d710da21f41a1883c815705a408388f5026212bc43c8167134a12cc43884f110c20a6c300814510420afc0b587e502da1ea40ae808f1082215c469888904da183c31186cd015a02ac018803b00c221b4375883d06da0cbc1d7414982d2041c430828b134904c60b4810710c223d414d8601028a059c41082bf02d61f940b687a9134a05740a485b5105204c443a808f09b221044b4885711a62222098c169134a23d408388610e9614541818131110a16bc142414982d2041c430829b0c0205140b38821057e05ac3f289a50a2a0c0c0ae85d90e2a1c7c39087231b9e0994136826710ae222442688d31052136c2f686250b16118444c85aa828b05a4083886102ce208415f816b0fca05b43d4874b134a14540ae84fd09f20f441ea83cd10e221fc43a853d0a7223d415181310bb21c846e7826504da215c75a8888826326940b381690b6a042e2a88828820f26940838131028a0a1c085414582da059c4d28107022e1ecc0b486050c0221fc46785390a7623040418065121d04c60b68167134a041c08b87b3041621fc0b48207111e14dc3ae851e8217059c4d28107022e0a643f7815d02d20bf4288810b09e613dc22e846108ce23244638889117a22344148dcf0bae16c440b85770bcd042e0b389a5020e045c3f78169021609941368267114a222444e88d3105204b447a8867102e1b8438a87230262135c464859711b104c62f6858b11b104b617e85110af204ae2e685e6821705b40b389a5020e045c3d982990fde14540ae81690a32183c6e7869f05da1a5436386f30e42349432a8465117604ac1718131028a1a9c25a812d096221c4085863b118d05164d28107022e059c0b687b3053213c42b0887f028a23d42ec85070aa2154c44b88c2828b05b40b389a5020e045c3d982990fde05a429d8539111e230403181d51b6a3c2c1c9413182ba041c14c869f0256183c379862302da059c4d281170f6605a4055806300ca223c438853d12de21fa095c16d02ce269408381170f660a640b483d107aa21c443f85390a7a23d444780631c15041e3bb888502d6200c174888908ce180c175812b02da1f0c0b388ad134a0574083890504160f54098814502820b1c162845711d20524427410782ce22b44d2816911ce0ba4444860305d6041c095816d0f8605740b484fb1b9e)))) (q (q (ReplayFast.packedGroup 6 0x4450744f984b2089c4758d3501c6226a27bc259045104be12b812e89eb1b6435983f1066e0c721aec35d068d13ce060822889e312e4260838089b3187436c86f4873b0e7426744d7890a19ba268c48506e9133e594852f160112a61d48e0d0705128e28e8d80883f125c74e867907050e761ce83d5083e11765938409159d107e22e84a916262c7c4ac843f083e128c6b68e2d0ce61f1c73f83c1095712e428d441f8d66107a254c45d15fa2bec57f843f083e1ab434686d707520dd423e8db888bb0f4422e8b19020e128c36c83f3094b121457544a395b61286015861c88bb2bf457d845d083e1abc686851d07e6120c1a48b051a523a7c23b8eb488bb108c1f886cf0d560c741a68ded15c1115e2428d06883f263418e441d883e142c20e43d58a622c021e6cd650ae10e761ea8b010a62016c250822904560e7422b841716210e7612a805b0942016c14882fb08ba07f41ce8b1307760f341c1855f0bee1272250c0c112ae0ebc58844658182118656684091641117617d82a9055600e602d851d06fe00e40414457892e254220bc3bb1d150f56580805b0a620f4458983bb07a70dfc1c1838508fa36fa1e8c403080a2b421e6c3bb0cd90c1623e8304875f0eec1bf83939dba0e0a1c8c3bb0ff50da6016832188563872182c38507010bb60678d6b05d7049c0e8808485d30e141a68e2a85c714c458941d58daa0fca0a2c5290289058e0b181d48597057c40942c982c62142160c5290d050a9615286ec82630f5c09842bf84e23bf2151c3970b490a860088d148537149c71942978a521e5a14ac2731bdd0a2605e89c4850f12dc3704107817a041a01dc52500750a1623984168267017409942678a4a3c0a0adc2df02b5082e140882a841311b4729420787d2368a0bdc5231b31052614088d4809f11e4027414788fa108c1ff4145847e347c1148283000a364a0a0c27d022504c6286851307b20ca41938527083504be05e82288257128c28084a0821707c40d0410784b608a2057c2f905f633aa056c20d03f902ae0b182670d3d00ee00b81e1030900e61ee80b91b0202da019c16702d226940198039023604740558829015a00ec27884f5099e206c05788270536176438e86f302d205b40b3879d0aa225bc41140af82ce05a44d280330072047408d80ad0076120427a84f1020e05ac3ea826d02da1e7439f860302ba14fc28f88190a82223c03383910d920a1c05740ad82ce05a408d811d0e7e0bf428885b1110622142f3403b934a00e4143816702d2269408380330072046c0b5811d0faa119c0b6879d0c0602b437c810b111e0a5c103803b09f212a42538827103214e42b0882280771c840b3815d02d213fc2ec803b104d042e0b4816d02ce1e740ae810b09fe0f441ea88190a7a208a085c16702d2042a056c107134a00cc01c811b02ce05ac0b4811d0faa09b40b6879d0c060574057888f015a042e25484a7104e151440c40ad934a05a40b38033007204740ae81070c06046c0b6879d02d61f5413680af111e119c05688270a761bc441140af852e081c6e740ad820e269401980390236059c0b58169023a1f54136846702da1e74301815d053617646e7871f0416081c3128823111e0f4429e88188157041c4d280330072046c0b3816b02d204743ea826d08ce05b43ce860302ba16e426882c10156209c254829b0bb21c7c39086251b9e0f441ea82071032208c29e888e815700e4160803309a216e408389a50236059c0b58169023a1f54136816d0f3a180c0ae80ab094e206429c85451046223c10582971aa102ae4d280330072046c08e803b058213442dc810702ce05ac0b487d508ce180c0ae86a30e4622ca01dc16902da059c3ce83d107aa206429c8822807300cc4d2803b0232059c01c8521026100ee0b48741007305a401989a5025604643ed80ab094e129442f803b134a00cc095811902d205b43d0803910c60f5410581070fb609b423380ad027e04240978652807705a401d885a815b05b40b487a107aa082c056863d0dee158a01dc16d02d21e8428a8519006200ec4b68858815705b40b48033134a04ac08c87a10072218c26981070fb6119c3018146807305b40b48033134a04ac08c87a109a6041c3ed826d08ce180c0b3815d050a00e441680ab09fe1b94312863f0d8e1c7c0a08833040e02bc42d85390216202415185b30d4e20a41638553107d0506142816906060bf429d88090d5205ec42540af82da05a43d085150a32081c03380af072600c401d831506d62162085c28502d214f429c82a30bb22022055c033134a04ac08c816902da1e8408387db04da180c0b383d1079a216c42e853d106615441038829059605240a24039934a00cc08c828502da05a43d084d3020e1f6c13684670c06059c0ae80ab07a20f3442d885d0a72202401c85b3021500e608c816902da1e840ae87db09a60a1405583d110b614e4404853d054600e410481450bb2050438d865102110a160b484a9094e202429c885a815700e410480ab04cb13fc31f80ac828b05b40b487a102ba13e41e8885b0a7a14e415188091b9e1c842ec412b82ce05b43d689a502d2051444082070406223c44a853d11520f442a9812a828b00cc0b38169102a12ac0b687ad020e26943ed826d0c0605740a28829029204ac1e883d5079a22a445788ab0a7a) (q (ReplayFast.packedGroup 6 0x13620a5c0bd17a62df40a586cd19ad052e1b48a56808302f451c8023064601045d88b310dd62e52020cb530856008c0048101074a0eac2d28bf3132a264420383f10da21b3c31586490c82039c07480cd027a0b1412382310466027c0a58ecd014e19ac5f4804103521a722d2c42b00460fbc2038c5e874b0e945f8432396a22eac1b48c528283169428085050a063a6c0a0832306c10506058800502811a5629086c70752172405e80c1015e1a5429b86c917b203045c2852302020304376ccdf195208d41a78eea8d93030450d8a5d14a6187430c86170d8619ec3218371070a148c1768409148502be3f58523015d1b1e1d485c9017a1b1c29085230fd602bc37680230d922f4c3708b9e8ddf12140ea46ed945a29541d28a348dd7121420381d48dcf1014372c61d09e91b26011842b0d921b943668b671bd62d02366c1010d991b966518c0b0dc3121468246cd880e08d47768ea901991b262158023069e0d0430e86b68d8f148405e8baf16a60da462f46a98a6230ca1d2c42b1bd50506150814100a902be05e8005001202c404e86a90a860e94079807d05f20ac46ae8227015e0442354c0b1000a1c9474d850b0a1a14441b081fb0542015413e84f68d4f08d420480cd0d433ba418f41118222014234fc28b1cf11a56011802d14551a0e01680a70162296c1a78101008519e6108830a8b4b00242d2463b880e26ac23e83f30d9e190433a82ed800a002411a82ec8c47100c2028b748b930efc7454537818214c42968c310a6e316a2d2c0b119fa027c2bac2db02ad155600483d28a6f096476645079cc61ab21f7c4850daa0fba252c5210949132659082351599129606080bd0c76148c5838b0d158e2c2456b8369880e0da203dcd5b00f612fc4d541118222044c23c805488bb15d42e341e388d210620eec5010a16113a079c07d010213246ad403981e618ec25280391e0a077406085b9045e0c546f18245073a044c17d82fd0566078c21d845d15f2141c29b87d1038a0d1c0ce85550a9a0edc1d2851a8a6f000c0f1853703460674028805703ce01c41a6854d063a154c3568f0719de2cac4f98aea8a6f078c4708d8902ee0d341c2867b068e153436083a90aa23c1c58c8aeb1b962caa283c5b909461f440e28347033a15541db854d074a17220eec46103ba002401c8af91e0a08bc6f18245054e08b412c8b1f0a0e1b3c29b45078d56141c59341dd80723c1418a85a5094611846f1824505f60acc0f182a7038a08b40ce825903ba15542a68385063e1abc6868537163d169657c8461000a3c14117824504460ac40f185a480733c1431180390489188e4a8839f00b6188a338ce3d0cf519b63588d0f0cd3397418e46678a5e2ca2252c0f30c7612940608417160214bc594843f07f60ffc29f82851d3e3a1a252c63b08c2105c58f8b19094a19963fd86578752389a326c219043e020231dc0f30c760f522d7c27b0b5d18ee326863a8ca305a40b6807c8c9b193429d4039873e0bec15881e30071193612c8cfb054e1812322c51d001d18fe23484208c77118431d463d805a186231dcb131bc62c7c56d863789ea1896016861c833709640cd4623800a3584782808503c60912302cf0504890f561ea8b128bef358404240f388ba03ca2f6c3b70aca15642df854c8bd70d3c71545db85ba16722ebc2cd0615175603f8e99010111861e884608b830b342d545b58b8216d22e4c9590a3616e62198e7f07f516d615685e68b670e0c3e08ea0849f093c75f819e8b570b3c0d045a5810a067c1c281a31b1115fe2808503084115de2868513084115ae2f985c48a67156429985c48ac71acc18e45618ace07c42ae453f8a3a140c2fb85a11d6a166a27dc27302250e761fd856107fd0b261db85650ab903ce1ce82c90a7e0e4457c83151bc603cc7288e7f0ac503ce0608229049216a4726856b062a10cc07983a5084215fa079c0c1045203cc1248e4d059a0a0c2b585a50d661c0418e834d068e2c9c27d8689039a07442bb81770cf6191433a8b27159e2b6c59485730ae216342e780cd000215340698551113d169672682830ad619f430f8177034606740f381ce8aff23c41fe8eb7165216344794577834606741a6834712b215542a682ad105d15ae5938235159d158e7288db90ac312e4210454583ce066a2a0c1a3033514fe1ce82c9072214ee58984f98a5a2ca227bc1e303b60c2a1c8c0c109ed0b261ce82c9163e0e4427c8b1b15da14e62428ded07e60d34689453787e20fcc29b842d15b514de58e848515dd13e618a839115f2107427c4507863e0c741c2834d06920d1c21184fb0d9e0fc227dc6750dce05dc0bc8573034607442e7819d0aaa153227ccde309f61abc6868adb07e20fcc2168507046a13e459445079596121456144fb863e0c741c2834d06920d1c21183a90a0e2b6c11a834d07e21b3c320867509f603346ca800301fe04040d18057141d141e5658deb158513fe407831c85930b2458f44fd8be61672266c48506e50b261ce8af9062a107427e8acf164e378c589823509ea2b6c33e842b1ad6074427a8647019e049c066852d1baa0fc41c284b50d9e020c35586e7063a15c419983cf059223bc26683dd078d13f657c805b073e254423e8b27159e19bc36786410cea1aac18e84fb846a36546b580cf019a0744093803f010a) (ReplayFast.packedGroup 6 0x15542d288288aab2b2c5738521080a2c6c32482350c8e342401c8a6886471554202852106450cce26b83330d5e169620184050f650cce26b855509ae1484202840300120cca2aac3bb0aa9135e2d2804109ae31142908cbb080605045b88c0f0dda2a9226bc0411066050434e8c490082135c33d8b730de22aa234ec83300821554290869c9067010441945a5808232e402085a51067148431148318a423052417cadf014a2faa19bc619066d20b60158e4088c30024341432387d60024201846112f60c8a415c0251c5520a61e287fa904f108c6e6466b9b9a0f140fc8ecd1bb6209433580a2904b37341e281f91d9a376c051804d068d20860528aec902f196c092480f85aa07f23a0c04118251abe012866c8d3b0efc58a468382660c8a336c61d0c931b6435986688b93101433645a5804a1a0a26bc0090d62343c182c31f060a0fca052c0091b9a07e476683c51b9202921d5c0250002370c3094393804a1872199c97b075d0c8e77a83bd07250c8605e8b328083149402041a98daa1b3203dc0c10665010603d8041017a192203dc0411042010419185a516a5010603d80410df102660608740808301ec05e80410a462f0a020c07b075602f4197840503522e7c04c831f07161fa4020869c835301ec40b404180821baa04cc6af1a1a135a03dc07b013203042918ca8813301ec01680c103521c542048c1f0d92185c0008e4101322ada0d4c0c100f62e1204cc6430cea172203dc07b005a06a403d8099061200b41908b46813310ac016809907de1f6e20186e7880a1f0a04cc02d0dce2d1a03dc80f00f61f6c3d685690131208e20383f29043030462c480d8812390237cc0c10df11e8e1d684a50f450266016807b065e335c5be840701321b24406404180520102393c0c10e4d207e05e8b9e902f01ec40ac0bd17a5204e0608c1a901b1b64252880c901f01ec0608cd0901b05045584809870a1c92184c5230611200e1d68d028fdf14942908c528fd714942908c5e8d2f1a5c0f647e98a422f723f2c521191d1f6e03d8c1c8f8714845c447b38a422dfa3d6c52119ad1ea620189a68d431a84684433988060ce203dc0c100f50cce05e8bac80f701ec199852518b11d0605e8b3880f70304199807b0df302f45ec414b8a42308203dc33300f600b43a0814b0df21e5c11a871f81822e1237cc5230e3d052e3a0802d066601ec0a580c10df1052e30e86190c2e1acc33d86430182001453a8409029608d46ca80cd063a28040d187a181fe1c723a0c0c10e811e5e0e98cf28ea7148455d474186661c52393c0bd17391c8e0608ca88e4313b40ab471f81822a7a38ec34d00ad1c6e2908c228e2b148466f46f98666307c5c284090d911bde0608a868de702f45e14333866601ec291852d0d8e32c4550832304b2074c30a4321880e0c82378c1d31ad51bb611a86628da31014201853686670ccc1d583a5880a0ce43724333801200b430e86d908560fd423e83831dda101435b83a5062e03441df8333159d1b362018eec8d9308d445046b58a422d2234ec0bd15010ce619f83391ded0c8e29283228d070024720861d070a1b6472f83808c9314945d74099880e3bb203dc523018201ec04c8ca880f7030432485210132337c58f8b85081202f45ec802d0002390431483850d0601ea324c0990a42337c014861d0c221acc3188009170a102405e831f17b2307c1c2813f06fe01ec1d486488c7700b45d245c9870a0bb2254c52d19c10e6634881cc866f1a44702411b8236033a04cc0bd01310c262908cae81330cdc1cc85270a5612a404c8baf0c762f7204cc4a9066e14ac29383990a5a172429889ab065e0504014847d08560fd418486d10132201c31d8c328b93318431d8ce48613001419b852b065e0e640a0802906120ea44d5847d07ea1b4435a8341069a002419384f107d6137c24e4337866e2f0c34e852909520cdc29686c7196232bc2038eed1a1a38a42e48a448d8f14c4636469d865e050419b8bc300521b5421583f508fa2542254c52509511a562968cb0895312a419781408cd7086c1b44649814e025a254c5310a5a3a2c5a38b6117162cec1d4813f04b2201c25481a1171a1a2c31bc1e713e502667458c8f18460ea409f80988b93096440f45a5880a18da29bc0bd167913fe058807c866f149419b44a9805a10ac04c853116c11296014861c866f0cdc1978141080a00a43724337866e0eae05e8b3a866f0cdc4d5832f028210ac23e80291ae50cde1c2832f028202f4199c0291c5614c4014834d069e0ccc19b8dd516762d1c002813f0c2e184c308864b1a5e02640738097147a03fc0538052813318c43248098874b002425483408133026469f80ea86d306740d0827103890c8e2918c3e858b100c27f42b580a20d340d18d8480f70014004808100fe0ad403d4141894a010429080af8182330405e85c9015e32e45258b7302822f2a119cddd1b290506609801f0dd63312057c0bd028214840574041894a02f434a81410082148406080bd17b2030429b82330a462e1408086ec8467030452d414b869e3aaa020c0bd094a172434a81410a4202f4020814b04662cec0a580bd058a2e7c01186eb17b90b165178a23080e12141f986d30d9e1a3432086751c920bb2119c23304622d1a119c2330d9a08c46114233946a08c601681a98856))) (q (ReplayFast.packedGroup 6 0x30da424ccf51c252106188851e860b1b64359830486970d2c1c1483f8622366a341c05d0d0520f62ee854e8bef001400485f6822f240443b8117118920ee0138ad8906714b455e482f8a5a3092410c22f0cc5205e0c381890366075a3fdc95115591fbe21483f08fb714bc5bb45cf8b9e07442a741e383ba078a3a0c487197d163e201858e8bef25441cf81e10bee099a05cc21b01710b261e28dcd03f220941a3846b05920daa38fc23f04cd1c0e1f3836a8aab17742c4858509e2155237bc0250d410d7e3818d10868b0d7c1a246f58bba1622378c13f134103a600f810101d11b465ff852f18491ae600e869c8d6b144424e46a7827e0492266c4851c4a13322c7c58f0ff5192620186488d43120c34fc61d1ae61b0c6f846698716074c3064657880619a2329c1e10e49193e35a85c88c8f131420c46278c3e1782162c487058917262018d130f5116962428c848b1f120c32b455588e6106229bc02b0d3d03ae012813f01d6185a27dc58f0b791326012813f102e185a075c64b01d5119601283ab885a35ca135cea704d50d5601b82ec829b05343138728866f009c30e42ed801a147a14bc52f19c109ae7678db1036a0bfc0cf8187041a0b54782830a84873c1404d4205803e3af20d7c2430311063e2c4858304f6396204cce4f0399015e2e78296806f015c05e80411796015c01b8099017a2cba04cc03700ae02f44b0800905da00dc02b8099090a148429b86d10ff637843d4403780ae207c05e803680f7112c6e6403780f6015c3f48409046a1be419b814b0b9219b4323867d0c3e1bfc06780cd1ad638bc2b8826b006e081423381090c9e194c38b8685050e06bc0c789f2866f01ec6ca867d029502be013833680f7015c03d8525017a2cc203dc05700f6149405e8b9480f702f4292805700f610143fd83a90aaa015c057407b8a4a01ea176c3af166d058e301816283eb112c2cf40af801202bc5d5414b880a1922057c983075d015e060852500ae02bc62c41058b461ae41aa4057815e03040a581f50b4a015c01586190002021c33d8641070a0e2c082840905da2ada082c0af0e3d015e05780c1190e015c05780a503e9015e08285a50ad202bc02b814b018205bc2648acd08ca1a841d541058b4a02bc02b814b03ea03040688b4515d22ff427d801f1466041437b838b0ce21bc20fac0c103e9185611a84090d41118608086f51c510eae01c8a6a829718540578057018233440608461163d015e06080af000a00940a58393027e1acc30c8613000219ec69786590c821f6c3f783ab046a10243648d6b1b2a390418e80cd03a2068c1a680ff02021d0402b43ab8c2a1f6c012814b0c26196469786190d2204fc06080af1cea0e2c410874103a20eac70286a69043148455c47ef8fb600940a586130cb234bc30c8691027e185406080af1cea0e2c53a874103a20eac7028b5e8e830e1400280090e811f6e012814b0002190430c867b07261acc06080af000a16943ed823508121b246ca8e41063a03340d18385069a03fc08082ed00af015c50045a5818216923edc0090c2a03040578b7b12ea0eba353c5211911052e05780c1168a009427d814a8c2b030405781f580823302082c1f50162185408281d110111a861c586a0820b102411a80050d4e362407f81048f6736f43e74741810202140538127012e0dbc09044fb881208d430c800119e6390433d8641070a033c17680690ded0f0e21f8dcc83eb001405881f50786066402a805106be13ea1e1c0b1001233f404e83c302ad1bd632180cc8dd7148459346af8a4233122d2c0af0e290c8e1dd86d685ef0f0c1dc851a82830d346ec40af8646149429082f70282169420180af0d5d1ad61a68dec8d5f01045f5882915bd0f46274809e8283169420183d1064605043d486ef0d9e00ac32086750d560c7c1c2838b152e0bb45b041418b4a100c17b83d10a4a0c8c02086af005619b4720814107162a12357c04115c220a45fc45a58a420c8c61187db0b4a00ac37745a58fb614841e882f7160601044148c7885ef0c8c01280410c3a0bdc20186490dde304a17bc0250646187436c85211846121417b8323004a148461184850082331430e86b487a30f44290852506461abc37a84030dd602be3d486d30d9e1a3435585a500822bcc0578a8d07160c7a2d2c4850b4a1fea375c041105d1abe01286eb0d5e100c33646ed897a126a375c02507a21484292832300822fac62586eb169d0f4637a83d106461d043fd83a90dda1bd41e8874106461ecc01280a515d51d0619183d10dea1ecc012852500821d043d486cf0d560c7c1c5814115511ece020861d0c32185c72086ef0c9219ec321838507162a141768b428deb1abc37a83d10a42149419187fb07521ecc2aa88208d5f1bd41e886ae8deb0f4429085250646010441884850dea141c1c5814115551bd601286ee8d6b1b5c36185a487a320cc20284030a420c8c35a86f5014a0f4237ac3930db21b0c37a8423085a1b5c5c783a9100e372c5c845178a2e073a3d9c66b15a114fe222853e8a0f141c18f46ed890a387c3d445e1890a178234ec4850c3a178636c86c31be21bd22d2c3a906e915562428e1f0cdd135e22283c10dad0c8e2928322866717cc29985c507820edc2f0851a8647135c19983230aaa1fbc57a84031051155626b83330646) (q (ReplayFast.packedGroup 6 0xa0c0b486b51c9a0c4c0b6870905061ad467d80d910d6096428485110066127c45180df018d228e1418167006611f43e2816d051625fc4a18129113623144af489b804a04fc738486b932e0a2c4e340d985061ad406c8e4d062605b40b4870980fe221438440d98f8a00ac14180330d6a0a24000864105ea062c40285090a22127c726822f01b226b44bf89431a121004728843f0a62278a06cc37f07760a2c06c46b58066142435a484381a6186241cc63d0731206e0e981ca8fdb00443f6868a8ca3002c00386508e130c0c17e8708900333bc0e547fd80ce20e23f6c8c90ca11f16144830305fa0c1c17a898a8f770a246ef89888f73142428883110626126a022c62b00891ede02380008d1705b40b4801100fd0a2605e82890d16206c4e141bf8c2e196c688409182da059c0b481bf0f76024446f8063108502460468091117d036e28a8519065e036a0bac16d02d219440ba807e81b70d8c06d408b82da05a4041807f00b6022a3dac16d02d21edc43587c500c623923d2c07301051e7e1cb8dae8f37069c67b468b82ce05ac3fe456d93d225cc40689ca837f05b40b381bf0ada1a2c03487ab01261ed2345c16d02ce05a43cf80930f3915b60b3816900ce023c0328810837f06fc032868a837f05b40b487b900d21e92039c56d00e6201c03c4145828a23dc06b88a2828b037406a88b880e705142b68073118e002c74941458fda15b41448145037e263a0a2c0730ada0a2444d85150a12115428c83c71d4e232c0a2852d126105160a2852d12f9051646681011bbe38a43488d0d0f3638044ae8957048e20040a2895a919b10ac21789ee9197249c4a989e112e2275c080842d0f35226e039884586263a4a315c62b0c21206e29789f48adb1fb42b647fd84b603d2306c3850c191fc629e89cc8d17059c0b48845011a206a33fc68b0cfe065a3f6c07302e70c3c749407385fa0c1c0f2807302e6022c2c0c30d1a6d05ce0b6816900121602045c073060e0bf40f2816d02d2022c0b9807f0f7f002c28f4543800e147a0b9c0070a3e022e4e68073060e0bf40f280610a2a0c0c0b681690a3214440b58521011601fc00881c506d610841228035136e27c44958977046a10243fe803f0fe1022e0e8830705fa07944e6852100b226dc4ac89f10a2a0c0c0b6816705fa1444210824512ee08d42048de91136022c3df40798a12144424f80e080e70c1c17e81e503a20e14464854300f201cc1d189b11196249446689bd034e1fb46d581728fdb232418382fd03ca0e8c2a180791196249405e87ec82e7272c4678283006608ac23e822f06e626e40b948cf9392272c0b681671a720ea41d6809f129d2336464830705fa07941d1854300f2232c49282890fd9232e28a816d0a3205ac6d589848fdb23240e8838505fa0c1c0f283a3130e272c00f861d0c321b0c34887ec91930c1c17e817503ca144428c8315074e230e1888e9281c30384019453d92560d3c4ec417582ea0e7c4f24175862a07441c285190a220db41d385430a7a01cc4618174918f05b40b388c4918736ac0b68167118623160fc809c918714641b68509078e15740f389f712b20eb44ec47ed86e607342f5c47d050600ca2dbc0230bd505d62888519062a0db41d3853d03c207441c282f50fda02b42ae83a902ea26bc2db894a82eb07444fb83710d7619d40ba819113851fb62888519062a0db41d3807302da059c04f83850a32144418a836d074e01cc0e883a90fda079c4fb48c19a1e1b044fd48bd85a60a4245dc38b0a0d11d623a8112916f006c4478ead031122ce6dc8e3708d2139422a48b188aa0e72457c5ad1cb222b623983fa88eb11bc23a83fa9107167444188ab88da16ba261c4690986146a454c05b093d179e15985e68e531ca407c81568e83229c6078741196d229e4528cc309123042452c4850906306233cc33107610fa616a8678842f085c0f24121890a048210fc3e9043d0b0611f82c09143009c30c489f88220ff22ebc26f0bad22762b38ea4913317743de85c709c212e424d425d83ee097244bc257033d21960608e011c52091c3218229045e219244ac895112e12142438ca6912f32b42448c9e912b303460384831809224e4498bf517de120c5f6489398ae12242438c4e911f006c77345a58b4a32345fe848918fd16962d2848709062fea2d2c5a5180116ce27885b2911b14942a44183847e14a40c148898182110c12d80fc910709642d0480599f620147264881910231ac637840716b122064408b6316bd22062048405191121fe4b3849c90fb114c228846b068d1ca605e81568e43027439080a08d331a64394421f843e02da160c2c10455011e31481a71e1a011a43cc2d504260c2a43ac3c11bf5219608080cc8b6711a42d9432b90ca0caa15cc2b91ab521c625e849e90db0e2c1b9486787ca151a3e0c7c11ace0e0a140c47b050216b2432c32d1af20ff2431c32b065211a47654861890e132240bc4030609155629085548bff005c40b42cb8bfe0b2a152c6010549217e00a8da490bb0044701485b8a5e2ab242cc30f19e1215e05880591b9a0f1404f8cfd09d215d2376c6ed0b8d21460248368909f140c24d45c58bba1712426cac50026281a27ec3bb068d11765a78013142d077e34183bb0be6349c2af821303fa0bc416a82cf03be117427e484b8a5a) (ReplayFast.packedGroup 6 0x8b411485c1054e0362160c6730882034a019c03305810cae019832a848700cc121433380660fa2185c03310c50c1e01984c2860700cc43c42fd806616ca17bc0330f810bd601985d6854700cc45b4289806617fa132c03305ed0766019833283af00cc20f41ab80660eba0bac03309ed05b6019841482d700cc0eb4169806607620b3c0331b3905760198eac813700cc04d41438066360a099c0330925040e0198d5281c300cc2f740db8066146a06cc0330615034e01986d709be1f1c1fd85b90955032e01983971aae000c1d740c9890634ca049c25b0459022e02e897880f3017415140658c3a1b0c049837480c71f8c42a40358a4636aa019c581134a018c019839f00ca04cc49f8959006a04a44bb4073845e1e5a033c1011c52190c065406593b226943e2802d006627341c28e2b139a184c32c8033070a14f4720840100ca27ac202897680cb146428a836100ca018c01987c507fa11f41bc8377092e06ac4fc895905161a9a032c16d02d600140294063939a019403185110a3200cc1d383850f8a25dc204880d063e007c03386ad1252340448e40658a32144401983a7139a23243288065110a144428c8033074e018c4e68061070a1f144f4892f003e036c04389de80cb144428c8033074e018c4e6838502ea002402c80670c261a34039840100f227a44d4806508ae11f41fe89ec80f314642888033139a23241d38651110901ce03189cd0a22146401983a702ea01640338069870a3902033c0e10f8901961b989e880c7146428a816d0a2200cc1d3801102d627343f68053119219441b08051069a016474981a3139a00cc1c287c51216018c18d8e2b0d66009433e89451b2a256a031c9cd00660e143e2882b129500ce01989cc806b1f1401286170cb601a2019c03300c60c1c17e803500c21f144d2813f00ca230c0f2406380f200cc3e2830305fa0c1c17a8067129201740998e971d3a266c23e899f0856018a033c03500f200cc3e2816d02ce05740b4830705ea05ac033805d122201cc04580d3019225140fe81290f4e1f8440e886f108e040c0808143071a0e3c101826481a71454288841881931f1414485150a12059c0b4816b128a04a43f0881d01aa035c429887704b21142045c0c9128901ce144849706fa01cc24b83bb100e22ca039c3bb07a9019e03c80331d3a019c048895680cf00cc1bf83bb00661f14033842b0122254a033c033070211f401a87c502da059c031895307ea35cc369801f01b233bc04e89271d4e079c40d89b280c700b46b94035927e00cc02d81750d160dfc28a851906d600d41dd853c806705b40b4803300c61e9449a40638066018c1c5899c80c700cc03c87c500e6258c031806501a62034045406580ce0192031c16902d6018c3ef408b813226a2031c16d02d61fe4031879880d304fc08f85eb1135019e0b6816702d2019c40c80630f61019e0b6816702d201a4033879c806701e4039809900e6022c01985150a2210841b185150a2210840b6816912e627a42b6812908121ff43d343638c3a1b0c1c5886d08fa121471b8975101a27b206fc1d31bd10266290883c811705b40b48073010624fa019c7c50a120c0c0b6816905fa1444015802d003e022c03980830132037c141803309360d8c49b893b122e3a9c726890b04890d8e141816702d20e2c41b80330f721f1400f802d03a60dec1b18e9312410dee3e2802b0ced0d8e7538825136502660b6816900e6020c3e2801f005605ac49e892913823a9c4da81d300ca034c04c40df82da05a403980830f8a00ac1b1893701b20e2c06f81d302e626ba1b1c08b118e022c3e2801f005a0d8c75382c9124d0d8e0b6816900e6020c3e2801f06c6245c490838b03a6037a1b1c003011605b40b5805305923be2045c7c5004a007c016802b129a254c48c89551d4e252c1bd890b12b6022c1b1893281170024001808a86f71f14012802b129a007c48c802d12a61a2c499890b1d4e252c4ad83638c2a2512070c01f004a2462063c4890991024602e8eee80f3031c3e2850902da05a4288809100f224e404180e11152074434581cd1c9e249203cc36300f1026604c879480cb05b40b381691122204403287aa8127024c68e43638122031c4a3894f06221f14012861319de07340e98e9313610246048807881bf1f140b3816b039a1fe444888430d2102660b4816b0fae01943fc4091818e0dec04889590f8a009468e409183ce0dec04c80c706c625643e2802501be02421b1c1e70132031c1cc81eb0d6a031c04c87c507760e6401280df0622186434881cd03a60d8c74989b286c714b41b188d113750d8e28a85191d4e0d8c3f887b48d6b1f1401283110c321a440e681d30cef3a4c4d7439992b20dee063816d02ce017448d813300ba05b40b381cf0d22186446280d88133031c3e2837b013224cc1cc893b005a01e448f8d1c873304cc03c40998f8a14240b681690a22020c07088a903a201cc3f683990266026448c43998a12038428888a90fda1f1441c89270f760e621bdc7c5004a031c0b68169127e020c06fc1d11cf1031e1418033018e142428888a9093e01741bd82830d6a3934189803308fa1f1406f828b1286257c44d812912fd037e11789351292037c749899281bf0bf4183816f03a607940bc80910cee079c40040d98f8a00ac01689be818f))))) (q (q (q (ReplayFast.packedGroup 6 0x31410c81db0a8e1414070856b0b5903862858513074d031613d80d905ea0b4c2e285a10b5a142c42740638b96171c270849b0a1623fa02ac14507be219a01ec5dd0dea14842c1827b01ba0c4c187800706220abc01e82d102d203840ba80d9042e086411080550a8e20d407184ef0e5211b4257403d8bba1bd4290858304f6037400382af0ad216c423d8d4b007a04dc2a384b10432036417a84c305760b4c2e08063106a0a040a480550b16034410f808901ee031420581190f261dec1f087808233136c0a6816481ef1e2c3b887590ed21d8426d818d040207b2062c0c50e7e1d0c3a6874508be0f3c16540c586260c3418780c501ee04a408c84050a622a9a08cc313061a0c3c54e8a9f153600bc26c40f79812101460f40c586260c34062812917fa10145fb40c586260c3454884051529018e00685210bba160c2b480f502320d943c28749018a1cea01ec27b08f6352c189800d061a001c18882af027614142e280f705a606740b48221042e015441a80f50232018c01e45058976126c28283a688f70a3c0ba440b8eb21d7c3ab875507c3117c18b840a86cb1d6c3be878f0f0a1de43c8815f09b6180428a40f785ba026a06ec5dd01322214188831301ba038c27780f70b961ffc24d40f781ba026444283110626038c16f85210bba15242c186f504f61f5a071c5c50976350a06ec5210bba160c04c854907c22214187831306ca003437a80f701ba08842e382d901c503de2ee80fd01ee11ec28485c70ace0bd2284c5951d110d9623683650b8a12be2c9836686cb12ec26e80da81bb14842ee8583110a037408cc313061e114c23687cd0b26171206ec0dd0231051623b83608233221418983110132046425d849a823314842ee85490b061bd413d87bc81c7159c11c40638ed61dcc0c68762807b0c3c186800700a20d945dd850900c6038c39b87310e7a00f408c861481c70c3c1868365028a00fc51e40dd8a4217742c186f504f6140c2fa85a10b59018e03187d901c603743ea440b895e102c36e85d28f7b17143de82d30faf0a9c3eb42878c020a1a0b6c39104b205b23f1c5f31179127e26e84550a16127a1f6c61d0d6e1b0c1f684f4847308e411e80d88fc3004442c479f872e148c3cf84710659186e3588d0f0cad0d7e243835f1de50f566d3828b07a9173e30d85cf0bef358c6b5400f80b6005c2fb800e8e570e2c770464580b202c439045758c8a062225bc257099512d604f85750141056659a84b5167d03ee0ac80fa838306840e044b588522ce2259c49d06f912c625984b5095e12c443944b5896621bc25b890c896712b425984b510f500f61868a45007a00fc39547df8a6232623ebc56701b114561e784ad0a291f1e05f82570f8b05b411447c18a0a144c22746f58a421bd23dfc3131d3e221428f82091a5117962f28582876b13cc0b6c7b519f501e603c805d02da0ed46d942098a3a08244568eb48f6b0a9c2e0810b0f69075e02e81d68f770ffc1fe87b98876103c06d461b880e08d430d408180fe1fd404047b59e0a03622b2c565026518ae12380ea883f167c2be822881cf192c07340438c56010a090c16102be04821e0c3c1083d1ece00181aa8427349c2af8213101d19fe0f5867f1a351ec622583228f57002401947a7873e153a3d2ce771a9a155e7368df701b10ae604182b90a9d154e060803285ef0c446bf42b784c206c406c419985e609440e1417f8aa605fc16e8e7703e2036415482ad111905fe16e8e7703e2036411d817f1cda089c0cc87a502d60adc3d5417f85ba39dc0f880d9047607e42ab812f044e08ac12c81991b8a1e9400485fd0dae05ac280850309c20bdc4478e4d02fe08ac764800d06f600dc3a087a68f5707e42ab8e4d0be639b46e885f5044e172c006837b10fa066423e851f0dae223c01b87a795362d946018bbf07022c1a3d2c0051d011e761068e8b03c91e6601781be8f2b017467643ed86820fb41ba4709887e034a36dc44b04b6167c41a8ec6873b10fc1ce42f5854e0bd235ac4df07ae036a185c4e506151a6602d81d68d1711cc74f467985de0bec0fe420787fa0fec245843501b5028e1e280a3040e157233bc3971781194674280fc8c2b39a460945ff8a5a2f7a2f8c55d0a7a15622f7c52518c9034e06983fe8bd7125c1fe42fd9b720bf471b40e581ca185a0abc2df02ad175e10e827101b113de2f9855a87970f2c27b41ed8be21a640f645b3851e173416c822c8b570d6c1a3456d8a4e38c229ec2dd0bf9146e1dd838306fa1efc1cd83950a6a1b5c1a3887508d6036a0aec2cd02b900ce0198e608a3309fc06c428782c212dc74882868a2b117c18b86da82af13bc0ab451187be036a284c5090a221fdc07187f28a23035406b88d68a13222c3f380dd110d13de26a8678887b10f41ff44cb8342042c782822d09870a9c16780d8895716ac0ae40a3878a028c6e641039b66148c3e581030f3d124e2de8e45039d10862e685a4853b139c2ac413589ca139c2af40c3976e2ef42148bb881570a7406184b5026a25ac69280aa883f0edc06d441587460cb21f4c1d312450f56348865d02450ebe10a854887330b642cd438f8d6619f43568cef071b074c3d943818252226a1bdc0410a3d0dde27184e91b7106de0db81b901b10ae626582b88653139419483d706150cae19583fa86c7) (q (ReplayFast.packedGroup 6 0x2a3a0b8c0e5070e1b8c35286210e2e05c42d182e704d217642b941718ae215bc14f85d881cb1804301856e80cf02bc3d680470dd603943578029075a0c24033861d02e21c54160c3ed062e13d20b8c0af0f5a011c37580e50d5e0eb40148d0508fa05c43f2803707fe108c38d82c103ce068412380eb06390b0630886311c8e34720b8c47b01cb011c37584d702e203943f280470dd60d8c25882470fd20b0438d41718e3603943f284b10fd2079c0d08247015e1eb402386eb0fd600dc075813f0c2e37a4211865b038e034c0b8812481cb02bc3d680470dd600dc38d861d0c2207ac68e8283045a091c37887e90bc20392102c2830df605da0b8c4850e29019e05787ad008e37fc37540478fd6011c3f283410cf61a44033838d0ea5019e0338335099602bc3d683090b6e1abc1f88087003e1fa2033c3350996019c357802306120d3c02387e5006e1f0c3f584b10fd2010c0008de90c5205c41024067808e1f9401b87c3066a132c3f5830907e21fa400f80010c52010c1b18de9048e05c47008e5b0409010e00f838519e6118403381d1062e049c0218083814e020a1f8c04709a10d0619a84cb008e1f946ef831c866b011c3f280af0f5a1fac18480370a3a19843a9838b05ee1abc1a086b10d82186418d833506e10d0633d869107190bde1c581011c7a068c348819d03ce206a023c0af0f5a0c2401b851d008e008401784cb0d5e19843a9838b1c7a0bda023c0370a3a011c26586610ea6186417bc6910cf61fac3e781911035011e29886af0fd60c2405787ad034e00dc30e86d90d861f0c30b8001010e192c33a804702ee0d3418b822f06920d1c11484230752091c1ba80e908fa1fa433983f10e2904061c586710f9d039609d8714815f12bc3f58309006e04043f280e50ea602bc375868300ba1abc01787c30f2e08bc115828309b21c5417e871b08fa1e62057c7eb03a602ba072c0e5099600dc02d84a282030394265803702021d4c0a5c01105ed0406080814b063b12c43f4414b804a00b420541018fd6074c01b80010c261e5c33a8cef045e1f3c0d1819d03ce0724141822a81cb1fac22f83410dd6052c02d87530e360c743f284b106c61fa4123813f01ca04043e1431d83a621220a5c3410dd60c7435787c3095e0c24271814b0e29138e22f80370276034c38d87e90846039a26cc40506090c7622f84af0d661adc184803706390d0622f84af0d661adc18480370d060174357831d869e0c6c18e838508020dfc1d4834108460fec3738714895f136437586830d5e12bc26c86eb0d061abc25886250fd1136630e84d7804a009c3f484d189621f92265c52114bd12c612b8362895f14c43f2447b8a621aba22fc01d0046102e37586830d5d09d606083fb09e6161c13a8597115d088628e810704b608821f3c4cb04510f8602580f485970bcc16541b7836e06721e8c07d00fe074430643a187d236a43e743818a4a31221bdc25906c7042c01b83631e0a08a2110c5f31a52147c110859c86cb37f4114824901b10c9e11685cb04560acc13780d886170d64219834881cf04fc08080e71c5100de29180368597086c3904233859600ac11942cb85962b540108a088597009c01282ca85eb00945dd420b9b2a377471041f584fa3b9207dc44b09ae07d403d85a1041617e407d42cb803a289a119c025003e282a111c3a1064d06060128aec82fb157c09a859910f904f61a386d708d604f40ec887c827b139c26e85328237189c4f940a58466208a026c2d1013901061c284cc806f0bd401b80c119522dac60480bd17860014004813d194212140208b0b004a226c1c08457024e182455040418236088c17a8037017a2f0c0208c99000a02941e28dcd1bb231b4151846b00561c0c02680b10596060455081d3187d04f601b8041056e326208dc037181203046548b6b017a2f0c09e8283044e08bc0be8c6d0056187430b86d90c860c24203811b104505f609e8283044e08bc01b80bd1786010464c819f034605f461f81770cf61864012830a85eb00dc05e8bc30082326417a802b004a31b4185c0a516150bd60e882cb806e04f4604828b1966030465480bd1786010464c80090c3a18643618691035632840e5848503ce13441d583a91a5632c2160c6f10c2104f601b8723006e302401b8041193200240d58ca1017a2f0c24285e10cbe187c3538125161604f41e28516856f00240d542a380121b5c1e884b4853b122c06d42818b0a16242398e8881df0b5c077426b85f23aca108ca6b03a62bda106c20d042203ca098c0151c960d6c098830b068d04c60988e14844315f4455421f913200f2021c01f00850866013867e842f09c415b4209817a1b6a0f6c2591105011e010804683bb14842f241db880e17da0ccc52104110636178819882cf14ac151400f8622003a0b2c4130ad90576006837a829b004c135414984e205720a2c4bb0d6904ee05f82c0826f12f42da4093817a024a05cc3e7009a02e2021c101008504662d0859d03ba1f04274846d01b502d605a805281ef0f6c2af40e38a622dd205bc4e5053902d606d846f016e02d410d816681bb17cc43e40c38186037463d842b19150376216842f18e90316271870680c7172c27085c680ab0b3c04d403d8a42147c37a80dd055e14842ee858304f60c44187830d06260154031803d0846) (ReplayFast.packedGroup 6 0x39ca1e5c40108fa38da1ddc38b1c810d8e1b1851e873703d476d80f8872f39dc0b48182863b353418e437b86f6147a192c355056f09641f3429b847208aa140c14f0139090e6dc8e5104b622246948324831f063c1fe803d10e1051615b829b0616051436b4165887e10ec21985270826059412180da842f15fc743418d847e14a47308281031a095c10b82ad04550e3e246889e86bb036c1e0835c862f0c4c18b851e870717cc74f847306450de63da822886b3116c1ac437783a639e2132c43304c90d6626a833107961b7c218435787b6156a1a5cd311ad10c961bb8e868647166c74685a086370304069421b88e211ac72840bb8032016c081407586b239fc3d7404984360f8c03a804901750b9609483d4856f104c1fc420781b613c410341658a4e063c26384bd02c9088e00c840f0445090e1ab832507ae3852119c6910c5e01ba108c4b501763a0c1798e6e83fb0a2c4f98d3b0d4d07965be81291839077626e84e506f9060614581fc82fb056c08c40b78776079405b40e981d2291205bc417016d03a626c8c6c81970fd435e80e8816f032c12183bb016e0604191842303ba32cc0be8c0883fb121c3e941dd87760e5c1be4181864611f405b80cb04860eec3418423030216ac1fa8d0d0422077455181fd16dd084630b8b99004a2b8a0fec1dd02522c3c44d8bc68303032c1f5824309ba1274286850b077621f41a38683030208cc1b5824301960fac26e87b306f621fa0c0c0cb084611f46b940b78776032c19180b7068e0d342118683062207f41728d7307ea1b641088d2103022e82108c21115a62b7c533841b056d0846012802714f22e5420d8b9683fb0eec23e837d07760d1c1c280b7069a1a0c0fe8e2b063608445cf82b7804a00ac57042118422009456f838f14cd08465ca838f14f107f6065832308460e1438583bb016e0d1c1a68683042207f47158ad31742009c294814d172d08461dd831506460d1c1ef8ef083fb1c2c715802500562bb45708529029905f624381dc816f032c1f58243056e0eec3418311016e0df423e834706460d3421184dd05ca07744428be5165a03ac123817c83bb0a2c78087d30da617a467786370abd02de1cd83bb016e0d1c2358322816f0eec188834706460f7c06d80b70a6a147a0d5c28b10c1032e1dd81ab06fa0d1c065832308d607f40ee834d070a0f943418495088a2f6441584ce83bb0eec0d58347064611ac1be81dd077606ac1c18347064611ac1be83df069a0e1402d80cb07ca0c54121868306d60844135c5250299084618d86ad0d6633bc135834b04220e3c5f7421187262c941088da686970e3c5d6426b94d60e4c53f41fd877607960d58347064611ac1be81dd888e12520d5c8c3035505f6157817c835707741f281ab00b6090c19184dd093a12f41bc826b0646090c15b83bb0d0605f43d8834b0ace07942a784b103fa0bc41298245045105f61a3846b10fa12cc6e2817d0ab112ce11682290fc616bc2ce417d849a0c0c0be426b848606ac1f2832309ba12741dd834708d612f41bc82b70d0609ac2a782af1b8a157c33c837b09621142157c22d054e08a2135c2b7055e35220eec24303560f9419184dd093a12f425c83bb068e11ac1bc805b062214842a3854f0ace079413581dc88730a5c643434b84860eec2ae8559069614f20fec5fd03fa157a065c3e501950a76248829c8197090c1dd843906fe0df402d847d0646137425984b9019632b454f8c0705162da42738d108873138c1dd839b0cee1b5c21c84d689c70eec36b868307ca13a41cb8b09004a0eec7458a9f072a13ac24a8135016e11140f38535068e138c1b5814d07d230f2275c46b09f913a61f2824307761a0c1be847d0646137425984b90196301c5848cad027e0a2c09284e78cb61974347871109250f9612183bb068e0c8c235843f087612541be848b07ca036a24ac39b072a036a1f2c3e50be1090e1888e930485123e0948b6a84870eec1a3832308d606ac15b851b092a0de424780db07ca17b42ae879d055e37f2056c2430159138e655852f18d513660d38c3e89af0d1c36b84470a210d2e1dd80b709c20d2a0d9ce8f0d1106c60d881b301b10e8667a83a08837074c33e8dc680f301741cb879f0f960cb44b380790835134618f8d7b0d5a08bc6778df91c99132e0bc8d7b0cf610043608e071c6d0ce619c86e4895f085428c447b802606120ebc0c103ad117e22f853110b5117e54c852d152503b6076809c828f00dc075814709910f3620183cd1a89102e01b822d0452170c455859c87e300941b24149829215321d3c3d7074d0fb601b838d845608b4402826f05de09121b2c403085a38721a7c5e31e0d0d062018664866b15a4033431d84720d92184cdc509d61b5a173ca9704d314bc55e41df80ce15a41848aa903be2a042588a970a5e2af407dc25b01f5077e0338523154209a455b840306122aa406881df156214e4544426986122aa4134816f006e04ec540831d157a14bc54b83630cd6091c53682e701a50c761848aa9062f00dc38443098a6214b418b8a9683bf2a040ef8309152d077e3418a6d0316009430c852f157a0c740ef8abe863b1a443418a6d03d627cc544431786f62af2184c68314da0eec25883630dae2a0412382e7884603ac544429f8f7e17cc69384350aca14ca134c51d1d26))) (q (ReplayFast.packedGroup 6 0x11c3588eab167504f65f080eb165504861a38581063610cc1b6836b0a1a10dc2bb8e3681d32c2c0238bc281bb12f41838e36815f2ecc51d8e0116ad0206518801d15b9011e14580c6808737342af813501b901061dc8e14806b04742988041015e00d4045812100860c4c015818b000219d41c182690cc2342c0408b6b01d236540234043862600ac06883150796128413486b300b2198409e851f008e08d44068eab00860d346ec8a4a827b0a5c5b94121805632e45be82090c3a328423986b302823aaa020c53100821be40578035024204f40b842979bb237341e2824d84361c0c21d84b482e3373421f835c827b04ec090cbcb011611fa057c035015e022c0908dd91b9a0f146d5846b027a1374228849b0be6148469384bd0abe3c1c126840a824301040b88296815f3304020c531008204841d840819b563262020c53101020ec41aa86f3103e00dc00280af004202f4516804117950ec6040808b006e14c41f440818b0202021c1c02b01bd082629183e8810302042988209024300d4045812d090a00ac04484a10c2e1b0c32d81211a0a0dcc1e486ef1ae612b42118427084a0ec436586a31b9a276a134caa903be36aa104c08b194214c40458cb90056187436c86b30cae11ca040c5310b0202041c184c7010308241348035056a02040b8830f15021f845168341046a22145ee408197960fec15a8405006a022c0838221045e36fc1a083851552020452543fb81160fec0b88bd287f7022c65c4269806a127425982690fc214bc0458a6100420fea134c2b504d111ce3d683e8844312140964209841208841c1cc9902e22f0a110c705041308841c1803116e6082459d4383856a00d45b983830fc205c4537438384122842110c2210706008404583fb825a18742f0849c870708841c180350fb609a43f08a1c8707022c096848507050886259808b17a608841f4417182e203ea1f4cdab19710c0e2608418856b06cc0c8c6190cf60642119c1d30466206a126c24d06050a8605882b5054101a601e85dd080201a42a343cb88e20f2c1c1439d8c3a1b0c1c58e4310d90e2620288288103016400880b10cc23a6c040807f098a1e1a1c1c86d0d761b0c33a861f08e500d6045803502590bb62988cb885c714c4539419187d206443e741b3832a064c0d9881a806b00d408ec03705d900d608e803501160b8c2978b291b560e0c21f8389087e0e7434583fa81ef17cc07b84f689af108c069411d8a62047223fc2430939047601a811d062e04ec013861106ba07ac68e82831c121bc21aec52f17bd0a7e2dc80d308760d7208ec08b006a32e4189811d0752127414f851e823b009c0f5847f1a3a047468244d584be34a2268c3db078d131e2978cb08967022c251c52f19b100d6298803486eb12143d1403586ea00d458f4375811600d466081eb061e009c68e82830a5e147c67085f3133214fc37640419b5a010470c4035806a0dd417185811616062c48584a300562b6c07d84ce8947185c68687a9164d0dd601a84b2815f1bbc200832d070a115a01ac08b015e00d404580af0116128c01386171a1a00043558ca11216195c66b40af804e32e4242861d0d86062c0f583751a3a0ea424e8283015d12ce0458b188083100402044a3804e1a72109c5311981022e0458531042511fe01381eb0c650bae05b8c02842702dc609408b8a62022c05b8c4883930e1417540af8be6084c116408b8a6202dc057808b00ba11fa057c08b0392210405d8067015e32620e4c84103be00dc58981d3004e22840f58cf30d2237940e4449d8a5e331a057c05b06aa205c30e8021015d11fe23f8c99077e36ca23fc3bf07a6100401e862288ef008452040af804e052c506408b816e330424b8841011600dc58985eb0d32009c2008aa9015e1b245b9447383a6379a238c1d30716134222dc1f50389116601b84a28897068c0cd4445817a0ada218c727056d0c6611a8460825b160409641438616030418d8e570f72050a096c431063204b42228c03088f057415b444586320dec096443186aa0c6415b812c863320bc60983191811106e00e869e8633106c0968c1d1216107c6d5843118522e8c201831907162a2c335803907261922218c41f1216308c5cf866b06ca0094575441b8836307a1bdc30f06f5106e20d816d0259106e20d8c1e883f02f41bcc25706f2374220dcc251812104c09680c10f8a1f1c60e8bf10492091c18d842301820c4c5cf83df151219ac442851f0072308c0128475168e08d4700861d19ee28d435981a300221c74755441787821582209c52d182502ce05984b4881f0b2c1b443df8716074c71f81cd07be132a1fcc31311090e261fd857b1d3d04b65ff858102590e0e0a2843f070603040a2843f13020fec2068e87064713841914383870639421a0c0210f3504b60968c08865302f40b8412d8da20ca40968341184e0fe460e80fb173e308c015840303b10d0648583f883b31b546b4412d825a30220b8c44b04b6107c6d5412d8da20ca460e83f9061e147c44289a3184617cc0b88b9f089604b419184771d3d05c620185b10b1600ac41683410c2e0e2423e847f0dd2076422c81708673100c19c4329983e0ca41fcc53118250a7e01b829e87c700ac0178b9a8487110c1214329862e1b420b2c0151c960d6c1948346828b05940a243df845e) (q (ReplayFast.packedGroup 6 0xd3c2eb4159828a376a077cc4901de008a0a2c31d0a4217742b383ae81df201c09d40cb86761b82011c11d00450326404837281673bcc6b88da6814b07e476683bf0a1e3abc07740a186d6124a02ec38b0191008e33582b7004633040118049189207e4766812d02561d0412b845300ba2ddc5bc8b71166a10b40c0405d9d9a094412b812d1bb6068c12381f9014a032c145805d028a05640c0842d01662ab420280a10dde007c52741599bb607e453e80590142103a0a2ccbd17922a9473e86451491032e6678ccd179e10b43c6888481672ab46858c9a80470adc01184a88143198402c80b100221ddc1e885c10289008e024813b03f23b346ed812d04ae09440d180230c8a028429680b3019608c459f40cb890a01741188a82816708c45f340a18142121c2968b8100ba2aca050cbd7156a18f433d87ce80473b3412b8ddb048e07e405984850346091c29680cb030210ac0ac8a3100ba008c0508059150506066f58181075237ca065ca651726032c5f340b38a5a02cc2158bd4814334146b983a9066210a40508a31008b029c02242978a5a336213ac4bb09310996058801100a1032e21580ca827714b46304049809220fa048c311110901760e982e4809301741df81f901220284024819c809f374c12b819f009e0e6a05fc0bf027509365a58405185508461788210847312243d142118602092c0a141ef88b60e6a0c7ce371da636e20a2c2ab0521050e11c82288277110c1ff4103876a08b203cc02f0c750026002800900f2040a099c28b06bd047e3548c4880ff029c03f41018c3a0372074c2c9161503762f0812c81070e1430986591a5e04fc264811f06de049c041809681a7010455b40af802a0d6c0208e4b068e13947118513015d02d624188c0815f11bc28580b480870f1402140478872010609d8047078602bc06080dd0a56006c195804700820c2406940dd853a02bc060804706160514020838d0f7604cc0a140db848e0f9a057c173015e036c074818b18c200d406e40e981b6011c1648c90816729645ea8e01170102be6be80db07ca02bc6488211008e01640f78297008d02be0f783e501b6030418d83e7016604b42118247015e09340748bd51506040459f40e981820f9c123831b084603a45c08e0114b103a60748ce70516030418d843b0846122433481df031e281453b840110c909361c78bc483df0d0c06080470fc20f9406d831903de084666c80db17be00ac14f41ef98e2320c61b83df1531036e0b980da837f0a2c0df40db8a5e036c18c8c3281bb03041db40b38182011c1f382510636016405981ef0a1a037413a40db81b60c645dd40db84220932059c04700b210cc21d82650166036a126c0c1008e0c6451e801f01be0b9c02c83c51bb2034c126804683df07bc107819c868b0e2c20084cb1c6e08bc23e8e4d050619a2108c52f008e0d1402e8210868b0a74640829d068a38d41ef8c32868b011c14e80c10fc20b9a14ec66b008d09d611c841104e9084602383bd06fe1e54745839509220a741088433068906ee0dd847a86330b24023423388120c62080c38b020236a41194317871633fc43641719dc6054c16b85a0808f02dc0b88047062e0f021a1c0130aa5011e0238c810276011c5e9834318390f0602384a282e3011c58c40e99b5605c406080e887730a2c68e43b7871a050e0a183b4871b03041c643b584520abc122c24505e20a420fec1eb03fa04b210bcdb9042e39421c7ca471c022db21aec52f14c10d262978ce685eb04b4143c1e703fb12240fe4047861e3a4c02342618a5632c20a1c2cd04c20be414840478286011c01a83170291050e060870902860a1a14fccb1073a2af20a1c047028604ec1ae836d025a030414f8247045a0a0c0638ce6853f030409684d701d50a1e3338046829314bc63041438a5e011e485804681d30c741c78416808f011c06083e70492094418d843b086604ec38480e90286155c0a482fb051a38e42f182cb091a0a7c143414981820f9c1248251063610cc06c82450ac2159c0f88e4d076e0f040ce80dd1b2e0522074c30f1d2603a2143c7d10691033e06c81f1036d011e0608709008e16046364047861e011c28f813b0b622c045dd82f516c22ffc30c813f0c3a185c37f80670d66190c32d8e93110a10244068eab18660fb41c38235050615c42b980cf024a118c2408286808f04ec5808c931776011c5ff42f585ea2c021cec0c107390d261a4834708660f021d8c0eb02590e0e00b803286d70ea46e5434386360ed4211862a865302f425b410588c6041214fc0c1053d0c9e1878362859716cc193420f841e0b2a106c2fb0419037628080dc80f3148c03c4309881a1ee2073c01d01cd088e298849c81f70ca407d42098626361a0ccc037033105c601b85b882bf12fc6ae403582de00d20a0c4070b9d04f60af8d9081d30c6c0748c9316020db42208bbb0243011c09640e981820db43e3831b0f8a108c123812d01d22ebc0758af881d30db409680c10f8a091c18d843308461f1c1978313027a0fe409083a906860f044e78dcb03ce1aec361819d0cea187c0d18da703a609a411180e90a3e019c6ca8039008e2cea090c36d025a0fe43e3831b084603043e28247027a0a2c244870906120cbc1898347069a04841ad80e90cd2147c2af826900ce079c4f980390d22) (ReplayFast.packedGroup 6 0x147a040c0810129021e02780810b16010405280410826210401280c1012a0a2c06f8087099102560208cc8810f11f40ef805b05f902062c58075025a02044b28083804a030430c80df1bd21a440ef8083048e13cc67d822f050633dc0fa81ce8107074401286131a5e0e4c361813f01d6051c21181c71b72025423e80a711360dcc09386068103162c03a8041197101d64b287c70082125c0c788b30bea14ca039c47103a60d12032c39104b208bc0578cfa809f013c58f804f00ea01940398083010233842228bd117b608e4218408380e6019402780750102020c0438259025a34f44014087809e12a4032408380523354669808310260ada041c2591a7a0ee2040c073009e201c67040738a5a0192034c37b19a501960278065083e2f62032c075009e3344660811d00ea01cc17b8dab064e077c123812d004a37a4308808703a21bc40e38082809f01cc1aa82b700ca013c27c406580ca013c0398b1305ee36ac0ef83350071019602780751631013e0398065052e0194039804f06aa09641168283045208bc01481c4809f01d40278cd880cb01cc1aa82b700e601d4027808100ca01a41aa81ef061e0d54062858f016a039412b8dd3033e079c05d40e5910a2f8a062c35517ce095c6e98165033e079c30d80bb83460312034c355004a02ec034829f199d01a61c986b30db20c3c37b8657110a33a2032c07306aa0adc0398075009e0204032841f17bd01961aa802507261b6405d806501ca0c74290856700d103960778cca80cb0d540128de9064e091c09680250c22121437881c700c90206027807300ea0d54040841f056e2f52040c355004a0e4c36c86b30e020394085808081cb0d5420188b51a8a039418f83f30cda109c21283cf094e275435280df0d89042e15b890b1979020615b8cdc809f14b403980750102013c2c580a506aa04b408a825704ba042c0cf81a10286068c0f380c51a1e1ea466241158b160452027c07300ea0204092804f0261031633d86910189013e1878355025a37b41a685c9110a013c5ee413180e601d4040812506aa0f9c12b8bd2824b10b401283ab1c3a101409681ab090a2e0a040c41f01022f2c0408075025a36ac03a8073024a37b41a685c900cd049620f8bd28103107c2c5807300ea0204229842d06aa35340968153027e1d6c098851e810310b41938247076101d603a80b701022c4409284471645049605b852d1621020603a8081005212a40ae80ba810302dc660807580e60d540ac8075010214b409284451651049615b8adc810300b40d48067108101d60ac807500e614b419c808106aa0c4409281f104ae111412e810b028633920f8c2b7174504960148355094a185c36c87130cb607c4243828b0cde04920f8c165110a2f920b2c257088a0974085814319d10206040884082b301cc0ac80b706aa0adc29d415980ea056403940c582ee073c11780c482b305640b241ef86f22f320b2c0b7108212c45e5415986aa00940ac80bb035602dc188888502ca0fc460b4165835602dc60a4159816e0d54188816507e20adc667407580e6201c03a84f90622147c040852d083e201c5ef408187261b64366806680eb107c1aa8d4d100e02dc18881ef162e2b9456c808102b20d8c03a8249159207c4067408186ca02020f8cdfd080a20820f7c41f016e2f2c05b83110a3e07bc098c3f1026220c20f7c0b7100e331a098c42d01d6091c1b140bb84b202ea074c4831ae502ee05d822880e703a4223807281d3160434a8072817708b411780af8506071203ac841006e052c0ef4071826212c4038407380e601d42c08b068103221458a407580e616040744071815e0d6c0988e4b08b2388c03a846f00e2217a039c0811982020403980bb088a160464e8bbf0356300a0e2cd1d19ee079c22540bb810201cc05d8c9882cb221466640bb883e02ec08ac741025a04540d58bca817702ec5e58025199206ac1d08a84822b333c2328bce81030dec040807319520a9408a8ce317b202dc0904115816e3342062c2830449020608a82b90dee020405b8bc31ba6079c08d812c81031bdc2418081006e02f420d81651459020605b80c503de1bdc0968483051637b4032835b0101031624182c11ba6095c25881e703e2067c0b281c51e0a093c13f8225018a0a0c34985910b1a23e2160c6f7090602dc0968ded08360d6c51642b9822a02dc65080b7053e205405b82b917aa07be0f78dd2857302dc15c801d17a629542588130857302dc096828b090e18646b9871109f50a7e0d5812c822b01cc08a8cb3053e2f84152cdd3017a07be12b84b103e2067c0b281ee853f02dc0128100822b02dc66d40dd817a095c08a407380e603742c08c9881bb1604654841f17860e4c06e8ca080e702dc403811d083e16041758c97177e326c012842d075603ac23e824712a208a40398a9a852f0eb414b429d8dde04b214bc0290c3a0b046ff41f583461512092c5bb02460ddc152411583420e6c0fa81150a0611bc32840658c2e196c0328124817302e415c420b8032148c20a4159804a007c50640a1891202820a2c041014b0a5c65c4049814a0122077c7a90259008e33580ef1982008c40384a881df04740ac80ef0046376c0a282b7198e107c5e5842d1bb6068c662820b16e5056608e82b7004605642c0852d19ca0ce465841818ab6)))) (q (q (ReplayFast.packedGroup 6 0x8140e7409584260254033c31300ce147a04ac0950486088a04ac0c10626025404c80830cc2031204cc2ed0a5e038c01880ef0c3a1acc30c86ff0cf6365411a8409101a3aac0d280990ae1038e0718b730466292a04ac0c10626056401580df012905665e4807314f9048e0d1812282ab056450c412390ba0ba439240c987a2049c09183d50cb6074435f80c88277041c04982a7048904162c087de816b001c05a40e38a622f2a00bc017017214a40b581af023501ee29780210056038c508807b143d038616a85da817306f41204099870e041202bc52b007607841d180b902f500f602c84fe800f211402b8007001308fc01e80090aaa000c3d5403d847e17746c5803d0e3e149410f828f051a04ec0708099095e150c1fb413b911e09fc0b34007800e149402b8dab0446149428f800d0275001e02b85251b56088c292851f0be6001c006815d02aa05a440581851abe06020aac237057e08a209dc52502aa39b40ae813a81b7005c06d415d851e095411641598cc22b2a0a9c28f04a61bf20a4c5130225002600d80090065045e02e883e820314ac42040e3804e00845034083805e28a202ec0371081015e29288411a5a020c02b81011941015e041823f1a5a05bc071814902a60d540198e610456005c00982470506045c0c181a30432015c017802108ba27f44268a21104e017202bcb8d06aa015c019411786aa08fc11582830066004c0e881cd19de184c010802b144208fc1aa822b050607440e686910d8239841668033002e120c436811714dd054e4228b8482932dbc4228b690292004c50a802100ad052611f8529006606241908b4103a214da071c0830202038a08bc21102d104061aa8033000e3482071c0831a5a038c38f890b0202004c08b80570a62327208bc02f08ed015e241823f000a08ac141861303b21c3c20080570b75040611f8529108a00cc0c480bd154222540e88531193a300c0a481be81c721146968ca8810705cc0a98d2d01c60bb43ef808301df14c45b94083880a03bc0418ccd017607641c2802700422c543298a4c8107005c057840502de120c0808ed901760764041852f0da61b3c1c38027005606541c08cef0c821aac0e58eab03a20d640c4822f079a0334136810481df10140b7818b005e0ce43e481d90db217bc3f7803b04ce07846748237113a045c0e140e382a634b417687df01de038c0ac853116f10566201848311760b8a077c40502b203bc6668ac1005e0eea077c40501de07640178aaa82b3101419c8159155e229445d4159867203bc554415382e6054a063c18b0872338c60f80fb10ae0a2c5ec80c7163d055611b8ed482a72114109414980560f8c1728a7c828f1a84010802b1459045e11d8237022e046a050c28b19de1a3438780a08277149409d41438626025209dc0d902d206ea098c2cf023504960928041093e085a092ce370afe021a090c0411161046e06c816b0375045e12a85f91d85045602c8cf882171014266406f870a01ba080c483104503be1c580bb880a0d2c05d40bf892e02fa070c0e10605039e28184dd064503965898661149503761c581de81b705ac0c240cf83f60a02062c02f005620ea05dc48306e502d62988c48815f14c4664408b836a0632043c041031d010e020804280d330c4011c023009d019600882a080c72be40348c5900c6013c0328581185a242c61680b7185e30ac61a864f025901960318c4900ca021c032808b004e0402043c08b18a1019603180651891020e73286d9104501d6013869e80cb01d4032408182aa05c203ac07506da318c0fe8bae80eb03ec0a4406598a202dc03240718082047a034c04100cb3124031c6a9009f018c0278071061a01d401b851e809f013c034804f02da04ea031c065009e018c62c406580ca013c034c04118910196027813b00c6013c032816d15ed01962228063009e01940348bad00822ea2034c06500c6013c0b6880704b2162c6238c5d17de02dc0348287034101960ae807480c7013c0318065064a2bc2032c44700c901d612c82af045a201c14882f105e607dc0e0819a80cb201c12c8065064a30e462180b703420bd461d4065888a0c945d3406380c6013c57c4063809e3184296804f07d6020c0318065025a01d412b8bae80eb06840f38c4918c6046c6284065809e020c031889308c9018e08e8d4d083e020c038804f025a054c03283e70492033c17d828d1bfa0c7416582b3056210743ee847d00c60fcc24d86cf0a161aac22881171bea10b4711892d174d0196096841f00ca2eac03a8ba880cb04b4032842d0101020e02780b71bad020651b80e7169d01c60278af90102013c038813b18990206038804f1bad01c60278c59016e04b402780b7010231542428071083628ea040c071009e02dc09680dd00ca2eac03ac6b91449019605b811d085a04b406d80ea809f013c0b6804f00ca010429d4065809e05b403a804f0f8e17fc0324075809e01941898075025a147c0208083014901d603a8081084610bc6dc847d184a13241458ce6810301d44178029018203ac12384f319f60abc117829119ee0b3c2a04065809e01943e3804117950196027802501020194189808706da147c041812c810f00940608041197a021c60b828b0992037c23e87fa810f010465e8075199d0206027808706da0484040409583be) (q (ReplayFast.packedGroup 6 0xa4003800d001600440f386790be6046c2e380e104be16842118ec30af2321c2ba81d107ea2004369407f85b201fc07e810f06cd01fe16f82d901e90176187800b0622004402e407b861e002c1888011089201761e3850d07ba0f5c2ea405586260c3c22980c30e5a1dcc10180a905861a5c31a404d8b4a0c4c1868881083a1e1a023c313001a0c3c005809f01fa1394226403d8ede1d4406b8734806f0c4c187800b0162191404e80af02ae0462014c021062204b4189802b061a0c3c0088037007a018c580804700f6013402a8c6918e600a400086410a5a320c083822f16ba33dc20280cd03461e846ba4055862204b401b803d062600ac5808011008e01ec026830d061e121402a87a318cd01560268485062600ac187800b00220dd402a838516b6101402e808503a205d40a980b318f90176155815f02721e1a02ac485062600ac1878507080a2d6a026c31300560c3c28e800b0622004463a8c7f075a00a43d1861d0b4a1b0c146828f06e203641c2864d02ea152a023cb0105060c4c187800b06222eec032813f008e31d463f83ad0c4a346430886c3024e18c41b88097070a01fa023c31105062eec6408485099100f601b803d05e6013402380b10016004402e404d806e00f4058800d00160044114805d06020bec186830f0016099442e804d08f2015467e83d906c10136058801101e5011e13281f30162002c0768644807b00340238229007a09cc1388264807b0b340088d5901b20aa401e40478162002c15380470986013406c404784f209dc1324037806e011a049c2b10079011e189802b190d00de006822b045e08b4188812d062600ac0058011006e12140238bbb0126026c04a8b01004a226c22b81c919e5025613780b1015e025432240af8016039204dc3130056011c5dd8311025a08c401b4093862600ac0238bbb062204b401b830d061e30b403c842b049a0fba023c311025a00dc189802b061e024c023884b1859011e189802b061e011c63b4095861a0c4c015830f18ce0c4404d8725012a0e1463e821f0181011e006822d04a6024c115826f062600ac186804718e23aec1d483ad160233f404d842910121c32023c00d045a094c049822b062600ac005801106720dd42968c95160208f414d80b1008e0174106809d052a099201bc311025a0034115822d062600ac1878c2f006e024c0574037862600ac188830f18e609bc123800b177610ac0758b01016200dc072c2d505ae027201bc30f06220c4c0158c73177600b41868c69045e191404d812319ed00ae28e814d00450096012802b1601001673b82590452067c1138005006e12ac0c440e3847e07b40bf81a081a706d444b408b800a0adc730808b04a20e5a03ace77036a01d417f40c98092013a063c7c70045030663a8ee118f102f6183856a815f320c2968c72813309e413e818680f70bc405e824b021a03e476880f480eb044477f81491b7501be08e87a480870b246e68ecd03f2010c05180f11a15019e0e981790cc619ec200862f00de0cb2032c029004a2eda02ec2fb042a03ca023c50b1d3602c4008810f070a03cc0e88064808b284c0a08a3e807310d41034021808a017401c807b00ce011c01080b70a5e0c3c003807519b222146728403053901ee01c805d008a011c020807b163d019e023806700f707ac0d380210682186468e822f0d020a0c733819680cf1604585404780ce02dc2978035031601ec2678cd9008e0d2203dc06700eb02dc01a800701f604b403a8b1917a606ac66d40758bc2128419b8ada80cf030405b8035008233440638a5a808f120c03a4045807202dc033803900ba01140238389004200d45c686a116f9011e2978dd9069a008402080470f6e2e1a023cdd9069a0262022c05d00ce00e403d852f008e069c0108035015e032468580bd0089032665286a1196902be0d38021006a03ec0228d0b19421a8465940459bb20d341e280450545011e6ec834d0316011c04cc1a70042010407d8bd91ade2e1203dcdcd084602bc15a8021006a2ac40748abe80cf00e405b805d006a00e404c806706aa03041c4830f0cc202240aa807b0d422882060c32f056a09a2033c0c100ce00d41ae8a5514c603ec0a340c181820ad46ec835b1541030615a8a02813300e402e80af00ce0262057c2b501a502660208a5a812b02c4008805909120a2c064406780220c3c08a885680bb00e405b8067000e018c187809500ba0d54330800700c637641a68a3916a61014732856280bb001c02e4095800e018c6ec834d00ce010404a8c51151e04b42428316812b001c62c4067800e025451c805d061e2214033409580c637641ad8c3e80cf001c0318dcd0846001c5a98c5f1cca182a02ec04118b100e605a8531020a025402e809100ce016c3118039066e0c1201cc3110c46016c003851f07a60efc01c4067856a2aa202ec095016a14c4082805d01320c44033802700420392033c06707f23302033ccc10c321a4403380af1a360a0c67d822304b6052c0718a4c80cf00c41a0822f0446041c0718066815f0c440724099813200d4003818b005606cc53e8aa708be0fe409d40998322077c420409585da041429880b5012a0d5401a80af0326065404c80ef07d6229c33740af806a187436c80ef080a35a40574095820a14c404a80b481331b4c3678cef0cea) (ReplayFast.packedGroup 6 0x12c5494017816e017a008c001190d002e04580328007134c26d85bc80030fe40108001002205b401280031902016c4a8839f1d16003c01384910916005c041825502ea1e9c2a6819907b6154401c859a8007000c0b7836d025a00441b68243000605bc010816d12ca148c0058001192602843094003802205b400183131d261aa2012c01102da000c42286a900222594291814302da00840128c81000601cc3634025802205b401088c300e200940018a97010200b45dd40118022160434a8002804f0bc417c829100850046013804100220132013c0030a5a01041898e93009a20cc63080c900e60512012c0010275000e0108002802f00042f381371c9900461898e93018e013c02c808e80070044012858100060db4097816d07f2005a012c01100060db40b68025047a01ec12b8581002d009600883f906263a4c302401780020492001c00302da0512001c05d0092211403140018b020c4c7498025006a000c0008016804b30fc000c001011a00040018c328003000c04983f9000202fc24b807700a212540144001806a000c6478c810486002c30c80010cf619043558b611b2a3aac11a840903460d3406680ff007e00bc72a8a3c8017010401380250021000e0b6804f03ae04b402a80970bea0fe406389651bb607e404a808f010e068c0dc800b036e077c001847d00ce01fc032821b045e014c053809900d6314406e886d0d7618b4036812916a501ae0bb867b0d8221b431781d303ca01aa04ccc3f02ee074c33d862f091e01aa04bc04f03f20c4c1b180550302067204ac0551bb607e47668181108a17d42f98093018e03240278087011e376c0fc848d0b7e01641b48561042a08741d3854c81270104026c223009901d60d880da80bb05bc064402980ea0174234849700820df40ee802908a901e60098116804f009c0628b00805f0e7454b4025805e01e4012802d00162ed40398a7a811f3b346ed81f90412094410788510e41023602080b48113006c0194085890a02146f5833d1ae5021619f80ca805304740144083823a040a01cc11d0071020608e80de80ff0474090407d823a0ada03dc11d055d01de08e843c80eb04742f54033823a00ca033c11d08e9019608e8dfc80c3047442c400b823a002a02ec11d1d71015608e8d4c80a3047428583fd0c7e0ffa026ce3b1921012e08e814a808f034c03a4025865e0092013c02700c9010e08e869a807b04746854037823a3502018c0b718f900ae0fc8ecd04d6010c38c80a2800b001412c80e2802f010400b4029892e17ac1d980bc804b020c0168e10802f1b1c6334011808231da006c23500cd002e3308011006214741868313005600a40b7800700160bc413181bd01323b5c05c8ed504ca01440e88077083a2204137827b015a1d1c3b487710e721d843c48161058608043018467035a1a1c34286550c1e042414c80251cf1002e18783110016005c01b800d02b60b6c2af84ed00950036189802b0052001c0058bbb006e2c04187800d08a6030c3ad813f17fd00de00b81fb0162005c0578089061e002c189802b0052001c00680c308a6018401880550ed50036005800d006e00340fd8016801b005c006803d01360b54116403d8052001c189802b002e002c5dd803d008e17e418783110abe012e1ab83c6808f0c4c18783110a0617ec0898733008e012c16b874f01ae1dac3e684210ed9012e189830f02fa0b82023c2d1059a1d3c06a8766807b0c3c189800b002e00f416682d30b3a16842368135089d00f6014800700160c4c015800d061a01845dd8017160207a401e80470706220201ec2bb06260c341888e6b083a012c02685a70c8e106425c85df0982020414285a5007a1d2c39e80ab0efd01361cc859e80970c4c186830f03c5011e014877503c2011a00bc51d0052001c189802b061a005c0b5811b00f6021433c841d11021da43ba8047838e1d92005c51d0052001c189802b061a002c008803101a20134023801701b605ac08d807b010a06241498679056216a420e888100fa1da43ba87650f12012c15e81ff02c61ce2023c04d008e01fc0a882db05be01742af407f809a0c4c006830f00fe023c046804d008e024c04a809b0abd0256006822c81270bbc199855e811f0134023800d1df6094c07e408d8052001c189802b009a011c580800d061e0c4404780fd05aa0b64166855f0ab60f6c1e384df08421db43ae808d0e5d023e0268011011e043c2358052811f3bec0148007062600ac580830f06220d9c22684dd011e108404d8134811f1e0c3ae808f0e5d011e00680b1029e02bc07e804708de03d2026c00b009a02c4067808580521474008816b0236024c0c4404d812a00a4189851d00160c440088097013a005c0b5811b03120ac402680e704ea021204ec30f0622097c2fc85a10abe156c09a84d080f700a428e801102d63b1408d404d812e02540148007062600ac188807b002e013203dc25f0bf2168403d855e812f02540148007062600ac580851d001a0c4433c811b05ba0b6c12f85a1012e01ec2d287830eba023c39783e10075025e1898311025502562f98097013602542e640978be600a4187851d0622025c07b855f133215ac1e382ad026a135408d409b8a3a00a4189802b0cf204c204ac095012f0c3c18885f301ee157c26f83c6812b11f4189802b0a3a))) (q (ReplayFast.packedGroup 4 0xdb4014802700050016014800380420004001802318ed000e0028aa9005a2dcc0078007071602ec0048002800f0034001c001001e000c0038c8118ea0e2c5ad810b17f1003e6968c98801b000c0064005800a00b2006c07d014900165b9800d000a00ec0da8a4a801b0014133800d045e3264202846106522f2a006c03d00ad002e73b8289047601d2004c06f199100160038c768007000c0038bf900fa305c20980038002000c0038005001631d2002c0010006001c044871f0016319c5498b5b080a04cc004803080073314016800718ee0034201836d000a01bc0018a1714a204cc00789fe800700340378cc90806121c162828b1de607541a983510c72353c369801d003e18042e88cef0e1e27cc00182c7027900360808c98800b0084000800d1902008c00280a4801b00040068023009601e40098525008d00360128c67001a0404616400d805e323c0128c6717f200540258a9316b6148c006402f804a21a46334025804a0244647402586222d6c5fc80251d2630b2012c00118ea100c11a8663004900b60008029198100ae000802b004500a60148531005a2d841d285810d8d00b603e8001005a008c014852d17160e941308840805b01f4014832f105e02140524029800214c4008807d0951009e640830f110a04b43278c8e804b) (q (ReplayFast.packedGroup 3 0x400280030342008c29581f7001500160018ecd0021000e00280290056000a002c001004614ac002825100160004007401180020014007c0230036005c01b40098012003629280291b56000a004c00100460084615800d00123202006c00100462fa4000806900460014187864f110a323a004c0b70002008c08f4007800a02dc0038869191e0c540088009080e003a004c011190205bc0048523001a05ec1d1801900c20d6c0968b010dde0074022400d801a2a5a007c401001a2d641058a70800f001c640400d816e32040e9830f002200244428c8f03b61cac1878d3716b10026640816f0441001e0088c6d02de) (ReplayFast.packedGroup 0 0x210002001c0014001801a00040114003801234b401080091866))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22191 : (runProg 6 (evenMask 217) (s22191,get4 s22191 0) p22191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h52 h57 h67 h74 h77 h85 h89 h116 h118 h119 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s22191 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z5002,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1206 32),Z6724,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2136,(R Z7422 u77 77),Z2136,Z2136⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z296,Z5184,Z296,Z296⟩,⟨(R u96 Z1458 96),(R (R Z6926 u52 52) u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2310,(R (R Z7606 u52 52) u116 116),Z2310,Z2310⟩,Z3505⟩,⟨⟨Z567,Z5732,Z567,Z567⟩,⟨(R u96 Z1652 96),(R (R Z7101 u52 52) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2472 112),Z3849⟩,⟨⟨(R Z930 u81 81),(R Z6234 u77 77),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1922 u117 117),(R Z7270 u74 74),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z2991,Z4620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5068,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u89 Z1281 89),(R Z6763 u74 74),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2188 u74 74),(R Z7471 u77 77),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3333⟩,⟨⟨(R Z349 u67 67),Z5247,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1533 32),(R (R Z6995 u52 52) u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2346 u77 77),(R (R Z7742 u52 52) u116 116),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3616⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5974,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1749,Z7155,Z1749,Z1749⟩,(R u118 (R u113 Z2553 113) 118),Z3879⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6324 u77 77),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1968,(R Z7304 u77 77),Z1968,Z1968⟩,(R (R Z3051 u115 115) u121 121),Z4757⟩⟩,⟨⟨⟨(R Z162 u2 2),Z5105,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1348,Z6839,Z1348,Z1348⟩,⟨Z2230,Z7528,Z2230,Z2230⟩,Z3412⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5280,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1576 32),Z7035,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2385 112),(R (R Z7776 u52 52) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3668⟩,⟨⟨Z736,Z6090,Z736,Z736⟩,⟨(R Z1787 u33 33),(R (R Z7192 u74 74) u77 77),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u118 Z2778 118),Z4148⟩,⟨⟨(R Z1037 u116 116),Z6418,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u119 Z2020 119),Z7355,(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3141,Z4849⟩⟩,⟨⟨⟨Z247,Z5143,Z247,Z247⟩,⟨Z1411,(R (R Z6872 u52 52) u116 116),Z1411,Z1411⟩,⟨(R u48 Z2255 48),(R (R Z7555 u52 52) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3451⟩,⟨⟨Z530,Z5455,Z530,Z530⟩,⟨Z1624,(R Z7069 u77 77),Z1624,Z1624⟩,⟨(R u112 Z2430 112),(R (R Z7821 u52 52) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3756⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6170 u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1865 u116 116),(R (R (R Z7221 u52 52) u74 74) u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R (R Z2864 u54 54) u55 55),Z4288⟩,⟨⟨(R u118 Z1140 118),Z6594,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2070 112),(R (R Z7387 u52 52) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u118 Z3192 118),Z4914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5016,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1218 32),Z6732,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2156,(R (R (R Z7447 u52 52) u77 77) u116 116),Z2156,Z2156⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z300,Z5198,Z300,Z300⟩,⟨Z1482,(R (R (R Z6940 u52 52) u77 77) u116 116),Z1482,Z1482⟩,⟨Z2315,Z7615,Z2315,Z2315⟩,Z3517⟩,⟨⟨Z590,Z5745,Z590,Z590⟩,⟨(R u96 Z1656 96),Z7130,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2476 112),Z3862⟩,⟨⟨(R Z934 u81 81),Z6258,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1929,(R (R (R Z7280 u52 52) u74 74) u116 116),Z1929,Z1929⟩,(R Z2997 u121 121),Z4664⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5072,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z6770,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨Z2203,(R Z7486 u77 77),Z2203,Z2203⟩,Z3351⟩,⟨⟨Z374,Z5259,Z374,Z374⟩,⟨(R u96 Z1547 96),(R (R Z7003 u52 52) u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),(R (R Z7748 u52 52) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3620⟩,⟨⟨Z676,Z5998,Z676,Z676⟩,⟨Z1761,(R (R Z7161 u52 52) u116 116),Z1761,Z1761⟩,(R u113 Z2557 113),Z3886⟩,⟨⟨Z995,(R Z6338 u77 77),Z995,Z995⟩,⟨Z1977,Z7311,Z1977,Z1977⟩,(R Z3100 u116 116),Z4763⟩⟩,⟨⟨⟨Z179,Z5110,Z179,Z179⟩,⟨(R u89 Z1388 89),Z6848,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2234,(R (R Z7533 u52 52) u116 116),Z2234,Z2234⟩,Z3424⟩,⟨⟨Z478,Z5298,Z478,Z478⟩,⟨(R u32 Z1581 32),(R Z7044 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),(R (R Z7786 u52 52) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3679⟩,⟨⟨Z740,(R Z6110 u77 77),Z740,Z740⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7199 u74 74) u77 77),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u118 (R Z2782 u117 117) 118),Z4168⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z6534,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u48 Z2032 48),Z7362,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3155 u117 117),Z4862⟩⟩,⟨⟨⟨Z267,Z5147,Z267,Z267⟩,⟨(R u32 Z1426 32),Z6893,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),Z7589,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3456⟩,⟨⟨(R Z536 u9 9),Z5537,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1633 32),(R Z7075 u77 77),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2434 112),Z7852,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3761⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6182 u74 74),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1869 u116 116),(R Z7250 u74 74),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2946,Z4396⟩,⟨⟨(R u21 Z1151 21),Z6618,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u112 Z2076 112),(R Z7398 u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3211,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5058,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1235 96),(R Z6748 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2168,(R Z7454 u77 77),Z2168,Z2168⟩,Z3319⟩,⟨⟨Z310,Z5213,Z310,Z310⟩,⟨(R (R Z1516 u77 77) u85 85),Z6961,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2332,(R (R Z7621 u52 52) u116 116),Z2332,Z2332⟩,Z3524⟩,⟨⟨(R Z612 u74 74),Z5883,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7138,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u112 Z2480 112),Z3871⟩,⟨⟨(R u51 Z943 51),(R Z6293 u77 77),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R Z1948 u54 54),(R Z7291 u74 74),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u51 Z3017 51),Z4692⟩⟩,⟨⟨⟨Z141,Z5083,Z141,Z141⟩,⟨Z1323,Z6777,Z1323,Z1323⟩,⟨Z2214,Z7494,Z2214,Z2214⟩,Z3384⟩,⟨⟨Z380,Z5265,Z380,Z380⟩,⟨(R u96 Z1557 96),(R (R Z7010 u52 52) u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),(R (R Z7757 u52 52) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3639⟩,⟨⟨Z680,Z6022,Z680,Z680⟩,⟨Z1770,(R Z7174 u74 74),Z1770,Z1770⟩,(R u51 (R u49 Z2591 49) 51),Z4056⟩,⟨⟨Z1016,Z6362,Z1016,Z1016⟩,⟨(R Z2002 u55 55),Z7317,(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3105,Z4775⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5128,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u89 Z1397 89),Z6855,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2238,(R (R Z7540 u52 52) u116 116),Z2238,Z2238⟩,Z3434⟩,⟨⟨Z512,Z5306,Z512,Z512⟩,⟨(R u96 Z1601 96),(R Z7050 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2404 48),(R (R Z7797 u52 52) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3699⟩,⟨⟨Z769,Z6132,Z769,Z769⟩,⟨Z1831,(R Z7207 u74 74),Z1831,Z1831⟩,(R u119 Z2821 119),Z4204⟩,⟨⟨Z1095,Z6562,Z1095,Z1095⟩,⟨(R u48 Z2045 48),Z7370,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3164,Z4867⟩⟩,⟨⟨⟨Z277,Z5160,Z277,Z277⟩,⟨(R u96 Z1444 96),(R Z6904 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2279 112),Z7595,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3465⟩,⟨⟨Z554,Z5635,Z554,Z554⟩,⟨(R u96 Z1644 96),Z7085,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2456 48),Z3823⟩,⟨⟨Z894,(R Z6198 u74 74),Z894,Z894⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7257 u74 74),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R (R Z2970 u50 50) u57 57),Z4488⟩,⟨⟨(R u119 Z1181 119),(R (R Z6662 u52 52) u116 116),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z7405 u52 52) u77 77) u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R Z3236 u55 55),Z4939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5064,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1242 96),(R Z6756 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2184 u74 74),(R Z7460 u77 77),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3325⟩,⟨⟨(R Z326 u5 5),Z5237,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u32 Z1522 32),Z6969,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2342,(R (R Z7735 u52 52) u116 116),Z2342,Z2342⟩,Z3543⟩,⟨⟨Z622,Z5958,Z622,Z622⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7146 u52 52) u116 116),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u112 Z2485 112),Z3875⟩,⟨⟨Z967,(R Z6310 u77 77),Z967,Z967⟩,⟨Z1957,(R Z7297 u77 77),Z1957,Z1957⟩,Z3044,Z4742⟩⟩,⟨⟨⟨Z158,Z5095,Z158,Z158⟩,⟨(R u89 Z1337 89),(R (R Z6800 u52 52) u116 116),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2224,Z7522,Z2224,Z2224⟩,Z3394⟩,⟨⟨Z404,Z5271,Z404,Z404⟩,⟨(R u96 Z1561 96),Z7019,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2375 112),(R (R Z7770 u52 52) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3656⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z6062,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u51 Z1775 51),(R Z7181 u74 74),(R u51 Z1775 51),(R u51 Z1775 51)⟩,(R u118 Z2774 118),Z4096⟩,⟨⟨Z1023,(R (R Z6380 u52 52) u116 116),Z1023,Z1023⟩,⟨Z2010,Z7325,Z2010,Z2010⟩,Z3121,Z4805⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5138,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u89 Z1401 89),Z6861,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2242,(R (R Z7546 u52 52) u116 116),Z2242,Z2242⟩,Z3445⟩,⟨⟨Z520,Z5363,Z520,Z520⟩,⟨(R u96 Z1605 96),Z7059,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),(R (R Z7806 u52 52) u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3706⟩,⟨⟨(R Z774 u77 77),(R (R Z6146 u52 52) u116 116),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1846,(R Z7217 u74 74),Z1846,Z1846⟩,(R u119 (R (R Z2834 u115 115) u117 117) 119),Z4228⟩,⟨⟨(R u118 Z1134 118),(R (R Z6578 u52 52) u116 116),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u112 Z2061 112),(R (R Z7377 u52 52) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3182 u54 54),Z4909⟩⟩,⟨⟨⟨Z292,Z5173,Z292,Z292⟩,⟨(R u96 Z1451 96),(R Z6917 u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2286 112),Z7602,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3493⟩,⟨⟨(R Z562 u67 67),Z5699,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1648 96),(R (R Z7089 u52 52) u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2462 48),Z3832⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z6212 u52 52) u74 74) u116 116),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1906,(R Z7264 u74 74),Z1906,Z1906⟩,Z2985,Z4568⟩,⟨⟨(R u119 Z1193 119),(R (R Z6670 u52 52) u116 116),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z2130 u121 121),(R Z7414 u77 77),(R Z2130 u121 121),(R Z2130 u121 121)⟩,(R u119 Z3255 119),Z4957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5007,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1209 32),(R (R Z6725 u52 52) u116 116),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2144,(R Z7444 u77 77),Z2144,Z2144⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z297,Z5185,Z297,Z297⟩,⟨Z1466,Z6930,Z1466,Z1466⟩,⟨Z2312,Z7610,Z2312,Z2312⟩,Z3510⟩,⟨⟨Z569,Z5733,Z569,Z569⟩,⟨(R u96 Z1653 96),Z7104,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2473 112),Z3854⟩,⟨⟨(R Z931 u81 81),Z6238,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1923 u117 117),(R Z7271 u74 74),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R Z2993 u121 121),Z4632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5069,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u89 Z1283 89),(R Z6764 u77 77),(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2189,(R (R (R Z7476 u52 52) u77 77) u116 116),Z2189,Z2189⟩,Z3335⟩,⟨⟨(R Z351 u67 67),Z5248,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1534 32),Z7000,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2347 u77 77),Z7745,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3617⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5978,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1750,Z7156,Z1750,Z1750⟩,(R u118 (R u113 Z2554 113) 118),Z3880⟩,⟨⟨Z989,(R (R (R Z6325 u52 52) u77 77) u116 116),Z989,Z989⟩,⟨(R u118 Z1969 118),(R Z7305 u77 77),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R Z3077 u52 52),Z4758⟩⟩,⟨⟨⟨(R Z163 u2 2),Z5106,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1351,Z6841,Z1351,Z1351⟩,⟨Z2231,Z7530,Z2231,Z2231⟩,Z3417⟩,⟨⟨Z471,Z5287,Z471,Z471⟩,⟨(R u32 Z1577 32),(R (R Z7038 u74 74) u77 77),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2386 112),Z7781,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3670⟩,⟨⟨Z737,Z6098,Z737,Z737⟩,⟨Z1796,(R (R Z7193 u74 74) u77 77),Z1796,Z1796⟩,(R u118 Z2779 118),Z4152⟩,⟨⟨(R Z1040 u116 116),(R (R Z6426 u52 52) u116 116),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2021,(R (R Z7356 u52 52) u116 116),Z2021,Z2021⟩,Z3147,Z4854⟩⟩,⟨⟨⟨Z261,Z5144,Z261,Z261⟩,⟨Z1413,(R (R Z6873 u52 52) u116 116),Z1413,Z1413⟩,⟨(R u48 Z2259 48),(R (R Z7556 u52 52) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3452⟩,⟨⟨Z531,Z5459,Z531,Z531⟩,⟨(R u32 Z1627 32),(R Z7072 u77 77),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2431 112),(R (R Z7822 u52 52) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3758⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6174 u74 74) u77 77),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1866,(R Z7224 u74 74),Z1866,Z1866⟩,(R (R Z2866 u52 52) u54 54),Z4292⟩,⟨⟨(R u118 Z1141 118),Z6598,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u112 Z2071 112),Z7395,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u118 Z3193 118),Z4915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5019,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1221 32),Z6735,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2162,(R Z7450 u77 77),Z2162,Z2162⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z305,Z5202,Z305,Z305⟩,⟨(R u21 Z1486 21),(R Z6944 u77 77),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2326,Z7616,Z2326,Z2326⟩,Z3519⟩,⟨⟨Z591,Z5746,Z591,Z591⟩,⟨(R u96 Z1658 96),(R (R Z7131 u52 52) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2477 112),Z3866⟩,⟨⟨Z936,(R (R Z6270 u52 52) u116 116),Z936,Z936⟩,⟨Z1931,(R (R (R Z7281 u52 52) u74 74) u116 116),Z1931,Z1931⟩,Z2999,Z4672⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5075,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z6772,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨Z2204,Z7491,Z2204,Z2204⟩,Z3352⟩,⟨⟨Z377,Z5260,Z377,Z377⟩,⟨(R u96 Z1548 96),Z7006,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),Z7752,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3632⟩,⟨⟨Z677,(R (R Z6006 u52 52) u116 116),Z677,Z677⟩,⟨Z1762,(R (R Z7162 u52 52) u116 116),Z1762,Z1762⟩,(R u113 Z2558 113),Z3976⟩,⟨⟨Z1001,(R Z6342 u77 77),Z1001,Z1001⟩,⟨Z1988,Z7312,Z1988,Z1988⟩,Z3101,Z4769⟩⟩,⟨⟨⟨Z184,Z5116,Z184,Z184⟩,⟨(R u89 Z1389 89),(R (R Z6850 u52 52) u116 116),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2235,Z7536,Z2235,Z2235⟩,Z3427⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5303,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1582 32),(R Z7045 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2390 112),Z7794,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3680⟩,⟨⟨Z748,Z6114,Z748,Z748⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7202 u74 74),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u118 (R Z2783 u117 117) 118),Z4172⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z6538,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u48 Z2035 48),(R (R Z7364 u52 52) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3156 u117 117) u121 121),Z4863⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5148,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1430 32),Z6894,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2273 112),Z7590,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3460⟩,⟨⟨(R Z538 u9 9),Z5591,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1638 32),(R (R (R Z7076 u52 52) u77 77) u116 116),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u112 Z2435 112),Z3762⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6183 u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1870 u116 116),(R (R (R Z7251 u52 52) u74 74) u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2959,Z4400⟩,⟨⟨(R u21 Z1160 21),(R (R Z6630 u52 52) u116 116),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2083,(R Z7402 u77 77),Z2083,Z2083⟩,(R Z3233 u55 55),Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5061,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1236 96),(R Z6751 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2170,(R (R (R Z7455 u52 52) u77 77) u116 116),Z2170,Z2170⟩,Z3321⟩,⟨⟨Z320,Z5217,Z320,Z320⟩,⟨Z1519,Z6962,Z1519,Z1519⟩,⟨Z2333,(R (R Z7622 u52 52) u116 116),Z2333,Z2333⟩,Z3525⟩,⟨⟨(R Z614 u74 74),(R Z5887 u74 74),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7139 u52 52) u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u112 Z2481 112),Z3872⟩,⟨⟨(R u51 Z946 51),(R Z6294 u77 77),(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R Z1950 u54 54),(R Z7292 u74 74),(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z3031,Z4732⟩⟩,⟨⟨⟨Z146,Z5091,Z146,Z146⟩,⟨Z1326,(R Z6786 u77 77),Z1326,Z1326⟩,⟨Z2217,(R (R Z7495 u52 52) u116 116),Z2217,Z2217⟩,Z3385⟩,⟨⟨Z383,Z5266,Z383,Z383⟩,⟨(R u96 Z1558 96),Z7014,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),(R (R Z7758 u52 52) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3641⟩,⟨⟨Z695,Z6030,Z695,Z695⟩,⟨(R u51 Z1771 51),(R Z7178 u74 74),(R u51 Z1771 51),(R u51 Z1771 51)⟩,(R u118 Z2771 118),Z4068⟩,⟨⟨Z1017,Z6366,Z1017,Z1017⟩,⟨(R u119 Z2006 119),Z7318,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3108,Z4779⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5131,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u89 Z1398 89),Z6856,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2239,Z7543,Z2239,Z2239⟩,Z3436⟩,⟨⟨Z517,Z5342,Z517,Z517⟩,⟨(R u96 Z1602 96),(R Z7053 u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2405 48),Z7801,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3701⟩,⟨⟨(R Z771 u77 77),Z6134,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1833,(R (R (R Z7209 u52 52) u74 74) u116 116),Z1833,Z1833⟩,(R u119 Z2822 119),Z4212⟩,⟨⟨(R u21 Z1101 21),Z6566,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2048 48),(R (R Z7371 u52 52) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3179 u54 54),Z4868⟩⟩,⟨⟨⟨Z283,Z5163,Z283,Z283⟩,⟨(R u96 Z1445 96),(R Z6908 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2280 112),Z7597,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3467⟩,⟨⟨Z557,Z5637,Z557,Z557⟩,⟨(R u96 Z1645 96),Z7086,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2457 48),Z3829⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R Z6202 u74 74),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z7259 u52 52) u74 74) u116 116),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R (R Z2971 u50 50) u57 57),Z4492⟩,⟨⟨(R u119 Z1184 119),(R (R Z6664 u52 52) u116 116),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7408 u77 77),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u119 Z3248 119),Z4940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5065,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1244 96),(R Z6757 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2185 u74 74),(R Z7461 u77 77),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3326⟩,⟨⟨Z336,Z5240,Z336,Z336⟩,⟨(R u32 Z1523 32),Z6992,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2343 u77 77),Z7739,(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3613⟩,⟨⟨Z628,(R Z5962 u74 74),Z628,Z628⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7149,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u112 Z2487 112),Z3876⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6314 u77 77),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u118 Z1958 118),(R Z7298 u77 77),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R (R Z3046 u115 115) u121 121),Z4745⟩⟩,⟨⟨⟨Z159,Z5097,Z159,Z159⟩,⟨(R u89 Z1338 89),Z6804,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2226,Z7523,Z2226,Z2226⟩,Z3395⟩,⟨⟨Z405,Z5272,Z405,Z405⟩,⟨Z1572,(R (R Z7024 u52 52) u116 116),Z1572,Z1572⟩,⟨(R u112 Z2376 112),Z7773,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3661⟩,⟨⟨(R Z721 u77 77),Z6066,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u51 Z1782 51),(R (R (R Z7182 u52 52) u74 74) u116 116),(R u51 Z1782 51),(R u51 Z1782 51)⟩,(R u118 Z2775 118),Z4100⟩,⟨⟨Z1027,Z6394,Z1027,Z1027⟩,⟨(R u119 Z2015 119),(R (R Z7326 u52 52) u116 116),(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R (R Z3130 u53 53) u57 57),Z4817⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5139,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 Z1402 89),(R (R Z6863 u52 52) u116 116),(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u48 Z2247 48),Z7550,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3446⟩,⟨⟨Z521,Z5368,Z521,Z521⟩,⟨(R u96 Z1606 96),(R (R Z7062 u52 52) u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),(R (R Z7807 u52 52) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3708⟩,⟨⟨Z775,Z6158,Z775,Z775⟩,⟨Z1848,(R Z7218 u74 74),Z1848,Z1848⟩,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z4232⟩,⟨⟨(R u118 Z1137 118),(R (R Z6579 u52 52) u116 116),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u112 Z2064 112),Z7382,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3184 u54 54),Z4910⟩⟩,⟨⟨⟨Z293,Z5176,Z293,Z293⟩,⟨(R u96 Z1452 96),Z6919,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2287 112),Z7603,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3495⟩,⟨⟨(R Z563 u67 67),Z5712,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1649 96),Z7098,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 Z2466 48),Z3842⟩,⟨⟨Z920,(R Z6222 u74 74),Z920,Z920⟩,⟨Z1912,(R Z7265 u74 74),Z1912,Z1912⟩,Z2986,Z4588⟩,⟨⟨(R u119 Z1194 119),(R (R Z6672 u52 52) u116 116),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z2133 u121 121),(R Z7415 u77 77),(R Z2133 u121 121),(R Z2133 u121 121)⟩,Z3256,Z4981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5014,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1212 32),Z6729,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2145,(R Z7445 u77 77),Z2145,Z2145⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z298,Z5186,Z298,Z298⟩,⟨Z1476,(R Z6937 u77 77),Z1476,Z1476⟩,⟨Z2313,Z7611,Z2313,Z2313⟩,Z3512⟩,⟨⟨Z573,Z5743,Z573,Z573⟩,⟨(R u96 Z1654 96),Z7106,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2474 112),Z3860⟩,⟨⟨(R Z932 u81 81),Z6242,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1924,(R (R (R Z7272 u52 52) u74 74) u116 116),Z1924,Z1924⟩,(R Z2994 u121 121),Z4652⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5070,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z6765,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2193,(R (R (R Z7477 u52 52) u77 77) u116 116),Z2193,Z2193⟩,Z3337⟩,⟨⟨(R Z352 u67 67),Z5253,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1535 32),Z7001,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),Z7746,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3618⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5990,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1759,Z7157,Z1759,Z1759⟩,(R u118 (R u113 Z2555 113) 118),Z3881⟩,⟨⟨Z991,(R (R (R Z6326 u52 52) u77 77) u116 116),Z991,Z991⟩,⟨(R u118 Z1970 118),Z7307,(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R Z3078 u52 52),Z4760⟩⟩,⟨⟨⟨(R Z164 u2 2),Z5107,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R Z1359 u74 74),(R (R Z6842 u52 52) u116 116),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2232,Z7531,Z2232,Z2232⟩,Z3418⟩,⟨⟨Z472,Z5292,Z472,Z472⟩,⟨(R u32 Z1578 32),(R Z7039 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2387 112),(R (R Z7784 u52 52) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3672⟩,⟨⟨Z738,(R Z6102 u74 74),Z738,Z738⟩,⟨(R Z1812 u115 115),(R (R Z7195 u74 74) u77 77),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R u118 Z2780 118),Z4156⟩,⟨⟨(R Z1041 u116 116),(R (R Z6428 u52 52) u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u119 Z2022 119),Z7360,(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R (R Z3152 u117 117) u121 121),Z4859⟩⟩,⟨⟨⟨Z262,Z5145,Z262,Z262⟩,⟨(R u32 Z1419 32),Z6883,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2260 48),Z7565,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3454⟩,⟨⟨(R Z533 u9 9),Z5464,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1628 32),(R Z7073 u77 77),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2432 112),(R (R Z7840 u52 52) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3759⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6178 u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1867 u116 116),(R Z7248 u74 74),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u119 (R u118 Z2869 118) 119),Z4344⟩,⟨⟨(R Z1142 u85 85),(R (R Z6606 u52 52) u116 116),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2073 112),Z7396,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u118 Z3202 118),Z4916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5020,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1229 96),Z6739,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2164,(R Z7452 u77 77),Z2164,Z2164⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z308,Z5203,Z308,Z308⟩,⟨(R u89 Z1499 89),Z6950,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2327,Z7617,Z2327,Z2327⟩,Z3521⟩,⟨⟨Z599,Z5800,Z599,Z599⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7134,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2478 112),Z3868⟩,⟨⟨Z941,(R (R Z6272 u52 52) u116 116),Z941,Z941⟩,⟨Z1937,(R (R (R Z7282 u52 52) u74 74) u116 116),Z1937,Z1937⟩,(R u51 Z3004 51),Z4676⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5077,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R Z6773 u52 52) u116 116),(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨Z2205,Z7492,Z2205,Z2205⟩,Z3372⟩,⟨⟨Z378,Z5263,Z378,Z378⟩,⟨(R u96 Z1549 96),Z7007,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),Z7753,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3635⟩,⟨⟨Z678,(R (R Z6008 u52 52) u116 116),Z678,Z678⟩,⟨Z1763,Z7171,Z1763,Z1763⟩,(R u51 (R u49 Z2589 49) 51),Z4028⟩,⟨⟨Z1010,(R Z6346 u77 77),Z1010,Z1010⟩,⟨Z1990,Z7313,Z1990,Z1990⟩,(R Z3103 u116 116),Z4773⟩⟩,⟨⟨⟨Z186,Z5122,Z186,Z186⟩,⟨(R u89 Z1390 89),Z6853,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2236,Z7537,Z2236,Z2236⟩,Z3432⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5304,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1599 96),(R Z7046 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2401,Z7795,Z2401,Z2401⟩,Z3684⟩,⟨⟨Z749,Z6118,Z749,Z749⟩,⟨Z1818,(R Z7205 u74 74),Z1818,Z1818⟩,(R u118 (R Z2784 u117 117) 118),Z4188⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R Z6546 u52 52) u116 116),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u48 Z2039 48),Z7368,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3157 u117 117) u121 121),Z4865⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5152,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1432 32),(R (R Z6895 u52 52) u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2274 112),(R (R Z7591 u52 52) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3462⟩,⟨⟨Z544,Z5603,Z544,Z544⟩,⟨(R u32 Z1642 32),(R Z7079 u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2436 112),Z3763⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6184 u74 74),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1871,(R Z7255 u74 74),Z1871,Z1871⟩,Z2965,Z4404⟩,⟨⟨(R Z1173 u55 55),Z6642,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2084,(R Z7403 u77 77),Z2084,Z2084⟩,Z3234,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5062,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1238 96),(R Z6754 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2176,(R Z7458 u77 77),Z2176,Z2176⟩,Z3322⟩,⟨⟨(R Z321 u5 5),Z5224,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u32 Z1520 32),Z6964,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2335,Z7630,Z2335,Z2335⟩,Z3531⟩,⟨⟨(R Z617 u74 74),Z5951,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1712,Z7142,Z1712,Z1712⟩,(R u112 Z2483 112),Z3873⟩,⟨⟨(R u51 Z955 51),(R Z6295 u77 77),(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u118 Z1953 118),(R Z7293 u77 77),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z3032,Z4736⟩⟩,⟨⟨⟨Z147,Z5092,Z147,Z147⟩,⟨Z1327,(R (R (R Z6787 u52 52) u77 77) u116 116),Z1327,Z1327⟩,⟨Z2218,Z7498,Z2218,Z2218⟩,Z3392⟩,⟨⟨Z401,Z5267,Z401,Z401⟩,⟨(R u96 Z1559 96),Z7015,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2363 48),Z7768,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3644⟩,⟨⟨Z697,(R Z6042 u77 77),Z697,Z697⟩,⟨Z1772,(R Z7179 u74 74),Z1772,Z1772⟩,(R u118 Z2772 118),Z4072⟩,⟨⟨Z1018,Z6370,Z1018,Z1018⟩,⟨Z2007,Z7322,Z2007,Z2007⟩,Z3109,Z4799⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5132,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u89 Z1399 89),(R (R Z6857 u52 52) u116 116),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2240,Z7544,Z2240,Z2240⟩,Z3437⟩,⟨⟨Z518,Z5345,Z518,Z518⟩,⟨(R u96 Z1603 96),Z7055,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2406 48),Z7802,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3703⟩,⟨⟨(R Z772 u77 77),Z6138,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R Z1843 u52 52),(R Z7212 u74 74),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u119 Z2823 119),Z4216⟩,⟨⟨(R Z1121 u54 54),Z6569,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u48 Z2050 48),Z7375,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3180 u54 54),Z4904⟩⟩,⟨⟨⟨Z286,Z5167,Z286,Z286⟩,⟨(R u96 Z1446 96),(R Z6910 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2281 112),Z7598,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3488⟩,⟨⟨(R Z559 u67 67),Z5658,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1646 96),Z7087,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 Z2458 48),Z3830⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6206 u74 74),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7262 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2983,Z4528⟩,⟨⟨Z1191,(R (R Z6666 u52 52) u116 116),Z1191,Z1191⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7410 u77 77),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u119 Z3251 119),Z4942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5066,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1245 96),(R (R (R Z6758 u52 52) u74 74) u116 116),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2186 u74 74),(R (R (R Z7462 u52 52) u77 77) u116 116),(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3327⟩,⟨⟨(R Z347 u67 67),Z5242,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1531 32),Z6993,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2344 u77 77),Z7740,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3614⟩,⟨⟨Z634,Z5966,Z634,Z634⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7150,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u113 Z2509 113),Z3877⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6318 u77 77),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1959,(R Z7300 u77 77),Z1959,Z1959⟩,(R (R Z3047 u115 115) u121 121),Z4751⟩⟩,⟨⟨⟨Z160,Z5100,Z160,Z160⟩,⟨(R u89 Z1340 89),(R (R Z6812 u52 52) u116 116),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2227,Z7524,Z2227,Z2227⟩,Z3397⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z5275,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u32 Z1574 32),(R (R Z7025 u52 52) u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2377 112),Z7774,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3665⟩,⟨⟨Z724,Z6070,Z724,Z724⟩,⟨(R u51 Z1784 51),(R Z7185 u74 74),(R u51 Z1784 51),(R u51 Z1784 51)⟩,(R u118 Z2776 118),Z4104⟩,⟨⟨Z1029,Z6410,Z1029,Z1029⟩,⟨Z2016,Z7330,Z2016,Z2016⟩,(R (R Z3131 u53 53) u57 57),Z4828⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5140,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1403,Z6866,Z1403,Z1403⟩,⟨(R u48 Z2249 48),Z7551,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3447⟩,⟨⟨Z522,Z5375,Z522,Z522⟩,⟨(R u96 Z1607 96),Z7066,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2428 112),Z7815,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3710⟩,⟨⟨Z777,Z6162,Z777,Z777⟩,⟨Z1851,(R Z7219 u74 74),Z1851,Z1851⟩,(R u119 (R (R Z2836 u115 115) u117 117) 119),Z4236⟩,⟨⟨Z1138,(R (R Z6580 u52 52) u116 116),Z1138,Z1138⟩,⟨(R u112 Z2065 112),(R (R Z7385 u52 52) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u118 Z3189 118),Z4911⟩⟩,⟨⟨⟨Z294,Z5178,Z294,Z294⟩,⟨(R u96 Z1456 96),Z6923,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2295,Z7604,Z2295,Z2295⟩,Z3496⟩,⟨⟨(R Z564 u67 67),Z5720,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1650 96),Z7099,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u48 Z2468 48),Z3847⟩,⟨⟨Z924,(R Z6226 u74 74),Z924,Z924⟩,⟨(R Z1918 u117 117),(R (R (R Z7266 u52 52) u74 74) u116 116),(R Z1918 u117 117),(R Z1918 u117 117)⟩,Z2987,Z4600⟩,⟨⟨(R Z1195 u85 85),(R Z6714 u74 74),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2134 u121 121),(R Z7416 u77 77),(R Z2134 u121 121),(R Z2134 u121 121)⟩,Z3260,Z4984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5015,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1215 32),(R Z6731 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2146,(R Z7446 u77 77),Z2146,Z2146⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z299,Z5196,Z299,Z299⟩,⟨(R u21 Z1480 21),(R Z6939 u77 77),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2314,(R (R Z7612 u52 52) u116 116),Z2314,Z2314⟩,Z3514⟩,⟨⟨Z588,Z5744,Z588,Z588⟩,⟨(R u96 Z1655 96),Z7128,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2475 112),Z3861⟩,⟨⟨(R Z933 u81 81),Z6254,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1925,(R Z7276 u74 74),Z1925,Z1925⟩,(R Z2995 u121 121),Z4656⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5071,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z6766,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2202,(R (R (R Z7478 u52 52) u77 77) u116 116),Z2202,Z2202⟩,Z3339⟩,⟨⟨Z353,Z5258,Z353,Z353⟩,⟨(R u96 Z1546 96),Z7002,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),Z7747,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3619⟩,⟨⟨Z671,Z5994,Z671,Z671⟩,⟨Z1760,(R (R Z7160 u52 52) u116 116),Z1760,Z1760⟩,(R u113 Z2556 113),Z3884⟩,⟨⟨Z992,(R (R (R Z6328 u52 52) u77 77) u116 116),Z992,Z992⟩,⟨Z1972,Z7310,Z1972,Z1972⟩,Z3081,Z4761⟩⟩,⟨⟨⟨(R Z165 u2 2),Z5108,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1360,Z6846,Z1360,Z1360⟩,⟨Z2233,Z7532,Z2233,Z2233⟩,Z3420⟩,⟨⟨Z475,Z5293,Z475,Z475⟩,⟨(R u32 Z1580 32),(R Z7043 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2388 112),(R (R Z7785 u52 52) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3675⟩,⟨⟨Z739,Z6106,Z739,Z739⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R (R (R Z7196 u52 52) u74 74) u77 77) u116 116),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u118 (R Z2781 u117 117) 118),Z4164⟩,⟨⟨(R u21 Z1044 21),Z6446,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2025,Z7361,Z2025,Z2025⟩,(R (R Z3153 u117 117) u121 121),Z4861⟩⟩,⟨⟨⟨Z263,Z5146,Z263,Z263⟩,⟨(R u32 Z1425 32),(R Z6886 u77 77),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),Z7588,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3455⟩,⟨⟨(R Z534 u9 9),Z5511,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1632 32),(R Z7074 u77 77),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2433 112),(R (R Z7842 u52 52) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3760⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6180 u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1868 u116 116),(R Z7249 u74 74),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u119 (R u118 Z2870 118) 119),Z4376⟩,⟨⟨Z1148,(R (R Z6608 u52 52) u116 116),Z1148,Z1148⟩,⟨(R u112 Z2074 112),Z7397,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3207,Z4921⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z5030,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u96 Z1232 96),(R (R Z6742 u52 52) u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2167,(R Z7453 u77 77),Z2167,Z2167⟩,Z3317⟩,⟨⟨Z309,Z5211,Z309,Z309⟩,⟨(R u89 Z1505 89),(R (R Z6953 u52 52) u116 116),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2329,(R (R Z7620 u52 52) u116 116),Z2329,Z2329⟩,Z3522⟩,⟨⟨Z600,Z5879,Z600,Z600⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7136,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u112 Z2479 112),Z3869⟩,⟨⟨Z942,Z6286,Z942,Z942⟩,⟨Z1942,(R Z7290 u74 74),Z1942,Z1942⟩,(R u51 Z3016 51),Z4688⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5078,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,Z6776,Z1307,Z1307⟩,⟨Z2209,Z7493,Z2209,Z2209⟩,Z3378⟩,⟨⟨Z379,Z5264,Z379,Z379⟩,⟨(R u96 Z1556 96),Z7008,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),(R (R Z7756 u52 52) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3637⟩,⟨⟨Z679,Z6018,Z679,Z679⟩,⟨Z1765,(R (R Z7173 u74 74) u77 77),Z1765,Z1765⟩,(R u51 (R u49 Z2590 49) 51),Z4032⟩,⟨⟨(R Z1014 u52 52),Z6350,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1999,(R (R Z7314 u52 52) u116 116),Z1999,Z1999⟩,(R Z3104 u116 116),Z4774⟩⟩,⟨⟨⟨Z187,Z5127,Z187,Z187⟩,⟨Z1394,Z6854,Z1394,Z1394⟩,⟨Z2237,Z7539,Z2237,Z2237⟩,Z3433⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5305,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1600 96),(R (R (R Z7047 u52 52) u74 74) u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),Z7796,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3697⟩,⟨⟨Z767,Z6130,Z767,Z767⟩,⟨Z1822,(R Z7206 u74 74),Z1822,Z1822⟩,(R u118 (R Z2785 u117 117) 118),Z4200⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R Z6548 u52 52) u116 116),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u48 Z2041 48),Z7369,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3158,Z4866⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5158,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1440 96),(R Z6901 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2275 112),Z7594,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3463⟩,⟨⟨Z550,Z5625,Z550,Z550⟩,⟨(R u96 Z1643 96),(R Z7080 u77 77),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2437 112),Z3764⟩,⟨⟨Z883,(R Z6194 u74 74),Z883,Z883⟩,⟨Z1873,(R Z7256 u74 74),Z1873,Z1873⟩,(R (R Z2967 u50 50) u57 57),Z4448⟩,⟨⟨Z1180,Z6646,Z1180,Z1180⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7404 u77 77),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R Z3235 u55 55),Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5063,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1241 96),(R Z6755 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2179,(R Z7459 u77 77),Z2179,Z2179⟩,Z3323⟩,⟨⟨(R Z322 u5 5),Z5230,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u32 Z1521 32),(R (R Z6965 u52 52) u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2338,Z7734,Z2338,Z2338⟩,Z3536⟩,⟨⟨Z621,Z5954,Z621,Z621⟩,⟨Z1723,Z7143,Z1723,Z1723⟩,(R u112 Z2484 112),Z3874⟩,⟨⟨(R Z957 u17 17),(R Z6298 u77 77),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u118 Z1956 118),(R Z7294 u77 77),(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3035,Z4741⟩⟩,⟨⟨⟨Z149,Z5093,Z149,Z149⟩,⟨(R u89 Z1335 89),Z6797,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2223,Z7499,Z2223,Z2223⟩,Z3393⟩,⟨⟨Z403,Z5270,Z403,Z403⟩,⟨(R u96 Z1560 96),(R (R Z7016 u52 52) u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),Z7769,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3651⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z6050,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u51 Z1773 51),(R Z7180 u74 74),(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u118 Z2773 118),Z4084⟩,⟨⟨Z1021,(R (R Z6378 u52 52) u116 116),Z1021,Z1021⟩,⟨(R u119 Z2009 119),Z7323,(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3115,Z4803⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5133,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u89 Z1400 89),Z6860,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2241,Z7545,Z2241,Z2241⟩,Z3439⟩,⟨⟨Z519,Z5357,Z519,Z519⟩,⟨(R u96 Z1604 96),Z7058,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2407 48),(R (R Z7805 u52 52) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3704⟩,⟨⟨(R Z773 u77 77),Z6142,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1845,(R Z7213 u74 74),Z1845,Z1845⟩,(R u119 Z2833 119),Z4220⟩,⟨⟨Z1133,Z6574,Z1133,Z1133⟩,⟨(R u112 Z2058 112),Z7376,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3181,Z4906⟩⟩,⟨⟨⟨Z287,Z5172,Z287,Z287⟩,⟨(R u96 Z1450 96),(R Z6915 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2285 112),(R (R Z7599 u52 52) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3491⟩,⟨⟨(R Z560 u67 67),Z5666,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1647 96),Z7088,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u48 Z2461 48),Z3831⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z6210 u52 52) u74 74) u116 116),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1899,(R Z7263 u74 74),Z1899,Z1899⟩,Z2984,Z4536⟩,⟨⟨(R u119 Z1192 119),(R (R Z6668 u52 52) u116 116),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2110,(R Z7413 u77 77),Z2110,Z2110⟩,(R u119 Z3254 119),Z4946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5067,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1247 96),(R Z6762 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2187 u74 74),(R (R (R Z7468 u52 52) u77 77) u116 116),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3328⟩,⟨⟨(R Z348 u67 67),Z5246,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1532 32),Z6994,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2345 u77 77),Z7741,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3615⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z5970 u77 77),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7152 u52 52) u116 116),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R (R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117) u121 121),Z3878⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6322 u77 77),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u118 Z1960 118),(R (R (R Z7301 u52 52) u77 77) u116 116),(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R (R Z3049 u115 115) u121 121),Z4754⟩⟩,⟨⟨⟨Z161,Z5104,Z161,Z161⟩,⟨(R u89 Z1342 89),Z6815,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2229,(R (R Z7525 u52 52) u116 116),Z2229,Z2229⟩,Z3399⟩,⟨⟨(R u65 Z447 65),Z5277,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1575 32),(R (R Z7026 u52 52) u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2378 112),Z7775,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3666⟩,⟨⟨Z735,(R (R Z6078 u52 52) u116 116),Z735,Z735⟩,⟨(R u51 Z1785 51),(R Z7186 u74 74),(R u51 Z1785 51),(R u51 Z1785 51)⟩,(R u118 Z2777 118),Z4124⟩,⟨⟨Z1036,Z6414,Z1036,Z1036⟩,⟨(R u119 Z2019 119),Z7353,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3134,Z4831⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z5141,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1405,(R (R Z6871 u52 52) u116 116),Z1405,Z1405⟩,⟨(R u48 Z2253 48),(R (R Z7554 u52 52) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3449⟩,⟨⟨Z529,Z5422,Z529,Z529⟩,⟨(R u96 Z1608 96),(R Z7068 u77 77),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2429 112),(R (R Z7820 u52 52) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3721⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6166,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1853,(R Z7220 u74 74),Z1853,Z1853⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z4248⟩,⟨⟨(R u118 Z1139 118),Z6590,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u112 Z2067 112),(R (R Z7386 u52 52) u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3190,Z4912⟩⟩,⟨⟨⟨Z295,Z5183,Z295,Z295⟩,⟨(R u96 Z1457 96),Z6925,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2306,Z7605,Z2306,Z2306⟩,Z3500⟩,⟨⟨Z565,Z5727,Z565,Z565⟩,⟨(R u96 Z1651 96),Z7100,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u48 Z2471 48),Z3848⟩,⟨⟨Z926,(R Z6230 u74 74),Z926,Z926⟩,⟨(R Z1920 u117 117),(R Z7269 u74 74),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2988,Z4604⟩,⟨⟨(R u32 Z1203 32),Z6722,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2135 u121 121),(R (R (R Z7417 u52 52) u77 77) u116 116),(R Z2135 u121 121),(R Z2135 u121 121)⟩,(R u48 (R u32 Z3274 32) 48),Z4992⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22191 ok22191)
