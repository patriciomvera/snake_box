import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s38638 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522881) (lf 1108019656671526926) (lf 90117)) (node (lf 516143) (lf 8043537106642709839900) (lf 516143) (lf 516143)) (node (lf 1053962173398221003) (lf 7600959373956556062766) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16577798375) (lf 747686059164614682) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435957261) (lf 8043483056850111528976) (lf 7453367395972985421850) (lf 5435957261)) (node (lf 1499191) (lf 7895963155152276619294) (lf 1499191) (lf 1499191)) (node (lf 7583965201) (lf 7896134305132256542774) (lf 7583965201) (lf 7583965201)) (node (lf 132507057856721) (lf 1157552659529269298) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 119859250954395) (lf 9371927853336512643088) (lf 9224480012531250675748) (lf 119859250954395)) (node (lf 138001394393267) (lf 9298275992726942973982) (lf 138001394393267) (lf 138001394393267)) (node (lf 135804116164759) (lf 9150512914241415659596) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440393817) (lf 6051225687487578062860) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3087335463) (lf 7379508360984463310872) (lf 9076743951245441122378) (lf 3087335463)) (node (lf 96718788214909369626001440) (lf 9371927866530652176424) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 1157515273583230988) (lf 6241820749) (lf 6241820749)) (node (lf 8523800671) (lf 1107967979624251406) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 2751668241) (lf 3473761) (lf 9076536757075279380502) (lf 2751668241)) (node (lf 3288670225) (lf 7379517370382741323804) (lf 3288670225) (lf 3288670225)) (node (lf 100344827939109294114947084) (lf 8855392014166615818286) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915945) (lf 1044923634571608090) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14228553884) (lf 7600815242275805528080) (lf 9076743924857162055706) (lf 14228553884)) (node (lf 105015642841255) (lf 9297942726354516951070) (lf 105015642841255) (lf 105015642841255)) (node (lf 6040502355) (lf 7527172404258653405242) (lf 6040502355) (lf 6040502355)) (node (lf 9224480056519836713138) (lf 1126007669787672644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302559) (lf 6420178589958019465240) (lf 8560199068592405823526) (lf 1302559)) (node (lf 8389107771) (lf 7379508369780556333096) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 9298122896727891165262) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 9076536751577721241612) (lf 2056315) (lf 2056315))) (node (node (lf 7046766629) (lf 8043618169236979400728) (lf 7046766629) (lf 7046766629)) (node (lf 9445588753034933305504) (lf 7379535393577343860780) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 88520752545806) (lf 1826911) (lf 1826911)) (node (lf 2105599) (lf 909817289648668686) (lf 2105599) (lf 2105599)))) (node (node (node (lf 614411) (lf 3375485) (lf 8707745990788493377558) (lf 614411)) (node (lf 3892740147) (lf 9150485866255372320796) (lf 3892740147) (lf 3892740147)) (node (lf 130305886822541) (lf 9372080992216517935150) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 1157536165915082788) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12282224791) (lf 6862999522521609830416) (lf 9076545771971115532324) (lf 12282224791)) (node (lf 1515577) (lf 9297996769550045495326) (lf 1515577) (lf 1515577)) (node (lf 12544308438262711230546) (lf 8855401027962940342330) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104664330421) (lf 1108013062487457896) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 122608365592731) (lf 6641584554839210524696) (lf 8707746006181656166450) (lf 122608365592731)) (node (lf 16980091037) (lf 7896044225443127574568) (lf 16980091037) (lf 16980091037)) (node (lf 52232909905995) (lf 9372026969911710318676) (lf 52232909905995) (lf 52232909905995)) (node (lf 138004481663163) (lf 9076599801972504543244) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 3959808045) (lf 9150512885654113337368) (lf 3959808045) (lf 3959808045)) (node (lf 5772001352) (lf 9371873825534146887724) (lf 5772001352) (lf 5772001352)) (node (lf 17114587351) (lf 111059332055054) (lf 17114587351) (lf 17114587351)) (node (lf 3408153) (lf 882803388063301646) (lf 3408153) (lf 3408153)))) (node (node (node (lf 94568470151309) (lf 6420151563962208682000) (lf 9076536759274302636058) (lf 94568470151309)) (node (lf 11363716799950966136868) (lf 9150566931048665137180) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6375989263) (lf 9150666023434607001652) (lf 6375989263) (lf 6375989263)) (node (lf 1080994218401956012) (lf 945847192018108454) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 50029725442059) (lf 8043681215233716191248) (lf 8560199067492894195748) (lf 50029725442059)) (node (lf 16711622837) (lf 9371873817837565493278) (lf 16711622837) (lf 16711622837)) (node (lf 9003002018649834406084) (lf 9298086864632337252424) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204444672183) (lf 747674506507698188) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1351717) (lf 7600833261072361553944) (lf 8707773037675025088580) (lf 1351717)) (node (lf 17114325179) (lf 7822347321140702724136) (lf 17114325179) (lf 17114325179)) (node (lf 122610245001371) (lf 9372081032898448162936) (lf 122610245001371) (lf 122610245001371)) (node (lf 114852675792889672658419772) (lf 9076842996352382992396) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103915460010125) (lf 6715326497336932417564) (lf 103915460010125) (lf 103915460010125)) (node (lf 127557845983428) (lf 7600878309163263246382) (lf 127557845983428) (lf 127557845983428)) (node (lf 2105567) (lf 801729254424723478) (lf 2105567) (lf 2105567)) (node (lf 3440941) (lf 1044946171204288526) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 565253) (lf 3490125) (lf 6567734527049943171094) (lf 565253)) (node (lf 104465417232550) (lf 7379472334386467536924) (lf 104465417232550) (lf 104465417232550)) (node (lf 128657491869899) (lf 8855337970971087274030) (lf 128657491869899) (lf 128657491869899)) (node (lf 1908841) (lf 801729254693158938) (lf 1908841) (lf 1908841))) (node (node (lf 96767761850508) (lf 6198817656675055681552) (lf 9002893898167406329882) (lf 96767761850508)) (node (lf 34638307680279) (lf 9297915704756752678942) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027448465) (lf 7896161326730020814902) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011328954544) (lf 1125997774183022642) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 10478020867438799962124) (lf 9372080975723843518480) (lf 8560090982201348735014) (lf 10478020867438799962124)) (node (lf 138001528610971) (lf 7600833269868454576168) (lf 138001528610971) (lf 138001528610971)) (node (lf 9076798002144061571222) (lf 9371900864724097204300) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950943320) (lf 7453178237092054122508) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 11745435815) (lf 7379517368183718068248) (lf 9224416983027188301898) (lf 11745435815)) (node (lf 1564833) (lf 9372080988917983051816) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 1157522970164740108) (lf 6241755165) (lf 6241755165)) (node (lf 140204578693311) (lf 801725399422943246) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 39584029343748) (lf 3375473) (lf 7748380190965030502422) (lf 39584029343748)) (node (lf 11879702697) (lf 8855256896282189807644) (lf 11879702697) (lf 11879702697)) (node (lf 114912724082829) (lf 8855401021365870575662) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789159081) (lf 1098966830100152346) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 47830836387863) (lf 7527046280379342618640) (lf 9076843004048964386842) (lf 47830836387863)) (node (lf 135801968418983) (lf 8043591150937750011934) (lf 135801968418983) (lf 135801968418983)) (node (lf 119861130461395) (lf 8855337977568157040698) (lf 119861130461395) (lf 119861130461395)) (node (lf 66528305913909) (lf 1157552661139882058) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 34636696870927) (lf 7379409281792660979736) (lf 9224281855247157641254) (lf 34636696870927)) (node (lf 4094009373) (lf 8043591156435308150824) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 9298239990318203011150) (lf 16711885015) (lf 16711885015)) (node (lf 69827243499579) (lf 7453232280287582666764) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 101716168335525) (lf 7896107267041817853976) (lf 101716168335525) (lf 101716168335525)) (node (lf 46184589230149) (lf 9371783753541599313964) (lf 46184589230149) (lf 46184589230149)) (node (lf 6376087583) (lf 90162369667086) (lf 6376087583) (lf 6376087583)) (node (lf 3416479) (lf 1098968476816801806) (lf 3416479) (lf 3416479)))) (node (node (node (lf 15944059559941) (lf 3473789) (lf 7748542320551616135190) (lf 15944059559941)) (node (lf 133603213615283) (lf 7822347314543632957468) (lf 133603213615283) (lf 133603213615283)) (node (lf 8707854109071898132620) (lf 9371783757939645825076) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68177238007884) (lf 1157554857613033508) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 963870386419859607) (lf 9371765723749927010320) (lf 7748434241857140441124) (lf 963870386419859607)) (node (lf 8120639543) (lf 7822320294045380313118) (lf 8120639543) (lf 8120639543)) (node (lf 14564368595) (lf 9298140900131284402234) (lf 14564368595) (lf 14564368595)) (node (lf 1135041812513849524) (lf 1157559260491448428) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 8191210140627843104918) (lf 7527028270378879615000) (lf 7748542335944778924082) (lf 8191210140627843104918)) (node (lf 4228341807) (lf 9371783751342576058408) (lf 4228341807) (lf 4228341807)) (node (lf 67626072694811) (lf 9298239994716249522262) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372081034554964132026) (lf 8560172032700990390284) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 3892690988) (lf 9371900836136794882072) (lf 3892690988) (lf 3892690988)) (node (lf 704590) (lf 9150666019036560490540) (lf 704590) (lf 704590)) (node (lf 17114587295) (lf 127554154201102) (lf 17114587295) (lf 17114587295)) (node (lf 3375389) (lf 1062947375842476046) (lf 3375389) (lf 3375389)))) (node (node (node (lf 918828892453732493) (lf 7600743184681767469072) (lf 7748380193164053757978) (lf 918828892453732493)) (node (lf 12685058227) (lf 9372026939125384740892) (lf 12685058227) (lf 12685058227)) (node (lf 122059751022794) (lf 7379535399074901999670) (lf 122059751022794) (lf 122059751022794)) (node (lf 8523751471) (lf 1157559255793827878) (lf 8523751471) (lf 8523751471))) (node (node (lf 50031738740763) (lf 7896125277042280857616) (lf 8560235096289913225252) (lf 50031738740763)) (node (lf 1531963) (lf 9298113863140357341214) (lf 1531963) (lf 1531963)) (node (lf 6376054867) (lf 9298113886230101524552) (lf 6376054867) (lf 6376054867)) (node (lf 135805995245751) (lf 945832893064790028) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 24191940468740) (lf 6862972505321892069400) (lf 8560235113882099269700) (lf 24191940468740)) (node (lf 12819226783) (lf 9298086847040151207976) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855771) (lf 141302814277665) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245805) (lf 9224470992137856385036) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 846773498580074636) (lf 7600770212876601507868) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 50033081294923) (lf 9150404811357684154414) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105565) (lf 1157536164975558678) (lf 2105565) (lf 2105565)) (node (lf 3424565) (lf 1126010965704917006) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1368215) (lf 3490133) (lf 9224065673668950442006) (lf 1368215)) (node (lf 12752117926) (lf 9371720694350722990108) (lf 12752117926) (lf 12752117926)) (node (lf 59928551710789) (lf 9298077843139431333934) (lf 59928551710789) (lf 59928551710789)) (node (lf 66527500509225) (lf 882790198017556506) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 936845490254913676) (lf 7526983229984559317008) (lf 8560199061995336056858) (lf 936845490254913676)) (node (lf 65425170161687) (lf 8043555122140730982430) (lf 65425170161687) (lf 65425170161687)) (node (lf 16174948553) (lf 8855401025763917086774) (lf 16174948553) (lf 16174948553)) (node (lf 16443662547) (lf 945863684692525124) (lf 16443662547) (lf 16443662547))) (node (node (lf 10478164998020239958028) (lf 6715317487938654404632) (lf 7453367402570055188518) (lf 10478164998020239958028)) (node (lf 9224227824150620029082) (lf 7379481348182792060968) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777753) (lf 9150666036628746534988) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 6125057699778824273932) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 15503532199) (lf 7896026202248525037592) (lf 15503532199) (lf 15503532199)) (node (lf 1548449) (lf 8855220876281263800364) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 945844441829752844) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099733975230) (lf 1044919782924828686) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1812045835) (lf 3482023) (lf 7453286328980669349910) (lf 1812045835)) (node (lf 16174686381) (lf 7896044218846057807900) (lf 16174686381) (lf 16174686381)) (node (lf 130306960629963) (lf 8855419035764380090414) (lf 130306960629963) (lf 130306960629963)) (node (lf 1080992019110232232) (lf 1125988427864424474) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 47282624069655) (lf 9297933711458680799248) (lf 9224480007033692536858) (lf 47282624069655)) (node (lf 135802505322647) (lf 8043600158137004769310) (lf 135802505322647) (lf 135802505322647)) (node (lf 1744981) (lf 8043699252721969889338) (lf 1744981) (lf 1744981)) (node (lf 65978550091828) (lf 1157562556744679498) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 52228882882575) (lf 7895918115857467949080) (lf 9224317884044176670758) (lf 52228882882575)) (node (lf 12685107373) (lf 7896026211044618059816) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 8043744303011894837332) (lf 14564368537) (lf 14564368537)) (node (lf 69277487677498) (lf 9002758782482003574796) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 128104984289445) (lf 9298059816646293913624) (lf 128104984289445) (lf 128104984289445)) (node (lf 46184589205508) (lf 9150485875051465343020) (lf 46184589205508) (lf 46184589205508)) (node (lf 8523604047) (lf 91270269943822) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 882796790993436686) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42334217707533) (lf 3383707) (lf 6125057707475405668378) (lf 42334217707533)) (node (lf 133053390684339) (lf 7896161312436369653788) (lf 133053390684339) (lf 133053390684339)) (node (lf 663631) (lf 8043681235024925491252) (lf 663631) (lf 663631)) (node (lf 132507057873069) (lf 1157562554194542628) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12416393367) (lf 7896044212248988041232) (lf 9224173767756588924964) (lf 12416393367)) (node (lf 8120639529) (lf 9150485867354883948574) (lf 8120639529) (lf 8120639529)) (node (lf 14295916741) (lf 9372026955618059157562) (lf 14295916741) (lf 14295916741)) (node (lf 69827109511223) (lf 1157562559026380908) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 270367) (lf 8043537104443686584344) (lf 9076707909254282559538) (lf 270367)) (node (lf 4228309023) (lf 7896107275837910876200) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608357357895706) (lf 9372081014206750490710) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084845) (lf 7748542315054057996300) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1417261) (lf 9298140881439586730008) (lf 1417261) (lf 1417261)) (node (lf 729161) (lf 9372080991117006307372) (lf 729161) (lf 729161)) (node (lf 778321) (lf 141303619682318) (lf 778321) (lf 778321)) (node (lf 3490077) (lf 909834881834975246) (lf 3490077) (lf 3490077)))) (node (node (node (lf 43433863667727) (lf 6346382602065745772560) (lf 9076545766473557393434) (lf 43433863667727)) (node (lf 12416622757) (lf 6420223629252828135454) (lf 12416622757) (lf 12416622757)) (node (lf 5436465229) (lf 7822320307239519846454) (lf 5436465229) (lf 5436465229)) (node (lf 8456634414) (lf 1157562554328760358) (lf 8456634414) (lf 8456634414))) (node (node (lf 405355854314037258) (lf 9371873810140984098832) (lf 9224317882944665042980) (lf 405355854314037258)) (node (lf 4228341787) (lf 9298122870339612098590) (lf 4228341787) (lf 4228341787)) (node (lf 65426781003799) (lf 9150548940839411433544) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372063017957968363734) (lf 1107962482066046988) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 98967590600869) (lf 7822203197156533583896) (lf 9076843027138708570180) (lf 98967590600869)) (node (lf 516157) (lf 9298113868637915480104) (lf 516157) (lf 516157)) (node (lf 9224371956933029675162) (lf 88520081391628) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131228) (lf 747680004065902606) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1062952877763625100) (lf 8855148809891132719132) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 49483258363979) (lf 7600896323561772761134) (lf 49483258363979) (lf 49483258363979)) (node (lf 1777825) (lf 1157554856673509398) (lf 1777825) (lf 1777825)) (node (lf 3359035) (lf 1108000964973576206) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 4899086341) (lf 3539291) (lf 7748371183765775745046) (lf 4899086341)) (node (lf 3288719377) (lf 7895990175650529263644) (lf 3288719377) (lf 3288719377)) (node (lf 59929625468997) (lf 8855364992568851546158) (lf 59929625468997) (lf 59929625468997)) (node (lf 65977744687144) (lf 945840589646340122) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 14295670941) (lf 8855148803294062952464) (lf 9224281848650087874586) (lf 14295670941)) (node (lf 93696104730989123407757334) (lf 7600842271570151194654) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 50033618231379) (lf 9372026953419035902006) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 1157554859760517188) (lf 16577880243) (lf 16577880243))) (node (node (lf 121506572230797) (lf 7895909108658213191704) (lf 9002893904764476096550) (lf 121506572230797)) (node (lf 1548349) (lf 9150368779262130241576) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 9372081008709192351820) (lf 5973385289) (lf 5973385289)) (node (lf 136905641238745) (lf 7748371178268217606156) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1384489) (lf 9371765728147973521432) (lf 1384489) (lf 1384489)) (node (lf 2105529) (lf 9297969755648862617644) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 1157559254048997388) (lf 14832803997) (lf 14832803997)) (node (lf 1056895) (lf 1125984577425457166) (lf 1056895) (lf 1056895)))) (node (node (node (lf 122891) (lf 3424633) (lf 9224173760060007530518) (lf 122891)) (node (lf 1466419) (lf 7600959364060951412764) (lf 1466419) (lf 1466419)) (node (lf 114912724033677) (lf 9298239972726016966702) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 1157522971775352868) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171548823) (lf 7527055287578597376016) (lf 7748380198661611896868) (lf 118208171548823)) (node (lf 9076653869361651925142) (lf 7527109338470707314718) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135158341) (lf 7896161328929044070458) (lf 64327135158341) (lf 64327135158341)) (node (lf 134706483601589) (lf 1157560358258262098) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 86441664369572614550798350) (lf 9297870665461944008728) (lf 9224471006431507546150) (lf 86441664369572614550798350)) (node (lf 12685058205) (lf 9371765736944066543656) (lf 12685058205) (lf 12685058205)) (node (lf 9150562459341049888920) (lf 9371909876321398472788) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139105067032763) (lf 7453286323483111211020) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1044931881915957412) (lf 7822347312344609701912) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13691846853) (lf 9298077842039919706156) (lf 13691846853) (lf 13691846853)) (node (lf 14967070927) (lf 107762944606222) (lf 14967070927) (lf 14967070927)) (node (lf 3440913) (lf 1062940778772611086) (lf 3440913) (lf 3440913)))) (node (node (node (lf 95118293082253) (lf 3539327) (lf 7748371185964799000602) (lf 95118293082253)) (node (lf 64324987412517) (lf 8855401011470265925660) (lf 64324987412517) (lf 64324987412517)) (node (lf 5302214671) (lf 9371873829932193398836) (lf 5302214671) (lf 5302214671)) (node (lf 132507057627309) (lf 909818389160312865) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 17044376608779) (lf 9297996761853464100880) (lf 9002893903664964468772) (lf 17044376608779)) (node (lf 12416639129) (lf 7896134291938117009438) (lf 12416639129) (lf 12416639129)) (node (lf 16443449557) (lf 9150503904843137646664) (lf 16443449557) (lf 16443449557)) (node (lf 65978684325942) (lf 1157562559697469558) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 1319071) (lf 9371702677753190219800) (lf 9076743938051301589042) (lf 1319071)) (node (lf 8523341855) (lf 9298059825442386935848) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066955) (lf 9372063002007264231514) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727329366109) (lf 9224281840953506480140) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 90673421238059478307602444) (lf 9372080980121890029592) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107668906181) (lf 9297969756748374245422) (lf 128107668906181) (lf 128107668906181)) (node (lf 106390194915959185433296928) (lf 725164212468531222) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440927) (lf 1098986069003108366) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1140973581) (lf 6862891436130552741904) (lf 7748434236359582302234) (lf 1140973581)) (node (lf 134702859460773) (lf 7379454321087469649950) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965261) (lf 9298059833138968330294) (lf 7583965261) (lf 7583965261)) (node (lf 7584194665) (lf 1157536166854606898) (lf 7584194665) (lf 7584194665))) (node (node (lf 120409073901723) (lf 9371900831738748370960) (lf 9076861023945032040484) (lf 120409073901723)) (node (lf 67623924949019) (lf 9298140884738121613342) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804250415315) (lf 9372026963314640552008) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372063017957162926262) (lf 7231799293808627335180) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12081004709) (lf 9150368770466037219352) (lf 9224434994127162933316) (lf 12081004709)) (node (lf 499745) (lf 9150548923247225389096) (lf 499745) (lf 499745)) (node (lf 1810525) (lf 725164211797442572) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 945838390622994446) (lf 2089087) (lf 2089087))) (node (node (lf 3288719399) (lf 6715371533333206204444) (lf 3288719399) (lf 3288719399)) (node (lf 120410416455883) (lf 9150422825756193669166) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925351) (lf 1157562553255018518) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 1126027458379579406) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 81924) (lf 3547567) (lf 1126034055449444366) (lf 81924)) (node (lf 385039) (lf 9297915703657241051164) (lf 385039) (lf 385039)) (node (lf 119860593524939) (lf 7822320302841473335342) (lf 119860593524939) (lf 119860593524939)) (node (lf 15638257831) (lf 747682209196195866) (lf 15638257831) (lf 15638257831))) (node (node (lf 5436219409) (lf 8855139796094808195088) (lf 7748515301152875118618) (lf 5436219409)) (node (lf 31339772796967) (lf 8043537107742221467678) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027448525) (lf 9150512902146787754038) (lf 14027448525) (lf 14027448525)) (node (lf 132507057856689) (lf 1157554858552557618) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 119859250970779) (lf 9298239956233342550032) (lf 7231925408891845099558) (lf 119859250970779)) (node (lf 138001394393243) (lf 9372062969021915398174) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804653068439) (lf 9298086866831360507980) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528440393785) (lf 6125012663782550487052) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3624206375) (lf 7600869289869380583448) (lf 9224317903835385970762) (lf 3624206375)) (node (lf 1564861) (lf 9298239969427482083368) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 747686058225090572) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634616894) (lf 1125982378402168846) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4899151889) (lf 3490145) (lf 9224110709665224228886) (lf 4899151889)) (node (lf 7583703081) (lf 7822239228152575868956) (lf 7583703081) (lf 7583703081)) (node (lf 100344827939109294114897932) (lf 9150539919346505515054) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108608430249) (lf 1157552657918656538) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 116560313417880) (lf 8855193839290336739344) (lf 9224317877447106904090) (lf 116560313417880)) (node (lf 105015642841239) (lf 9371729702649489375262) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410953392339) (lf 7822320309438543102010) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 1157562556342026308) (lf 2007157) (lf 2007157))) (node (node (lf 17044242358287) (lf 6641539518842936737816) (lf 8707773021182350671910) (lf 17044242358287)) (node (lf 4094074925) (lf 7600869298665473605672) (lf 4094074925) (lf 4094074925)) (node (lf 8120901657) (lf 9371909873022863589454) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979483) (lf 9224110704167666089996) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7046832169) (lf 8855274908481676066840) (lf 7046832169) (lf 7046832169)) (node (lf 1613893) (lf 7527109346167288709164) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 141297310679054) (lf 6376087639) (lf 6376087639)) (node (lf 2105597) (lf 945846087204503566) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1155085) (lf 3391869) (lf 9002893895968383074326) (lf 1155085)) (node (lf 3892756531) (lf 9371846795140289593372) (lf 3892756531) (lf 3892756531)) (node (lf 130306960629901) (lf 7379517383576880857140) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930605) (lf 1157540563961659428) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14429708439) (lf 9371756716550672252944) (lf 9224119724561060380708) (lf 14429708439)) (node (lf 3825655861) (lf 9371783745845017919518) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262509879364) (lf 9371909862027747311674) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1135043461982863572) (lf 1157560359734657128) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 122608365592727) (lf 6715371531134182948888) (lf 9002893911361545863218) (lf 122608365592727)) (node (lf 9298010295745849426076) (lf 8043618178033072422952) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626341195859) (lf 9372062998708729348180) (lf 67626341195859) (lf 67626341195859)) (node (lf 9372081034555501134042) (lf 9224173754562449391628) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 3154485259) (lf 9298086838244058185752) (lf 3154485259) (lf 3154485259)) (node (lf 5772001352) (lf 8855419034664868462636) (lf 5772001352) (lf 5772001352)) (node (lf 14967038111) (lf 141300800765966) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 909824986230177806) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112160656195725) (lf 6715299469142098378768) (lf 9224110711864247484442) (lf 112160656195725)) (node (lf 101716973740197) (lf 9298140883638609985564) (lf 101716973740197) (lf 101716973740197)) (node (lf 122059751022794) (lf 9298239976024551850036) (lf 122059751022794) (lf 122059751022794)) (node (lf 1135037413930401964) (lf 1157540564095877158) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 50031738724379) (lf 8855337954478412857360) (lf 8707773020082839044132) (lf 50031738724379)) (node (lf 12416524441) (lf 7896161313535881281566) (lf 12416524441) (lf 12416524441)) (node (lf 1761367) (lf 9371873840927309676616) (lf 1761367) (lf 1761367)) (node (lf 136905775440087) (lf 801717702841450508) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 29139809902597) (lf 7895981166252251250712) (lf 9002920942854914785348) (lf 29139809902597)) (node (lf 12819292335) (lf 7896134297435675148328) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356763) (lf 88520082333708) (lf 138003676356763) (lf 138003676356763)) (node (lf 114852675792889672658288700) (lf 9224416948942327840780) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 130304812884133) (lf 6862900449926877265948) (lf 130304812884133) (lf 130304812884133)) (node (lf 127557846040777) (lf 7822239238048180518958) (lf 127557846040777) (lf 127557846040777)) (node (lf 1826977) (lf 882794047717539862) (lf 1826977) (lf 1826977)) (node (lf 3457325) (lf 1062960569982205966) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 2483134469) (lf 3391829) (lf 7231817313704694988822) (lf 2483134469)) (node (lf 11812593830) (lf 7527046286976412385308) (lf 11812593830) (lf 11812593830)) (node (lf 1679437) (lf 9150485876150976970798) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 801725404724740122) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 114359947894924) (lf 6346391609265000529936) (lf 9076680874462378754074) (lf 114359947894924)) (node (lf 30239992635415) (lf 6862963501421172195358) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027432137) (lf 8855392018564662329398) (lf 14027432137) (lf 14027432137)) (node (lf 9445818463007429755056) (lf 1157562555134066738) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10478164982626875817996) (lf 5829873772398985314328) (lf 8707664934791293583398) (lf 10478164982626875817996)) (node (lf 138001260109979) (lf 6641611585233067819048) (lf 138001260109979) (lf 138001260109979)) (node (lf 1108004270019068054) (lf 8855419052257054507084) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 113643749955258445950943288) (lf 7748326142271943819276) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 127005338443943) (lf 7527091320773662916632) (lf 9003074068540780544074) (lf 127005338443943)) (node (lf 2105535) (lf 6862972516317008347180) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 882794047046451212) (lf 8389369885) (lf 8389369885)) (node (lf 140204310257855) (lf 882790193923571726) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 39585103085572) (lf 3408241) (lf 8707610882799672016918) (lf 39585103085572)) (node (lf 16174686383) (lf 9371765730346996776988) (lf 16174686383) (lf 16174686383)) (node (lf 121509793849541) (lf 9150548926545760272430) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835670185) (lf 1157559254988521498) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 47832447000599) (lf 7600833256674315042832) (lf 9076861018447473901594) (lf 47832447000599)) (node (lf 135801968418967) (lf 7379517371482252951582) (lf 135801968418967) (lf 135801968418967)) (node (lf 133055269994707) (lf 9150485882748046737466) (lf 133055269994707) (lf 133055269994707)) (node (lf 68727329169461) (lf 1157554860163170378) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 52228882915343) (lf 7526983234382605828120) (lf 8707809049979369701414) (lf 52228882915343)) (node (lf 8389107757) (lf 7379517376979811090472) (lf 8389107757) (lf 8389107757)) (node (lf 14564384921) (lf 9372026966613175435342) (lf 14564384921) (lf 14564384921)) (node (lf 69277555056730) (lf 7748380185467472363532) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 128104447402149) (lf 8043681219631762702360) (lf 128104447402149) (lf 128104447402149)) (node (lf 378344154973380612) (lf 7527172396562072010796) (lf 378344154973380612) (lf 378344154973380612)) (node (lf 6376054863) (lf 90170758299662) (lf 6376054863) (lf 6376054863)) (node (lf 3449251) (lf 1107975676205760526) (lf 3449251) (lf 3449251)))) (node (node (node (lf 24740152582149) (lf 3506557) (lf 8560199059796312801302) (lf 24740152582149)) (node (lf 102266796671155) (lf 7896134290838605381660) (lf 102266796671155) (lf 102266796671155)) (node (lf 8707854109071898083468) (lf 7527172400960118521908) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68177238007852) (lf 1157559255659610148) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 1253401) (lf 7379535378184181071888) (lf 8560090981101837107236) (lf 1253401)) (node (lf 3825639449) (lf 7896107270340352737310) (lf 3825639449) (lf 3825639449)) (node (lf 121510330785989) (lf 9371927876426256826426) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135043461982617780) (lf 1108015261510713452) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 999903581619609754) (lf 7600815246673852039192) (lf 8560199075189475590194) (lf 999903581619609754)) (node (lf 4228341791) (lf 7527172394363048755240) (lf 4228341791) (lf 4228341791)) (node (lf 67626072629275) (lf 9372026971011221946454) (lf 67626072629275) (lf 67626072629275)) (node (lf 9298289549712696230074) (lf 9002893890470824935436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3087368202) (lf 8043744270026546003992) (lf 3087368202) (lf 3087368202)) (node (lf 1646665) (lf 9298239971626505338924) (lf 1646665) (lf 1646665)) (node (lf 9371950412022486253726) (lf 141302814277646) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3391773) (lf 1098976173398310926) (lf 3391773) (lf 3391773)))) (node (node (node (lf 25840603766799) (lf 7822104113566684741648) (lf 8560036932408750424090) (lf 25840603766799)) (node (lf 12148170917) (lf 9372062967922403770396) (lf 12148170917) (lf 12148170917)) (node (lf 14899871951) (lf 8043618185729653817398) (lf 14899871951) (lf 14899871951)) (node (lf 7583948847) (lf 1107976778603741222) (lf 7583948847) (lf 7583948847))) (node (node (lf 50031738707979) (lf 9371864802941729341456) (lf 8707809048879858073636) (lf 50031738707979)) (node (lf 4094124083) (lf 9371900839435329765406) (lf 4094124083) (lf 4094124083)) (node (lf 52232641470487) (lf 9371900862525073948744) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204310323383) (lf 1044912086343335948) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 28589986979844) (lf 7379481339386699038744) (lf 8707809066472044118084) (lf 28589986979844)) (node (lf 17114325167) (lf 9371873823335123632168) (lf 17114325167) (lf 17114325167)) (node (lf 138003407790235) (lf 141303082745889) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067180253) (lf 9224479999337111142412) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1062952877965025444) (lf 7822131141761518780444) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 43435877294091) (lf 9297978763947629002798) (lf 43435877294091) (lf 43435877294091)) (node (lf 1810593) (lf 1157540563022135318) (lf 1810593) (lf 1810593)) (node (lf 3359031) (lf 1044950569250865166) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1360022) (lf 3424599) (lf 6125057705276382412822) (lf 1360022)) (node (lf 1450033) (lf 7379481341585722294300) (lf 1450033) (lf 1450033)) (node (lf 42336231399437) (lf 9371864819434403758126) (lf 42336231399437) (lf 42336231399437)) (node (lf 65978214719560) (lf 1157532866709061658) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 12147990681) (lf 7822131135164449013776) (lf 8707773014585280905242) (lf 12147990681)) (node (lf 65424633159703) (lf 9297933719155262193694) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027399313) (lf 9371909859828724056118) (lf 14027399313) (lf 14027399313)) (node (lf 16443662515) (lf 1044942876494856260) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537361549) (lf 6862891440528599253016) (lf 7748515307749944885286) (lf 10537361549)) (node (lf 1126004373065261210) (lf 7822203205952626606120) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401685) (lf 9372026965513663807564) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554793) (lf 6567779557548658819084) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282355879) (lf 8043600154838469885976) (lf 12282355879) (lf 12282355879)) (node (lf 2105533) (lf 9297942734051098345516) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 1157540562351046668) (lf 14832853149) (lf 14832853149)) (node (lf 1153061709118423230) (lf 1062934181702746126) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 106507) (lf 3506545) (lf 7748434234160559046678) (lf 106507)) (node (lf 11879653521) (lf 8043618171436002656284) (lf 11879653521) (lf 11879653521)) (node (lf 121509793849485) (lf 9298140893534214635566) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117020816129196200) (lf 1157562553523453978) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 47282624118807) (lf 9371720687753653223440) (lf 6567788577942053109796) (lf 47282624118807)) (node (lf 135801968320663) (lf 9297978755151535980574) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972369477) (lf 9371864826031473524794) (lf 48933972369477) (lf 48933972369477)) (node (lf 68177573347380) (lf 1157552661676752978) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 52231030431767) (lf 8043492068447412797464) (lf 8707908129171172032550) (lf 52231030431767)) (node (lf 12685107357) (lf 8043600163634562908200) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 8855401042256591503444) (lf 16711885001) (lf 16711885001)) (node (lf 140204713140467) (lf 9076545758776975998988) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 128105521160357) (lf 9371846792941266337816) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111747322053) (lf 9371846803936382615596) (lf 117111747322053) (lf 117111747322053)) (node (lf 6375989279) (lf 141298384551950) (lf 6375989279) (lf 6375989279)) (node (lf 3383707) (lf 909818389160312846) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42334217805837) (lf 3408255) (lf 6567779565245240213530) (lf 42334217805837)) (node (lf 133053390700723) (lf 8043735265026314502172) (lf 133053390700723) (lf 133053390700723)) (node (lf 5436465167) (lf 9371846808334429126708) (lf 5436465167) (lf 5436465167)) (node (lf 139104127639757) (lf 1157522971909570598) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14563877015) (lf 8043618164838932889616) (lf 7453367401470543560740) (lf 14563877015)) (node (lf 8120639513) (lf 9298059819944828796958) (lf 8120639513) (lf 8120639513)) (node (lf 16443416787) (lf 9298276008120105762874) (lf 16443416787) (lf 16443416787)) (node (lf 66528440148023) (lf 1157560360539963508) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 270365) (lf 8855193843688383250456) (lf 9224281861844227407922) (lf 270365)) (node (lf 8523341879) (lf 8043681228427855724584) (lf 8523341879) (lf 8523341879)) (node (lf 121510733439179) (lf 9298239996915272777818) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084797) (lf 8560199054298754662412) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3020201997) (lf 9298239960631389061144) (lf 3020201997) (lf 3020201997)) (node (lf 860233) (lf 7379508373079091216430) (lf 860233) (lf 860233)) (node (lf 761945) (lf 135250735710222) (lf 761945) (lf 761945)) (node (lf 3522845) (lf 945863679390810126) (lf 3522845) (lf 3522845)))) (node (node (node (lf 351306060776202250) (lf 6420169578360718196752) (lf 9224119719063502241818) (lf 351306060776202250)) (node (lf 134702591025317) (lf 6641584558137745408030) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436465225) (lf 7896107283534492270646) (lf 5436465225) (lf 5436465225)) (node (lf 7516831790) (lf 882803394304573490) (lf 7516831790) (lf 7516831790))) (node (node (lf 102815008792731) (lf 7896161305839299887120) (lf 8707908128071660404772) (lf 102815008792731)) (node (lf 8254906427) (lf 9371909846634584522782) (lf 8254906427) (lf 8254906427)) (node (lf 65427317907479) (lf 9298122893429356281928) (lf 65427317907479) (lf 65427317907479)) (node (lf 9372063017957968363702) (lf 1125976880843964428) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 98967590600869) (lf 7895990173451506008088) (lf 9224416979728653418564) (lf 98967590600869)) (node (lf 516153) (lf 9371900844932887904296) (lf 516153) (lf 516153)) (node (lf 9224371956933029609626) (lf 141296639524876) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 801723200399654926) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8707709976289488437388) (lf 9297870667660967264284) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42886054371338) (lf 7896044228741662457902) (lf 42886054371338) (lf 42886054371338)) (node (lf 2105553) (lf 1157559254720086038) (lf 2105553) (lf 2105553)) (node (lf 3391803) (lf 1126015363751493646) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 2751668229) (lf 3375457) (lf 8560027923010472411158) (lf 2751668229)) (node (lf 7583703087) (lf 9297942725255005323292) (lf 7583703087) (lf 7583703087)) (node (lf 59928551661581) (lf 9150512897748741242926) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803303) (lf 945844442769276954) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12080873624) (lf 9297870661063897497616) (lf 8560235090792355086362) (lf 12080873624)) (node (lf 101717107957911) (lf 7895990176750040891422) (lf 101717107957911) (lf 101717107957911)) (node (lf 49483795300435) (lf 9298276005921082507318) (lf 49483795300435) (lf 49483795300435)) (node (lf 16846315731) (lf 1098986072023400516) (lf 16846315731) (lf 16846315731))) (node (node (lf 12684861581) (lf 8043483061248158040088) (lf 9076680881059448520742) (lf 12684861581)) (node (lf 4094124085) (lf 9297942731852075089960) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 8855392031758801862734) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812229816) (lf 8560027917512914272268) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2751782949) (lf 7379535382582227583000) (lf 2751782949) (lf 2751782949)) (node (lf 1450145) (lf 9150404810258172526636) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 1107974028415385612) (lf 16980353229) (lf 16980353229)) (node (lf 1056893) (lf 747687700647411726) (lf 1056893) (lf 1056893)))) (node (node (node (lf 5033287691) (lf 3449251) (lf 7453367393773962166294) (lf 5033287691)) (node (lf 32439284441139) (lf 7896107269240841109532) (lf 32439284441139) (lf 32439284441139)) (node (lf 130306155323533) (lf 9372026949020989390894) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846250187) (lf 882795697723179044) (lf 16846250187) (lf 16846250187))) (node (node (lf 12282175639) (lf 7600842263873569800208) (lf 8560036937906308562980) (lf 12282175639)) (node (lf 9076626847213796245654) (lf 7896044219945569435678) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327403610181) (lf 8043735281518988918842) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028053) (lf 1157562557281550418) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86441664369572614550765582) (lf 9371657641756916432920) (lf 7453367409167124955186) (lf 86441664369572614550765582)) (node (lf 16980091061) (lf 7379535391378320605224) (lf 16980091061) (lf 16980091061)) (node (lf 1794139) (lf 9371927890719907987540) (lf 1794139) (lf 1794139)) (node (lf 140204578791611) (lf 7748434228663000907788) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1044936279962468516) (lf 7896134288639582126104) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14228717765) (lf 9371864818334892130348) (lf 14228717765) (lf 14228717765)) (node (lf 17114587355) (lf 141300398063630) (lf 17114587355) (lf 17114587355)) (node (lf 3457297) (lf 1098969576328445966) (lf 3457297) (lf 3457297)))) (node (node (node (lf 112710479126669) (lf 5756068777307456864272) (lf 8560027925209495666714) (lf 112710479126669)) (node (lf 64325524299813) (lf 9298122869240100470812) (lf 64325524299813) (lf 64325524299813)) (node (lf 5302214671) (lf 9371900851529957670964) (lf 5302214671) (lf 5302214671)) (node (lf 139104127393965) (lf 909818394999078950) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 32437673631771) (lf 9371783738148436525072) (lf 9076680879959936892964) (lf 32437673631771)) (node (lf 16711622839) (lf 8043708244528061857822) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206597) (lf 9298077857433082495048) (lf 134705007206597) (lf 134705007206597)) (node (lf 69277219209270) (lf 675616911396028428) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 1319069) (lf 6420241640352802766872) (lf 8707908135768241799218) (lf 1319069)) (node (lf 12819325111) (lf 9371846801737359360040) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356819) (lf 9298276037806919712880) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727329366077) (lf 9002956940865608237068) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 97318390243469) (lf 6198817663272125448220) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044953874766045380) (lf 9371756733043346669614) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1827037) (lf 1157509776696098838) (lf 1827037) (lf 1827037)) (node (lf 3490079) (lf 1107993268392067086) (lf 3490079) (lf 3490079)))) (node (node (node (lf 26939175854093) (lf 7600761199080276983824) (lf 8560090975604278968346) (lf 26939175854093)) (node (lf 16443220149) (lf 7527028273677414498334) (lf 16443220149) (lf 16443220149)) (node (lf 5436448785) (lf 9371846809433940754486) (lf 5436448785) (lf 5436448785)) (node (lf 7584194641) (lf 945853789087875122) (lf 7584194641) (lf 7584194641))) (node (node (lf 102265185861787) (lf 9298122862643030704144) (lf 9224434976534976888868) (lf 102265185861787)) (node (lf 8254873627) (lf 9371927861033094037534) (lf 8254873627) (lf 8254873627)) (node (lf 119311441748119) (lf 9372062992111659581512) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372058511608756486326) (lf 7453160222693544607756) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1368103) (lf 9297942723055982067736) (lf 9076897070334237114436) (lf 1368103)) (node (lf 1056829) (lf 9298122875837170237480) (lf 1056829) (lf 1056829)) (node (lf 6241869909) (lf 693631317086257164) (lf 6241869909) (lf 6241869909)) (node (lf 8523833463) (lf 1044917583901540366) (lf 8523833463) (lf 8523833463))) (node (node (lf 3154436111) (lf 7379454319987958022172) (lf 3154436111) (lf 3154436111)) (node (lf 129206509478091) (lf 9297996778346138517550) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990887) (lf 738678859909857306) (lf 1990887) (lf 1990887)) (node (lf 3440961) (lf 1099008059235991566) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 106501) (lf 3391821) (lf 1126035154961088526) (lf 106501)) (node (lf 3154436111) (lf 9371702679952213475356) (lf 3154436111) (lf 3154436111)) (node (lf 128656686547147) (lf 7896107279136445759534) (lf 128656686547147) (lf 128656686547147)) (node (lf 16577781927) (lf 1157516374034399258) (lf 16577781927) (lf 16577781927))) (node (node (lf 82209907429036952849072140) (lf 9297861653864642740240) (lf 8560172040397571784730) (lf 82209907429036952849072140)) (node (lf 31339772796951) (lf 8855193846986918133790) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027448521) (lf 9298086854736732602422) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011597586608) (lf 1157559256599134258) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1286173) (lf 9372026932528314974224) (lf 7453286337776762372134) (lf 1286173)) (node (lf 105015911276699) (lf 9372080983420424912926) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108007568621101266) (lf 9371873843126332932172) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 66528306077753) (lf 6567734521552385032204) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3624255527) (lf 7896017195049270280216) (lf 8707908148962381332554) (lf 3624255527)) (node (lf 1564857) (lf 9372026945722454507560) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 1157516373094875148) (lf 6241820701) (lf 6241820701)) (node (lf 140204578889951) (lf 738675003700232206) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 4899282961) (lf 3514795) (lf 7231871356900223533078) (lf 4899282961)) (node (lf 7583703057) (lf 7896026204447548293148) (lf 7583703057) (lf 7583703057)) (node (lf 114912724082885) (lf 9298113871936450363438) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803273) (lf 1062938033081122842) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1237015) (lf 6420241635954756255760) (lf 8707908122574102265882) (lf 1237015)) (node (lf 135802505322675) (lf 6862999530218191224862) (lf 135802505322675) (lf 135802505322675)) (node (lf 133605361361107) (lf 7896107285733515526202) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867093) (lf 1157540566511796298) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 34636696870935) (lf 6715326495137909162008) (lf 9002920926362240368678) (lf 34636696870935)) (node (lf 4094074909) (lf 7822230227550390878248) (lf 4094074909) (lf 4094074909)) (node (lf 14564384981) (lf 9371927887421373104206) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979451) (lf 6567788564747913576460) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7046897705) (lf 7600959361861928157208) (lf 7046897705) (lf 7046897705)) (node (lf 46734412161093) (lf 8043618180232095678508) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 88521021014030) (lf 6376087631) (lf 6376087631)) (node (lf 2105593) (lf 1044925280483049486) (lf 2105593) (lf 2105593)))) (node (node (node (lf 42332338626571) (lf 3416479) (lf 9076680872263355498518) (lf 42332338626571)) (node (lf 102816619602099) (lf 8043699236229295472668) (lf 102816619602099) (lf 102816619602099)) (node (lf 8707854109071898132676) (lf 9371765743541136310324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 1157552658589745188) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782210711) (lf 7379517363785671557136) (lf 7231925407792333471780) (lf 118209782210711)) (node (lf 3825655849) (lf 7527172388865490616350) (lf 3825655849) (lf 3825655849)) (node (lf 12544308438262711230532) (lf 8855419042361449857082) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1135043461982863540) (lf 1126027460996972648) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 855771900802187414) (lf 6862945483724127797272) (lf 9076680887656518287410) (lf 855771900802187414)) (node (lf 1564735) (lf 8855274917277769089064) (lf 1564735) (lf 1564735)) (node (lf 67626072694859) (lf 9372081013107238862932) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372081034555501134010) (lf 7453367388276404027404) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 3959791627) (lf 9371873814539030609944) (lf 3959791627) (lf 3959791627)) (node (lf 639048) (lf 9298140892434703007788) (lf 639048) (lf 639048)) (node (lf 17114587343) (lf 115459526115342) (lf 17114587343) (lf 17114587343)) (node (lf 3490073) (lf 945853783786012686) (lf 3490073) (lf 3490073)))) (node (node (node (lf 112161729937549) (lf 6862873421732043227152) (lf 7231871359099246788634) (lf 112161729937549)) (node (lf 12416622771) (lf 9371927859933582409756) (lf 12416622771) (lf 12416622771)) (node (lf 122059751022794) (lf 9372026952319524274228) (lf 122059751022794) (lf 122059751022794)) (node (lf 1135039063399170220) (lf 1157552658723962918) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 32437673615371) (lf 9371846788543219826704) (lf 9076707901557701165092) (lf 32437673615371)) (node (lf 16711622825) (lf 8043735266125826129950) (lf 16711622825) (lf 16711622825)) (node (lf 5973401683) (lf 8855392028460266979400) (lf 5973401683) (lf 5973401683)) (node (lf 136905775440055) (lf 882782497342078988) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 29140078338053) (lf 6641611576436974796824) (lf 9076707919149887209540) (lf 29140078338053)) (node (lf 12819292319) (lf 8855364989270316662824) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855819) (lf 88521021857818) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672121417788) (lf 9076861010750892507148) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 130303739076749) (lf 7379409283991684235292) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874766045380) (lf 7896026214343152943150) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1810649) (lf 909809593067249686) (lf 1810649) (lf 1810649)) (node (lf 3506477) (lf 1098989367538040846) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 4630618117) (lf 3424597) (lf 7453178242589612261398) (lf 4630618117)) (node (lf 12752126127) (lf 8043555121041219354652) (lf 12752126127) (lf 12752126127)) (node (lf 44535388921925) (lf 9298059828740921819182) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642281) (lf 1157522971104264218) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 936845490254913676) (lf 6862900443329807499280) (lf 9224254827052323602458) (lf 936845490254913676)) (node (lf 65424633258023) (lf 7379472335485979164702) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948557) (lf 9298113876334496874550) (lf 16174948557) (lf 16174948557)) (node (lf 16577896691) (lf 909834887673495620) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478164998020239958042) (lf 6198808653873847435288) (lf 9002812839971183280166) (lf 10478164998020239958042)) (node (lf 855787295844221082) (lf 6715398561528040243240) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1108007568621101206) (lf 9298140910026889052236) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 113643749955258445950812216) (lf 8559982881516640485388) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282306727) (lf 7600878297068635340824) (lf 9224434997425697816650) (lf 12282306727)) (node (lf 1548473) (lf 7600842279266732589100) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 1157532865769537548) (lf 14832853205) (lf 14832853205)) (node (lf 1153061709118619870) (lf 909811792090447886) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 39585103151108) (lf 3441009) (lf 9224119716864478986262) (lf 39585103151108)) (node (lf 11879686313) (lf 7379535384781250838556) (lf 11879686313) (lf 11879686313)) (node (lf 130305886871749) (lf 9298122879135705120814) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117024664621465800) (lf 1107974029354909722) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 47832447049751) (lf 7895981161854204739600) (lf 9076897047244492931098) (lf 47832447049751)) (node (lf 105015642742935) (lf 7600878300367170224158) (lf 105015642742935) (lf 105015642742935)) (node (lf 133055538430163) (lf 9298059835337991585850) (lf 133055538430163) (lf 133055538430163)) (node (lf 68177774944340) (lf 1157559258209747018) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 52231030431771) (lf 7600770210677578252312) (lf 9002956955159259398182) (lf 52231030431771)) (node (lf 8389107741) (lf 7600878305864728363048) (lf 8389107741) (lf 8389107741)) (node (lf 14564368585) (lf 9372062995410194464846) (lf 14564368585) (lf 14564368585)) (node (lf 69277555056698) (lf 8560036924712169029644) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 128104984289447) (lf 8855337958876459368472) (lf 128104984289447) (lf 128104984289447)) (node (lf 41786274258948) (lf 7822320301741961707564) (lf 41786274258948) (lf 41786274258948)) (node (lf 8523604055) (lf 90168610816014) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 1125990074983677966) (lf 3482023) (lf 3482023)))) (node (node (node (lf 24740957921293) (lf 3539325) (lf 9076707893861119770646) (lf 24740957921293)) (node (lf 1089973376620331187) (lf 8855364982673246896156) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1695823) (lf 7822320306140008218676) (lf 1695823) (lf 1695823)) (node (lf 61579966644268) (lf 1157560355171254308) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 5972893719) (lf 7527109330774125920272) (lf 8707664933691781955620) (lf 5972893719)) (node (lf 8120639541) (lf 8043681222930297585694) (lf 8120639541) (lf 8120639541)) (node (lf 14832804051) (lf 9150666026733141884986) (lf 14832804051) (lf 14832804051)) (node (lf 2023543) (lf 1157560360003092588) (lf 2023543) (lf 2023543))) (node (node (lf 999903581619609750) (lf 7822176175558769311768) (lf 8707773027779420438578) (lf 999903581619609750)) (node (lf 8523341883) (lf 7600959370658021179432) (lf 8523341883) (lf 8523341883)) (node (lf 104575551798932480008470554) (lf 9298276023513268551766) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9372076526007534436538) (lf 9076680866765797359628) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 3892674570) (lf 9150548914451132366872) (lf 3892674570) (lf 3892674570)) (node (lf 7047028805) (lf 9372026947921477763116) (lf 7047028805) (lf 7047028805)) (node (lf 778333) (lf 129753177489422) (lf 778333) (lf 778333)) (node (lf 3440925) (lf 1107983372787269646) (lf 3440925) (lf 3440925)))) (node (node (node (lf 43432789811215) (lf 7895891089861657165840) (lf 8707610884998695272474) (lf 43432789811215)) (node (lf 134702322573477) (lf 9372080982320913285148) (lf 134702322573477) (lf 134702322573477)) (node (lf 14899863754) (lf 8855274924974350483510) (lf 14899863754) (lf 14899863754)) (node (lf 8523472943) (lf 1157560355305472038) (lf 8523472943) (lf 8523472943))) (node (node (lf 261225272941174794) (lf 7896134284241535614992) (lf 9002956954059747770404) (lf 261225272941174794)) (node (lf 8254890043) (lf 8043744273325080887326) (lf 8254890043) (lf 8254890043)) (node (lf 7986667603) (lf 8043744296414825070664) (lf 7986667603) (lf 7986667603)) (node (lf 140204310192311) (lf 1062926485121253388) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 28590255415300) (lf 7527055291976643887128) (lf 9076743947946906239044) (lf 28590255415300)) (node (lf 17114325151) (lf 7896161319033439420456) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029675210) (lf 141303619682337) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180221) (lf 693636807732150286) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1062946280693858444) (lf 7895918118056491204636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 50032947060747) (lf 9371765740242601426990) (lf 50032947060747) (lf 50032947060747)) (node (lf 1777873) (lf 1044923634303172630) (lf 1777873) (lf 1777873)) (node (lf 3424567) (lf 1062964968028782606) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1677860869) (lf 3359067) (lf 7231862349700968775702) (lf 1677860869)) (node (lf 3288719405) (lf 7600842270470639566876) (lf 3288719405) (lf 3288719405)) (node (lf 59928551710733) (lf 7896134300734210031662) (lf 59928551710733) (lf 59928551710733)) (node (lf 65978214719528) (lf 909815645750247450) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 14295474329) (lf 7895918111459421437968) (lf 9002920919765170602010) (lf 14295474329)) (node (lf 93694038668630720082395158) (lf 6715398556030482104350) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16174948497) (lf 9371927874227233570870) (lf 16174948497) (lf 16174948497)) (node (lf 16846348531) (lf 1157552660737228868) (lf 16846348531) (lf 16846348531))) (node (node (lf 12684861595) (lf 7379400274593406222360) (lf 8560172046994641551398) (lf 12684861595)) (node (lf 1126003273486450842) (lf 7895990182247599030312) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8120901719) (lf 9298276018015710412876) (lf 8120901719) (lf 8120901719)) (node (lf 136905775554777) (lf 7231862344203410636812) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 127005875364007) (lf 9150404799263056248856) (lf 127005875364007) (lf 127005875364007)) (node (lf 1515697) (lf 9371729710346070769708) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 1044923633632083980) (lf 14832804045) (lf 14832804045)) (node (lf 1153061708849987774) (lf 1098962979258581006) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 5033271307) (lf 3375481) (lf 8560090973405255712790) (lf 5033271307)) (node (lf 16174686377) (lf 9297996768450533867548) (lf 16174686377) (lf 16174686377)) (node (lf 130305886871693) (lf 9371927869829187059758) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117024664621220008) (lf 747687708901818404) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 10671562903) (lf 6715398548333900709904) (lf 7231871364596804927524) (lf 10671562903)) (node (lf 7010591510958326464662) (lf 9371765731446508404766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51132995625029) (lf 8855364999165921312826) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641320629) (lf 1157554860700041298) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 86441664234464075638292494) (lf 8855148807692109463576) (lf 9003074048749571244070) (lf 86441664234464075638292494)) (node (lf 16980091067) (lf 9150404808059149271080) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 9150548947436481200212) (lf 14564270233) (lf 14564270233)) (node (lf 140204713140459) (lf 9224119711366920847372) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 828759099802173604) (lf 7600977376260437671960) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 116561924391109) (lf 8043699245025388494892) (lf 116561924391109) (lf 116561924391109)) (node (lf 8523603999) (lf 97867339808782) (lf 8523603999) (lf 8523603999)) (node (lf 3375377) (lf 945847186716147726) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2804103266384421666820) (lf 3441023) (lf 7231862351899992031258) (lf 2804103266384421666820)) (node (lf 1482805) (lf 8855392004271011168284) (lf 1482805) (lf 1482805)) (node (lf 6375989323) (lf 9298077846437966217268) (lf 6375989323) (lf 6375989323)) (node (lf 139104396091597) (lf 882796797234806822) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 972878685320454294) (lf 8855274904083629555728) (lf 7748515306650433257508) (lf 972878685320454294)) (node (lf 12416639157) (lf 8043699237328807100446) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 9372062984415078187066) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826975031351) (lf 1157562559563251828) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 270361) (lf 9150341748868272947224) (lf 8707809056576439468082) (lf 270361)) (node (lf 4228243487) (lf 8855337967672552390696) (lf 4228243487) (lf 4228243487)) (node (lf 121510733373595) (lf 9372026973210245202010) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732019293) (lf 9002920912068589207564) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 7315234853) (lf 9372026936926361485336) (lf 7315234853) (lf 7315234853)) (node (lf 7047028805) (lf 7600869301964008489006) (lf 7047028805) (lf 7047028805)) (node (lf 1056861) (lf 141303753916430) (lf 1056861) (lf 1056861)) (node (lf 3359007) (lf 1044942872669356046) (lf 3359007) (lf 3359007)))) (node (node (node (lf 351306061715726346) (lf 6641530507245635469328) (lf 7231925402294775332890) (lf 351306061715726346)) (node (lf 16443187381) (lf 6715371534432717832222) (lf 16443187381) (lf 16443187381)) (node (lf 7583965263) (lf 8043681236124437119030) (lf 7583965263) (lf 7583965263)) (node (lf 8456355886) (lf 1157532868319674418) (lf 8456355886) (lf 8456355886))) (node (node (lf 120407194837147) (lf 8855391997673941401616) (lf 9076843009546522525732) (lf 120407194837147)) (node (lf 3959840795) (lf 8855419026968287068190) (lf 3959840795) (lf 3959840795)) (node (lf 7986667543) (lf 9371909869724328706120) (lf 7986667543) (lf 7986667543)) (node (lf 9372063017957968232630) (lf 6124994649384040972300) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11544101029) (lf 8043564126041450856472) (lf 9003074065242245660740) (lf 11544101029)) (node (lf 516145) (lf 8043744278822639026216) (lf 516145) (lf 516145)) (node (lf 9224362949183415074970) (lf 725162012774154252) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445872513899808129212) (lf 882787994900283406) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1433647) (lf 9371657643955939688476) (lf 1433647) (lf 1433647)) (node (lf 49483124137994) (lf 8043618181331607306286) (lf 49483124137994) (lf 49483124137994)) (node (lf 1712289) (lf 1107974029086474262) (lf 1712289) (lf 1712289)) (node (lf 3522875) (lf 1062977062656868366) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 4899151877) (lf 3408225) (lf 8707601875600417259542) (lf 4899151877)) (node (lf 3288702993) (lf 6862999529118679597084) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114947140) (lf 9298086850338686091310) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404873) (lf 945840592800858138) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14228357272) (lf 6715371526736136437776) (lf 8707809043382299934746) (lf 14228357272)) (node (lf 135802102669491) (lf 8043564129339985739806) (lf 135802102669491) (lf 135802102669491)) (node (lf 5772050515) (lf 9372062982216054931510) (lf 5772050515) (lf 5772050515)) (node (lf 16846315699) (lf 1157559257807093828) (lf 16846315699) (lf 16846315699))) (node (node (lf 14832345229) (lf 6198817661073102192664) (lf 9224254833649393369126) (lf 14832345229)) (node (lf 4094124077) (lf 9371729708147047514152) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 8855401038958056620110) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302006923448) (lf 8707601870102859120652) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 57727112241189) (lf 7600896311467144855576) (lf 57727112241189) (lf 57727112241189)) (node (lf 2105521) (lf 9297978762848117375020) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 1157560353560641548) (lf 14832738461) (lf 14832738461)) (node (lf 1056889) (lf 801730896981164046) (lf 1056889) (lf 1056889)))) (node (node (node (lf 221195) (lf 3506553) (lf 7748515298953851863062) (lf 221195)) (node (lf 31889461510195) (lf 8043681221830785957916) (lf 31889461510195) (lf 31889461510195)) (node (lf 130306960629957) (lf 9298276001523035996206) (lf 130306960629957) (lf 130306960629957)) (node (lf 137454793089226) (lf 882795695575695396) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 14429659287) (lf 7895990169053459496976) (lf 8707610890496253411364) (lf 14429659287)) (node (lf 9076653869361651826838) (lf 8043618172535514284062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327672045637) (lf 9371900854828492554298) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028021) (lf 1157554862176436328) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 105014032031895) (lf 6346436649659320827928) (lf 7748515314347014651954) (lf 105014032031895)) (node (lf 12684992669) (lf 7600896320263237877800) (lf 12684992669) (lf 12684992669)) (node (lf 51133398278219) (lf 9150666041026793046100) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204578660539) (lf 8560090967907697573900) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1044936280432255142) (lf 8043708241229526974488) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14228750533) (lf 8855364991469339918380) (lf 14228750533) (lf 14228750533)) (node (lf 14967070879) (lf 111055640731662) (lf 14967070879) (lf 14967070879)) (node (lf 3490065) (lf 1107976775717404686) (lf 3490065) (lf 3490065)))) (node (node (node (lf 112711552868493) (lf 5829855753602429288464) (lf 8707601877799440515098) (lf 112711552868493)) (node (lf 11363464596172608782372) (lf 9371909845535072895004) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 778319) (lf 9371909858729212428340) (lf 778319) (lf 778319)) (node (lf 1135039063399416012) (lf 909818392851595302) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 50029859676187) (lf 7600959357463881646096) (lf 9224254832549881741348) (lf 50029859676187)) (node (lf 12416622761) (lf 8855364983772758523934) (lf 12416622761) (lf 12416622761)) (node (lf 14832804037) (lf 8855365006862502707272) (lf 14832804037) (lf 14832804037)) (node (lf 140204444672231) (lf 693631310173945868) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1319065) (lf 6862963498122637312024) (lf 7748542345840383574084) (lf 1319065)) (node (lf 12819325103) (lf 7600977385056530694184) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066907) (lf 9372063014101892137072) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727329235005) (lf 9076743917160580661260) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 130304007577765) (lf 6346391615862070296604) (lf 130304007577765) (lf 130304007577765)) (node (lf 118761216090308) (lf 6863008546213539004462) (lf 118761216090308) (lf 118761216090308)) (node (lf 1827033) (lf 738678859641421846) (lf 1827033) (lf 1827033)) (node (lf 3522847) (lf 1126007667169984526) (lf 3522847) (lf 3522847)))) (node (node (node (lf 3288473615) (lf 7822122127965194256400) (lf 9002812833374113513498) (lf 3288473615)) (node (lf 16443154597) (lf 7600815249972386922526) (lf 16443154597) (lf 16443154597)) (node (lf 7583965257) (lf 9371864823832450269238) (lf 7583965257) (lf 7583965257)) (node (lf 7584194609) (lf 1157540564901183538) (lf 7584194609) (lf 7584194609))) (node (node (lf 119857371906203) (lf 8855419019271705673744) (lf 9076897052742051069988) (lf 119857371906203)) (node (lf 94905178124558541550665754) (lf 9298239963929923944478) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804653068499) (lf 9372081006510169096264) (lf 135804653068499) (lf 135804653068499)) (node (lf 2039929) (lf 7748308127873434304524) (lf 2039929) (lf 2039929))) (node (node (lf 30239724216359) (lf 9371729699350954491928) (lf 9224471022924181962820) (lf 30239724216359)) (node (lf 466993) (lf 9371909852132142661672) (lf 466993) (lf 466993)) (node (lf 8389369947) (lf 1157509776025010188) (lf 8389369947) (lf 8389369947)) (node (lf 8523833439) (lf 1062931982679457806) (lf 8523833439) (lf 8523833439))) (node (node (lf 385063) (lf 7600815248872875294748) (lf 385063) (lf 385063)) (node (lf 129207314784459) (lf 9371783754641110941742) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990891) (lf 1157515274522755098) (lf 1990891) (lf 1990891)) (node (lf 3473729) (lf 1108015258624950286) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 303109) (lf 3457357) (lf 6051225692985136201750) (lf 303109)) (node (lf 104465417232550) (lf 6862963500321660567580) (lf 104465417232550) (lf 104465417232550)) (node (lf 128657491853515) (lf 8043681231726390607918) (lf 128657491853515) (lf 128657491853515)) (node (lf 135255501365414) (lf 801725399423000602) (lf 135255501365414) (lf 135255501365414))) (node (node (lf 114910844559501) (lf 9371648630159615164432) (lf 8707745992987516633114) (lf 114910844559501)) (node (lf 34638307680295) (lf 9150341752166807830558) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948559) (lf 9371873831031705026614) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011597390000) (lf 1157560356110778418) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 51129237069837) (lf 9372062961325334003728) (lf 7748434242956652068902) (lf 51129237069837)) (node (lf 138001528610995) (lf 7379472340983537303592) (lf 138001528610995) (lf 138001528610995)) (node (lf 999917878962176150) (lf 7896161338824648720460) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 66528305946681) (lf 7231817308207136849932) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 100617059377319) (lf 6863008534118911098904) (lf 9003056054142271029322) (lf 100617059377319)) (node (lf 1564849) (lf 9372062974519473537064) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 801729253753634828) (lf 8389369933) (lf 8389369933)) (node (lf 140204578889919) (lf 747682203089190926) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 4899282969) (lf 3539297) (lf 7453232285785140805654) (lf 4899282969)) (node (lf 11879702701) (lf 8043600157037493141532) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323595) (lf 9371900848231422787630) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803241) (lf 1157554856941944858) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 30238650343447) (lf 6862963493724590800912) (lf 9003056027753991962650) (lf 30238650343447)) (node (lf 100617327796375) (lf 7379508364282998194206) (lf 100617327796375) (lf 100617327796375)) (node (lf 133605361377491) (lf 8043681238323460374586) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 1044946175029739594) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 52228882915351) (lf 6862900447727854010392) (lf 9076707902657212792870) (lf 52228882915351)) (node (lf 8389107765) (lf 7896017203845363302440) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 9150666037728258162766) (lf 14564384969) (lf 14564384969)) (node (lf 68727731871803) (lf 7231871351402665394188) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 97318121824421) (lf 7822320290746845429784) (lf 97318121824421) (lf 97318121824421)) (node (lf 46734412128261) (lf 9297996777246626889772) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523604059) (lf 141297579147278) (lf 8523604059) (lf 8523604059)) (node (lf 2105585) (lf 1062939679260966926) (lf 2105585) (lf 2105585)))) (node (node (node (lf 42334217674763) (lf 3441021) (lf 9224254824853300346902) (lf 42334217674763)) (node (lf 133602945179827) (lf 9371864809538799108124) (lf 133602945179827) (lf 133602945179827)) (node (lf 8117504253868195217548) (lf 8043618184630142189620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 1062939682818326564) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14429905047) (lf 7896026197850478526480) (lf 7453286336677250744356) (lf 14429905047)) (node (lf 3825655833) (lf 7600959365160463040542) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530437) (lf 9150566947541339553850) (lf 119311307530437) (lf 119311307530437)) (node (lf 1117027414004367540) (lf 1157562558757945448) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 999887088878043286) (lf 7379454317788934766616) (lf 9224254840246463135794) (lf 999887088878043286)) (node (lf 4228341815) (lf 9297996775047603634216) (lf 4228341815) (lf 4228341815)) (node (lf 50033349713947) (lf 9150666042126304673878) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372081034555501002938) (lf 7748515293456293724172) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 3959808011) (lf 7896161310237346398232) (lf 3959808011) (lf 3959808011)) (node (lf 704584) (lf 9371927868729675431980) (lf 704584) (lf 704584)) (node (lf 14966972575) (lf 141301337702414) (lf 14966972575) (lf 14966972575)) (node (lf 3522841) (lf 1044932977064558606) (lf 3522841) (lf 3522841)))) (node (node (node (lf 112161730035853) (lf 7379382255796850196496) (lf 7453232287984164061210) (lf 112161730035853)) (node (lf 103915996995749) (lf 9298239962830412316700) (lf 103915996995749) (lf 103915996995749)) (node (lf 13960339658) (lf 9372062981116543303732) (lf 13960339658) (lf 13960339658)) (node (lf 8523751503) (lf 1157554857747251238) (lf 8523751503) (lf 8523751503))) (node (node (lf 50029859659787) (lf 7600977371862391160848) (lf 9224281854147646013476) (lf 50029859659787)) (node (lf 16711622809) (lf 8855392005370522796062) (lf 16711622809) (lf 16711622809)) (node (lf 48934106587159) (lf 9150539933640156676168) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775308983) (lf 909804095508955148) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 28590255439909) (lf 6715398552731947221016) (lf 9224281871739832057924) (lf 28590255439909)) (node (lf 17114325175) (lf 9150512894450206359592) (lf 17114325175) (lf 17114325175)) (node (lf 120410684874907) (lf 141300800765985) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792886373586534460) (lf 9076897039547911536652) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 130304812884109) (lf 7526983236581629083676) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663051) (lf 8855256906177794457646) (lf 1663051) (lf 1663051)) (node (lf 1810641) (lf 909809596758573078) (lf 1810641) (lf 1810641)) (node (lf 3391797) (lf 1107996566926999566) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 4630814725) (lf 3473749) (lf 7748326147769501958166) (lf 4630814725)) (node (lf 104465417232550) (lf 9297933718055750565916) (lf 104465417232550) (lf 104465417232550)) (node (lf 51132458688581) (lf 9371846805035894243374) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129453998121) (lf 882794047985975322) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114361021759633) (lf 7379409277394614468624) (lf 7748542322750639390746) (lf 114361021759633)) (node (lf 65424633258007) (lf 7527046288075924013086) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027432081) (lf 9371900852629469298742) (lf 14027432081) (lf 14027432081)) (node (lf 16846332147) (lf 1157536168062566468) (lf 16846332147) (lf 16846332147))) (node (node (lf 85837127663781805736280076) (lf 6420169582758764707864) (lf 9076599816266155704358) (lf 85837127663781805736280076)) (node (lf 1126004373065261234) (lf 6862972514117985091624) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1108007568553951382) (lf 9371927886321861476428) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445145505848) (lf 9076491715581447454732) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 127005875314855) (lf 7822239225953552613400) (lf 9224480033421971603530) (lf 127005875314855)) (node (lf 1548465) (lf 7895990184446622285868) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 909815644810723340) (lf 14832853197) (lf 14832853197)) (node (lf 1153061709118619838) (lf 945840589646282766) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1006739467) (lf 3457393) (lf 7231925400095752077334) (lf 1006739467)) (node (lf 11879686289) (lf 7527109337371195686940) (lf 11879686289) (lf 11879686289)) (node (lf 112713566560397) (lf 9371909855430677545006) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664621465768) (lf 1157560354500165658) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 29688827412503) (lf 8043555114444149587984) (lf 9224470999834437779482) (lf 29688827412503)) (node (lf 135802505322663) (lf 7896026205547059920926) (lf 135802505322663) (lf 135802505322663)) (node (lf 133055538446547) (lf 9371846811632964010042) (lf 133055538446547) (lf 133055538446547)) (node (lf 68177774944308) (lf 1157560357721391178) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 34636696838159) (lf 7822131139562495524888) (lf 9076743931454231822374) (lf 34636696838159)) (node (lf 12685107381) (lf 7822239234749645635624) (lf 12685107381) (lf 12685107381)) (node (lf 16711885013) (lf 9372081009808703979598) (lf 16711885013) (lf 16711885013)) (node (lf 68177976049722) (lf 8707610877302113878028) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 128105521160359) (lf 9150485864056349065240) (lf 128105521160359) (lf 128105521160359)) (node (lf 46184320770052) (lf 7896107278036934131756) (lf 46184320770052) (lf 46184320770052)) (node (lf 6376054815) (lf 91262015512590) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 801731996492808206) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42333143965709) (lf 3359103) (lf 9224281846451064619030) (lf 42333143965709)) (node (lf 133053122248883) (lf 9298086840443081441308) (lf 133053122248883) (lf 133053122248883)) (node (lf 5436465227) (lf 7896107282434980642868) (lf 5436465227) (lf 5436465227)) (node (lf 68177036410924) (lf 1125990077601628196) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 10330573028833030774806) (lf 7822257235954015617040) (lf 9076599815166644076580) (lf 10330573028833030774806)) (node (lf 3825541145) (lf 8855337962174994251806) (lf 3825541145) (lf 3825541145)) (node (lf 134704470319301) (lf 9298239979323086733370) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827109511255) (lf 1126029660020228204) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1318945) (lf 7895963151853741735960) (lf 9002920932959310135346) (lf 1318945)) (node (lf 4228309039) (lf 7822320299542938452008) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608357357961242) (lf 9372062999808240975958) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 9224254819355742208012) (lf 2072701) (lf 2072701))) (node (node (lf 3892690954) (lf 9371909843336049639448) (lf 3892690954) (lf 3892690954)) (node (lf 598085) (lf 9372062976718496792620) (lf 598085) (lf 598085)) (node (lf 778329) (lf 141303082745870) (lf 778329) (lf 778329)) (node (lf 3473693) (lf 1125997771565187086) (lf 3473693) (lf 3473693)))) (node (node (node (lf 43433863553039) (lf 5829873768000938803216) (lf 9002758790178584969242) (lf 43433863553039)) (node (lf 16443154611) (lf 6346436652957855711262) (lf 16443154611) (lf 16443154611)) (node (lf 1712209) (lf 9371783759039157452854) (lf 1712209) (lf 1712209)) (node (lf 8456634446) (lf 1125991177113255974) (lf 8456634446) (lf 8456634446))) (node (node (lf 405355854179819530) (lf 9298086833846011674640) (lf 9076743930354720194596) (lf 405355854179819530)) (node (lf 4228341811) (lf 8855401012569777553438) (lf 4228341811) (lf 4228341811)) (node (lf 5839151127) (lf 8855401035659521736776) (lf 5839151127) (lf 5839151127)) (node (lf 135805189939383) (lf 1098955282677088268) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99517413531813) (lf 7600842268271616311320) (lf 9224317900536851087428) (lf 99517413531813)) (node (lf 9371806279240076607646) (lf 8855392010868080934952) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8191345281055680184474) (lf 141303753916449) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527037) (lf 738672804676943886) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1062952877965025420) (lf 8043492070646436053020) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 50033081278475) (lf 7527109347266800336942) (lf 50033081278475) (lf 50033081278475)) (node (lf 2105561) (lf 1157552657650221078) (lf 2105561) (lf 2105561)) (node (lf 3522871) (lf 1098993765584617486) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 2751602693) (lf 3391835) (lf 7453223278585886048278) (lf 2751602693)) (node (lf 3288719401) (lf 7822203199355556839452) (lf 3288719401) (lf 3288719401)) (node (lf 59928820162629) (lf 8043708253324154880046) (lf 59928820162629) (lf 59928820162629)) (node (lf 61579698176040) (lf 1157536165243994138) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 14295670937) (lf 8043492064049366286352) (lf 9076707896060143026202) (lf 14295670937)) (node (lf 93696104730989123407855638) (lf 7379481342685233922078) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 9150666024534118629430) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1062957275004371012) (lf 16577880275) (lf 16577880275))) (node (node (lf 14832345243) (lf 7600761203478323494936) (lf 8707745999584586399782) (lf 14832345243)) (node (lf 1126004372998078618) (lf 8855220874082240544808) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973401625) (lf 9372062994310682837068) (lf 5973401625) (lf 5973401625)) (node (lf 136905775456441) (lf 7453223273088327909388) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1035927981531660455) (lf 9297978751853001097240) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1515681) (lf 8855247897879028072492) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 1157554856002420748) (lf 16980353237) (lf 16980353237)) (node (lf 2105473) (lf 1107970178647539726) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1812062219) (lf 3408249) (lf 9076599807470062682134) (lf 1812062219)) (node (lf 16174686353) (lf 9371783744745506291740) (lf 16174686353) (lf 16174686353)) (node (lf 130306155323589) (lf 9150666020136072118318) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 1157516374705487908) (lf 16846266603) (lf 16846266603))) (node (node (lf 100615985504407) (lf 7379481334988652527632) (lf 7453232293481722200100) (lf 100615985504407)) (node (lf 9076653869361651925158) (lf 7379535385880762466334) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327672045651) (lf 9371873833230728282170) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664576181) (lf 1157559258746617938) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86441664369572614550798358) (lf 9150296712871999160344) (lf 9076861025044543668262) (lf 86441664369572614550798358)) (node (lf 12685058221) (lf 9297978760649094119464) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 9298122900026426048596) (lf 16711884953) (lf 16711884953)) (node (lf 139105067163835) (lf 7231925394598193938444) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 8560118009301034123428) (lf 9371864807339775852568) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 116561924391109) (lf 9150503889449974857772) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967070935) (lf 141299189956622) (lf 14967070935) (lf 14967070935)) (node (lf 3408145) (lf 1044926379994693646) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2804103272981491433476) (lf 3506559) (lf 7453223280784909303834) (lf 2804103272981491433476)) (node (lf 33538661834789) (lf 9371900838335818137628) (lf 33538661834789) (lf 33538661834789)) (node (lf 647243) (lf 9371864822732938641460) (lf 647243) (lf 647243)) (node (lf 139104396091565) (lf 1157532867514368038) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1269787) (lf 9150422809263519252496) (lf 8560172045895129923620) (lf 1269787)) (node (lf 12416639145) (lf 9371864810638310735902) (lf 12416639145) (lf 12416639145)) (node (lf 14564368581) (lf 8855355999663247949896) (lf 14564368581) (lf 14564368581)) (node (lf 69277286588502) (lf 1126035157578367094) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 270353) (lf 9297915701458217795608) (lf 9002956961756329164850) (lf 270353)) (node (lf 8523341871) (lf 9150485872852442087464) (lf 8523341871) (lf 8523341871)) (node (lf 138003542139035) (lf 9298276025712291807322) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732019261) (lf 9076707888363561631756) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7315234829) (lf 9372062965723380514840) (lf 7315234829) (lf 7315234829)) (node (lf 128107132035269) (lf 7822230230848925761582) (lf 128107132035269) (lf 128107132035269)) (node (lf 729169) (lf 141304022384654) (lf 729169) (lf 729169)) (node (lf 3408159) (lf 1062957271447273486) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1187857) (lf 6715317483540607893520) (lf 7453286331179692605466) (lf 1187857)) (node (lf 12685058213) (lf 6862945487022662680606) (lf 12685058213) (lf 12685058213)) (node (lf 5436465169) (lf 9150485880549023481910) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 909824992068845618) (lf 1974385) (lf 1974385))) (node (node (lf 120409073885339) (lf 9298113855443775946768) (lf 9224416962136467374116) (lf 120409073885339)) (node (lf 8254873651) (lf 9150566932148176764958) (lf 8254873651) (lf 8254873651)) (node (lf 103367511432038939215151126) (lf 9298239987019668127816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9150697582724241866934) (lf 6567716507153875517452) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12080971941) (lf 8855220865286147522584) (lf 9076861041537218084932) (lf 12080971941)) (node (lf 499769) (lf 8855401018067335692328) (lf 499769) (lf 499769)) (node (lf 9224371956382669815962) (lf 1157507577001721868) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872510601273245884) (lf 909809593067159566) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3288719399) (lf 6420223628153316507676) (lf 3288719399) (lf 3288719399)) (node (lf 49483258355722) (lf 8855274920576303972398) (lf 49483258355722) (lf 49483258355722)) (node (lf 9445732885817342951584) (lf 1157560354231730198) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375425) (lf 1108013059601661966) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 4899282949) (lf 3440993) (lf 9002749780780306956310) (lf 4899282949)) (node (lf 7583703085) (lf 8043591149838238384156) (lf 7583703085) (lf 7583703085)) (node (lf 100344237589254090412032012) (lf 9371873826633658515502) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835915977) (lf 1157540563290570778) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14228553880) (lf 7379454313390888255504) (lf 9002956948562189631514) (lf 14228553880)) (node (lf 135802102669479) (lf 8855220868584682405918) (lf 135802102669479) (lf 135802102669479)) (node (lf 6040485971) (lf 9372080996614564446262) (lf 6040485971) (lf 6040485971)) (node (lf 16309182643) (lf 1157560357318737988) (lf 16309182643) (lf 16309182643))) (node (node (lf 8117414157133615939724) (lf 6346391613663047041048) (lf 7748542329347709157414) (lf 8117414157133615939724)) (node (lf 4094124061) (lf 6715425583125804515368) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 9150548944137946316878) (lf 8120901705) (lf 8120901705)) (node (lf 9445854496202495295672) (lf 9002749775282748817420) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7046766631) (lf 7896044216647034552344) (lf 7046766631) (lf 7046766631)) (node (lf 2105505) (lf 9371765739143089799212) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 1157562552583929868) (lf 16980353181) (lf 16980353181)) (node (lf 1056881) (lf 882795691481792526) (lf 1056881) (lf 1056881)))) (node (node (node (lf 5033385995) (lf 3539321) (lf 8560172038198548529174) (lf 5033385995)) (node (lf 3624304691) (lf 8855337961075482624028) (lf 3624304691) (lf 3624304691)) (node (lf 121509793800333) (lf 9372062977818008420398) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 1157532867380150308) (lf 1941613) (lf 1941613))) (node (node (lf 118209782161559) (lf 9371729694952907980816) (lf 9002758795676143108132) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 8855274911780210950174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544200349672429731908) (lf 8043744288718243676218) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905641074869) (lf 1157559260223012968) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 122606218076311) (lf 6420223625954293252120) (lf 8560172053591711318066) (lf 122606218076311)) (node (lf 16980091053) (lf 7822257249148155150376) (lf 16980091053) (lf 16980091053)) (node (lf 67626206978131) (lf 9298239993616737894484) (lf 67626206978131) (lf 67626206978131)) (node (lf 138005018534075) (lf 9002812825677532119052) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1044936280432255140) (lf 8855364980474223640600) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 5839118409) (lf 9298086849239174463532) (lf 5839118409) (lf 5839118409)) (node (lf 14967038159) (lf 111061479538702) (lf 14967038159) (lf 14967038159)) (node (lf 3522833) (lf 1125991174495322126) (lf 3522833) (lf 3522833)))) (node (node (node (lf 112711552966797) (lf 6198790635077291409424) (lf 9002749782979330211866) (lf 112711552966797)) (node (lf 11363716799950966136882) (lf 8855419025868775440412) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 647183) (lf 9371927873127721943092) (lf 647183) (lf 647183)) (node (lf 1135039063399415980) (lf 1157536166049300518) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 32437539397643) (lf 7822320286348798918672) (lf 7748542328248197529636) (lf 32437539397643)) (node (lf 12416622745) (lf 9298086841542593069086) (lf 12416622745) (lf 12416622745)) (node (lf 16443416773) (lf 9150512912042392404040) (lf 16443416773) (lf 16443416773)) (node (lf 140204444672215) (lf 738667307118739468) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1319057) (lf 7379472332187444281368) (lf 8560199085085080240196) (lf 1319057)) (node (lf 12819325087) (lf 9371864816135868874792) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356811) (lf 9372081028500401651824) (lf 138003676356811) (lf 138003676356811)) (node (lf 114852675792889672658419804) (lf 9003056020057410568204) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 130304007577741) (lf 6641539521041959993372) (lf 130304007577741) (lf 130304007577741)) (node (lf 127557309112516) (lf 7379517380278345973806) (lf 127557309112516) (lf 127557309112516)) (node (lf 1827025) (lf 1157516373765963798) (lf 1827025) (lf 1827025)) (node (lf 3391789) (lf 945866977925742606) (lf 3391789) (lf 3391789)))) (node (node (node (lf 5435957263) (lf 7895909104260166680592) (lf 9076599809669085937690) (lf 5435957263)) (node (lf 9002857885867424759972) (lf 7822176178857304195102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436416017) (lf 7822347328837284118582) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279994892218925104) (lf 1044932980890206258) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 981886983952629915) (lf 9298140877041540218896) (lf 9224471005331995918372) (lf 981886983952629915)) (node (lf 103916399648923) (lf 9372026940224896368670) (lf 103916399648923) (lf 103916399648923)) (node (lf 122609976631447) (lf 8855365009061525962828) (lf 122609976631447) (lf 122609976631447)) (node (lf 66528440393833) (lf 9224047653772882788364) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 29689901285415) (lf 6715425574329711493144) (lf 9224480030123436720196) (lf 29689901285415)) (node (lf 401441) (lf 9298140890235679752232) (lf 401441) (lf 401441)) (node (lf 6241869853) (lf 738678858970333196) (lf 6241869853) (lf 6241869853)) (node (lf 8523833407) (lf 1098960780235292686) (lf 8523833407) (lf 8523833407))) (node (node (lf 4228243471) (lf 7822176177757792567324) (lf 4228243471) (lf 4228243471)) (node (lf 129207314800843) (lf 7527172397661583638574) (lf 129207314800843) (lf 129207314800843)) (node (lf 16242262246) (lf 747682203089248282) (lf 16242262246) (lf 16242262246)) (node (lf 3506497) (lf 1126029657402867726) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p38638 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4443e787ad100e108c31f87771272190449a84910c521a2a906c007000a00240ab807f00fa005c00a8019241a48f4052926324860e2c1c38383020a048c937891d12524a0404d928325094a2631b8662a50b041404d809d250a3c5426f827ea50b14b448f827d250a06ac1f09287865213741d9892b0b1204443e787ad0fc6076431f86470eee24e2942c91f1e4e06f479a83b30c5224ac49a864524ee3cba941c26b1e4649f47885281802a02949318123002e001c002800902ae01fc00c923d241a490c937891d020a4a040b78f151e463c4404e927d09be4982940c015014a498c0918007000a00240ab807f002e006491e926f24ff041404d527d860e0a8493dc69d04a549be08280a52456144429885350a6e14ac0508a7915962b2456885850f3a49ec546832924dd49ee0b7927987763c52921c123248549d6315871ea48704140529257123a24a493a809b24f2490a910d2210fc5490e921832f04ee4a04493524381ae490c93d927d24fe0e840d3928185ea3c4a93fc2f51b0d49f617a8f24a4f70bd46c452798136247c04e826b04d236046bf8f151e460e841d98235125624d43228f1d24ef18dc3305275813649ce116833702de36046bf83a0a4e308b419b816f03d1495e08280a52456495c28885310a6a14dc2958a8d15962b2456883290b0a1e74937c1110f961f343d487ab103a203427384be8bab0c942ea526d8c761112935ce4f1ca20e82934c15d245617bc1d05267822209843e6883b0fd1499634a85fea4c7035c0ac814501ae492c0719252a4c305bc19b827ea4bf247492ec2dd0135496e18f82c105be0b8c16c8a7314ea175611d83470baa097292cc6030bfd495e0ae922b0bde14c429a80a114f2495619b822d074148f60828077247a0182929c389028e0da42ee85bd0b8e48ac4ba806f137949460ac8144a49f0ecc1f2524d8c6e17fa925c389028e0d7c1b485dd0b8e48ac924c99d00de25a2921c30d2486051449380d5156d491e53b82e3124d49163e883810f5e1ffa921c15902ba249a920c59b0eed48fe4ab80d516b148f60e882030002072a91dc35b061948e61389237835205da917c09b245e028291aca9701aa2482919c1d1039548c61358250a45f14c4915522d84d6026a057c281015d03560ae853501a948ae0ae80d4a45305641af8144a44f06340bb52258c0a004a911c2e301a913ae196921e89cf13ac27385d8a44320c43e7521f8f36162c1c081110ff2487642287caa4370e0441788310ff9486626884aca42f1a5c25752158bb22054428881aa4271a642ff52118496094c34c869d04d64402907c27d02f1483600b81fb030117563f387e90f521eac3fc87cd0702175408851b18f4e1e8c3d08d2f0cd234a2608c7a323623042905c39d071608228ecc69723b1482637f8e2aa40f00e4902c1fb039d480e1358176a3871e9c3d291c2a40311348ffc4e3079103c609180f0a3fb11641fb51fb8f4e1e948f5c62d23af0f2c1e251c38c1e18446a351a789da0f2273cc7a30f420e4c1c58e79234e1d243a1869d061946be007816ca34f46bc8eb91a70a7639e40bd839d071647ec10485ff02f61e943d0839907161a5434e8e87056e07f48f591c3094147ee73e91ef8d3a17fa8d7d1a71cf21e8c3d085fb0e8a0ba48d791971c3d47a63d387a323d1478621783bca35f39e43d187a10bf61d148f085e90bc2469c2b787a523520ba48f791aea3ef18042768ed2a3df0ba429d91ef23ee47e424f84b1232e07f470981c903ae0ef42178d7ca3df47bc8fcc4b9093d47de8cb8e26a3c339e43d187a10bf647828fac5fb0f4a1e8c250849f09c612c436182430f4a1e84140828d0dea3b4a8f9c4ed094147c63538240a3cf01446cb51e38d52127a8ebd1a723c61a3c34a91d71c3e479c75c51d7a3ae38ac76991e785ea47428ebc5e90bc215bc8f3817b04720e2c1cc82b723ad47be3d387a30cba197c216843503a2384c6c6803123db07f40e551d78a761e943d1823f23ae127a8f5c7a50f4207f45f68be90d9e12828f4c42d0cb9479e1468ed30a76127c0bd85f3073e0e741c584b109723a7c1de83f9085e3674048820f1baa01e410291e588be22ea8f1c2391cf21e8c3d091e187260e2c1868744a3bf08140c251dd9da612e474f51a79cf21e8c3d0869b0aca469c3a251db833a060a8ecc7a50f420e641c586f10de6140415a51d78d521aac64d51d5851608f28e9c5f30bde0f7431a51d1851a090a8e7c2590481473626880a0a3971e943d184d30d8547260e881cca38f13441de51c5881646fa8e1c6d323831b5461f51bf80820fd28dec6d31a5946ce3d287a304da1b128d8c7a70f4646cc8d851b588220fd28d7d1971c5539e63d187a10bfa18dc31d91af0e8e39e429d91b51c4e00fc8ddc45707ed46e612991b7850206128dace790a7605ec1c5839d041201041fa81fd039646ce3d387a30c8a191c61c4e798bfa385c75581fd007a46840e582f503a2075473c8e4104a605d4140819902fd46c65c98641172146be31d91a785d2465c8d351ad83a246ae1358178a35309bc36251a79c2e468e0fe91a2a34b075c0e651a38082073a8d0c03d039d2f563d287a317aa306c3538c1ca33f115c756519d8de20aac283519b8c8a191c6a9519988ae0f228cbc03d232b07f40e751938c0a1bca8c8c1fd1cc5) (ReplayFast.packedGroup 6 0x1f2c3e687cf0f521eac3d687f9103a20343f18ba102de09f45d68585097e13149468baf03b218fc0e0877718161a946064baf975e38f45d8528d994a32ac71ec79d09cd2eb65d68ca30382300a5d0c1b5037e180c37c83bb21b638f427a838119e20b2463945d5870e0e0c1bb831f065a0ca46518ca5195632b45d085850e1205bc35181b504fe49f43b942918af2164c2cc8933125e03b62d19296815f055c03e8017002a048c2ea80af014a035c1c292510522247417289370002001c16e892305ae24943ce80ed24e70d1c53b525f872a0e1429687e5124201bc4968485002606bc1f147e58312081a148c2c1000e000416f82e305b20b9c4ed8a7514e62a1c04a8a7f0d52146c94681458f3a09843f387a90ff220dc1c082910e1902be0918015000e00240ab807f00fa005c00c80d70baa27940a2890b123a1f941c18387015e49cc48f80a50026062491a81c124bd49ce04c81231252035c052816f036a130c1de8189246a01bc496848507ba177423544c382b6167402f811e815f001c004815700fe01f400b80150032035c09185d513ca051449187e50706048c00a8007000a00240ab807f00fa005c00c80d70baa27940a2890b02b649cc49780af023e15e42c9859d0b3e24cc4958939251e1e6c355925f0e4e1d8c42388490f561eb440688070986151c20f40af824600540a280070012055c03f807d002e006406b85d513ca24a405287e5251648d4037892d1216056c08e925f05d24a44057836ea52f144c24c85d9097e4a5640e9293908a202a948c48507160d141b385c5124a17dc53b85330f3a24da411c7af10461762945c35d2516249a947c1230baa0004946c31b01d949ce3f2838b02460054003800902ae01fc03e80170032035c2ea89e5028a242c0ad8929123a02942cc852d24e60ba4945923500de24b424280130bee06342e2836ea5170d141b1836b124a24ec93fc79914ed49ce09185d524bf000407647e58246005400380050012055c03f807d002e006406b85d513ca0514485925f0672056c494891d014a02644978e3f123e1f841d08235045224d491a806f125a49cc3f2892b0b3a49fc08f47e58b0219143f2527f890a004c0d683df07c610bc2ee8464a4e7005400b891d1216001c0028009013238fc48f8001063a03b23f0c7a30f4a1e9c49c8937126a160c19586a50a36190c26281d9101a20ec3f04e3f867208b4939816f00be0ef471f525f8246005400380050012055c03f807d002e006406b85d513ca05144918929123a242c92f8319071e0cf41a0811b123e24e4404892b24fe0ecc49781790d5606fc78f862b0d9549fe0bc8f149013161c32387e583b2108c3f288251011497e0ab807d002a048c2ea8007000a002403f80170032035c4f281451246497c485815b1252247405283a1045a08d4114891f126a48d4191879f00de24b4945927f023e15e42cc859d0b3e24bc49589390d56191c0ec87670fc620c4424527f82b6047493f528b8b8a19a449d52858fee4a0e428884ea4ff12142fb92638a5a027a92fc00700021e5c3d087a30f4a24ec49c8937064e1a9c16682610fce1ea43fc8381069a03b2929c7970f421e8c3d2893b127224dc1ab924b864e0b34921c6a714f50516003800902ae01fc03e8017002a006406b81230baa27940528159028a051c1b2836906da492c92983450706176c2ee85df0b7a170c2e3890f023e483491e879914ee245c4d29243127e01bc4a549a592d601bc4d2524381321ca41c38015000e490c0da81bf0c4618ac37c84a907ba478492b927d24b60bd4867525b8da21b544e65257a1e2151c8735243814a2b1253bc31b058608ec1c08a7704b948f64be806f138948364b3806f13192b161f18a8d8356004a48bc96500de260a487c90f00de245a4f2c0a502ba48ac28885dd0bca17bc29885350a6e14ac0a38a7915962b2456889e50f3a024c55386a9059a07fc38485810b062b1456983410742047c1a2805f151a0c8c53dc261070229de3f388450ff11c263ce84c510161ea440e88370bb213cc38641ff845a08a45469235064609843f387a90ff207fc1c045d58246035c0528015002e01f40ab8005000e29ec390870905820e141c6925114ee247416e82d7124624942ea8313248d29de1c6838505c6496c1898a76a1b314cc38e4709802a029493181230032001c002800902ae01fc00b8a7b0e1224a448e920d070e0e0c93f90d9036a06fc301862b070643643908105013a48f449b83830e42035c17d892706b60d8418a8249124a24ec37986d121b548f61c583870706137426f92430ee60cb449c50d98e42035c135831521b1483600a9263020a026c906832f21b1483639080d7241938fe71f8e3b0741483618990d985f6249a384c721020a029491585110bca17bc29885350a6e14ac92b80a114f22b2c5648ad107060e1c2c2879d241a06fc30483bb21b21a8c262880b0f52207441b85d909e61c2286cc77321b21a94569520d8e42035c135831505f62ada53dc12301ae029400c8015002e01f40ab8009000a001c91e920d070a4944082925f07320e541c6810505be0b8c1738a79150e29cc19280a1250205c45378f1509ba0ecc26f8a7b1e3e1624353811115121f3c3bb87ad0c7e1f8c0ec528182ee07a2937c387070618dc0f7524389ba0ecc26f892b0b12)) (q (ReplayFast.packedGroup 6 0x3b405780770012001414280a124aa018437c80fb05d20024002800724f209540048005034e09ac1dd8f3723aa3c9a37cd22b0a62028437c9268850b48ac29a85310bde057403b8284869b029403b834d06c203ec91585350a62051c91585350a6205069178141106b05bc030434d869a48ac2f785dd01fa03ec39e87928df30cbc07d44e789ce01bc0368a9689cf2b1c0358c00869b48ac29a85310bde0574142c0a124aa01840a04147877641520a0c3bb1e0d03b605780a5002a005c03e807f02ae0024002800702b203b40a082c1070a49440a685a10b7a170c2e385c9028e03cc142895912a2253c4a28799069a1ca427382db05aa25544a086cf0636169e3c192850701139e4ac8799129e28244a6894324e602644a04285872a0e1416e82d705ca2d043f28157122e48349399248828f02940ac8385029a17242e185bd0bb616841cc838d02ae4974486895912a2253c3cc857f1412042c4a687c90f961ecc3d48815103a176427385150a9e255439087231652255a0a0c0ed0032005400b86f906d205044a3893f00de252c2e387f082830a1437c836d06d20d941af838b07060d140768159014a006400a807d00fe055c00480070282171c0a380f50fe226cc4cd896b131217544d587990e52169c08b8baf0bee14444d489af0da20b244e88783109e1ecc3fb883507021c3418e86a324c2257a4d4c52f0a52269c50489a8975f121c33489ac934b05bc0df47f1890a11aa0a0c6f906da0da41b280ed015e029400c8015000e48344d2923d0fe217742ef85c302822eb492d86f516632b1483047f1802a03b437c8369000e055c03e835f24920d94906836d247a1e649398917003226941c38285071605640528009000a051c07a87f10a4e14cc92d86f5022614b429392491e4205bc25489611eba13bc0e089728fe348f490687f116622ebc912848b0da23142912c6f5244a31d637986970a0d314604c8113077a3d32598c1170bed1fc63159275037a1c7435f86b50c0a1bec2568506850b1be41b6836906ca0d7c1c5834501da05640578019002a005c03e8157000a2cc44a3890d12b225144a1893f0f320c7c037810912961f243e585c7090a1ecc3d487f10ff20e04164828512aa0bf429987290e4a17dc4a8859112ad2cc637c836d06ca0d7c1c58383068a03b40ac80af014a006400a807d02ae0014598924518a2171c63a814698a30db41b4836506be0e2c1c3834518a1491648a89b3133626243cc831f02121f243e587b30f521fc43fc838105920a144d782fd0e421ca439289ab13621af42c8877298eb491463a528d89e20a3c4c852458a5a027263ac48518ea17da71ec68d0de531d6080858d013931460ab920d134a48f4924890f0f320c7c08487cb0f521fe41c082c9175e18ac0df853304fa49d25d7c9c100de25e22eac5d513651be60768159014a006400a801700fa01fc0ab8009000a001c928814d0bb617742ef85e10b7a170c2e385c9175e03cc62886f912b225444a78799141202644a646f986720e840528229134a1be45d68e3d048e31d4908d2250de11be61149249247a0ce49068bad24b6274408992110deb1bd42fd86f8a4233d04790828b034e3cca4e8c25324221a4c34e87290e4a1dcc4e84c5182ae31444a08959129625143cc806f24e624fc4a1819319470ad415e8c718d320942628cc5118e12c966518b2498e3055c6388229122e4924939920d194638f60c682b49947094434c8c75831a0af2638c11507412ebe0528159029a17242e185bd0bc2176c2d080ed015e005400b807f02ae00240028b31175e24344ac8951129e1e642bf8a09021625343e487cb0f661ea440a881d0bb2139c28a854f12aa1c8439487230d7e25144ab832f0ee52ebe0528159029a17242ef85dd01da006400a8baf18a31e645a08bad13652ebe002807d002a006405280af01da2cc45d7925102b205342de8100989b055c91e890f241a04241a9828524892ebe0ac814d0b92171c2e185e10bbe17740ab832f074208b411489a5247a243c5d68961065204243e587a90ff22ebc906824505720ad4187860517631a543784baf86a60e0410182c912f125864ad806f12c12eb631583e296831e643ce89d6967f1ec44134b3181da026a594c6bb0ee517563cc85d4964b061c15a45d593122604939899a81db056405780a50032005c03e807f02ae0024002800701da0b041c2839505be0b8c16c82e724a205342de85c30b8e17245d685d501e602545928b2924e62ccc5988a09165d2ca65a08b4314122cfa592cb29164a282459345d5802e17545d6c7990f3a2e1a2eac0af002e01f40028007041a17525d0c7ab10712c2e08589f78bb21f2c422881c8bab055c2ea89f7064a04243e587cd0f521eac3fc87e9070209741448a1396720d5c58649f793fa01bc4fb45d5961601bc59140ed82b2029491585110bba17942f785310a6a14dc2958147029a0d141af836506d20db42ea80f50126284c52080ed0f321e7467d40ed974215ec0768c4f14ee31ca5d0cc5114ee31d2520cce7189a31c43ce8a76942732ac3ce8ca3194a329c504c57b01d917561a285d516762d5c59589fb063e1e7416487e3a48a04222eac0a1070e17545098a211476290451686d30fc605bc0e08a088fc706d40df860307761be486d45d5870e0e0c1a285d50212) (q (ReplayFast.packedGroup 6 0x1f7c3d1897b12d30c9c92147df82b61f7c2fb495b8b2616644ba8a0912e11f7e28a82cd0f3a16e42e2897512fa1b3c2d3896913ca08b411a895b12ee0c8c1c087f90ff61ea43d587df1072076449dc6790e1d169e166879d0b4d24ae24285bf08d5213e242806b026204bc0ad81570f4a18ac93a899b0e3a0f9435189730d9a02b437c834d12ea1b844be8799141225c435d884f12f50a460038005001201fc03e8017002a00640768077028202bc0ab8923052207d4114928b126a24944958915126d24ae03b80ed002a01f40ab8007000224ac03a49358452061c103492b8f3a056c939892706660e843d087a71276199c49a491582b61e9431583a1037e0cf40bc4291814a055c54682912469213e193857d0e4615e63c18763109e21444204291a4c60a421abc4c312550a460ad892324a6245449b879d090a266c498857906ae0a442fb4357859a1e742d085b90b8a24cc49d86cf06ae26bc4f289270b4f0c6c39485a693cb056c199835b074126be11a86691269266e242815b0b7e17dc1ee8599130316741de45799246056c9298915126e1e741668485014a24c428a8981125e1aa43848a090af231444994981926e249449886d3090a056c2cc85f70b8a1bd45988113158a3c8248ac4850a6618ac93a83e5121b137c04f4141814a055c91580d50126025428885dd0bca17b429b852b028201ac097890d045226bc4cd891513020b0c1668c7693370d8c5924981922a26044cd879d19e202b463b49af86660d74934499b94ee290418d8c770d5229ea4c0cc69015a329248acc43015a313a486c15709ce300c6028bd318161aa4166879d0e1228242c08c0717fe0fe40ff81130776111a0ffc1470add0506052922b0a5614dc04a809301aa04145658ac913ca2a9c56886a9022a0b343ce81ff141249a4566834501ee2adc18d8a7a80ef03b40578019002a005c03e8157000a05041608077121a251c53c89fb05be0b9c0978b2113362d5a486c2c105ba0b8c17289811252245454b89ae80ef05041ca838501da02bc00a801700fa00240028007121a01dc48e806b041a24fa144c48507320e543ce879f12aa254c084c6250d1101de1cc83970582055c03b853505be0b641738109025e01b414484851b1a03f437c83dc9b1b36340bb8f009b1b018c6bd817720a935ee1d980a096170e341c2830d0626276e34e824e85132c8c5b3899b13f904264ed8a73150e29d4192879d02121f2c3e687a90f561fe43f483810512097254bc12f13370c943ce87e2924301bc0368920921b0504171925c828303b405780a50032005400b807f02ae00140a0890d128e29e44fd922b026214442988537169e2d5c2c2879d161524360a080ed015e029400a801702ae01dc0048005000e035448e806b025e04c4036893f121a252a4a2c35d0741243e34785fe921b029406a890d121e266c4a249d1844e07ba4cdc09d0a5a121448e80a501fa004c0c983dd0b72250c26880ad0a0e253a4a2cd791afa3c047838d7b02ee05d437c827704d6089c4a883a11e0a15fc1b5835d06c6042c4ac894512861f24394828f0f66213c3c1490f814a0354487428587660f720a0c0ed003200540a08285133624a4035896b045203ec1ae87e49337266c4e88285028203b40528019002a2a5a628c5b90bed2a5e04e80fb01fa0d7454b8a8d951a20d237cc4850b72262437c85f707f22b1e29683bc93372744142814101da006400a899b158d3136147824292bf08a44af818903692b1e0528a8d106a03ec04e80a5158d2ebe6c58d8d07412ca61d98595088d2b1e07e8a978b720cbc242852d08ca0f8c1ee83ff0c46137c56285ff049209fa345c7a70d152a36037806d246926262c6858f077924b624585b9122d20d6496806b12dd17563fc8380850b050407680af0032005403e8157000a001c142834507060e2c41a892900d625ac1b5835d06c649142ea483593a20954142838b07120504057801500ee00240028007013a14b441a8485121e3c04783827d04d6137426892751e0a17dc78585c50b7e258437a928d1e1d2586140823e921f121404e852d152e0f7241ac141013a2744142838701da02bc0528019002a01f40048005000e20d47808f0702de09f4487895f951a06240de490f87160e0c0ab890f12c24a1c035895e906b027403b898906ba0d8c563883520a92b1e1c3838b0706137426f83b300d205bc93081b5037e07ac129927d0c5217f43b9865c9313029403b890f152e4154708816f04d6258483a832913120d6c1b08c4c952f0ecc03149d18282026a4d5c6790ce526a6056898c850b05040768019002a0a14494806b12d6266e114820c850b050407680af002a00240028007050a026a37cc48508c90a160528077013a0a146bc8d7d1e0209dc13583a11e0a08a40d38f03056a0a2c1a6c92500d6259a142c2850df237f2142c285069a01a24c4c9612492070491a895f80da25ba37cce1302de0ecc034434d8a5a122c1d9905507ca383c13b81b107410a160b78dfb24a9050607680af014a006403b8009000a001c91585dd0bda14c429a85370a560d3414281410df203f407d830506b6257c1dd86f51e6e3d341478c7718e61b3c63d495f80c6245e1fc84648df3139c1ae80fa828f12a4255869b0ae505060a380a500ee0502142c0a5245614d429885ef02ba) (ReplayFast.packedGroup 6 0x24ec49b87a5193a327c75f86a7125a311249dc7a50f4617cc2f786910d8617fc1d9862307b524de3d087a719321e9464e860b18f624d6304892f8be617bc1f1492d8f4e1e8c1ce8399134a197a495c83b108d1f1e3d887c6836f05bc0db49299d020bdc76349238bfa247e3d287a3123b09f43624917861e31ba35ac6390d6924560478062909f162c08848099daa0bdc74247f1801e0eb23efc7a10f4a32743d18c9f0bde1a940a28c8e8e13365c0e98e488d6b1e843d38c990be617841ce838b041a11a45f6866b190d0d3634d834c8b4f1a7418582528af300ec1f9451183fa399a1b1c69323650d5e18580fa869b1e8c3d087430ad239e2191c7a10b8a17da18cc34f05860e02160c22d02de06d2148c79d0a2a168c2ec428997421fea0a2c48b050905064fb8110821306f40dd822d02f103b62f0846a815f0e2c2f0814a80ef006400a801700fa01fc0ab8009000e03b403b80af05820e640848141123a251c035806d127e252c1448145129a1ad428885270a66253c4aa80ad1412250c4a882d512821aa43848581125a25220a2c4850732056c05285990a5a17dc2df87de828302942bc82d7021224841a68835028201ac056896b125625ca0a0c109124220d416b834d05ca0b741cc838d058202940ab8929124624dc3ce9273248e497c497851b0d520514191891f0282149c4988a090e1224cc2c080f706ad0506242899b0b4e24c4504893282130e541c682c102ae0b7c17182d905ce0504098806d05222c845958b570f3a49cc59d8095169e146c354814506460424583429185ce0b6417182df07320b0429a8095052212142d3831906c62c9c5bc8b6d16ea1e7428d86a90af6256a18cc0ad16662c7c5978b350af6146c354870885230e541c682c116ce2c8c5968b610f3a146c3549273028a2cf419181091611050617382d905c60b7c1ca838d058229cc53a8a870f3a49cc04a924714fe146c3548145064629bc084cb0b02264a02057c07701da02bc0528019002a005c03e807f02ae0024002800702820a4448e894700d604bc098806d127e252c18c81090f2e1e8c3d2923f12aa02643f8894c8213029408480990d6a149c3efc94f015a250c0c98012863302944a083190f2e1e8c3d2923f2496255218cc941128e12140848319129a1ad428885dd0a4e14cc4a7895514120b3435489510e12160448b89488d6b253424285a706c62544504894e8633251c296831882131e74084895486c712140ad85bf0bee26041ee4109890a1e7c4a9822b02110c664a3848502b602942cc85f70b7e253c056894306c60c641d0822702e21ad40898f1509a213bc78c46b5a0aa134427790588633251c18c833d068205c449e923f101225241d9811520a90a4605281572456035404980950a2217742f685370a5629e45908b4f16ae2d4403686a90f3a0b345048b4d0e122d4c2c089171695050603b80ed014a006400a801700fa01fc004800702820a44494806b12d615e60c480128523001c002800900fe01f400b8015003203b403b8141015e029414887df0af2149c4af806b014a25cc0568915069915e60368131025e055c4a285790f2e1e8c3d280990d6a24ac4e089c313721fc628d89648d6b24d43d287a10dea1ad44c889cf24b6260a35ac7a50f4217cc05280ad13322654367897f166115e6114833902b60e841b5835d06c615e45a086b5125627144ce898d13821b4416480991372146c3f889bd0b2616dc2fb848b092226d44df85810bb2207440f87a90f56201441c893b08451ad619c815b04520e841b5835d06c615e45a0884f090a169c04c86b5132227344e7899f138e272c28d925b0fe11ad6056898f1412264a2bcc62b24ea1afc35a871d0d461af449586cd138627144ce89b90f3615e24a2c13100d602940ab8a8d125625cc04c89710a2625143cb87a30f4a25ec4bc89658d4a160c4adc5d9252a13124a2c4850b4e25d4504879b0f3a25ec4bc86bd24e91f7e4af87de8fe31e642bd87290fc317643f087828af30c8439285830af11f86941881a8d6b08a431592750d6a1c740de818b0df51f7e0ab8a8d0fbe17743f847df890a24ac49887df126e1e7404c892f141224cc2d3838b0fc238fc48f4915831a004a3efc4850f4a49d435f85a70d7a24bc49989390f3628222d3c15b12ed0a460038005001201fc03e8017002a00640768077028202bc0ab8291025e04c403687df0b4e14442f785270a6614b44ad884f126a08a40ad8915132227344e382c30f3a1aa49398145133e0c644a24915815a26544c7879d059a1aa4504870913261604496898a909f26ec49a89a88b4f08a44b28915090a213c495893502b6169c4c889cd0f3a49cc4cf833306ba0e843d086f5139e1b444c145a7815a26544b685a70f42266437a86cf130738bc4bfc1131b39169e0ad83a106d60d744cc89870d9e169c4c989778b2631424b6c2cd0f3a0c641a08381132e1fe435387a912d31f9c13049158452056c49a898d058625b448a89c10f3a49cc4ce833307421e8c4b489c292db0dac1ae89c524fe26724b2c9831256256e4c280ad12fe24d61b18934909f12145d647df80d602940ab8a8d12ca1f7c28885270a6614b44b9897912e21e7416686a914121c244ba8581125a25b23efc48500d604c40978157109e25e43ce82cd125625cc056834d12b6)))) (q (q (ReplayFast.packedGroup 6 0x23ac0ab8225090219fc41987af0f7a02141068469182601bc682496b8f421e8c68c87970bd217841c9838b02a6162c196876710961ebc3e8810f01ae0c4c2b98cb301c6343a4a8c7a30f4e199431f87a50f42345c68c8d130f2e0b44111860d12a20164523858b065a250c3b385d7109219fc4b2c7ad105d25463d287a11a2e1e9c689860d04460b4431f879711d6018c240867f105a1eac41c87110a36026468449158f421e8c68c87a51a2e1a9468480990be60e7c1ce8914929b148c4a14937873a0e4c0f448c9873a0e4c0f547df820a0744321804d00d2365a3dcc39d03f30e640de41338266010c3d087b913321f7c63d85f3073e0e74011894c82671e843d38c990fbe31ec23e87a5193a182c3d18c9f11922e7c3218797043e19fc41787ad10421ff441687ab0f8620ac3d487cb12a207e476486a7188a1ee44cc82d302aa24dc28f8099019e04cc51548c98f421e9c64c87a5193a1f7c63d860b03f21e8c64f839d072625943538c45119231f43208ebd03d625a63d387a502de18d24b2c7a112a21e9c64c81f90f46327c764864118fa23263d087b913321f7c63d8023128223223dcc9370f421e9c64c87a5193a1f7c63d860b0a3e07e43d18c9f0f2e0e741c9896b12ca025c04a8c4514560c9c16687110f7220dc0f987a902c225a24b2c9370f421e9464e87a312ca327a4b5c951126e1e843d38c990f4a32740fc87a3193e2e7c3218ec912cb1a9c4b24951926e1e843d38c990f4a32743ef8c7b0c1611f43d18c9f0f2e1a8c4a8862d0bf61b144b58b9f043e190c195867f10561ea442187670b160264515496b92a21e943d187a70fbe18b42fd86c50c0618d41cc82c08f73010c3d087a719321e9464e87df18f6182c28f87a3193e1e5c4a187b90c82232402e8c7c92a31a8c49b87a10f4e32643d28c9d0fbe31ec305851f03f21e8c64f85f30bd23af43218641173e31f44a8844b0086017402f88c914561ee416982cd1332259604b8c4492a3137c49bc7df07761e8c3d08c9f0f4a327464786a50f4e32643ef8c7b0c1607e42f985ef0bd20e644ad8c7d0896010c4b2895f1d92190c5cf805d00be2324515893712a125962f485f303f21e843d18c9f0f4e32643ef8c7b12b631f422580430f4a3274305839d07323af43218b9f00ba017c4648a2b12a20b441668b39134a31124afc7a70f4a1e8c36185fb0c59256e32083a51d311f7e2f985ef0fbe256c1de83dc92b71e843d38c990fbe31f423c87a3193e19042c381f90f4a32743cb85f30bde25141d183e30c12255446482250cfe20ac3d488050846013c515809909be31143538ec892ab17cc1cf839d011d25162f785f307b91f7e4a281f90fbe3b244aa81f90f421e943d185ef0bc21b0c34686911d9a3ad428284ed192525562f78144928b17cc2f7894507b91ee63d187a1193e0cb42c587a71932120411281570f4a32743cb839f0f7125463d187a1193e0cb42c587a71932120411281570f4a32743cb839f0d4a146c3dcc711106e20e43d487ab0f961ee440f810f010a176406b812b015e2ad24a2c7a10f46327c4a287a5193a1e5c1d183b3191e1a9428d8583125e182438888370f52202c2624133814a1e8c3d08c9f0f2e17841cf838b0b160cb42ec810f070204cc06b8149156925163d087a719321e8c64f8643173e1e9464e85ef073224de16882d3059a2ce44cc8c450582004491546b582de18ba0fcc9370d6a18fc3d087a5193a1e9c64c87a3193e1e5c2f785e90cbe19740fc89450ba6175c28d851f0a46323c63d899907661384351809514560cb43b388430f52250441588c9129f089433f494583f21e9c3d186b50cba24dc31f87a10f4a327464f87970bde17a42f089450d461a943538c8f188a138404b8099085a266451581550b160cb44a787a90f96210c086876501ae15bc64a85490a963a924a7c7a10f4a327416981550f2e17bc2f087c1106e033c38780a509ea1b342848c92928b24dc31f87a10f4a32743d38c990f46327c3cb85f3073e0e744a28a2b02a6162c19689430ece0df4421884b0f521ebc41587d10cfe04442408043129b024446449458f4e1e8c35a865d0cbe24dc31f87a10f4a327464c8797128a1c4441c87ab105a25044648949844a120433f4947864e1d9a4a2c2d3059a26640498c4492870cb42c587110ece20dc142c845108507e63d087a5193a07e459c82d1092e1e9c3d186b50cba197c49b8c9f0f2e24fc6478943050a1c443538c45128223240108097133125062f9839f073a2502142c7970f461e8464f87a5193a24dc24b81f916720b4449f8c8f0f4e1ad432e85f30bde147c1428c7a92871e843d38c9904461e8c35a865d0cbe24dc31f87970be60e7c1ce88390f5620b433f84811192250602e8090927f1a9428d85830e2224f62609293106d24ee00783b083f307e448bc691239507e63d089170f4e06643d186b50cbe074449b839903f23114930816f0d3e17fc49d81671c8924ee3d186b50f4e197c1cc8603058124b629d84e3095d07e63d087a5193a31ec28f87a7193211f43d189370c7e327c3cb839d07161a9c1668ebf0e2218b430188391cd21eac416867f03f208245f649178f4e1e8c35a865d0cbe1e843d28c9d193e0e641c9838b127624b431185ff0d3e1a6c9308c450d4e202448b492d8f421ad43d387a30cba) (q (ReplayFast.packedGroup 6 0x17bc1ee875b12da33f24a8c6d31a9525363d287a30f4235843698d50926f1e943d186c501321b0a0f9c64517a1042608482010f4e1e943d185f30bde0e741cc81f304fa48bc3628177002217ec0de86b987ba18b20f9c12f12aa018c49b87a30f421e9c6af85f3073e0e741c9809103e624245e880510c8a365a084c2010d4604bc3d387a50f4217cc2f7839f073a0e641c9838b0212027405088c904fa49a40da80bd01760f74047813312be018c4a689371aba33ec4ad8d428213080409786b90212026a3aec7a70f421d72084c8c90f4e1e943d185f30bde0e7c1ce839907260e2c93480bd01760f74047813312a217bc2f983dd0d461e943d083990212253467d8b87004a241a4a6c5ef0be60f743d387a1059225344b68b85004a24124a6c7a70f421e5c67c8b5b148633d4320860d0a2a250a464c39d07320e4c1c5801124d11ae626982010d4604bc3d287a10bde17841ce8399071609f413780970d722324008850724220ae4099894d04be06fa4a6c5ef0be60f743d387a50f421e5c31a87e90c822564164896d16b6290c4a689b292db182c1e78e9492b31e942f785f307ba1e844ac48c98f4e1e942f985ef073a0e640da88c923a60f92464c399073a06d43d287a10fd21904464895999f6275c0138b8691930e641ce81b50fd21e9c3d286350f421e5c4648b5b148626cc168894d8c1a2532464c399073a06d43d087970a3e182c7228e65033628144ac82d312851fa63d387a113aa2e140138cf88ebb19043238bcc8eb71e9c3d287a312be18b404c87e884bf1e9c3d285f30bde0e741cc81b507ba180c316420189be0ef2098c6a7064e097c38887e7108a20da097c7a10f46346410089150f4e344c097864311922eea097c131002204ba098c915040239243d0839d073225b2097c75b0c121e9c3d08d130be60e741cf808f11d608943cb84810cfe20bc3d688210ffa20b43d58839122a373c6b587a51a2e1e8c68c85e107320e4c1c58df124d205344db8ad70a460b4c098812f0e2217643ae838092e71a4c8d4496d836a399c0cd8b5e8f7f1ec43df47b7873a08043d089150f4634643d38d13072607cc5dd86430e111d6e100875b122a23223adc201122a1e843d28d170f4634643d38d13073a0e645dd86431d7a18340df8b5e8403080413e897284031e943d08d170f4e344c3db8b5f0c1a24543d18d1912da1a94684897b1d7a1d6c1008c1313030e741c5820c8fbf080c6e542018f4a1e8468b87a71a261edc5af860d1ad225cc11182d10fbe010c3d18d190402026490f8a4692ff15ac711497b8f421e9468b87a31a3225b43528d0912e61f7c3d38d130f6e2d7c11182d1008624541ce8399071625d431786010412304c288875b04d6026415b8a470266054c1a7921e92db1e943d08d170f4e344c3db8b5f0c1a3afc4ba896c92e71edc0bb49518c5a1fa62fd86c48f6f1f7c3d087a51a2e1e8c68c87b70d4e1a9462b8d0902de026403347b78fbe010c0b087a50f42345c3d18d190f6e23ac3f48a4700ce162c196816f18ae0b34427c15324cd1fa63ef89150f421e8c68c87a71a2601644a847b7922a1e843d18d190f4e344c3db816f1776190c13e8ec88f6f1e9c3d08d13090208940ab87df008605843d28d170f4634643cb8c57064e0b344b989b704c21f9c3f487a90f561edc3fc87cd010a0e044bd884f148d25ee3d287a30f420e7c0898095015e1b2c56b81291c5525ce3d287a11a2e148c16687a31a320c9c3d38d13090208940ab87df008605843cb85e1073e0e2c13087e70f521edc3e087f9010a033c1c080a5025e053456b47df922a0e741c981ef0fbe1e843d38d13122a1e8c68c89519776190c9078ec88fbf1e843d28d170f4e344c4b9860d16be25ec47589150f46346435386a518ae34240b78bbb0fbe25424bdc5f3073e0e740484973922a1e943d08d170f4634643d38d1312e6315c4bf898102de25ec5dd8a470c863b2404c86a51a11260648a839d072607bc0ba497f8f4225cc13e8c5692f71e844b98c57122a1e8c68c87a71a2617cc1cf839d02de2eec04887df11d525d63d387a50c0606ac317497392ea24543d287a11a2e1e8c68c87a707320e2c12a86a712e63b241b186c51d0617ec346862f1d9a06ac4bbc9771ccd25ce3d087a31a3224543d38d13073a0e4c4b9497984720e641c586030c0239a47698977856e0a340994975872624541ce87a10f4e344c3d18d191d7a25ce32181ef177524563d287a11a2e1e9c68987a3073a0e4c1c58665122a25cc4ba865d0bf218dc0f492710c5e0d8c5af830f0c1a24a46594975922a1e8c3d38665073a0e4c4ba81e90f421e9468b87a31a321a94684891512e61e9c3d186650f4205bc5af85f3073e0e7404888eb0042025c4db497592e624543d187a70cca1e843d28d171a2624dc0b78b5f0cba18342fc862f1d7d25ce48a87a30f421e9468b8d190be60e7c1ce8c5712d61a9c6cc809111d625c603c8dd092db1e841ce838b041239a40fe8c12926f1e8c3d389370cc925ae3d387a50f461b142fe865c92a3026452349158f4a1e8468b87a31a322544353891518ad25463d187a70cca07943d287a11a2e344c1ce839912d606fc5af860d1d7e19742fe89510d8925ae3d187a70cca010c31f87a11a261e5c2f985e1073a0e2c304865d0c6e18e44b58a4700b2) (ReplayFast.packedGroup 6 0xde40df81bd02c209f448f817918a61a3c4a082cd064e098418788e50fce32bc0ab82250f5249cc3fc81330702061c1a48c0e86f317bc2f983dd0eba0424205875b1d2a00241d540f386f21a9407984b10f4217cc2f785e1073e0e741cc838b07ba023c25f83a512563afc6e88e9d07aa1d6c47281bd03120044076814d09cd24ae3d387a50f461b0c414c5fd0cbd12fe2f9839d073e023c07985ef07ba0de428d86a509621e843cb8399097e232491580bd017604cc1648829037a24ac049875b1d2a250c1e78a428eb71e9c3d0893f0c161d6a49fc7a70f42261c67c492b87320e740de85ef0be60f743d287a30f421b2c0bb8ebf1d3a39a4725819b079a2d6a414c51b0d4a12c43d387a50f421e5c1cc860912be18b431a893f12f247dc160813118b912fe2f785f307ba1e9c3d2809f097e18d44b4825e897f17bc2f983dd0f42260c22a87e912da23940108b5a88ab0e741cc89a4874b1e9c3d287a30c5a17e432f437981e60e942c184b10f4e1e943d08d5d06f212fc4eb851d013a11544148043086a017c02d8113179e241c10f87a50f421e5c2f985e1073e02bc2328b031a5a16cc03685d9010a175c410482988aa1e943d087970be617a41cf839d0726111c08f863901ae174404684091a5a241c07a80f7160633542d9806d0696176409c87bb889e206a2e8c5f301d911563d087a50f4e35742f9839f073a120422a8907086a02322a6c7c31076207a25fc3790f4a1e8407983a50b061744535832d0a9a12fa2ebc7ad0f7515363d287a114d61e9c6ae87970be617bc1ce839907260e2c3e98b0307ba49a467d80bd0a3211f46a785af0282010c2eb854c8fa717bc1cc897a8baf17cc2f484470f4a1e84090882901fa0fe4696454d8be617a422383e70f4a1e842eb8b03105234b41fc8d5901ba16a4709810d09721f4c2a687b1103120a63d287a10be617bc1ce839907260e2c1ee926919f602f43eac3bf1a9d175e2f0839f071602d40a444bf8f4a1e8407985d114d60cb41bc858309621e8c3cb85e90bc20e4c1c5876710961ebc3e8810d01ae12fc4ac86c30d1e1a44188857119aa038c6ac45d18f4a1e844c2809318ce1aac25fce9d0be617bc1ee87a50f420f3c67d43798f4a1e840a9815514d6275c4c280931ada1aac63340f3874a1e943d085f3073e0e74220837901e6055c048890681e71e943d0837909620eec1d284410bde0e6407985cf0bae144c28e8d4f13ae174406b922b0f421e943d38d5d0f2e17cc2f7839f073a029405f80b901220f8c0998b03120e18241a884be8ba31e841bc87a501e6144c6a7851d13ae175c2e787a71aba12c41dd83a5088210b42c187970be617bc2f485e1073e0e741c9811f14d60cb42e885730e421d9442187a9105602441f189070c12253a2e8c7a50f4217bc2f08d590ba214342838697095917463d087a50f4e35743cb85f30bde0e7c1ce80a5017e02e404883e302662c0c483860906a2037425fc2250cfe04dc414844f90a21f52079c379074a10b41d185830f2e25dc079844f08aa1762227c3a5074610b41bc8977096211042f4839f07261744227811f097d113e3d287a10be617844958d5913162c0c2d9844e931717bc1cc80f5013a25ee05a922a92571e943d085f30bc2169422744bf8b061e943d087970bd217844bd8d590ade15cc24b8721097e1d94495880c92f712c43d287a10f2e17841cf838b141216a46a78b03029202e404e40f38b061e943d087970bde17a42f0881b103a207c3d987a90f561f543e5880b10861f0c26284bf0eca1aac24b872118ce15b46ac87270a92151424c854319aa043470b8d4f14d603cc2838093160602944eb813706e6033a4bbc7a50f42160c3cb85ef0bc20e4c1b8832d06420cac5358cd5179e130c06b80f701e6356458185a908aa1764504881b103a353c3d987a90faa202c09b84bf014a125c28344558f421e943d38d5d0be6178423a844f88ca34b21bcc4b1074a110421683a30816160c3d387a50f461e5c1ce83930d4a146c262880b101a1ea43d5881d108e1d9c1bc844f0d961b0c13e85fd03d2197a227c7971d5a366401a83f3089e11542ec43a589620ef41d2497387a63a521d2c1090f461e9c09787a50f4217cc2f0865d0bf218e423183a50d4a34b435c897308ae3a3a35cc7a70f4a17cc2f786b8874b17cc2f084630f4217bc74e8ead074a115c67191fb07b525ce3d287a10be617bc1d183a507b633ea4b5c7a50f421a3437884e30939247675a84ed1d991d762f785f307ba1e9c3d287a30c6a18b412f85fb123907ce3d387a30f421d740f98d5e92b70bdc12049598f4a1e8c4b949379d063b341cc838b12ed248e04889048eb718445c24109821224dc4c2875b0402256c097839d0732248c4ac827d037d24de3d387a30cba17f449b492384021d6c08489851306256c09787a50f4617cc2f785e1073e0e741cc838b12d61b2c2698959037e06f40c8818d124600442ff80ed0266141c0a6868d080a25ec7668e9f08223aba4acc5f30bde0f943d087e912b219044b68ebd130f18345ad49858f4a1e8c04a80930d95260e2f985ef07ca1e9c3d287a113aa275c4b689b28eb7080408485f30bde0f743ad497b8f4e1e844c18af31a96029c4bd49838f4e1e943d086d3015635744bdc6411be1256e3d187a10f4a35843d38d5f0be6))) (q (ReplayFast.packedGroup 6 0x1e5c2f985e1073e029406787c10f861ea43d587cb103e129c5348113015e2bfc23b85d90b6611ac69544778f421e9c2f9839d073e023c48285ef0bc211dc23f847b1a5633e409784650f5b10bc1ee475d80861e8c3d087a71abe1e946ae87970be60e7c1ce84230fa602ec05e841d15fe04cc6a5808f14d2054416483510a2a16bc482858b065a13ac04181408e7f1e8c3d087a71abe1e946ae86a50d4e350404b8c648a3f1ec43f744bf90a21faa20ec7a30f421e9c6af87a51aba02544c28d410d4a1072211c39d07320e4c1c59268883b1e843d287a71aba02ec05e81330dea352c3698ed2874b15c4390876286ff054c06e85a913ee043a1bcc7970be617a43e58843094e1d9c02183198c7e112a148c83d04c320943e2425d843619fa0ecc379079a04c60fe8e6481e71e9c3d287a30f421e5c2f985ef073a0e641c5826105220f7407986090c5a18d41d285f90c06180412f865d05820584104894103b204c46ae890718ce30fc23e8157044a0c9c33f882b105e1ea43d687e70ffa0c6409982b7057a08e412e82cb0176275a098c5ef0be60f7430181d907160e7410487a10a3e04c45ed83cf06f307f472b41318c121e5c35382cd12f204c20ecc38b073a08243d287a119f6314c60786a703fa39a2079c5ef0be60a441ee826101e61e943d0839f073a0d2467d8ceb06f23afc3538c53012e260c0ec8b5b0042023c47241d985220d242f785f307ba1e843d28cfb04c20de475f86a718a61e9c3d1839d073206fc22a81d90cbd0de614882610bde1e842f983dd06921e9467d87a70f460e741cc875b037e076432e865f128211540f288e518a6087e35389711b3107663d080f30bde17cc14883dd19d61e9467d82610bc218e42318ce303b2314c353919e83b305843d087a719f21e8c2f985e9013205bc52186651766054c2c5832d088e087c02181d92442129a148c7a50f4217cc2f7839f073a0e6414883e307721104048837919f6241c0128b87037a1e943d080231192275a1bcc5f30bde0a441f183b9085a17842318261052217cc2f783e307760e741cf83b9088202441bf842d0f4e1e841cc8379037e06f41d583d319f219ac607818b030e115c3d387a50f461e8475686a70dfe314c757816f10521bca1d5c4571d510dfe3d387a119c634ac478860b1d7e008c35389c5012e31621bcc5f30bde0f8c3d0875b1d52115c6718b6b004a23c2148c2610f4e1e943d085f30bde17841ce839907160a441dc83bb0c5a18d41d2842d09a2180c300846305821414104837906fe0eac3358cf9077e352a1d5c7a11a46316435391f71d6d0dfe6078c1f077e30ba1bcc7a50f4233ec3ea8d2c852303cc3d387a50f461e842f985ef0bd217841488d43028a1344097865d0c6e18e4231856d1a5a35641f4845f1b850a46304826101e61e9c3d087970be617bc1cf839d07320de4148837f122a11040a280911a8234e447c81570902089433f882b105a20bc3d487ab0f5a210c3e188390ffa0eac62d841d097e108c16982c9139204cc383c0bf2455108e3d087970bde178438786cd0a1a02940678423139112fe3d087970bde0e642918707139248ac211c093017202fc52b8aeb02660cb41a88380883b1e843cb83ab18b6108c3b38377065a1c4452b85230839108e3d087970ba6162c3888a5705a6107604989c887571a9c16683ab0ba61c421bfc609074609843d387a50f4617cc2f485e1073e0e742058665077a197426885f90c6e18e4231862f0ada1c2c20e87a910560dfc211809124e212fc3538ead08ae47ea25fc7a70f421e5c461894f18c9108e3d187a7081619942c387a50f421e5c2f785e1073a0e6402181e5084606d440387ad0f9e21241d584a7097e141c28282b30de512fe62e809914b9129e196811086ff17cc2f084630f4e1e843cb837f1ace19fc22b8d2a852303cc13083790c120e8c3d387a50f4617cc2f785e90bc2129c0a284d1025e199432e85870bf218dc31c84630c5e15b4385841d0f52207441589550a2a1e9c3d08797052216ac2ec815706fe19fc48242919a4a23c40ab8290883b1c2c2c387a10f2e201442183ab097e108c20e804307d249c462c470b8f4e1e8423c84711a5512fe3d387a11aaa317c23c92710086108a253c4e30f4e1e8c3d087970be617a42f0839f073a35041de842d0882024447c81570902089433f882b105e1ea43d687cb10420a4469d84ab0ada15bc31b874501ae03dc52b858b065a04321bcc6090f4e1e943d187a10f2e17bc1cc85fb0bfa18bc32e865f23d205144a08d4111f2055c24082250cfe20ac416882f0f521eac3d68843107220842538d3905220de469d87210d3a1cfc9308cbd18b60c6c3538760894f1e843cb85ef0bc20e6425385050d9a1a6437492610266316c16486a70e15129e3d087970732129c34f8d3b24c215f462d83ab8d4e251a1bcc7a10f2e17a42f083990a2a0a4469d856d0d3e498462d86a7059a1c42148c57d0521098607987a70f4a1e8c3d087970be617bc2f485e1073e0e74084826109be10b422083bb1a82350c361809107c61a34347869111f21824282856d02ae1204112867f1a7234ec417857d0f5a208414842618f4a1e842f985ef07ba1d741a4826119f50d261e7897284c31d742f785f307ba256408486a301e61e9c3d08797073a0e641c9838b19f2) (q (ReplayFast.packedGroup 6 0xb4c291832d0b16054c3d287a30f2e0e641c584b10d4a38ac08686cb04de1f2c09482b880ff01ec3d087a707161784052839f02922bfc05487a51aba148c024853b0f46357c196858b02a602dc03f8d410d4a04343e687ab09422034260407f8f421e9c1c585e100f602941cf814915fe17bc05480a71a9604cc25185090dde01fa094c7a90d9a20dc38640b787260e2c31d831280931e843d3838b0bc201ec052839f02922bfc3d387a100f603642f9839d073e01640468905024635cc024800280ff1ba42ff407d865a162c3cb85e90bc21a8c14483a480f71e843d38059073a0e4c03e807b03d22f3203dc7a30f421e9c6af858b02a601ec3d487cb094e01642f9839f073a0134491407d80f61ea43e587a30f421e9c6af858b02a601643d28d5d0be60e7c1ce8091120a01fc6a080b70d4e3194253804d179a05bc03e80970fd101f602c87a10f4e17cc1ce839f012224143d18d5f0b16054c03d87a90f96129c02787b700fe35042f7807d249d02de3d387a100f61ea403f8d4110861f2c3d18d5f065a162c3cb87630ece18fc39087a10f4e17cc1ce839f00b2024448287a31abe0cb42c581530bd21784253810d009e035c3db844b09be13442b88eb70a92355203fc7a10f4e17cc1ce839f00b20244482884310161f2c3d18d5f065a162c0a987a51aba1e5c2f486a50a361d9c31f84a7098a013c1d1844b0f6d01f64ba87a10f4e17cc1ce839f00b20244482807b0f5220143e587a31abe0cb42c581530bd217844a283a3076604bc027847b021e361420f80d71cf20f9c6cf8573025101ee3d087a702a61e946ae87c100f6275429182d3019d01ee1ce839907260e2c93480590f421e9c2f9839f073a248c3d087a50f4e35741958d4b0a2a20743eb87a31abe162c0a9879700f60dcc1648133016e2bfc2d785d900fe04ea03dc8370f421e9c03d8c650f4a35741958d4b0a2a01f440e87f90fae1e8c6af832d0b16054c3cb839307160e0439f870d0da604cc05b8aff0b5e0d2c2ec8cd1048a0c3406b807f026901f63d387a106fa088410e8b85179a1e843d287a71aba1e5c39f807d0e210cae3d087a700f6319441b87f90f46357c196815300b21e946ae87970be60e7c1ce80b9017e2bfc09982c906a20e0439f809701223504482851b044208743888b85179a01f6304845480f71fe43eb87c10f461e843d38d5f065a054c02c87a51aba1e5c2f9839f073a0b343e189d50656173c28a8d4b084602e405f8aff02660d441c0808d120a01f43d387a10bde0e641ba807b02762bfc05c922a80fb1e843d387a51aba0cac28a8d4b0b9e1f043e189d5059a1fe43eb87a31abe0cb40a980590f2e35dc05c80bf15fe04cc1a8838100fa04ea195c7a10f4a1e9c6ae82cd0f46357c3538797106e1c3436687110f821f0c4ea87c50f461e843d38d5f0f4a3574353825507320e2c3e98df30d96134c195813312b2232415a47d38c121e843d287a71aba095408280590be60e7c1ce83990122241402787b70fa61d6c00881bc8fa717cc2f78d7b07c91f1630487a10f4a1e9c6ae82cd0f46357c353832d0b160e741cc884f02c206fc0d08b848f870b340a98523019d1d763d287a10c0a0aa434c86f28e171e8c3d087a71abe162c2c18a69013235021bcc7a50f4238f2195c7a10f4a1e9c6ae85ef0bc237dc284895085131e943d184cf0d221b0a12fc83b0f8502be3fd838080b70a241c040598f421e9c3ae89d50f46357c1c9805b065a0c9c1958a6918ca2f340898099098601644828023004233e45c2892f02de0ef412f405b8f421e9c3ae87a31abe02bc2c585830b0e29a46a0812f00b624143d087a713aa17bc0a2812b804633e2076cd4101323192057c0af0f421e943d38d5d0eba2754291815500861e5c2f985ef0bd217841cf838b029a2bfc09580ed06f202a46a584650a0e1434695869723961f143e984a309a23554222812f07d21c2c7558dc3028207cc0368a6900b224123e9c75d0f461e843d38d5f0f4a35746a0809d0d4a044c71581231ba11f163d087a70f46357c079c63f01e50de63d087a50f4e35743ae89d505a6148c0aa80430f46357c3cb85e90bc237a406787c50f821a8c3d487cb1086129c3b18a690e42044c2b98ddb0253152c6aa40ed8f421e9c2f080af07160e7c0a68aff0f4a35743ae89d505a6148c0aa87a31abe1e5c3e9842f01da352c0548da3019e1f143e087c30d461ea43d583790ff629a4089805f00b6376c5e68905025208741c040ed8f421e9c2f087a51aba1d744ea82d30a461e5c2f785070a1a125c36680ed0d46134c386893d1a8111de3d7881081db17843d087a707160e7c0a68aff0fa610d42f9847701da1e8c3d087a71abe0e741c58d2b081218ec1068c3b00e237446e787511bad1f4e3d087a70bc20e2c1cf814d15fe1d744ea81090f8a02a46a585d108ee100a3e2c7a10f4a1e9c6ae875d13aa0b4c291815500861e8c6af8df3019e1a9435387c11a8231943d480990f96129c53444778f421e9c2f0838b073e053457f87a31abe1e946ae85ef0a0e128c2b38d410d4a38ac6e881231be504ae3d087a70bc20e2c1cf814d15fe1e8c6af87a51aba17cc2f785a90b6616bc6aa8d2b1a96141c23284a30ace0fe46a081090d4a38ac0958dd0815f1e843d287a71aba1d744ea82d30a46055402187a31abe) (ReplayFast.packedGroup 6 0x24fe27a828f190124f6763845712551f0e3d287a10f8524ae3d387a5183630643058c0092471e8c5bd91c319e524563d287a10eb634b2483cd230cd234723e1c7c3120e1b443678be4920f1e843d287c302661b4c617480b83fa39b2279c5fb0bf21e9c3d287a30f4217cc2f7839d0716375c4058dd5041a1dec024890703fa1fe46d98d2d0c06372c27986790c161b0c6e78ce3249e1972483c7a108ae307a482ce63051a39f247cced31d720a2474f48b98bf21e9c3d188b90cb923c67338ecd051a3a0a3fdc7290e4e07ca3f4c0410a760fda095c5e90bc215cc1c9838b06261e8c0958eb11c2e0bec4788ea90fd21fec41b47e9873a0e2c104818b0c0a1fa405b48f1873a0e2c3018601041223e4757412b8bf21e9c3d18041119223c402085e90bc215cc0e7839307160c4c1ce82fb1c4e115c339812b0c0618041048e2f11f31dec41b48f1808217e43d387a311e2232476848f18082073c71985e90bc215cc3d287a10be617bc2f0839d0716118c22b86730cf23b1c301860104123b6460d8c1f182e1b3c36880e9182a2f8454c80c50a19239e17d91a091cb067c0c048c9a466197a461c5fb2372042245fc041246522e60208810916717cc2f783e30771213e01e81cc908701040e6483d80820fca41bc7a103e630d43938bfc905f2e443338b8c905b2e8c414ca07009e229a408c40b07e5202e2f985e108d11fee5fa872317f51fe6336866b00911fbe45c88e700e222423f5c05311011fa63bd8eae8fcf01b40378a9c8fbb3434685864317691f566008ce30cd233723e9c4e711b91f4609180748f9b1e7c111860f0cfd0236117808c8f9716ec3ca47c58b8214123e1cbe9238230aa3e0c28d03090f8624a8237011d0f7e1ef85ed07c11ef6245858f0bed1b0636085970ee51eee3d182e10d7a1c6a3dbc3a104c607a23d9c32d0ec91ec62e4836d0f2a1e4c3d7c6950c0249323d5c5db0bbe11223d4c5270b7e12142fb473f8bb21eec09d470b8cb60ef2374c6e9117e086c48246e9844a086461d411182ae013c2c481108c471a4426984ac8a9b0b4c29185158bb2153406745098d2a1d12279cdd11b961bfc6ea44c5885e018a253c5670a0907ce2e887a10f4607cc6974455904a1ef20f9c7a30f4201243d285ef0bc20e741c5866b1882083c46481930022276464f922503e5108e11284810109107e34686f083e714340f9441d89be0eea1d2c68d06fb18042ff43758c4617fa1b9c1d51c890c662c584a706321d9a0f9c7a30f4225340f98d50852305541698523019e0a44388432b8b160cb43b3810d0633212c168c8250fa1087e34685fe83e702ac6fb40918122299451b80e913e902460488ac301ba332a095c6791c45042608482fb05ea3a2a094c7b10fb9042671982f71c1903ce30682d101db486c33f40b780921e943d08cd50c1a2d22048c0e301b62bea040c081110e014c4594081809e0144508407b9cca3b0c1468e8080b309f40f440498102016402480911b31012603d80590f421e9c2f487a31abe1e942f980490d96137c079844a80931e9c3d080590bd2012453480991a821c2c3d28d5d130a2754169852300f602043d18d5f0f2e17cc2f780f308960e8c26283bb10160f8c3d48609106e1c42048c7a10f4e17cc1ce839f00b20244482808112e101ee3d087a70be60e741cf8059012224140248a690bde0e6403d8b850042275420e922a81031e843d3804914d21e8c6af87a51aba1a9435380ec80f71e843d385f3073a0e7c02c8091120a01ec08487a31abe1e946ae9271043e319203dc12f00b21e9c3d187a1179a19940f991e6809301643d187a10f4e357c3d28d5d0be60e7c1ce839907260e2c03d80a5012249a448289d5009204bc0278021170a04246cc86a718ca49c433281f31b2d01263d087a50f4e35741ce838b07260e6403d80a524d227542f9839f00b2024448280490f46357c04086a51a822ca40954081810217cc02c80490bd2112431f87a10f4a1e9c6ae839d07160e4c1cc807b014a49a44ea82d30a460e7c0488905020a1e8c6af87971286366401180210c12013467c8b85179a2ca422a80a2810317cc02c80490bd2111c224863f0f421e943d38d5d073a0e2c1c9839900f6029493489d505a6148c1cf8091120a1e8c6af832d0b16054c3cb85ef0bc21a8c144876710861ea440e88370e1a1b342848d4b09e213cc6c980810bb101263d087a7073a0e2c1c9839900f6029493489d5009202dc6aa85670bde178428381291a9602a457f40b78a7602da094c5e1014a0e2c1cf814c816f178403d80a507160e7c0248105029a03f203ec15300f901fe0a9872100fb154440a87b30f920432024c3e700f6029402c87a70f4217841cf838b02922bfc0248d5501ba16a46be807d13aa1e843d287a71aba148c3d18d5f065a162c0a980590f2e17cc1cf839d021a1f2c3d4881d0bb20204491407d8f421e9c1c585e100f602941cf814915fe16a406e87a31abe0cb42c5815307261cfc0868e2b0f921ecc40a85510e421c9c6688959062101263d187a10f4e357c196858b02a601643cb85f30bd2012403f89d50e7e043471587d102121ebc425876700fa0c6203fc0490f421e9c1c585e100f602941cf814915fe1e8c6af87a51aba17bc2f480a9014e352c099807f016e350425185710a1218ec3748744816f))))) (q (q (q (ReplayFast.packedGroup 6 0x260c76c498f889a0f224c5cec309da3aca1cfc195073e138c4c3c45f079125c622f8194873f06544c3820307160e7410785e10be611ac3d287a1073e1bd414082ab029a25c41cf85f3073a305454d806d011e22f24c3c1950bf617e43d187a10be617841ce838b130e39b4103846b08be257c3a2830b1cf1257e3d1819503f630743d08c1f1db21c949034837906e257c58c860b1621261e2f785e10a0a06541ce838b040e080c3e182811316477c4c3498d8f4e1e8c60c86431839262e2f085f308d61e9c3d08c151852199c617498789da398a4c2c5f90f4e1e8c1ce839303d607a421a865c930713b475d49798f4a1e840248d590c1a2e024bbc549199525363d387a30092354c3928cc4924714ec25049078ea21cba47cc7a70f421f52478c7a30f4233d4676872319e522e629d8730906f1e9c3d288f889e713cc4a643c19a5a306c3348d2683b31e9c3d08907182906563d085fb0bf21e8c0ca874503b218141e0830b1cf236ca1e0c39d0716076430282090c021e842fd85f90f4606543a2874307260c342b585f30bc2118c3d38db31b9622e46e141d9832a07641e0475b99021b4468f46ef8f4e1e946a386d1192113ce27684f51bd50eae75483ab094f01041fb41d98f4217ec2fc87a30e8a0c2c3a1853b1baa369c01e84a71b8615940ec44a78f4217ec2fc87a30e8614ec8dd43c18f4217ec2fc87a3032a1d0c29d874507260e2c18685691baa07668f98dc6832b13cc2f785e103b2065441b86030c0a23c414082a7031e1434253892f078225dc377875b0e461dec4a6892292ef3b0c6f7877b09ea1b6a1e0c5e10bde14343d38ec71db237e43ad84f507822ddc8e18cee8ddf1bbc3ad877b129b3ae42778df68eb71e943d080490eb625343078cfa8ddf1bbc3bd84a11d7123c641b860503b213cc2fc87a10be617bc2f0839d0716375c1068dd508d61dec20485671b8e141427687c30ff2348a41bc8f1106d25c60c28ddf09de398a4b6c4ef0791257e306860f181523e661b8b170c223022478cdb303fa18044728dca906f0e741c5820903b213cc2fc87a10be617bc2f08dd71b66375423581fd0ef610242b38dc70f7314142768c2e894f17ec2b384ae876b13d41e4419587260e2c18787a1076a18146eb84a7032a37546db87b90ef60bdc5fe44a789e607641c9838b061e0ed46eb8605106e0e741c5820d094e375241bc39307160c3c6eb87b98be617842358db705ee250a377c7a50f4201246a7860d16f90ed627981d907260e2c187839d0412375c41b860111e21e9c3d286ef076a2fe45fb860d0f722c3a1dac5f90f4e1e8c3fd82f7076a1c9461c8c330cce19e460e8e8307f219721dac5f90f4e1e943d187a10be617bc0248c3f0cf2182c1da8e8291e31e943d187a11d02399409882f717fa2fec5fc872317ea159c75991f123e920de27981d907260e2c187839d0412375c1cc82b70dde129c74382f711e225a2253c5ef0bc21dec3e184a7106d1bbe0fe8db28783199c1e443b58dde303a0ecc4f307260e2c189895f03b218146eb88f912da0bec2fd87a70f4a0ed41298195031e2fe45fb860d161d0ed630286090f4e1e941da818f016e19a46668b450c2224bc65443b587820ed24b6c6090bf21e9c3d287a30f4217cc2f7839d072638bc3bd80490cf2389c32e865f085a10d41ed8e1303d20f341b1920919f523e66eb81d90c0a257c1c9838b06261e8408488f912da1dec5fe818b016d25b68d08e2e91f307643028dd70212257c1c9838b062613cc1e083b5031e02dc3bd82431d0d0f064a187f90c1217e43d387a30be617bc2f485e107821dec3348ccf0e4633142b883d307f2125c654865d07b63b341d1875111f10f0630485f90f4a1e842f985ef0092335433c860b195e0f6c8f48ecd0da60f02461c6d104851bbe4bc865c876b1e9c099866918d907664af860907260e2c18987a70f4a0e741cc8209118607644b8828113060ed44af8977118607641c9838b062625c414089830bc20e7c15581490dde13cc2fd87a703fa25b46ef866919822afc27780a91cc6268c255809704a1260e17d8e0512f707f40c241d992be0e741c582090c120e4c18987a70f4a0e6408481d9076b2fe45fb860d037a2c3a0ecc10903b20a040fe82431ca507664bb810912be230c304839307160c4c27987a70f4a1e8c3d085e90bc21bd44a1896d0cd2333c3918cc507f215c4251892f076a0764654496d8c121e943d085f30bde012466a896d0cf2182c2888caf12f310b41ed49438ff21e9c3d08cb50cd232da461c38b07260c4c7198e711286230c8cb497792be182430349738502090a4b8c5fb04a525b602481f30bf21e9c3d1865d025e190428848f187160e6415b85f90f4e1e8c3d08bfd17f62fdc5ee872317ea0fe432e8bef0c8223c24b4c7a70f422fc45fe866717ed257e1c9838b06261e841ce8dd7041a372c6d386030c020bec6d98dd503fa1dec5fe493d89de128248ac19f030513ce6e185f30bc20e741c584f30c0218141048463122a24bc49e845712a125565fb87251871254602087a30f42307c60e872307ed245630086050f4e1e9409887b9125e1fe448a866916ca349c3088cdc929f2d945b3860b169925363d287a10eb62e1a4a3c3bf16b125161458242928707f473848b983fa115c60c86791172373a4a0c77b0ce9) (ReplayFast.packedGroup 6 0x127254dc30104a12a1e1818a86953309cc91b4a9783ea072a546c48f011d2a1e18483a094ff14dc04f4a7b84ee05e253bc7330bfd29d617481cc94e710fc1de4a6f86ca0532535c41100120eb2532c459076929762768834948f09541204a41879e0f1a508c26f137128260ea8a078342265a4fdc04113ef001c00149e5850208ec0cb819902cd21160e6816d05d221124ecc21b015d275e19f877693ab12c41db405580f2001402a49cd84b208fa4e5c2f51385272619881ee938b12e424e49c38482073412a89c183a205e24dfc11300cd26f6276883a93731a741858250936f0fcc1e589b588160ee2490c41507e521461378250908b0954128483b8a8e128241ac459079120c608980a0904f259440e4825800e05b2079c22301e51ede19b87b68283054c0a047e382a61f8a2a6c1550a990c660a9831886ff15fc1bf47b18f421ec2195c15306552086490883489d7054c275481f817e47ea377c6ef00911ece3cd87b284bb1e7c12e48038f4a49d2388c79d0e211c3e3ce870e821f054c087410d82a60432085c15302151e0e3cc87828e1b1e7438647618f361d82042c157010919fe3cf867e819f055406747638f361d8a3b3c79b0ecd1d7e3cd875e8ecb1e6c3b247f590061fd23edc8250fb5201e4188806902720ec409480d907620323f6c83b0fd9205e4228816900b211440247f3908a1fca40ac8511029176641385d8903b20842ec481b903e17623ffc81d0bb11ff640d85d887031ffc1c047cd8ffa0e0209ac151026904de0a881368273054409c413b82a204ea143c63b050d11f623e87cc8f971e843e546c18f461b024d9c7a521b102360af808c935f0cc44e8442382ae108a4a4c79f12910516296814485830b7416049a98f4649024d2c2dd24c1268e3fc91b08117057c045408982be0222047c15f011d047e0ad811e933f02fc8ec414d82b205320a4c15902911a263d386888d0f1e9c34346858f4e1a124cec63923d11dde3d187768e3f1e9438f47958f421e5238ec7a50e391c6e3d2871a829705640a547938f421e4a3c8c7a10f211e3e3d0878e8f1b1e843c647758f461dd23b9c7a30ee51dc63d1877087c3057c1f04379817e0de2261c33d098520061c085d9167e20024ccc1130201265e0038168932307540e549858336060a3fbc7f7070111b61c088031001119e29d849e842311b42ef84668417082c1c382108fa300dc3e84971807647f2308c6110ff21f0a4b7c6910bfd1d6e0cc8182825702fc3d287a10bde178409546118c221e943d0875a92bf026407d492f88be115c6e1483990720f22463c77b0e6120e63fc81848a131e8c3d08508869b01243d387a3069920de3a88ebe869b32d43928d2885231dec02442878f461e842b586950e8507e63558d4c83b309640b34191817e1e943d091b70de504ae34c919d0de502fe0958191017e0a44143860903f10656557806d118d02fe0958191032a117c2f085f308d60e740ec812b0bf20e641a68995106e02fc30481bc906f17ec2fc87a30f420c2c3a2434d832a080c2f085f308d61e8c1c5839d041e30743d08c1f0bf21e9c1c9834d06262fc441b87250cbe2e344c68ed0906f17ec1c9838b069a0c4c128812b03f2182405f816f13090d360ec81950bf617e43d187a10e860d344af899683f30e740fc812a8c231e943d083ab237a04ca1d5c6cf0daa320a095c12b0bc217cc0ca846b0c0617ec2fc87a30f42184441b874312be14ec22f839f075520de0958611073a0e2c0ca820d0bc217cc23586050c061e8441c883708be3b0c763877b183d20e61018194825724bc0958287052307642fd85f90f461e841c9838b0e8a1d0c2b4830c850f065410185e10be611ac1ce838b040e07642fc87a30f420e641c9830f050e265422f8c1f183a2fc414887250c023b6415b8992850f0e4c1c58838825724bc0ec85fb0bf21e8c3d085f30bc211ac0958995017e15a43a140bf8bc217cc0ca846b0f420e741c582070406117c60f87a3183a0a4430080bf050d0a464cc8e64850f3abc4a88ed8817f17842f9846b0f4a306c3cb839907161b344c98991050e0af44ce8c15014a091405f8bd5052225ba095c195040617842f9846b073a0e2c10385fb072604ac4af831304a60a044b8899d8f461e8460f8c1d17e21c940c28e70825706540ec85fb0bf21e8c3d0845f02561d0c1a689978a76265c72f412b832a080c095499b850224d61748252925f0e741c58195040e080c49a88368c23180c497460f8dfe1b621cfc7a7073e183c308860d19b9183e3d387a51a4e183c66f4999832a117c0ec85f9069a3b1c7548723132f00ec1fb49958ace10224c9cbe113231e943d08c1f0da2306a4afc1d90bf617e4279c7a30f4215943a142878f4a1e8460f86cf18350766143860503b2004427941d9850e17842f786050a0a0e741c5820d0bc217cc0ca846b08be07623adc75b1a45253e037807111290a1e0ca87a50f4217cc2f0839d07160a1c300846b041e080c22f892f079224ac2718e65236e1bd241cc30f032a080c1ce820f0bc217cc235810908be2fc241bc7a5106d0e7e3d387a5129d0a1e1cf81950f4a1e843cb85f30bde17841ce83990716141415b860708d6083c30482030f8639b47438eb908be30545f08c1f183613942748283050e257c387872110721e0c41d88549307)) (q (ReplayFast.packedGroup 6 0x3552478c5f30bde13441f183ba883f0f1c271812b0d3e3052095c349025624721a6c0b7069a23c4144891f1bde0d2405f87a50f42138c20f891c9bdf0d241448eb50f4a1e8c55783b309421b0c2a2868f1da1247e1a688f105120eec25883491d6a02fc4b5891d093923c61a683d30c1217cc2f783db122e0d2474c87a50f4623c436184b1123e369c72448f1869217bc2f485e10d1a1a3c282891d1da215b44784d298c8a191c67b48c98f4e1e8c66b864319b50d361e980b711920d343d287a31a521b0a6f5c4ed093934a630487a70f4617cc2f785e108c619e422b8d2919ba191c1ed83b319fd0d361c9838b0d1a1a3c3488693061e17842f984630cf2115c596834d1305232605b804107a617cc2f08463119137a620883a8919318242f985ef039607d44644b4b96fe2d2a05bc0b71d5e0d2475583d30cf2012430986cf078d02de1a48eab07a617a42f08393071637a434a86990d2e3ac4187856d16ea02da6f4c0bf0f4a1e846efcbbb0de1376e1e983c49baf0a3c36c492b925612826c0c349073a0e641c9838b1da2075493547098e1207540eb8d809ba3245c2834dc784863a126e1d23b0e8d36ee20583f49b6f01048dd4db39d6210447514d478e4a0d243d287a31a8e090476482550d1a1b126abc77b0dad2dfe0b781ea968f06740c049798502095412740b7968e02dc3fd8978968f1e9c3d287a316fe1fec3918ccf19a618345a34b7f8f4625346ab860d16fe1c945a14d578f4a1e8c6ab8725198d369e00783ae8a1307440e4428787260e2c28482870619368e0e98d2c9b2f1bfc36b44f38d3613ca6c9c3cd07890d264c083489b2300dc0014bd78f4a1e8c5eb4d8d8972126a4aac7a70f4625526b6c7a3129a19a46b68bf49b0b0a143ff4d6d8cd235b269cc6c3096225aa1e0cd390f4e1e943d083c09afb15142504d7b8cce30e26bbd22b013d35ce5fa8d6d8e4a30ca6b4ce711db20a347454d6787f215b26b0ce8505ea38aa611c00f02d10156017805497af308c61286a717ad357675c877b1d753566763877b1d85355617b82429a9b12e41d84d478e4a47c26a1c2f703991f7e22b881e86930d243ef8d3b8f4a1e9c05f862d079624bc1e2482f8f4e1e8441748f9800a000a3efc3490be6178423187df1d5217cc2f783e307a623e24a8c24502f124ae29d82e90e8d1f7e2f985ef0bc20d2423187df11930f8c47c47df869217cc2f084630796115c3ef892b12a2232476347df87a61f7a464c0410f4e1e8c31b88c89a731fe43d387a50f4230dc3338c3e972b3a8c1e68ec6905f2ef44178b94977b1fe43d387a1177a19a45e04d1d801e347a4cec639086a10121a4cd391a3a17bc2f9899d07b60d2447cc7a70f4223e43fc8c090cce303a69cc99d0d7302fc35c4d1d933a3472696c033039534ae00683ac9a4f003468fc3cd0759347622683490789346631c84049a2f047c19c809e9a2716342b94d0f8d3a48c219ec33d03dd343633c864c9a17116c1018c289a1336e46dd85f69a0b1a6c2b484ac99fb0f2c3184c29808230a267dd1c902e933d62ee83e299e317142314cef83fa0602676c2850ba9338e278849c985330a40e54cdf88220ec41fa8cd1896214ec2564c6583f63192660c62b0d8d32de1468182996b1a6c90c4cb3896212aa652c1d102f209542058647193b0ef425886b2992b15a45c64c93811e0192562c1d11589324619b82270741320e3a687450b223002640cd931b220e8263ece1f1c360e8263dc3d30c3131de37f861898df12e43594c6d851a08fa634c6ff0d5d319e0e581d117da05d2632cbed008248cc0ba4c5f882a10447934a9b8d3a099c54d4c5d84621a1a62dc28d18b3060c0cc8c57970205da629c3cf1f1531461e78fc08a9f48542a74c4f8502060a622c4ed078d310e16e81bc983709b41274273836609cc0bb47378e6e1b224dbc2031f3d0ed61da8b330082304c02089b7217207f40c281cf05020a341748c1a98571bf43614c2987e619143394c1ba4f643221dacb33008207540e581fd0406304c7da80111ef2115c1da4c1589a212aa609c45707ee14ec5c68c0b89c64662603c411076130163a5874506ce1f2a601c74d0e860cd43bb4c0186761dda5ffc2db0e352fbe34d84aa961f102c5874a6b879e29aa4dbc0111f46299480c42bf88b226da15dc2bf070a0aea4dbc9b707892fb60cc818097d3138c5204be58d3617fa5eec6ff07a62f6e0cf861897ab1d3c3564bd3896200241d84bd189ea2f3e1e38bcd87962eb25ddc4e3078d2ece34d84ac975b13441dd4b9fa37e102c1de4b91899e12aa5c6c69b095d2e1e02080029703095411f4b7984aa1b2a5bac19916bd2d9e15c819696bf19e430b4b5785d226625a9c0fd02b604642fb4b4f8a8e0fda5a4c28f13992d1620584ed16832b2424e4b3f8962127a59ec3cb07512cee0208b3988ae0fca3a4c2d310011d1e3a485fd0e8d2cd60ea819b132d2cce27691989663080c0e54b2d88ae0f0a594c3f30cd61932593c0b502992c963ed83809647102c5574b2184b205b258fc5290e352c661e584b107752c5e0cd8180961f14ec1fa4b0b83aa05b2584c1fb03952c1e1e683c696070cec4d44aeb87a60f1a56bc547237e127c568c40b159312c41de4ac5833205d255bc6ff0d612ad622c83f2955f0ee41e583c6954f00240014a9d8962) (q (ReplayFast.packedGroup 6 0x32aa1d4c3790ea220e473442b5873a0e2c08482910eba08243d280bf0f421bcc14085ff06920e4c0f583a9105e07544bd8e3685230de408480bf0bfe0a243bd8349073a0e4c14881eb195e0ea415a875112b23b4a15ac7a319ce2efa148c37905121dec05b87a70f460e741c583631da61d441488d5307fe268c1068caa852302dc3d1839d071619e433486671ab225d41048c1d07fe30ca144c0b706921e841ce8393071601240f9812f0c860fec1fe8d25178e1fe40f58c3506c608244ba883682130de4144875103e61dec1c9838b061e02fc3d287a1120e0bdc0848e870de2138c14886790cce3a043d380bf0f4a18b41e584e307850a461bc80b7017e25342b385ff1cfa0ff46c6849b159239d2144c39307160c3c1bc80bf0f4a1e8c3d082890de21ae436282550522256c7434291817e1e843d286f1016e0e741cc838b05221dec02481f3025e190c15a82b7041218441fd85fe856b02dc1a480bf0f420e741c985ff07fa332c5e382f703d625d474042898f4a1e8c15a86b90d861b14258825506f2230c14482f70fb90a262f785e11cea0a2428248c386f202fc3d387a50fba0bdc74382910ef63a045bc8b3d0c591f761bc88c704823a1a35cc3791da6202446342b5817e1e943d086f305020ad44048dc6856b1e9405f87a10de60e4c1c5830f0f4617a42f0839d07321b0c36284b10d7208244cf82b5018a1f744af857102122fd2459c95500911f764cf80bf12d6464235cc7a5017e1e8437982b30bde17846e843a9816e0fec1ff87dc86f302fc3d387a506f23b1c317819919de39c44ba8d2886f318241bc88b306f20d2476880b7081610bc6cf81d71a190de61a48ed106f23b543d387a30be617bc2f48ea30d723b1c1ed8b9511863aec27084b9075233a43208ce491873a8c1bc8ed5016e17cc2f7839d07320e4c1c58609079a0f6c4648e8b061e0f1c27188c3000200340078d9f24d6272c71985671331230e05b83ad075e102c25884ab09521a5c2b388c291930f341a48ed1017e1e943d0869f0cf2184c37f8ddf1db10de61bc8ec707a60f1c48b8ebb1192260a1bcc7a50f4e02fc317819906f234a67288d81132d0de63d287a7017e18bc0cc897506c639c40c1828106f235a2658c69f095d2ede3d387a5176d326e0eb8d2c8fc316d41ac87e0992f199c41e4b9b8f4e1e943d18c971936190c5cd4c758e8203ea48cc9ed014e2462488c9e101522442522ca4515aa036c6584c198ad203f25e2cba31416036c5474a9193ba2a440718a8a978701b441e47cf821e108c2eb87ce925f066430c412f96f204ba3eec7a70f461f745da8bc50c822f0a3eec1d10f4e1e8c8cd87dc852319e414848c9817e1e943d1868d1a711f7e0e686470e5d02de4648d7b016e07d445f40b798ea24bc6bd80b70fbe02fc3d387a50be617842318c1923d604c260cc7a70f46306460e47df86921f7c75e4c19907a190460c4c7587260e741a488c903d635ec2f985ef12ea02dc1f18dcb1d7a116441e840b08220ee474a48c9869217cc2f08d291a7602dc2328c7502ea25d40c48dcb1d7a117c4644c759a7602dc0088d29017e1e9c3d287a10bde17841b9862f031a06246db8c750a1936de2f985e108ca1e943d086f50c2232be1a48cae9a7734ec69480b71b6d34ee1ce8175073234ec0de4db7817e1e9c3d2839d07320dcc0da862e9b3b0d2476681d71b3935ee6bd80b71d521e9c05f87a5069225d472080070c5e06647558db383aa05a26bdce5f03fa397c05f87a70f4a02dc7548c3197da18ba5f3c2f7240d264e3d387a3009230e43918c3082671e9c14689930266199c5f34d479992036c5314d118a96129a5dbcbb71a211f763d387a30fb92e665cc864518c534a62f985e1073a0e2c234820d105d3456007816a976f1e943d18d150c862eda675c03508260fca673c7a70f4607cc3338bca99bb0d2466dc2031b9d336625c83ae86e70d241b98ebc995f32bc7664cd78072072a657c1d51c9932ae0f987a70f4635ec60e4ca984aa20c2650cec3189719e43254b79809219040f94837809207cc33c88368daf0d243d287a30ef607cc36b84a1093a1a943fd84b11d922de41204c1589e212825d5d1ff0de103c601b80f09697159c2034ac38896044c07e49b58072073a4c6c723158525a6106891f928625a248ec42f0809230e084839307160c3c1a487a70f4a1e8c3d08ca9195a32bc6558ca10c823b344618e8291e3134c25548c9840626322bcc4590789107e22c8578873f0f4c095c44d078902de30485f30bde0f8c09580b7136a2cea1a6c67908ae3372095c0b702560d341e9860906921e9c2f985ef0bd211141ed839f1d3a104433c8cd6873f17cc2f48349088a17bc30483db073e107c02087a30f4236dc29d81cd05d21fec3a38db2883f1e9c3d18d28873f0d243d387a50f460e741c98cd719b6336446486a70c1a2eac5a58c4a82570f4c1e385ef0be6182420f83db06920d3476480b707a602fc3d287a10bc2138c09588f10de23b3437f861908ae0664231839e91e30d243d2839307161a5c34d869f1d9a3b441878e830dfe0bdc655412b89c60d2474c8ec9017e1e943d187a10bde17a475a891d0256138425c86f10d2a3a0c6738ceb19d2351c768441f86920f4c30480bf0f4a1e8420f8e83078e138c478891d0de21a5437a8ed10502) (ReplayFast.packedGroup 6 0x7cc024837906921e841ce8393071604247648643106e2ea40f58975041239a4164c1fd17f904263d287a102fe33540f98511092e0de43a886a50d4e042465e8c49013222e4080417f8a220de41a480f30f4a1e8c1c9838b02fe1a3434c830f07823a0c76482f705920d241e0837901e605fc34c8e8305ee1a34764839307160c3c3d387a5073a47c46668669041a2fe21e0c51101e605fc34c868d06f20f043a88e850e461c943d287a10942138c4b986f48937102c1fdc44d08090f061fd84e307820de43fd84a10a210fee05b80f302fe1a641e085fd07f624a433c86490c96102c202844d038226aa1fdc38b0be617841ce83fb041211ac24d43fb8f4a1e9c05f862f02fe1e8437a80f30d1a1a641e0880906f21fec1c9838b061e14441a480b70f460e741cc8975030e07ac13f849b1ada0fe460883fb0cd2478c6ad43c187260e2c079817f0d320c3c3d387a3073a333c334820d17f50b2666987a50f42090c14086f50482138c354849c82ff0de43bd817f0523080c6ea417f86f21dec0bf8ed3052207449078cae85230de43bd80f302fe3b4c34983c105ee07220bfc34906f21dec76687a70f460e741c5875105220ba40bf82c9096e2f2c65781c111661f940ba44b786923b3405f87a70f4a0e741c981d103d61ad465042c981e6144424b86a3016e0d2476683790ea217f42f785e9073a0e4c3ee84e1059207bc2e8891c85931e9c3d18bcb02f232ba0bfc37905220bb417480f30a22125c35186a10ef60d2476687510efe1df405f87a70f4a1e8c1ce83930cd219ec33e87ad0c5e0664164824b050205fc7368975030e07ac6578b92859303cc24b86a30d420d2476683790ea202dc6b787a30f2e0e741c98255048e1acc35784b10a36477425b880123c20b240f78d9d17390a460798511092e1a8c350834906f21dec76687510f4e1e8c1ce838b0d7209246678669052208245fd46b98a220de43bd849701e60d2476687510d461a8435c875d0f4a1e8c1ce838b0fba19a4148820917b22f5c3548c3c8fbb1e9c3d287a31ab6318c3548d3e8ebb1e9c05f87a50c5a1a8c1a48ecd092e03cc2fe8379016e17bc2f484e10766101c29d89068d730d241bc877b1d9a03cc3d387a30f5a328466781d1195e09240bc451181e60de41a485110d721a4434b87dd0eba1dec76647dd8ef63b4a3aec51101e61ae434b83790d3e0f0417b839307160c3c3d387a30ea2333c3ae87ad8cf235623aec393071603cc35c869f061e14443d387a3073a333c3ae8975041219a45fd475d87260e2c07986b90d3e0c3c288869706f20d243d1839d03d62e9c3bd8cae8d7314441bc834901e61e9c3d1839307163ad46ae868d0d323adc1878e7d0ea20bdc66786670c22207c759451181e60de41a481f30a221a3434b8eb70ea23ad2288c1f300920de41a480f30f420e741c9838b0a221ae475a86430ea23adc349830f1cfa0bdc5d481eb12ea46440e446b983e603cc1bc83490f4a1e841cc839307161a4434f830f0d723a0c764893705ee25d466a827f0d4e312235cc393071603cc34f830f0d221e9c05f87a50c5a07cc0248379016e0d243d085f30bde0e7409786430ea220245d487ad03dd144607983790692144435c8ebd1d661a4441b46b987260e2c187804901e60de41a487a50f42184434886b91d063b2476682f70dfe335235cc679009118461a486791d691446079837906921a7c34988371d690fee3d387a3173231521e0c77b1d0d0ea66a38af88323037451a41098692389c1bc87a10bd2178475a857112ed03ce0848cdd075206441a4810906f235ac3d08797073a0e2c1fd82e905e60bb412982810a22082473383c11166126c3928c1f08ea03cc0bf451186920de43ae8ecd0ef60d243d0839d0716373c106845f183d0fee08483fb039d0ea60c8834902120de41ce839307163a0c18782f712d106461a4810903223a0c66d834902120ea4288428985122fea288c3790a130bdc0e7428997fa1c8c5fa4191889a0d24084837903220a2428881cb07f70d241d4c0391b9d0a261a483a8832346b41a4810906f21e8c1ce839303d60a240f9877b1d9a1d74905851103222e4a144c109016e02fc2ff834907260e740f583ff05120646084844d06920de41fd8e670a2225040c88cae87f70d2422683a98eba3b3466e894085130de414483638f421fec3928bc6851333740e44109817e17fc1bc81090ff602dc1c9838b05121c8c024812f0c860fec1b1830f128607221b1c37902121fec14487510e46012432180b7025e0fec1d48349073a0e4c30883630a1118461bc8349073a0e4c41b89750a1307ac5de81c887530de41a480bf0f4e1e941ce839307160824417891f03d60c3c1b188371cd218bc15ac1fd17d90a261bc81090ff602dc1ce838b05120ad4104849b07f6142460842b585120de408487fb0a760e741c582b506f204243fd80bf0f4e1e943d187a107260e2c379875d05020c3c5fd8ccf030e19e431782431d010ad6148820d13250a461bc81f30ef619e46ac8975195e0722144c37903e61dec08487fb0f4e1e8c1c9838b03fa19a410187f9199e0c3c144875d1ba90a2605f87a50f422eac736410986f202dc05f87a70f4a1e8c3d0839d071604242ff828905221bc4379875d09c60a0410482b506c60ea424d83ff186619a46a9449b9346)))) (q (q (ReplayFast.packedGroup 6 0x3ea405c43503ca0192401c45f10052026258809e9007115c7e147fb83560b840bb47f98b761cf43c847e58a6614bc1dd47dd8e8e1d3434787768f8716dc05f85270a4a0eea3dec3bd080e0ee429685b90b1a121405f46d78b6e1b5a3dbc41307591eb66c287628f53151424f47a782f20b740ba47a589221a223d1c595017d1e860ba8797866e05da3aec6f30df614a438f47578b8a1e4a3aac3cf07591c262a283f68df313f425746f5879a0eba377c56517191b5e29381308da3163c22346b985ae1ad2062c365018a170c0a646b5845a0cc405b46a78356180c31946a1835605d2323c15b02ba48b230ec03900050af618780fa832b057c4768159112a01c445e8611014e065405283970712064c15e461582b6057404e461182be05640ae89bb10da01b449845f78d3e12aa2f9c65f0cc20cec2cd87728bdf17e42f4c6630cbe123434445e18a4a17462df80be8a37104441e414986be16f407c81488a230f1c369818289e709b412644b78c76101a1e0c5290e390e86280869709550e76172880287330d1c16185d48727162c142921d0eca0bec087438b885a34621bcc33f0cb61dd21b9c3630bfe187434443638ca21a1a1a4c11b01350c5e2b28406862b11041dc42918b1e1654256428780ce018c117808e823b179408e81f9899a07ce050809d05be48aa024c049192107660248b5282ff0124543413180921ef2097c0490f51042602487b681e7012437c40bf809217da05bc049074101ee18a8383062d01263d287a7017e03cc097868f03f201ec05b8e4b03aa01240bf8ebe816f03cc097868f021201ec74280b70c760a1c769813100923afc4ba8e69026707f43e0404981e607e405b863b1a1a102c20381f3021202dc079863b050e07e4097868f00f619e40248e851da614ec2b584a11ac21b54121413181e604bc347810900f63a1405b863b050e3b4c0fc81d102f2095409881331d7e19e402486d1047d04ce1cc810901e604bc347807b016e18ec1438ed31d0a0e2c4ba920b1cd20adc0fe85d1026504c60e880f3025e1a3c03d81f902ea066405b863b02120a1c7698e8507320e2c0988ebf12ea39a415b828d173504c60fc86790c2901ee0fc80f3025e1a3c08480b70c7613cc1a487a70f4a1e8c2f785e9073a0e641c9813103d609fc0ec807b0dfe19e45e48c611ab61c2432386ab176e34f421784e080f704c408481f9017e1e9c3d2807b1c723a040ea817f8c5e06644cb407b80f607cc3d287a7017e18b41e58c4503b101ee09880b701e618ec0848287017e39140bf8373239e01ec4c089e483b30e6408480f3025e1a3c1c9813104fe0e741a481eb016e18ec14381f9017e1e9c3d28e87195e39340ec825903322e5c31786791d8505fe05b80f302121e8c3d08e8104860ba417a897f0e8d04c61cc8109016e03cc31d8287071604c415b8011057104c60fc87a70f4a04c40bf82910dfe19e44c08c36852307e44d58109016e03cc31d828708be37520bfc0b701e618ec0848287052207cc08481f9016e03cc31d84f3050e17bc2f0850509da19e43774131817e1e9c3d2817f06c604c431683cb06f231140f94379816e03cc31d8109050e202a1b1c17f016e03cc31d8109050e02fc3d387a506c639b46188ec282ff07cc08480b701e618ec27982870f461e842f785e112ea3a04282898b125605fa1b1c0b701e618ec2798109050e17bc2f0920b0a0a1f0a0fcc34906c639240fc81091d06090466e8255138207221b1c1f902120d2474180f3025e1a3c8e78ec883f304241a48e8301e602dc3d187a105d20bd43a3856b1c4d07ce05b80f30c7613cc0848287025e1a3c75b8eb903e63acc37f861107a6184a0f9c7a50f4e02fc3178199069202dc079863b09e63ad4097868f1d6e04241438eb91cfa07cc72189751cc624140c141f383aa07620bfc7a50f46090424e86a903f104be08480b701e618ec3d187a107260e2c3a187450ad60c32084c0b701e618ec05f91ee81e704240bf81f300920de405b83490f420e741c9851b078204bc33c8643096e144407981eb17820fe41b140f381e61a4c494837912ea07f417b8e528a230de41a4851101e60424349817f03e601241e084b70eaa1d5c321812f07260e2c18787a1073a2ea439881ef00ba017c2a482030086236c3e78a36878303cc084868d06920f0228dc7f9096f03cc084868d069212dc1e0c3c11d9912de07981090d2605fc0f9804906f202dc05f87a70f4a2de409786790c8607240e58d2d05ee24a40008d890c5a10bc1e583ad1ce90f061c9838b01e60424349830f02fe14441bc83490f4a1e8474182f70dae090c3698cd4821305fc0f98379069203cc2fe80b707260e2c08482e9061e1a641e087511d9a337446389410a76113420443c1816e0e2c1c9810901e60c3c34c82e906f205fc1a485fd017e1e9c3d28ec91da620dc31688c7079614ec095840882130de40bf81f300920d2405f87a70f4a04247648b79025e190c41b862f0c5a06641e583c103fa39a44ba89971c950f0605b81cb1a5a00046cc83ad085e3a72084c37902fe07cc084834901e60e741c5875105ee3a0c34c8ecd078208341bc817f03e60d243a88511092e03cc2fe80b7017e1e9c3d287a10bde17a461f86a50dfe25046138ebd089a138431683b308090f060bf81f306f21d4466e410982fe) (q (ReplayFast.packedGroup 6 0x24424085b50ec21ddc38d839d1a8e1b34653858b0a421f823b0c15d1342056c5198159157a053c35186bf0d7a32ec6a385850a3a1eb23acc0a30bea0e6c3cf87118d0e3312110c0a302ba26840af88d317b2028c3ac868b0442057c469819117fa1c442408cc48eb3056455e815b06b20d44048858718d51a2e0ad80a31466056455e83910bd60c941968c470d16351a388c15d1342056c519815f11a6056455e85f1029e0e042ea8261050a008c653839d0e2232ec2c2851d144e2002388c6a30d76351c2c587628443057c4698221044a2d0c5fe8cc48dc317c40ac82cf05962a0c55486bf0739037e2f8839702b2216442687830d9a1c6c35186bb01bd1b7e2f183890dbe1e52345c6bd0eed182e0ac815b01b6161c048815f112e120418f85f1029e1eec5ff8c0315f21d1c3518ed70ec6212c3c088228b0f178c1c486e10f29037e3b18af88147028c0ac80db1266057c44b80df002b0054001431d82b605744ac40a382b60e442f5815d0b0e298c3bb831d0d7a1aec051431d8bd60e440ad858714c61ddc0ac89ef0696057c44089330bea0e6c53082d30a461d643458a5f0c160c7418d8a0d143e1c440108a008e230e441cd8b7e8c17056c0af8881044a148c169879d0d46053c236883f0e22182c51e85f10bea0f8a3acc15b14c21e742f583910eea1ddc34786a302b227bc1a5815f1102053c2fa839b0c121c44343883f14be0894236831d0636283450f86a50e9a17e45bf862e8d4b178c1c48735074a1e522c3c15902b627bc1a5815f110224cc2fa83211026298416985230eb2161c3048c310e9e1d1c29182d30f36178c0a7838908da20fc35245878e9e0b4c29187590e8e1e6c0ad815f1102178c0a785f507360e243458a5f044a11b41c0883f04c2161c352c70f0d9a1e522c3c84d02b60e6c2fa868b14be1d3c0c881590bd6182c51e881b0ec21d9437f86a50b0e3b2c5298a450d2a0ecc936874a9037056c1cd85f50d16297c3058a3d02be2204240852305a61e6c0ac89ef029e1904522881b0bb2289e09380ce903717c40ad85f50b06493c529475982b605640c885e30bea0e6c1c48ecf10361e4404887590c121a2c513475982b2056c4f785b50f36057c440814f186e297c112848108da200441f87590e2130de2fa839b0d0d206e3cd815b02be22040a785f50d9a206c304870f107e11b4618c21d044a283462e8a5e90370644767815b0bea0e6c61848138e9e056c49981910bea0e6c40987471d9e206c618c68b1d8a289e33c8a5e9037056c0af88810046008451e862b1401204e2f183890f2a0c843cd815902b627bc1a5815f110224cc0a785f507361b343708a27014e0b1c3438a5f044a0bd414bc7f7097e0a5a27bc81b102613da608c5e307121e4a493c15902b6057448980dd124d064639085e307121e4c0c84af794c2036c57b4c0381b6162c57c493382b2056c0ae893301b6246a5fec5f50736189c34541918bd60e44390877502b2056c0488bd7032217d41cd8687198a19a41448bf987360e241064bd980422d0a592c0a7058e2c9409d4bd782b2056c3948725075106460ac815b0e4606445604bcb9c2a35e420a8e249793128c30a4bc785522f0634c8252965b0eec1e58b2c977f0bfc1284b0980722c222c9c2030ce503d607a8593023d136e29884e089ab135426d80be977b10b42034bb7807a000a5a7c03f169d2eae34a86370e992ea6203848308112e9e31b868f0ed21d2a5cec58f08912e6e01991a49733121c344475580121d525cbc5c90f211f0e2c783bb09161f0a5cac9950ace2e4e2fe84ae971b094416a825296f310bc2014b538c76300a35cc35b02f21ae40bb45e189061a6c148869b171a17842564b3d898e0eea564c4c909f612a251bc38b0b72101a4cbc1ab0c61257e4c9815f02b6257c1fc89969377475c1dc497585d209024afc03913761014205815f02b6257c26289e512ea37240008d1e9377057c0ad83fd132f018c4af497592ea14ec4dd8a37137625d424b85f10bc605640ae8a870072265c0ad815902ba15ac07d8ac9048a026a564c39107120c3a543c5050191257e019895e946f128427684ef1be926ee30089bb0bfd28d61c8839b03d6267a4f2c5f10bc617d42f580391a1126ee4ba86990bd6178c24b86950ae2268e0ad815907220e2415e49759326057c0ad803d0066268c2628063081626ec4ba8e1a937700f400085670eaa383a4d1c39707220e6c1c48c810ace35e24cfc15f02b601824cbc03d1b49264e02080391b7d262e0af815b00c5260e020803d1c29260638986c492ff01040198d8e92ef1d4432749758072159c6e2425f821a04dc22787c8815f033c12f80ae92e717c42f186050a1925ae0e8816c92d31a4c127495f807235c24acc4b1014507c60f2817883db07b41c781f08a1f117c6c9450b8a1e1774285495580d60d5409d494d881a103c40d494385ae08a40c381bc926f17240a640c58d3e0314129922906be052c27f8936818b1a7c1b280c5029624de2de84ae9263152424f492b885e0ee2494c1e303ba02da48fc1db03c202da48bc33b0d8124163b48744919319640ba48c78c0618c2385c70b0d95230e3029264917313bc24e48b38962027244ac1ab0c060f8404584930c6120e60d5860302ea0f840ed8631106f124c047482f891216e4235481f8226) (ReplayFast.packedGroup 6 0x1f60ac815b01fe0e5c1c885f50bd60e6c1c483e70a8a111c63e84cf0d2212b2037c15b00fa057c03781d100c101be03e845b00fa262c1c8839b010207ac03f80a302b2056c07f815f0bd601bc3ba8e3101523044066c0cd0e4e1c8c46d40cd91b21ca448440a9814605640ad80ff1c6217ac1c8877500fe38940af88d311fe0bdc39287511c122404714869304da13cc2c386c480df01bc05480cd00fe057c0ac815b01fe028c71285e3071218ec61b88fd0f2a19e40928e20819b01bc0ac815b01fe028c8df8e14815301fc051815902b603fc0af83910bea17ac1cd87dd12021a1c31d80cd11f901be03e807f02b2056c07f80a300de02a40e640cd992e3852054c5f102be056c2fa8983098a383c1e783dd119501be03785a90e4201f4021807f0146056c0af815d069602a442d857f063e033408740a980de16a4390808100fa0e441cd81eb008601fc051815902b603fc2f5810d1c2a18ec3ee80a90afe0c7c0878551102a1f22054c34b0b521c841cb815f02b60e2409c81350aa220643fa812905fa04dc11c80a50152029c43f88770dda0ae209ace250afa193a086c391073602040f5807f014605640ad80ff072e057c2fa85eb07120f9c2228135027204342be857b0a7a221443e8c7d099e1dda09cc15f02b60e442f582eb06420c6c704888510ea09b43bb410d826a01bc2d4806f069601fc051815902b603fc7128d650bc6057c0a785f507360e24086844f0d0e220c20f8c970cf619f459288870ffa21dc3ca85170dda21fa086c0a3021a01ba09ac06f069616a403e8043014615fc18f810f0f92113c086c41f0271020603e804300fe028c0ac815b01fe01bc0af8069114e22bc438840b069616a4040857f063e043c39080cd8f92113c40a8139083e154203ec07f014605640ad80ff1c4a057c1c885f50bd60e6c6bc81ef03ae01f42248bcb115101f60ac815b01fe028c03f839b072207bc7128d7903ae057c45388af01021c84438831f0afe01bc2d483e700f902060af83910bd61dd47188727116101fe051815902b603fc03f80cd1c2a102c1c885eb0712101c201863b0eea38c43ab898b1c4a057c0ad8391073635e40f7804f03ae02045068723141d0336205815f02b60f9c0318bca80ff05640ad80ff014638940af8455014605640ad80ff00de38942fa85eb00fe043470a8449008646fc5e18d650b52193c326857d029e056c0ae848108461ed42eb844f103a04d409c80cd06e20d2c3e78912821b028c0ac815b01fe057c1cd8391021a07bc26287551c1d04360ac815b01fe028c037899f1af236940358d2c80ff028c0ac815b01fe01bc1c8839b131607bc5058bb5174615fc2d4834b063e043403f83910bd61dd47188727177104365e18139021a1f5a096c7130c59039e389862e80df039c167812d00de05640ad80ff01460e0222dc40b131511560e881d700c235e21c0c7330e6a38942f183890f2a19e41be8e2081cf039c1c0831f059e04b4037815902b603fc0518e250bc60e243ca86950e9618ec70a845508b6190420f8da488b7178c0af8159072217d41cd8af911362a4c2bf81ef00861f3c22d846915bd11560ac839b0712190c0e0820d15410e060738159157a15fc0af888d059e04b4037815b01fe028c71285e30bea17ac1c487950cf23884092863b0e6a3854560832d0c822ae441e844908b6010c3e741258d2a0e442f58124859f05640ad80ff014601bc09683910bd61f7431d839b07120b3c106815915460ca61018da4859f385471286690cce30a2096c0a302b2056c07f85e3071238c409682618f26088611087270e4a2bea110c98d157904b60ac815b01fe028c7128e310bd60e443ba806f01ce359457c8ac10afe1ca418f8b05025a0bcc0ac815f113608940a7838105a2043c026804f0c9d04b60ae815912720b1c1698ab30b0e2c02037c0a302b2056c07f83910bea17ac1cd806f0eea38c43438abf15ea1c9c57e406f825a01bc3bc866e825b01bc0ac85e3072217d42f5839b0fba1a1c31d846315b901be051815902b603fc2fa839b071201bc3438aff0cda083454f406f8bea0e6c343815f02b22264096806f153d04b63bc81f50ce1043690e810c81cf05640ad85f50736039c34389f081cf05640ad89ef13c603fc05185e30712039c4f987271c621d1c3ca86950e9618ec70a812d0323116c6d2412d82b2056c2fa8cf113d1039e0ac815b01fe028c71286791c420e442f587750eee1a944fa87dd0cd2199c31d8c291c2901be0378da48147028c07380eb81d2038c075815b02be0564437815d002a242a073c15901ce028c493815b13c60384093c15f002a2232092c3a50eee1d2a073c15f02b6028c06e80af90f2039c00a89268147028c2fa839b0e22057405189a10322331c29182d30eb2056c519815f11a6056455e814f072217ac1cd81251a8e1dd43bb8127015e0c941948c47174a00845bf8b42824f05744d0815f11a6056455e815b06b20d541a8809117ea31ac352802112862d0a057c0af090208944008381020e115413084230246033a057c225015d0496112852305a60cb409280af825a049c0574125865a162c24082250a460b4c40081250a9906463ac80a302ba26840ad8a3302be234c0ac8abd032217c41cb814f072217ac3458221059e0b1c1658b4318d6311c5fe8587198a))) (q (ReplayFast.packedGroup 6 0x17540118acd0432041c1308801180616242c28a4515ca19541d9810d07ca1824076426182b201f406c80db0bc617d4230846b15b5041e0a780d9063e175410c846d109a1f342eb815f02b201f406d889700de18fc2f1815b0712041c04285cd009a013c5488a450cb6028c3b2872104c108660af815900fa036406d8897063e01bc31f815b08f61204522810d0caa19640518a91009a0e4a083c7cd1002175c0838084832b1a5492641918b161d9a06cc07d02b22af406c815f11a6057400a89a081db089424080ec828312044138948821b05640ad8a5f01b62bd2054c07d0be20e5c38e893302be189c31280a90042009c47040a982b2056c50080db1505020603e8081198d028e03e815902b60ea2041c0db143d02060ac815b15ed01f6037815902b603fc0408d7900fa18dc04186950e961d3c5d58ba707220e5c71480a91bf6028c704827f04b20c7435940a982be056c0f2806081471a5431b82530dd617fa041c08300fa1a6c037815902b603fc31b874b095a12c43a78ba71c52057404d82550d65020e1cb85f100de01f45d3871b02b2056c07f8e2d07220e6c1c48c7d015206446ec84f10106028c5a08e0e814705640ad80ff00de01f431b80811af2043470a8ba71c5235942f885eb02ba0e8c05184e11a0e271c69a8ae3197234c4528840d0a460c7c1bf408387120e440ac815b01fe0e5c1cd8c7d015206446ec8e2d09e217c4037807d174e1c6c31b80811af2043470a8e291aca057c2f584410942383c270853d0a82028c69a88f315c632e452887030e020d2c18f814101061f8a0c8c15902b603fc0408d7900de01f45d38e290c6e057c0ae80c90502018403181e50cb637ec3a5869d139a3822054c5f10bc61412040c15902b603fc04080a900fa064434d869507120e441cb839b18fa38b410c85f10bc617d40088da508ca14146ec80790329086627880111bb1064603786370e961d342f18389032218143ca41918c6e29da085c6050bfd020604080a982b2056c07f806f00fa2e9c714863701522ef470740a9801a028c203840b0761028e1cb839107360e2425884b9176631f2040c15902b603fc70a803501020fcc0ac815b01fe064470a408182b2056c07f8e151c0205640ad80ff010207445848da4810305640ad80ff0826383c0af807f07d2020402887ea8103057c0ad88af009e283203fc40b137501f65fc815902b603fc71885e3072217ac1c4879300fe01f43b9808106520a2439482890e4e3102040c15902b603fc0408e2d0ef60ca461a408182b2056c07f8e290102382417b8329051102060ac815b01fe1a640408c3503fa094c1548e00810302041018d72810305640ad80ff0efa1dfc6b2814f02ba02041448abd1342332410c81fd0ea62c9470082a918d502060ac815b01fe1c9461981fd178e380203ec07d00fe2fe40ac85e30bea02043f3820308d6305a040c15902b603fc6d2407d80de01fc0ac815b01fe38c4054807d01021c8c0858e0107360e2410481fd0145042e0ac815b01fe38042f185f507360e2410481fd17ee199c2358bf081472fec32b865502162e2a040ce0107360e2410482c880fb05640ad80ff0152380403e8e091c6201fc040806f1aca17c42f1839707220e6c1c482f305da1ca439380a318fa14fc2a285431c2a18e42ff8209064207f416783a50f7238b2167c15d12fa17c41cb815f029e17d41cd868918761ba424082cf187e1af438e86e50499028e0ac815b01fe38c43938729015201f470480810722028c190ce0107360e2410481fd188102a60ac815b01fe01f47048e3100fe020403780a905e60bb439486231aca17c42f18397029e0e442fa839b0712057463e853f0a8a150c70a86390bfe18143018e2d0e3a1a2428284ed1a96353c4e7822509020b3e291874881530204037815902b603fc1cb839107360e24167863901510b3e0ac815b01fe17c42f1839707220e6c1c482cf18fa17fc3028e2d0a0a1dec2768cc2859f094c2ff84af054e25ca066c77b0db501f60ac815b01fe38c403e80cd02730bdc09ac03303990336037815902b603fc6bc80cd024b18e4086c435080d03361cb839107360e24054407d82b2056c07f8e3105ee01fc037839707220e6c1c4810b00fa04346bc407d82b2056c07f810b00de010c03e80cd1c29042e0e8815f02b601a46bc8051009a28ba040c15902b603fc349868d01023822066c1d1086a35e40e9920f1bf502060ac815b01fe38b46aa828f051a37640088e0080ff05640ad80ff1c62057c1c885eb024a03343b9807f0d6e1a4c0408e0880ff05640ad80ff1c62049403f808104a23822040c15f02b2056c0ae82f7111a219443c88db118216a42bf8359064a097c053824280ff0e442f5815902b603fc718815f024a03343b980811aca01bc0a7839b02ba1b0409a8e0905ee2234453886510f2233c2d4865b0cae15fc28e807f11aa11e413e87ff03d24874021810a826b0e442f5815902b603fc718815f024a03341378772824b05640ad80ff1c62057c1c885eb11a6240417b87251c1223fc3b9810f8d262142040c1d102b2056c07f8e3100de0e5c0af83910bd60e6c1c480cd0ee602046fd81d31af201a4086c435015338542a2862318f9028e12886c1095902061c885eb02b2056c07f8e3102be03343b981d1241d01fe466872911d5) (q (ReplayFast.packedGroup 6 0x2606346898091a7115c1e248cd919a234a4c1c7692511234e1e288d3030125f61c3830c8feb18ec3fa47498c761d220e3c28b0006090c0e3818492e70fb4001484d8cf22134309495989621b224a1c60124c924e636c893787961bf4319493383fa249e523892397da05da48dc5250ded244e0bb81790352247a480c48d120124263198901846a1a1a47fc68d0e261b0a413c241104e1cba085c68d021523f6277919891e7102c33148eb83ca483a470c233011d23662fd8769174e1d142f783870f95235613681f091a7066467e48cf86da1e52466c6770ce52306347924c909f1da44278ba691631da436448af851a477a454c0331de5229e0cc80d91dcd226e2098f2e913315bc037489780663b9a44ac203039d22363a7866286e715148fc4311871217ac1c8831106e51c362a3912880b7016c386484d909a1922443c5c10f2502ce09180b2910b09540b645718bce177c24585710805220601d80351dc121de3468876825304a442c487d8a76102c20148798c76499243bc7130d8d046608c828690eb07f463348718e261bc2432c71302f2216e3638107820e1b12428c63b23dd213e3a183610f2921363a78c2a90970a2c62c43c185c20f0241fc3c10d8d209e3a78826907318ec5f2482784aa1b2240dc7871b861bca40cc0091a3d205617a8752888710ec221481384061f42400c56b02490fb600083ed07611fe61c381ea8feb15ac20347eb80663c223f3c20513551f8e17a919689e31bfc2788dd68fc3003c30e47d789de000c4b683ef87de12823e7c4e310691f362ee814c8f9313bc41d47bd88b22d3a0e2c1c504811eee2088d1c8f73002c3d947b5801a1ece01980028f5b106c1d847818a921dfe17c89068efb106c68f46f589721bd23b3c03100051d8e27a828f01651d860de81708eb319e43abc19f0c2d1d4e10189b48e9315ac20443fb88160fec1e247278dfa1862392c2fb109d1c8e0ea86428e23423417a91468e07117c380c203135511b6236896c8ddb117c4b646e985f2473a370c3cf19b11b7e1e783c48db70aa437b4645879a308c68e86450c2d1b0627783c68d7b176c2f285068887110c05f46bb8226027235bc19b02d5185627086148d4b179c2ca82868d17018454680668cfb0cdc0f5433984fe0ce404e467b85c21c7a338c2df0a5648aa1bcc339066e0de41c78339066e023c030466f801e06840b546698552065a32ac01111723dfa328c75105f61cba327c7510d65193615585a68c8700f417a81cc8c831114143437980ce123c03040e986b602da071c42906f1037637f8dd68107037404189df01c62aa2041c0e90105037650e8c4701ba2a92313c7390c4b0cd43b9460b80822a9a2f0c259239e000c0e2816c8bab104459c45d188122ea42e845d39ee60bd47b645a988ae3f8a2c4c15d02b6026a2c3c1f5032d15fe07d85728afb11942dc85bf196115de0f381df016d15d60088f7e8a9b0aa4127454383fa2d1a2a0c2fb232d14fe00484688a7b102c3aa45218b1a16542034517807e000a288c25918d913ce065809e890302f404f447b819600b223cc3c908db1134491840888d30f3c1d744618aca0b442f08408838712e46f54169838605a222dc547007e0fd21f6c3ed093d115612c816a884712ac2718b0687d3003c60343e580820ea60078002873b13bc583439985ea473a1c9c3cd1b4d0e0617b91ce86ff0f3c6d34379886602fa1b9c57100dd0dc6258883086c700f47c74359807a2a9a1a5c4ef13890afe01d82be865700f44e541418f3e0502194c22b06e50c960a887e0864320e444a431f86360e6218ec7bd08090c661968318862f1a445c842f3885a28da178c79b065504b6300812c81cf180407341bb8c722ef20dcc1bb072a06e2176c3d916790b4e113836285a318ec18b42cf8d3e48c2165c15d24450b262c587b280fb0d8403e428986da2e5a130c36d126d0886299839c843b0d843fc42198b360de20a7c69f04a5049e34f82508223144430c410d80121bd2083c33f0b2e1dd2076c581084103ae2bb85db0ae9039627a83c681c31a64155824e81bf1a4c36340db8b221dca06cc1e502e902be22b8fe0815317e421283b9090a101203ec73d0b761e4a037c07d00de03ac037807d01520374070892702b2049a054c06f00fa05640ad89e302be02ba048c00d000501be0ae815b00de246c0af8881146601f40ac89ef01ca0052040c6dd0bfd01be03e80d9012201bc178808080df057c0ac807d01b2036c44b806f02b61e7c3cd810d15f2195432b8ad500d2013c6b1409182be056403e80d901b6225c03785e302b60e2410e822515220434328865701221e4c3ca80a38d2a1d2a048c15f02b201f406c80db112e0894086806f02b60874548865915aa195c60180a3063e18fc11087b310960b44088408182b201f406c80db063e24cc0a7815b072217ac05485cf0ba6145c28e85230a422bb45728081159a1b7c370809108da037c3908bd70d761dca054c15900fa036406d893300de18fc0ad80ed058e0b4c1658ab101022aa42c38091020e028c6018bd70f66212c4209283043216b457686e70152182c086421982be056403e80d901b6225c0a7882309021e0c08686cd0151041e03785f1072217ac3dd86bd17561dca076c15f02b201f406c80db112e0c7c499806f0c7e17c40a7815b0bea) (ReplayFast.packedGroup 6 0x1d0611c8391071201bc5f8830c8e73056c0ae84d10139119621683b8862312e41bf420f802222ac107815902b60c4407d82e908c90c4611c839707220e6c1888601179606f444c8bd302be056c1c8839b02ea15fc262838b03dd11965eb8240841f08e42f885e302b205743f7887b0be2178c0ac815b0bea0e6c346801101f603f4452873d0e821ce42b583a5041a11941f1899f0bfe083c2f78c03173a0ee2452c23908c521ee45588a5047217c42fa887b11b9083e2fa839b0d120e5c0de8389041e139c6d88dc90faa067c5aa866716b5264e1e98dc891bb0f8c20e48ab847217c42f1815902ba1fba452c2390be2178c0ac815d114a1fbe3f78a86914b17c42f183970bea0e6c1c488a507b6004460181bd0d1211ac10784e71b6237240cf8b55162219ac5a648a5847221ee3008311862221e444c4873856e03223f7c3970712004415b457f8be217ac30a446393460c462f18310869b057c0ac834d00f21fba1a6c15f02b20d34231857f00a6222c03888a48aff057c0ac815b10e601c4437446382b2056c028806d009e27721a6c34d009e27a21a6c15f02b622ac029887a85730e5c1c8839b07120f3c5d7420d97c20ae43028bd902be056c1c885f507360e24106834d0356305c3348bed0afe2f1c92681ef0d0e018c31789970dce0514255434d87360e242f185f508c608342f883e3069a139c60183b90816107c608434d8be22f642fa83e30bc6118c4c9815f02b636fc6e4834d08ae0f4c0f283f311ba28e40278d70869b17d41cd86890be20f8c2f184631b7e37246e683d306992fb634b869517e92a5e2b680fc927f080c4a042b997da2f84008899303a22a5c1c4839705722f645f08c170be217d41f185e30a1a0e241cb82b9127e36846da8dd31b920a3c27a83d318e524fe49f8459182330447534c178356180c0cb493f8bc617d423285f10a1a0e241cb82b9182239fc6f6893f1d8130462f885e30bea0f4c23283e309cd2f6e37f8bda98070f3c1e98e9297ff0ba45fec1d110852fee0ac815b01f52fe61c88389111d2fc60ac815b01f927a60ac815b142a01ac4f44be197b22fc40f285e30bea118c4c981d117c22cec1cd83890412057c0ad8457166236c46b881fd142a013c45d4bf187220e6c0f7815f02b6018c20581d116762f8672d8b091b7d2a562f183910bd60e245f848b597c222d40368a9497ef0a3c6aa4bf58bc60e442f58389061e15b403748998bc60e442f5838911310af60ac815b07220e2460c82bc97e30c4c2b9806e97db191c5ec4bc78bfe178c0ac815b072217ac1cd863703de2f1c63a856e8aff178c0ac815b072217ac1c4830f0afe01ba5eccbd907360e444c581e897cb128c04e4bd98a7a0e6c1c881eb03d2110471d80070a7a0e441cd81eb03d211045c38e8c91330c3444c4bd784aa16225e9c27f0b112f2e2f185f508d522de13e858890d7009c43544e782be0564273488f8c8e0c323e9c40b02b605745e9809c89cf139c3e988b700e2223a3e9c15f02b21f4a5e3c5f10bc605641c885f5071201bc0ec830c9787034c26c809c977b135c26e80be97731a641274bb585ca2ece11681bc974b0d841894b978d26306a5c8c1a904c605da3f2c7e50e392e2e297809e81bf137c06f4b7f82ee1ad40bc4b4f84d62aa2334c6050cd12d1e1358172831b06340b84b4188be19d219ac335062519ee34c9193157a14a433d454d8d32153259ec2fb164b0bdc829481786761dca2a8c7ff102e1542580c5f90cb9167e2cf8776867b08b419e4afb848a174404c81008e0f0b6438340e985aa03a257cc7690c6e2e9c3a285bb0b1a15ba14ec29d04ca093a505c02d14160eba57bc0050c39166604d809f0b32047a57ac69f0956480c135809f03662aa4383c52b0e0d2bb600386b695cb2b9457685470a92459a576d16f0a964572572d08d210615148404add95ba418c82c854520ad2b7692b854b0a92437a56dd1232222106c794470d8e1a44c4834854b223d1c3638685490a8a419a386c70d20e5174634f84ac8a4314842e84ad58ea21aba566c3a10a020aac0708ac1812e032255fc5ff0c0617ba55ec6990552181437d429b853609941254ab981f60d941294ab1a23a1d4488b4aa98d3e093a552c59f023d216634c869d0f1d147e28f885895471a4c136824f0d7209420c9c691148a12aa0c4c7130d1a18140c981890de6039c1b5822b04192a860d5817685a706ac30186a105a6065a54fc68f0d921b0c29982e10e3912260318489050d2a4e330865d0b2f0cfc2cb8772952317ec2fc8407095a12bc2ca85d18a4a1742546c58d0a4a16dc05f4a45948a0eea53fca7f0d8d2a0e01a8a7788260fd2531c4910cb929862a2872a94bf0c3c1af80fc94a71b5c215812f081129161de86d709591e8e1dd83b90a4a1e8a51ec27d02ed28de5d4859d089528ce089868a8ae312142b8477d801a1df20a0c15702811ede00687b68653124419443258f320c92230c63b08c11f0e3e183bc86331e6c18c4a2f8d2e1532179c63905e5289e1748102943f0b7c13f4a1d816213cc11f4a0f8226026a506c56b1331282e0658808940311644b649f3970205e24f7c22d067e07ba4f1c33106191d0e3b4874293bf124462e49cf85ea09024e5c3cf0d8113ce12a84f2938f180c4dac63b121d268691585e5023d263608282550141)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8340348d8b07fe3a340ac85171c1d0136028815f02b601a40268d8a82b3029c029815902b60d5a029c20d00a212dc6c58e731d1a057c0ac815b07220e2402982bd1c1e0c3417a882917890af60288e8d096e362c0298035057a3a6c2f88002857b029c351857f0ad229d4037405380a2029c0eb8e971306014c15e857e80a700d473983910712383c18682f500de14ec1fa805301dd01460048050896f057c0ad887a80a3029c02887f500d60e5c1c8839b07121d9c25b82d10a7624f463e47678ece029c028898b0fea2edc6bc405182be056c106806912fe000a027c15b02ba22cc1d8404d809e057c0ac815b00a2279c026889080a3057c0ac815b00a6014443746cf8a8a0fd22f1c25512d5029e2f180a70c2b262c6c540a78bc6029c019861187fe000a027c15f02b2056c54789dd009e222a1ffc00b07fd178e3da80a70bc618743e98d708bc7057c0ad800f00c6191c6bf43ff8c8e38ea1fcce0f05f63a82053c39107120c3c0ac815b01f62a541ff85eb0722029c3b98389061e01bc29d85e31d36383c75083f9120e3a5c31c866303a2190a2f1c39107120c3c2f143ff87220e24187806f12be39cc04883fe814f0e441c4830f02b2056c07d80a68be30034005920f1c75029e1c88389061e029c0af815b0bc6018c6c545e380de257c55343ff9ce61f4c6c340a787220e24187806f12be029c0488e72814f2a54037853b07f2029c7078e3107fe1d3c39743ff80de257c8e483ff1c4a162631c8662814f0fe454a806f0a76162475085e3014e1cbc31c888c8bc7010c1c8839b0be1162654a83f900860e441cd85890c72178c2f8c8b703d1178e1fc806f0a76057c0ad86630e9e1cbc2f181d31059178e9078e4e8b13010c1c8839b03de0ffc32181d3241e391a1ffc41b03ae2e8a053c06b02b2057474b81d704862a2c053895c87f30bd417b8e3080d701ac1ff8d7500d6057c0ad87d3133e0fe46f1457d801610160e9816c87ff01ac1ff806b080a37642c482550c8e273c6f0440580d616245fd82e9080a291c6f0440580d62fc44af8647080a3772273c15902b6232c07e43ff9bba002c2c4825507fe05b2202c15902b603ec17482b887ff01ac0e98ddc87fb159c5f843f9898a0832078c06b1c1e36e40788de2869b00d4490420f833a059a103c4b10bed01ae008820f040e0834035806f05d2267c6c192071ae1083e103804312fe083c035806f05d20d3415c8daa869b083c0088207008625fc035806f05d20ae49038e348573074c0e6420f80d605640ad80fd00d62fe4037420780d601bc1c4839102b2056c07e83130c7617d420485e308d5031e58d8b6900e22a22035c57d041e0e441c482b90d3e159c2b2831304a601ac06383f880d70d3415c80110afa15942b3838907220c4c1cd82071b62380473782fb1792057c0ac8bf3157601ac468434d841e00442be82b902b22b342b2856707120e44189812709c60fe41a68e6a87f317dc258869f0ace0e241c885650626094c14091df0c8e1ce46d5837f1b710d361c483910626178c3c8815f02b636c47008e6f05f60d346c184c50fa639521a6c5f1072e057c03c88db0d9e09bc38d88d68573083c008815902ba0ae427180c905560d3473084ed1cd50d360ae8159041e0ae427180c905560a041a683f909da374a1fcc15d02b2138c064828123bd0d368ef8dc48573083c2be815d0be2178c0ac82b905022a1c4c38699078e0f2c4c983cf069a36e215cc20f002215f44af861105561a6412982e9057246546d842b987360e2410386990be217d415c83e306fa0ffc10183fc85730e6c1c482070d320e5c20282b9069a06f41fc43fd82be056445a43f9880a05741fe83f912ce008458643fd82be0574431802711390fe60ac815d00d6008c492434d8c020ff41dc42b987f21a6415c8c0307fe0d32202c15f02b223145ef806b15550d362f885eb074a185215cc3910736139c60182b90c020ff4202834d0c7207ba1fec3fd0bfd0fe62f8815f02b617d426282870fa60f741fc83fd1b72139c9098601180518461cd83890022081c2be85f10bc6057c0ac815b0bea057454388a5098a018c3e983f9018e39546dc83dd0c2207ec2738023117922961cd820f0722229432381e8914b05742f885e302b22a1c1cd83890022081c2be815f02b625446d88d83114a0fe4063807910fe22b402988e8914b057c0ac80c7114a01e44a788ec92a305742f885e302b22a1c1cd8389041e004410380c702be477c6b888a512c622b40e081d311a225446d5496382ba268c4b180210305268e0ad81c103a601346d58951146122960af815b143222f40268b8e8afb083c2f1815902b617ac2be856f06ae15b22bec20f041a22942fa857d07360e2400882071cb636fc0fd8dbf02be267c6c7807923c92296452895f0a7647f2452c20d0a761ce46dc88a5150635c2452c15f02b64714034420f914a0af410748cb8ace15ac23148a5914a083e29d820f1cf622ae0ad815d167e0272452c39107120c34107853b114a361c45587391cee361c5418e729157083c70485f102be056c2fa85651d120bec39c8e7307ba0f3c4658a2d009a1c92452c739041e39cc3e9c7d31315226626287ef841a267a3a0c3910712159403782bd0619083e3a0820f02b2056c0ae87ef05022e042c4487b841a01a23f7cbe50191) (ReplayFast.packedGroup 6 0x347a4d7c5dd0bca359a4d3ca2314a21b5452b49a38f0a1c741ca8688933f435c0cf90b48b5b16ac2d68b6a85cf14dc173871c91bf284c1a9834f163921ae4cf886b11bd267e0128021134d194e2cd86530ee9264e098855f0f550e261c485b7087215da4c5c5df0bda141a200c63b080125fe21280be876718ec48e892b23c212141d948b18d1e22c24b5cd0f04d60c744ed47438d1e18dc3a1444b8ab2177c2ed8995080618e4225496784fa483c51e8bb50d8d258e12a8aa8910f1bdc3798361110d257e135831d049d25762b2862292a30eec2458448929f0aa42d347ad801a1eb249ec3cd116e2c1a494c69f0e71249634d87389053170c41447278e4e1bda490c1ab1479247e13780e0923709bc4b4491984d631c241fc4d3107e218a489c26f0a9921661bc827e902309ac2a64793a4721e4a3f9cbbb09510636135818c8fd70bdc483436586b60d9407d43698f460da407d4793888609dc05b418d97220b3c554835b072e06323c7c28f047d0c060008d42845318140d4829f032d082605b8397031706c40ba4187830e08240c58b468413061c1b58859172208243c988870f1e177415486db0d422e5c38f420986d60c04104822924050c061b5885924610936020803d0fd5061e1b58b91044e02dc1c88397135e012442c824d030e1e82104c301016e2e44104431f88b200ec18dc81107790bf618d823b063e1fcc17e4333866603dc55240e9865e03a22dcc5b9090602fa433c78d0b761704254401b8a661c6a00bc01b002e007c43348f18a5e246a438c60110e10ece31d839b0766157c20344f98d2e12b4255855309f202fa231c4d1243217f42038463077523a62e185c71729118e1d984ad095217f423142db85b61b9447448ed8d261b1c20e809f049e0b9c05d80d491d3187c4d9441b88361d5244ec99d086a227246dc1fd1a59091e12282471809235e14f82af072d23461468914837b0b8c0de48cb813e0b5419cc339013d231607e8829020122f63a786ae916f138c65983ae916b0e3c1ca827e9167104468f48ad8822107a455c41b0fe1126e1e2849b07591f7e17b87de914b345c04e46718ce20272295c52b013919160d08644913b044c244489988b23f4a448cb79085e11344dd46b98d720314566488f882a25da3f7c5ad0fdd223606d88170682028228ac2c502fa0a620aac1550b0a1452445c3510b6604ea43dc4cb077921be29380be857b0d6c15e48638d2223c20c8c32d03211e960a9858b1b0a0b2211ac2350c521e9239ac3d907751cce38c80be8b471ccc39a85fe836b0e340da44f78932168c27b473f8b661cfa416c2e70a6e48aa414c35f02991e5e2ca848b017d0236247808c83db08c432c81ef0f2e07b2404c53705ce1c6a3f7c6d50f051f4e3cf89d884bf16bc056825e8f8718ac110871d0d1a1b2237cc6970df106d61c7833b067e05e40da47a3865e0d7405b479184821aae24f86ab0e5d1d9e0b583af04aa2022079c38b037603cc23245b5890a0f8a263c42f04190bbe26385350775064e267819282530bbc2da82f505ee04dc09487828e83074c797473989a215fa36bc5690b4e2bec4dc46b9959a14040ac80f919611ad607e8333061d191e02080331e5118562de85c3196118461eb83b88beb1a6c92645f180761164384457f8afe12aa2f5c32f016d01360268aa28aff01345224577809a1e8a290c04d1779139e0268520832701340c944d5809a2a4225bc04d151903a602680e888c701345294461809a2dfa221c04d12250ffe026844287fb013423040e3809a038a1fcc04d0aed0e6e02684d4872f013448f4391809a24a21c4c04d0dad0c8e02687c2863b013435c42bd809a1ad2106c04d06390126026804882ff01340bf4131809a04c2097c04d025d0426026810881e70134079415f809a0c8a05fc04d017d02de02680b682bb0024370415b84621e920acc2ab1781023602e808c824705d40bb83b90776196431886350c0214bc35f82e10e35014e31b88c2809b014c4af8bf1009901be48c8a24809b01340ad815f0246131403741238fde01be029803d00dd029e22b8d1080a7014c001406b885a18e432e4053809a056c0af88990246001402980071afd014e026839707220e6c1c487390c8e001464080530772029c02683bb096201ac6718d9a80a70e241cb804d0e720e441cd80051902014c03540a78c02029a091c005009a0e5c1c8839b07121ce46408d9500d603c61e986c0814f118c34a85f50bd621e4926844880a70f2c360404f896222e2026c0530012014c026840b009d01be0198d7880a701342fa85eb014e279400180530a7601bc1c883890246362c1ff80f08247013421a8a350246191c739412380a614ec0378391071208e4078c4e70619029e3f7844680d310249008cb080a701340298d8b133e083421a8e9703a222ac748840b02b6057404e84d31d3625dc75087410c8e28d2029c05311563a442f585f5009a010c223844b0c72159437784e3131e1022029c5eb0bea0134021844711563a441fe83f901e1014634f84d304de1b22026c0510c2a029c02987f5009a0e441cd8389008601a429d806f111e07a2034c05100d239cc02880a700a61fd470782f501e101a60288db9014e014c3fa8e0f006e1842026c051014e014c3fa8e0f00d601340918db880a7014c028815f02b6)) (q (ReplayFast.packedGroup 6 0x4de0a881571111031e162846f04f60164055868f0ed222c431b86c305c223fc46380810cba087431f86a30e421d1402481b711be0cb42d680c7056e1e6c19286d513f22cac09b8b2e864b0c945b9432d96c62df43338b7685cf146446c42c580b202ac20e827b0ed218dc32e88ff048e1a3c45886c305c2231c0408719043a18fc3518721017e16842dd85630e8a130c02488df018e111c02182c516c62c543358b76858b0adc18c8a050daa27e215bcb890daa2cda13dc0590ed218dc32e88ff048e1a3c45886c305c208743a18ba7109e0d842ef83f90275091e31b868f10d102ae02c87690c6e197434787b109562182040c247180a0d6c15b404986ba012202ec5d3015501663b486370cba22c410e83370d1e1b0c170805d0e3a0b9c54f85dd010209ec21a8795070e016213dc21d083a260c02f809c844f288436a8a42836f03dc26140818ed218dc34787450e861b0c45882e100ba1c742f685e5153e0f0432e821d01020e1c0ef89110ad604ee20e844681031da431b868f0e8a1d0c2ee85e511621b0c170817f010210d407cc4ab0add0206458821d066e016202ec7690c6e1974458821d066e1a3c361871501f2020402e807187fe016202ec8b10d1e1da436182e1043a18dc085865d0e2a03e404081b7066e02dc3c387450612130c3a1858f0b720d7c3d180e9068a1b3431f86a30e4216842db8227018e017412f80ad00e2029441640718a2614dc0a9858504f604ec5828c411abe01c43cf84750e7d04ee3cc878310ae1f6c411845308ea04ec57e427b990a34bc60e87830a3e1452056c51306a22104941844f097e1e0c162827b02a202b409d88d90a2a114c60f427b8f3627d457f827b15c10b163cd8c87145609ec64c425f866e0b8405b83450d4620b4052825f06a22104941844f0f06348c5798c2f00e204ea12fcc2d1aa219b4690421786a20c644248a4b143221fc4f68a3b0bae01c410b847f0109017619b82e1016e0d14351822500ba2b8c69b8d33191229440a8879b0322088c162832d19d9089611282c504be1e0c52b8c271a8a350419685150fda054c3e9425f90a6215414287ed0a2a285c1648c24844b323c5f1866d18fd017619b82e1016e0d14351827d03d2010c02e822514460c646464225815a0b1444989eb15d22b9c11284ea818f097c192878310a6215c14287db06a22dec59b8a89018e2da4056888a864b2df45c48b6b170a2814289879b04f711d43d2425f96e62c4c3368b60844f22c434787690d86087419b82e10c6e197438a80f9010202dc3c388b10d1e1da436182e10c6e1d1410e8337016e0c24261809c81f3109c21880bf0abe1e143a14081843a0e1c34787690d861c5431b865d1162020421e8437017e1e143a287430ac62442040c68f0ed21b0c31b80f901021d12098c51311b103e634786370bfe03e4098821d044e077c34787690d861c5436686370cba18fc35187210dba1b8c3a183db1216155c07b85b901ae111c237825f1a6e33cc6a88a450a320c9212fc2f1149629643358a1881f304c410e81df0d1e1da436187150c6e197431f872111821b74371874307b6242c2ab80f901ee16e42238aef15b227b45798acb15e22b8c237879f0b6204de28c87a482631a3c3b486c30c6e1974271890b0102087434787690d86341406b822d044e1c5431b86cd0cba18fc35187210e8621842ab856301ee02fc2dc813108de04dc37285fe826f1f64289813706f6097c1a9827a86f7144c0a885af015a236463c83bf190904de289813704f605442d788d9190a2fac3368c9e84f709ec4f04137826e097c1a9c3530fde214c142835115a60efc56f43518b061d7a12fcb0505e227d209bc51302a216bc1a888d9026e14dc227858504be0dec3fe47d9947216bc52380ad06a204dc3ec87db0fda215c3f78b730a2a309a523ca2305e2323251cc9eb05e22ba246cc79b0b062362485c21d03be0e1c34787690d8618dc4f185f72426242c36e874293470e1c48849838bca17b4223497d84621a221edc3db0916298a488c26f13c5242e2c7856f0bbe111a46cc7ff050a1d7a434c5db0b1e213a14ac2c502fa0d3c14a473386d60122340c6370ed21a3c118817f016e1d2c3a287890f0e155c39985ed0d021c72399c7330d11218631b87690d1e1d143a1858f0b7a03e42b7485d8b1e16dc05f43db8a660f6a2f5c743174e1e242f54821904221a442e807110c102ae7bb91a31ee101be0378911015a02ac4854537949e29b43368a1a84f72ab45558ab30b5611cc3cd87a4843b22c4137827b134622c4137827b130618dc3b4865f091a1a3c3618a390b1e02fc38c85370e2a17fc10e874511b225f2522c5850b06296a46cc0f70139087631b821d11b128e631b87690d1e1b0c3a18ba706c202043ca49a3930618dc3b4865f091a1a3c36188b105c2177451c87430f12268c34180b69473260c31b87690cbe123434786c30ac616ec3a285ff0c3625f64be8688946b075c02a493f88be24fa518c5b70a1a17942b94a2d822a0bfc07d46718ce212aa512cedf03ae3e9a509c42d158e11924f4c03904061422324c6790c91279e1e683fb1a3d279613e80a093bb0f345af49d989260ee24e7c11300c11d9e245853307b9032e004802d01961d9a0adc7690772260c0ad865c93771da432f47298e5219d24d9c2d10816) (q (ReplayFast.packedGroup 6 0x1aca193c6b10d5a0c9c3b244538f361e74356444f85b248aa223c2f71f910ca67ff84592319022e247808a8453149c28341af8bf206bc38b862f0bfa1a8411483290d4d10ee004861c88632ff403044159752101c21880be87bb18e490943db85f61d4a1eac41514690f060cf8cee877f010401c8fc286830d042cf437b885e1fd21b4c3ff0cc90d5604b827101aa0eea1a9c633120218b21a8c9090c590d1610181fd1f610cb633880a0864b154c05f431984b20b9a088c3d3033e044217ec153036606c405b421d84d624649018bb9043a05e2178c63309220f72173c1a1000e05aa164c59111190b1e1c3836880e3144c03842c595f2008215ec4d914fd03160628aa8856f0aa433d41898c6e062209bc13702f10a56020899084f7137c476425f8c0a1b6a12ec3051571091e3018996842f26bc10b42278ace118a112c68d10e1088e01c8b3081bf09bc06f421d85ae0af210bc58f0b7107a62968796836f164431341918b92233a0c4c68f109d057e389868d0d860cec43b41578c0206240cb41558dee1704379415384f21dbc4c04151862a11040f280d903e208d493b81368277124c470413782ea0ef41dc8917046a1992062c5f7018a2b02098c98b096d03e637d86f30d7a262c2e18529017d02c600e80b0818f28940e981d51dd902e6292852a815b07f47cd40ab9fea0f547eb40718af613da037c19b19dd01b60ea8f1880bb0d1c17e40598ac602fa010c68f0ed218dc361821d004208c402c85ff0c362e62011cb4d1142008c4a54059843a008445883370d1e1da436182e1046202dc34086370bfe186c34485e70bbe17b438e87870dc61d0c19b827d095607a44ce856e80431a3c3b488b10c6e1b0c02c88ff0cba1c6401081410e961d143e58387043a0cdc03840218d1e01643b488ff0c6e017401087430b82213a010c05d0d1e1da436188b105c2087419b86370cba016438c88ff048e031c024808d0bfe180c040861f026202ac304863f0d461c8442e85b70e7a06dc23785050a1a125c68280a500de02b40aa80f90b0a01b405c81370982203c4b2813b120600844e941378a3a14644d840f999d2009447b406d82a61a8c2c2806d044604dc4198477098214643358c0c80db2bf467b89031872357c1aa806d0a321e6439f40ad814a18fc2c582c91082211c424844f097e20344b280f9027602b426085cf0a32238c6048955159d02b668d8ae7191602b447a40f9814a18fc05c835f016e084c33f89e3047203e46108295191503e6260851d0a3226b2037c0a50d4603e405c835f016e084c0a8806f147d054633f882b050a21ac1a881550cce29b207cc6a301f205440aa8a670cd6286a0a8c35114aa29243358a1681f32104424844f12ca03e409dc2230cfd03e65268a2913e2220c056c06d1115017634787690d8622c4170821d0c6e197402c88ff048e012404685ff0c060204304863f0d461c840a8805d08de177c213843b109e1cf40db80ad0276269c1a8884912ca03e40bf82130cfe29a451486d514b104ee3b486370cba1a3c02c88ff048e0874046805d084e177c42781510c7e1a8c0af40ad8ed218dc32e868f0d86016438c88ff048e031c42785ff0c06102c31f86a30276055c056815f85e2035c07c4157a24e107c7de40ad815a3f9c01a8b3882770c647998ef1015b081422f8a1480bb08743b486370cba04ec0db805911fe091c34786c30e3202fc2af85630b76055c2d088b105c2031c024808d02a217fc30180810c3e04c4055863f0e4209bc20e844700860fe40ef83450d46017405280c902be0894056825e82bf0c644d38351042e2124113896508fa01be012888280bb0c64416806f10d6017410b80ad1042009c113413b8ed218dc32e868f0d86016438c88ff048e22c4170821d017e17fc30f87430bd61e240ef813b0ed218dc32e868f0d86016438c88ff048e031c458821d066e1d24137830c82af1ec42de874282a322c434787690d860b8410e80490c6e016447f85ff0c3e197438c8247018e04c4055815102ab338401288ee82a3016434787690d8618dc2ff861f02a233dc1df8d4882a31a3c3b486370d8601642ff861f0cd630b41df8c0c82831d2c2dd8744826f11d433f41318c6e1a3c31085fe818f120c2dc815f0e8502ae34787690d86016438c88ff0c1218dc32e88b1043a0cdc170863f0d461c8405585ff0c06187c040824702621d143a18049036e21742db846f091e143405280c701720d7c05b8213026e05045b88b8916b22cdc50189570f3214641638b690b6205520a0c351032227fa09bc84912ca19fc5aa89530046228a098c6090c7e1c843d887330b821f1405f850d1a0a11bc24780a50986031e06385cd026220ac142875f16d216cc5444131826216cc450894916c904c6542825d14e1031e06389fd169a22845b28b6116d2162c28c8140818f04c40638b830cd62c6a098c1511625031e09b835111b2210428c844f14f22c444aa889e8157016434787690d8618dc055861f0bfd02ae34787690d86016438c88ff0c6e197410e88b105c2091c05584270e9202fc2af85eb13462e9a055c68f0ed222c431b86c305c2197410e863f0d461c8405582c508de123c0638733026e04c45b18a8116a22db45bd85b305cd04c609885ab0b5e29f2098c1570262251c5b4415796262d840a8c66b16dd) (ReplayFast.packedGroup 6 0x54c1a882c505ba0f9483a84ed051a08fc0c1816300060fbc1e442dd86a2054c16e89db04aa1462162c1530e7e1dd483a828d058a273484447758d3a094c3b7c2e923450d460a990550ede0d42162c4970d1e0b1417491d08edf13b43b789c520bd1dbe35b80208e2f054c38b90830bea0b7238bc1530e2e1cfe1f281528e670ed484e4717a0b21c2e2fa83508d8f0ed483645b18d3a114a1a8c3b520b90bf60ea804123d90b761da908684bf066c65b424d89be00820a9c2fd04be054c16e82af06a2069c3c9824c86a3054c17e85b105bb0b7417e825f0d8e06ac1a845f3872217cc0bc46c785fa097c0a9860502ea065c0e881f519ae3e322d8c2a920ee0a0462b825e88d309544ad4153a12e0b742d78152869709f490784df0e15054e84082fd05ba054c84a834b0e65054e12f86c702a6424417e82dd073a1cca1a8d091002203c4806425f8b620bf4234873284531c4c34686050552004412f8155131608a41a845778c0a1bdc0aa8011131608a42bb471188822aba2d8d08120ae1f847c6424d9e12093447c42fda0ce33bc83382fd033205d40e88b091f19168e4bb87510816327222ac68d04fa137c43b896685fb115480682fd08d313ac16e4455a0ae11a483b84552122168c18c90948b47419c17e85b10d1a107426f83bd09160f8c15e825515d9115617e800720ce066c2d885a308aa42522d1c601083a137c1d283d907ae0ef447f815f0b36194c05f85a30a060892234d0570b62038412a84688d6f12c46f545b18b62425a341c4ed15d516c616e84ed0b620bf22d7c5af1bd511be1e58c4488d3001c35b906685fb420417e909502ba0b7217ec73f0e2e42043468153212211bc086415380121c4423440e782a60bf405b868301cd1c4625887108e7f0b7484090570e7e0c4484a473fa0ae419c38b90810e7e424434684768e7f066c39f81828ecb0e34917473f8e261804346828117d21bda39dc4b104de21da38bd0810d8f0b74178909688df12c44b342f189da290216ed08f05e2167c16e909121020bc484786970e2e11bc25542dd8eca1cfc11c86c70eca0b7439d873e8ecb0bc4847859f20ce1d9480682dd10961cfa3b2d081211e0bc41d084b10a7d1c3e00483ae862f09543c742f18e7e425c84782f1062e419c008900d09ea0a3c2688a1c862f423c17882dd212e1c5c39f8317212a1c3c84882ed0e72471c49285fb21321e0c205909502ee05d413881d10e3625dc317865921250bc684b9081079e1d9400890970e7e419c146876f21020f3c00482f10ebf12c41d742f185ba1d7c84790670e7e425c38b84ab095217ec3ba82f10f07066465b42f182ee09c438d82f08eeb17942ee81fe8edf2454848476581ca403239fd08f20ee1b9416ec2dd211e1a5c38b84ab09620b74847869720ae1ce41bf908085bb415c16e90970ebe42545a4900d00221cfa178c2f10c5d0b7682b908f0e2e41dc2fb82dd000e423c38b90770bee12c4234473fa12e415c39f90668ebf423c38b88628e7f066c0c18717211e0a04149828d201a031483b473b8356315a363d077211e00448068f8d051e425c34b873900722a9c8404477879a003c23b82e7075e1bf412a84b10d8d1cce008900c8093305c02486a08e2f2fa484084e3179e423a38ac25915d91c4613e88768de71bcc39d8ba48db3060c36c83c7033224da387cbcd17b51b96135831c8dc706ac901431d95520c7409342dd89a24202096c6010bea21e434a87690e2604b416289810c661a0c074832f05ba1bcc36ec787016d1b6e1e983c508b23e12361c4e309de12ac82c46bd88162ce235ac3cb01c91ac61c286b506b62ee44b486b08d6b0e14638810f0d6320245c5871a815f117c05745b78b6e21ba356c45719d51a2635a81028d030e1c1c7830e84af0cbc187405b8f3a096412b805a8cff3e5c22c90968cf715142a5907889cf1a5c25684e7242d06263a185c50311183625c86b08b7716ec68945c18c1a17022ebc5d7169513e634b84f90ab212b2338cb931695198622684028c4f14ec41344cf890e0e2a097c4cf025e0c5a310c2f9048104be09783b681b718e403581bb01b6198230fc63915250cfe330865d01b70cfc06d433b84321dd419d81788c370cdc0f745eb89a212a22ebc5fd0959174e2fd87388b9f17f439c406d83ae01b22e6c22d13911726097892a8b8346248c28751230d16e605f84cb899629ca2d9c42b12fd15ee2bd85508b6312742d7cb19188916b62a2849f0a8a12c45cf45a18c8e350a130c45f078903e613080f88b3f1a5c39c45918bf6114a26ac56709a9162e0ea8699108914764cf851d034244520b4c1690301161625c87ac8b07094c197824e8aaf075c32143258ab20c9229bc71105f60bdc83a452b800a001c78a4529807200f47c5436380720d8a28fc039007a3e1228ec19b133d062e0c580b68a33066c68a4515834e06a405b4507834e06a4221850584f202da27bc88510ed0da62f685df06d113ae3608b19117105960b28240860305d40e883008983074439244b7806e3b82249c52f0bed11fe3a78c6e88fb13d45204477834231ea23ac25505cd11be258810c84f709bc13d4453a40e266c8ef440d84d22efa1bbc14f15f6049a193c4d1063d07160078003038a46ba166c56b02050a16229840d129a1ffc5d08285064e1c3c1bb82cd0eca)))) (q (q (ReplayFast.packedGroup 6 0x4cc83a42c5a0a20b14830429783a6211214ac15304bf115c8cc84e3097906e634681b884b713d430741b98e2615da0c0c1990cd1016e0a989fb00b503ae26f831a80b703ac0a9805b20c6060482c85f11f09060634b873904b5016e02d900702a6096c075818111fa41620c0c6950e7104b6020816281d7054c0dc818101d6418483f90b105ee01040b240eb80b606e40c0815304b60a5424b80eb05ba142c14b807b09da0cd412f812c866b0bdc2a28cbe85bb125c56e8c15200d0a5e80484f5106a3e2214ac1b902a6060402d825b052a0a5c161cbad09a20ef41e5840b00820fd429d8bbb0bd50a5e8518bf7201d0a5683c8bd12011016e008805a84bf11bc20e41818372054c0c0825f2162010433f870884bf054c4fd815314ba3e120c0c1b904b6016c12f81812141097e0a981b904b6016c0c08011201e13d441a8f8e830313440c041b984b6054c0dc85af052906e612d805b02a6097c4929059214241e41da909d1182427c5a481b8852b27ec830425f8d3a493412f869d0e71097e39990a084b7146412f905483ef1a749264165800605940e641bf86260e141c3835d037e19a20dcc011201d060600886c6825b42bc5a4901080b7054c02d812d030207dc0dc42158796102c42641f7808213cc839416388ae1c22096c05b02c61a54926906d20a2282409641b980b6058c0c0859f20d1060602d90510e7e4192096c05b20d6058c34a905102a604b4832924d20da01040ea82951652102c1dc83cb11a504b60a9800f030204b416e906e825b054c27b812d20d906063908e031bfe41a42fa906d03020fa483741818bea13dc836405b80b6125c38581630d9a054c0fb83b7097603ac20886db082206740dc81830302085427e854500f60cd210ac34f1c16381c83e82e7140e0f4c161825b042a1b0414b44118822416a27ec319215d12ee0a984bb0a861b6a25dc1630d2a4934385821b02a50ede0fb815302c61c2c34683b713f6054c829906305ee468a1dbd24d0436150c25d433585ee2d0a17ec4df01be09bc08786b1066a1b22148c44107790a0e26f826f0e6e043a10dd05b05fa42920fbc1630e16054c2dd805d8db6416a02dc70b02c61b3402e81f720b2386484d9079033a06040c1834f0506067400383d305ce00b43ab86190a46086c02d420f85021c9a0fbc1630b3e07da02ec70b03ee058c0a986c30522426c1078e1d1c321a64390924d213a010402e429182c61a640fb872909a2486425584e309fa0f1c2b983cb05220eda394c1630d324934385878305fa054a361c69920b2416c35c900709a21b0c575465387a6234a0afc3a50402137c0af865311fd12ee82e83a183fa115c61442258d32221c12941f789760e840fb82250e5e1ca482a908520ea0c64844472982a60f94394472f874212ec0fb816302a61a343979055211a42140ce8d7d09c6476c14086f70dfa31ea397c1630d1a0e8425d822502a60f9424b906315ba414c24f84b1164a209a112c1f709760e8424b816302a6089482a8ae5211a421434c91db1afa0a0427186fb0ef224d4398422582c60e8425d82250b761ca624b8add23f2417a112c3a102c612ec0a983e50d32125c8318add04de043c174872f0e9e256424f41f789760e840b1815303ee41543949075044a1c548444225844a4232394d0550b771a6439442258f5235f425884e311fe08943a7877914c10e9e02086cf00060e9c3d443a18976058c0fb905521061a5c3859085033a1e4c83a818305020a2c80583a10a0212bc2dd86fa8f2707dc0b1905521061a5c39442ab82b20aac44345a589a60e820fbc4bb0e7e07da107c6d9214507de0a986d920c501760ce81d50302060c0fb820f00ba07322a7c1d5108912ee38581630d2a12ec0a944bd8fd232c225dc5ff0c6e12ec8438793210912ee53590a508e7115c6c94411a0f61c5485343e988220fa43f8851b237e12ec25e84730b4a153a385c6ab02a513de00781d509ee12c41f4412d801e008409684b107960eba355c45703fa23320b1c16320a2097e4fd815282c7058c385825f20c21aac83f81530f2e4284858854512e23e5a3cbc1930e2a42b2355c70b04be42c4830816304f61aac856479589de35f2355c153125242842a2819b000e2614140816b04aa092c17486aa8a230f2c20e44f38d9e2b443d4425f82c616bc0b187950f2e097c288819b000e2eb426883cb005a13cc0b5425f8326097c83c479782a624a415f8f8e8f2b1c2c0b1815320c61e542a28041168a0fd23cad05902a6058c26883bd0816107c7c24511a13e144483c47938cf2115c0fe86728f070f048524775a15a066c003898502d60a0412a825913b641fa385c06f0e151ca60cd8007130a25e40b54717806a000a385c16320c2054c38585af20b11c2e385906082c714640b181530387419484581c321191b6622b81fd0082073c39483f68d8f174451885f68a33182c0a943ef85ee210a162c13320a5070e0fe84571281058e0b181c3058a419482a90850502476a162c1c302c6054c1f2828120a2245482d41c382c60b140e1906521160a0427686d88387054c17881c285bb12e44b942c582a61c5c830908b21421a6c2fa90ab001e010466f416382a6058c84581c387ca41820b1c15302c6419416290690d8e13b416e81c320dd0b7654e8020858b17d436341638e2e) (q (ReplayFast.packedGroup 6 0x4144263803d11f23c42410c5af20c2440487e88210a92241c07990f8908f42e482c803707b743c41ed8fa2908b24a40608847002221142d78fab0dda4082423c4c5018203cc49488450b5e211a424cf9b1dbe031c46d4847a18243e42088f20908b43c4877893f1f4520ae11c83e7105610fa419c713110d20ae494853d037e20ac8748fa5108243d2415c53d01e620ac34188329083117c8d348339f561c0c87c482ba0b23e8c22f82030fa2004480c453d81e60044262853d105320a4874453d8a7a1022262c42f022613144ec82868a7b1cf422f820312da14f239ec3fb1dbd164e22f859288131ff47d141bf8552181434c81bf1772094c31d89b5056e1cf43c28409175211aa0dfc2a90d32160c0df8252825f10b42bb812e8d5f095437e86ae904716bc8604821a2020bec830480f899213e2097c12f071510fe21f880f087e20841e0882290533e94376901a90473e9401b90f708be07f44a084530d3243d2410c3c12195203e1e090e0901b13448f045b58716284c2da846490130744584443f887e42da103c3c709c6081c1d747fd87a6098221fcf9b08be42ec3fe80f3087d1ff622f90bb1b2642d221fc203135642f208cc43f02311fbe13e86b08f9707ec493428b85161f2a3f6c03b006a3ba20b2c7c502c91fa6007800d1e211f9e62f889a8fb7075c44747d983aa1c923e9c1d712ed1f3e17b82f520211f2e45f89f28f8b010401e81528f8701040198f568f631ec44a09171135645da3d8d173135645e23d6c09906791e9619581528f4709c405b41c78012071a3cfccef158a088a3cec193224901a62b380688f3700e42a747998ace188a00dc01b0c5d1e5e80b806f204d1e4e119868a8e17002438547838eee1d1a3bcd0b500163c9a3bacf4b01ba3d223abc0051e911cfe0028f068e6f00240028f268d8f001c363473380123f02398c009000a3b92397cf9b001e3ec21f2c00707c91ca600480051df11c9e0028f408e17001479b46f3800a00247a746db8d22134c4b346d5800a00247a646d3800a3cd2364d11b001a3cca363c00921691b0e0bb8bb302f11ac6050833d82ee0cf40bc46ab84e205da33fc69f08a519d60ef88368ce312c45ea464198be0fca059c28f0165183e36986ae8ba71a4413e827309a60af46bb45bb836228ca2cdc5fd0de50bf63468864822f179408b40df81be0bf2155c6990555036e21680da858f0e14163433b8b360cea20ac639082916c62b386708b1310b42c44577885621ea227c0bb089d128e31b89ba8263128c098429d8d320a722b9c009141507e617287c281030b54040415b8c6e056a08bc11703f115962ef86408a870afc7d1404f809e2cb229ec9ab2039067624f8ad107e905a6001819d02d114e6258837e8a5712c4654452388ae466449683f68a3313b4277904489fb24947f544f788820c5408983d7050d103e0898569192a30644cc80c310510a162078284897b200c1e444bb96163f8a219c6010d550b6e5f48862850725c429d87cf095d037e34e80df0506246c20e82db121d081622f820511990fa60ea83e886b30fec78c403780de0d6401b87f5085210cc21787490ad6200431d80c109763e7c86281fb0f82436c34a88e521ae0e9423585c516a512ee237803688f325b4817446f8a7a1fd2236c7f112760f2c2588538806f0d6431d84c700de00dc19a90548487289c121441183ae236a1acc06f006e18ec1ac83fb1dbe3c040fd87490fea0304226842d1e263c743e08f210d2a0df44d58f1a87f700cc47c435980de0d6476f843b1e290d660198003001a14aa060c56b0e9218ec060835887d31a7442243598d3a0c2c1ac85c50e990d662d3830b14de040a060c56b0b4e0c2c0608102809700cc76e40378c760fa426380370436012c0028ede8097012c457803704360d6434a83e90c760df401b821b01e6001478d82931e3900de1f4863b098e086c01b800287d3012c10d8bb707ca0bd4000920487cb00247cf4037806200dc76f43b789de11b21dac4ed08f10d660028f20866b18ec0cd404b8096086c31d84c7066a0d647cf43358c76012c263821b066a16c48624335806e2a9a025c21b066a3e7478980370096364219ac21b066a3b7c0028bb6866b00f434e81fb066a477a025c45f03f601cc02588da86a301e4039434f878a006403943359336073a0cdc3cf07f61d52065c19b079e032a16ec0a500250b161e7849a852b159465a416585ea0592149c45f0fcd086e01e89f6818b07540ce8c2280bb102c686405b82a6194c02e81530386031402d909b20d6115c30291a72151017602e854300ba054c0628457043607f41f28da3210a3c348eb83148387031402d85fb02a6070c32987392109070e39f805d82a6031402e40eb9816218a062c05b0c02180c0a98295018a03ac30082930589031614a815300b6180430180c501d741c45999068818b054c02d8601052a070c06282dd0082115c075877485bb0a4c0a942c58db242c214ac05b0ba60312149c1fd08ae25ec33a86d5233103160a9805b0c020a540628335038741845999058818b180c30080c507ca070a062d05120c20b144bd919905020a4c27180c5200d0a560a9805b0c020a5416e833587ca422c599908285bb0a5402d860120c20d4482c429582a6016c14a82dc8637010460942dd8c02180c30590652116) (ReplayFast.packedGroup 6 0x36e1c582f301b6133c2354205975211ac2ee88dc83871a6c038c009009f0f3c45b83c6806f01c401b831b006e01c412f8037009e070c30590c513d243720e1c60b1f3d02b630185f4806f08141ac82050012081403880ad00e2081401b83db0ace0ff410f81c30d2e485c25684e305a1070e1bb81c3127e2fdc7ce4377a04224fc7b742d189620ec41e4840b0cc108ae2b384ad095e149428685bf0895087e2b39023079e039488086970ebe12b201bc205001200da0e1d0cf13d23eaa01bc20506b201c401b81c307b6159c65884e309fe13ec071898f0805070e0388011043e070c001421f8ace01a41bb863905d21d4c42440ad879e081a01bc20500e2004410f8037167a02b48298541216502b628f89e9015a073a10fc3fd0ace04ac11582d1043d0d462b38113159203f447480c301c616c2168c2f713d23e6c8e88faa806f0b44868803721650b46168803720a220547cd42d1a1861f8c831422ba1a23e7449f90ce843f10ec7d6420580e2013c869820521a6405410f8f9f08be204c82a85670ea60ba41bb421f87fa0b42102c071009e081400083fd21ba26dc0088f9f216a142433f90c4840b013c00180391f3d070e01e822a82b318e410f4071809e01c40ac860b08ae43544b6901482b301c4305804f00e2004485a83c1038642d4102876f02b1081610291988387435c0fe90c50f8210cc86d4071809e0d44038804f0766070c00483db8a3e000a0e1c51f1f3e415440a90c5038600dc00890b480e3013c03883b3a1a60d661e782611f4101c6027807106a30d4486a843b1f450d461a889cb08763dba1a8cf9f0dda4052161c60107b9070e86e8f9f08be080c16181c302b101c603880c1009e0d4436f845f1f460f941e78c45075e3eac25c80e104de3ea21a8d0dd1f3e117c10182c30d32004422990b480e7080c0394071814a013c008807106a200dc85a843b1f350d461a8844d0dbd01c6027874906a21b7c22f84511f3a3e8c7cd8fad1b5236b41f283cf05ee47441d7849b096212e41e385fd1f5201c44134351809e0b4686290dd13d23e7a161c94121b5081686a84ed21b504ae280921680bb04c428685c301f9013e0278041035a04aa027c12b009e017449490c682570a5409541f78c0607da0e1c2e9112904ae02e90df00ba04ac80b86ed1f4104ae008804f087e017485b90c71f421644102404f809e0b0c09541ad89a21af41de412b809e01740d682391f4200e4101881506a2070c78b819309a220c435d82df10b100d601a88f8809f013c095829588ae037a095c05d216e01740fe81ad11ca1f0487090e50c02233206fc07f1079013e027805d0a86437a027c0df0256013c0298b33233213bc0089020809f04ac02084570e1204ac008804f204504ae06f805d052a014c0954295a1ce0bdc3a98fa0835b117c7d040df80ba037c02e81ad00ba438c00888fd203906b60d68d0b002223f47b741ad9f4204d622f803904060d3c001404f89de013a095c5af21c9037e86f90eb1a163e8a036c42d05a1017607981ad01be0a5402e806d032643cc87583d30d82004480e406d938e208a02ec29500ba10bc100405d835a037c14a805d138e0f6a02ec29501be06b40c9805d0766478449584b10796121424f853b02562de202ec1350c76042c02e83fb1e361a0c790405d80ba035c036429581be0a541fd8f1d085e208487d863b0fea2474203905d0a7600f417a80ef020a122214ac29501be06b4204853d0c76250c26383590e7a117c10191a719363c8229ec3db12560f2c1eb853d04c210bc2428fad050e1e040898f848a7b24ac1e590ed0d82004480f43db8e7a27a410183da890b43c44f48fa288130a5406f81ad0a7a18ec2cd842f123a101c29d855f002220a42358409090a275424f459b8b3614f2036d05900da190a2cdc59b1f4a3c6c328c1d70445166e33c8593018e3434321840b0fea3e1229ec1350a7a166c17b89070a76224209ac59b05ee27a476f80c70269017682c806d21d201743fa429581be0a543ac8651104743ec410c9e91f4d1d665d682ed07ae0c942314651852a14f42cd82f7120e14ec231459ba1ee1c0c7d6453da1fe27a47d441bf8066075c6a140df81be0fec0df43db99363c8a110c3d30eb106b60d680df044242cc1ed90c30c760a544a1882321710f6e4f48f9a844303cc0fe803701be08841ed90fb0fc6326c83184c51e450f6e06f822107b60bdc28f919488232eb417683d70aee02fc19284ff0bd50f6e06f8221098a27a4424422184424332115c0331e0108860fe8c9b037f3c4c49583cb04c23e720d6c1ad037e03cc85e41bfa17619e42c98f9a835b00dc0d683c121ed06b61f3843f078227a47d240df87b61a640d680df0456181415481bf24b2094c2c1863b05d2166c189835d0cd2088449587530e790a762a4865084570f6c0d6869901be0f9c11c843f0c02214439c837d0c7208ac20891e10962119c448422ba17241642a090f0835b0f6c14e8699044e1034410853d055213141298305016e06b4334822b118e0f2c130873c9043030407983db04720f9c21f84c502be10463008821108a20ac86184111e4521161fd8f1c90571d44357828112f60fec78846af97721abc112482187f63c7a1edc82b1252211413d88470c06214441083db20b1211e4228929108e09ec41080370c76))) (q (ReplayFast.packedGroup 6 0x142e072850a82d70ea401240f9807616a403685b51fe2004430282a90d3203e4012800f07462ee412a83cf02d6253c112882d0cde3fac16187131fda15ec4558ee882d71a64154825305d22ee412a836302d516d62d4803b0a1611f401245a9804a01b42d487e10b6a1814154822505521bf45dc8255002218344e58f7f0cde1c4c7bd45b5804a1f844e582f10cc116a6012800f00da03042d4801105522ee493d825505d21f842da816b007a3db22dac4ef05522ee412a800f138a05ac01e89131f2916a603680250fc2030400782f1176e3e5a2bdc6bb022623c407e855509c100ee3f0802580da00942bd85a91fa645742da869905521534129825505d2001c01d816a8b6b19542da916c8cab004481e45b594ca45722d4c57b004a14447e883e500221f5c7ba457b804a15ec2888fd28af70094036851107ca16a47ed80111eea0aa434c86050af60eda2d4c06d07ba16a47ee84ed019a0edc14085f90bfa15ee31c82531fae0ba42bd45a9818214a44fb4511800e18720dcc3d31e9100960038025037218745c38fde8793194c7f541b9804a0f2430e80f30371142e0088f7883733fcc0368fed14123fac301850b1fe20aa40dc8fef0ea21aba285c6031fda36cc0cc80111ef213d407289371aad0f26079863b00da1a7492c861d0a2108a62768b2312ed009603680250d320aa4114861d0a160df45dc825304aa0ba42d4863d07921f1427b853c8b53253c3e2816a8a17004428585a39eee194c7bd450b89de133a1e4c06d05d205aa114c06d055218741e482c304522ee412a860510f200442758f7d1f063dfc0ea85a2879316d400884eb1ef628247be40258caa0094013c61d170e3f9a012c0250c3a31141e583150a7a000a012c61d0cfe180c27683c9188a0f2c2d48db30332009c0128633118e004441683e10a1621b233fc00300821a0c7f046558b5e18740088f8113ee22e401984b123c23bc22ebc3fb1db5161e3418f7a899f0f2457580ae830316f40a6416b839e05ac0fa818089770ba4125440980d6133c20444a187a615e2077c2f501de2634120406d80da00da063c4ef09da4132025c03d009501b60038b87018e18747e1806d018e187425082270bae3f02250c0c70c3a3f1425d8c51094112ee063861d1f8a12841e5892b0f663b8a250c6c100223dca1e8c69700e108164b68630821701e447d40c7970e031c085869100da18743cc8193009e3f42085c61d018e01b4102810b1fa20f3c0018da7038a14ac29e410b82163f4c33f8ff305ee0b146aa85f90c720a042bd8fec82170f44250863902161c22250c003006612842fc84bb05ee3554120828104aa15ec7eb83711dd915ee0ea8db3039206642c344bb9fba0f3c360865489430edc16283dd80223dd21e8c4bb138e1fd420583d103aa281c3aa8fd487a33fd468e8fd6840b031c30e806d040a3f7c1e88fe907ba3b9c00886ed1eee042c27787110c790f466de8dc101ae1c840088f7712da13bc36088b908ba114425083d10af5081630e80c700da081433f8ff307ba1314774467f8976271c288cfed14123faa102c0c70c3a01b4102873d0c72000c01985110cfe28240af87528a2314442d786608a2314443604753898a3baa39ec10b076e0ed43304205938e15ac3a4863b04091c2616287088ddb3f7c2d78fe68d7b0f4c8af44bb8ad61d24029818886e30dc41bf43118466273a063c61d0622031c5c384ba8cc300447c0465580223e0a25dcfe504b212ec1c08fe889770b9c7f080ad09750c4603680c70c3a2e1c7f28fdf04b20c447e887b91dce0b9c7f084f70975031e03680c70caa0ff430e86bd0bae198235ecfd90baf0f3c2b3837f0fe212c420585d68cab031c036861d0d7a1954330831107023fca330c3811fb919567f7900307ba3bbc3308255106212c432a46bd8dda09640e2863b1fa61af4384c3b51fb51bb63fa840b0eaa3f6235ec63b118519864ad9002818f187403680c70cc209643dc895b0cd519fe2628eec8cd713147794661a0060f742628eee818f15ac3fa81bb085e031c59087b31ddd01b6003806d176e18747c44631802240ba2fac4cf07c517862fe807080db001c036447789a20a42097c42d238d01b630e8bb700b617847c7806d0d2217d47cc866b1f2604bc31c8f8b091211dc7c845f592ba3e3a036c05b1f2a17d43188f9300da02b47c589b31f2118c67ca8259161517862f08f950cc23e643358f930c7203cc0858c530c6119ae6aa8db300220a040cc81a11eda3e4414781571f2d198631d89c71f220f4c4618631988a3e5a2fac3811f3117263e280028b7318ec26345b18bf2131a1edc35f07b5166e35d8a1f106116460f58a328b13159c1a8811301fa23a44624543885e159c2d884cb0b922de229ac53507c514f602088968a3f07441114509906214c45074501885a1fd2273c63b0ad61fd451b81008913180c4b744858ad61d2407e85c71189114e17685b888971f140e6439b8c6e1a3c010876902820e6a1a6c457069910262c4897d00d5101e220820087bb0bdc15c43db861e0cbc3b242b980660ae214bc033052d0ece27a893901c9006e00d8630871713b46ab437786ee302460786670fa90dde0fa87d50cda19ac67c435988721842179c56709cd036e09780da85a3159c4ca8b4b175211ac2ed88e9044e2b0a10fc6010c61) (q (ReplayFast.packedGroup 6 0xc341c3835f03de05e412a8097002603242718241097902ee07980ba81ef0e440c540f5870609dc23040bb82f601ac037803701ea04c42af85db0c7602ec07b817902ee1ac44eb85cd028a1d1c2e2840081ef05ec035806f006e03d41e5863b017606cc4a181310bba1c6c2af85db12d609dc60081110f121f741af83c7078a138c22685ca81eb18ec05d81b3128604c42ee871b12d611941dc80f71352157c2ed863b02221e2407a8b5282230c3405b874b036205d411885fb0c5d03de1c182770f4206d4230814101eb17ec1a940bb8d1e10741ba8a3c813b1aec1aa883080d701ac8e3809d09a20eec24580f70176134418f86ba817701ac0ff91c7013a10bc26883bb0796102c37280f5008202ea07bc06b03fe13441dd91c709160274229817b002613fc2f5855d0a7610bc20586e5237e03d60a9832b069503568e381790986473205dc3f50a761fca04ec1ff00d613441dd91c7091602ec1f1817b0dca167c18f809f0a4e17ac2f288a5013a03dc13b80f500260c8c08f82810a76095420591bf0222174417b823c817707fc03584d1238e0eec245811f02f602ec224859d04a2004c05e809c817706cc26883bb238e122c372859f0326173c115807d10ce082c11a80bb0aba12a427f8012817701ec45280d50176050c1b742358be60e4411a8174823f13442bb8227114a047c18f841101a907fe035892903fd0a5e1dd852707c5051e2688bad238e051c21c8cf484a32eb48e3848b0c21047e1c688a5023e0b7c05041ff80d6064c26881ff238e0a4421b83bb04a20a5c18f83e30672232c04e8ac90a4e0e3407a80c8852f01ac0ff91c7085a08ac21b807d006e094427f85eb0aba0a5a128c17b002507fe279806b04a205ec0ff80128c23471c5ce85ea89e701ac12884f3084a471a279c2270aee064c268831f0672027c45283950cfa10bc649431f8a6a2eb2128c03700d613440c9817b0026104459a825083ff13441de83bb09160f8c2f285dd1592034c29384490d7607fa128c03704a20c7c15f8fc8863f0c7c01b87151ff509468a6871523150866068809e833b022c03e406b833a03cc0ce85f500d60864279884b0c2108662fa819d02a201ac12882188c2317d40ce825102a2452401a8f3a84a30cec2fa419d8bea05840ce82508beb01bc01b44f3852a41220fec1fd1245086610c84f30e120fec7ac44f387f63ce210cc2190e1223f436c4219825a23f481c406b80d608640fc82d7885a284c23283bd0bea187a10cc21902a214f416b80790f3e1d7c7e242d782a214f416b879f098f23e4773434b8f3e3f0a16bc1510a7a31940a882a389e61d4a10cc06b02a203cc29e821885370c14125421984d605ec0bc81d10d8629d414d408b886e184203cd18318ca3fca035c0f300d6054410c817b04161c240a8853d0422200c0fe83c507960ee4205808b167222ec7e180791e71086610c8fe9006a3bca10ccc6515ee3d620fcc4df241e107451e820104fa0d2c10c81f880d706cc115826b009a480c0bc81d103c60e443b982a304960ba4357844b08ca18a4035425184a21cfc38482d6826304c41dc83bd07ae1482191c0fb02060264049832301910b5e3cf8ffe84a30b5c12885fd04d605dc0bc84c70b9a092c140875b02ed0b5e0bd82d704d619d41358177033208747f68fe31ffa13b441d8f930d5e1ae2128c26b04a11d967e2841f22911d7e17b91948cd71e7c335475391f23bca39fc79f1f91067633f819d006d19ae1e08fc684a3257c128419d833a0cec335870903fa150464d8f89098a3b8a335cfcf06563e641fd866a86770ad490141bd867606f239ec7ed11f23ba2388c33d245d1b6601a8efe84431ea43928152833b06747f986d91fbd06760ce87110b5a08847f0472f87a62d7a388cfe90d97010443a419d833a1b2c2d68fc30e130bdc49946cb84d605e40e892030332313c12582e908961abe135830508c106763578fe915ae01040018f99033a001429d8ef31332044c2dd833114bd1abe10e86ae8d73313c12546af8b5e401233dd157229241e417d867b120d1aae20587d282234544088914a8ba3463c8c488d122a506f69078a3d0ba208b40de42d784d605e40bb86c3045a0b5c1718385071a07bc1258a0f062512ee0c18907050212ea33fc79f006d0cee26f841d147a080413e862b06761b2a2ddc5bb02e919d640481788cdf0e8c3f341198bce0462330c05d0e5d1956004873e8c1b1fa43bc44618366118229ec0390a79174613e890c8a67017485c41b383661aaa190c32100b900960b0802483f314cc0fc45b585d22e6a077c4b101dd15ee17b85450f2115962ed8564887b0bdc3c8442b862a110408980630cea26fa1f2c00912e508ae21e84dd077904c6212842b00fb148439a80be80db13d4575405d804a00da01dd24d0f050096036802500ba0aa40a786b90d3e01f41f281310075017603680250a2208ac1f2805d0d3e15ec2d4c69f00e115ee7e8816b8082148a02ec69f0ace32c42e880110a4a05ac02e43e580da144411583e5004a1a7c5db80711f150a5e3e289f6845701b44948024826304c407b832c82d7044c115407d8552053c658807d157903e600582968077174451786f901322312012c03b004a03e47ef804102d50096012800f170e00ec01280f900da15ec7f3815d12263f922bdc2f10049) (ReplayFast.packedGroup 6 0x1ac3cf8fe885271e0424f8153051b14ec145c11314be266211ac27703c205e210fc21f0469094617b92071fa508d601d879f1fa5087e1288235008200d414581e50d9e102c4df821e851708d41288545007600d4145826b240605e40cc81d10f521c942588831211212ec843428b846a09442a2804100761e7c367828b22861f7c8ba428b887a3f02128c03b00d61e7c7ee423580761e7c7e840918972043201ac09100822a9c01a4091812209ac11a86751dcd08d63da80358076024413580350cea3b9201ac03500760fec7a2409185160944048914f0d5a3cfa048c06b0f3e08d47e1804106e602447a1428b84a20a2c14687b51eb50a36035828b04a20a343da83a71ed10a363da8f5485170944145879f0f6a3ba2145c06b09720a2c02087a918ca0244779428b80d61ed47ac8be71dcd0946035803b04a245f48a182f70f963f62128c03b03fe01ac01d879f1fba3f442bd8fd2847b2684917406b80d60ff411e418b89a627920b5c16b031508f6035821f081e02ea10fc7c510e901ae4b5806b043e08ee43a80391f8908d63659148843f25ac365806b0cd601ac01d879f1f8618ec4a18fcd18a231120ffc79f1f8107f63cf8fde83f700e47bb41b5807200cc76d419f807200cc77241858a7a000a0bec39702e904a61e688b3160e000409440f5872205d206bc99d101620bc092406b81ae01ac07a879f18b61ed4677819901b23bc2035c0d70c6e01ac34a817d03fa095413e82710f3e33bc0cc80d902ea0e444ba87870e8a1d3c0cf82551fd631bc3da8f5e82fb035c3cf8cef033203640ba81d118b200ec0be8d2d1dc9035e09980d6825337a424c91b4822309c40688a0e81eb00ec07a40d780d600ec06b8111066a00ec03580d7022210ec094411182f60d140c2828d22e245dc1498fda81af00ec0da80d7022218ec34a8cef033205dc0ba825504e20e5c4ba8787190506d605d869500d633bc0cc817702ea095413883970f0e25d464185f912c21d72035c06b02670ad451e40f58f3e07ea035c06b0c76250c0da863b128600ec3cf81fb026603d41468deb13e612e40e881e511b63bba07ac93306560ba47cb80f5141a3bc20fdcc5b1fb506d601d80d70f3e0cac62d8f9681af18ec2b587f50e922ea423585c70bb62b0a035c03b00d61b2c06b413382663fc206bc63712861e7c7ef8fe71fca035c6f5418b8f3e03d44538cee80d701ac365879f18b63f9a035c721007610cc035418383660e5c2dd406b80d6052e3cf8fe480d701ac3cf80d79fbe12e47e8406b8f4a035c3cf8fdf1fa236f46e08fe30eaa127424f8417083213a42728550807701ac492803a828b0fec778413189d616bc81b40f5806621d2041c04100663d4201dc06b00de00dc01d817b010610ac07a837b0f3e04a608f865307423fd208fc3c11fc103d60d985bb002602560ed839702fe04f440f4093812a0322041c17b00d601bc01b808300eb1a3c07a80748107024c035811f028a052c094853d010616bc47c8ef0825301ac049811f028a052c01d839f0e91047e0378037023e03cc05d411f80d601bc01b803b01761fd4212814108d61d22049c06b00de00dc01d817b023e024c03780bb006d024e0d9896b0ad61fd4098842d0e92004c2df85c7020603f4184833d012621ca08fc06b00de00dc3008879017714f443a407589be259a01dc06b007616e403a806f006e25ac3cf8fc51f122b5c7e1407580ea01bc01b879f078202ea07ac4df083a28f413e8cc080eb01bc01b80f500d601bc01b803b0c02054443c8075023e0cac7c7411f8f4a2b5c1d08f9280eb00ec035806f006e180443c821102f6082c36681b30f4a1f140fd86750f961164145827700ea04a41048787183d00ee08f806b007601bc01b896b0cd503d60a2832b01e9020e0418ff0829713f42d78ff6828b01bc33f41418d2a176c2af878516a5047e037803702231e7c19583fb1db902ee7c882f51265020e5ee8fee807700ec05d806f006e1e7c07a80830dd903d67cb85af1f1d020e56b873c807701ac05d806f006e020c1e5896b0076200c1e2403b80d601bc01b808301ea09dc34a80bb0c0249340bd845507b20f5c0d9896b02220ef425884dd0a421e14009850317621bec315923b02ea00ec0e8853b0c862c2424f8f8e8223180434a806f006e102c4c98b03022207440ba862b0362206c05b41118c86051207ac6950c0249341eb817902ee1ac42e689ef0c5613742908785176216dc3a34083817601ac0378037036625ac1dd83b90816020c31b84370246250c29081b101ea095413b816f016e1e240888765052a16bc8a8411182f6004c105897502860dbc14089f281eb01ac037803707760ee404184370a4205e432d8637083a06cc26b89430e36196431685fb02820ba405d8110810701ac03780370776137426b83b9083a02ec0d9817b0f5611242b7848d01ea020c38d86350c5a17e42fd874b036a1dda041c0f500d601bc01b83b90776137405d8449091a1eac2b7841d03661a54300821f0362020c13b86dd0075020e035806f006e0ee407a83bb09ba02ec3d5856f02f21124246821f128649bc0a5819912d6020c1dc840b0cea1d947e1845b1f11020e19e83b90816047c04181459676054a08fc1110476060a088c17903a2112a07ac06b00de00dc1dd80bb12d605ec17480f52476))))) (q (q (q (ReplayFast.packedGroup 6 0x1f647c341bb867e159c0dd86231f7506ee19f8567037612bc271829b1f7e0d0c7de80db1f72033414084ad09620e0432789631f5d06ee19f80db0bfa0b4206dc33f05363efc31c80db0d3e1a447d78fbb04b218847c38567132a06ec22683758dbe3ec206dc0db067e18e42ff84d5007a3e1a06dc16101b6198400140db8536036c19fc375067e1ce47d8437586ea3e1c19f8fb1071e0dec7dd829b1f7e1a7c7d782f7070200dc0a88fb9120e14ec1cdc23505150e3e77080051f662204001433f9f660e3c03885fd05360dec1ba8f871f6629ac1e7800914823ee41d683af09c6044c20584b109520a1c0318495067d0e3e3568ee086f70b6c0c98fb086eb0a6c7df80a71f650d0e34b83338e720cca18dc69712790a6e18d83fd0d3624940388fd084ef01740d58fe103321cba0f1cb91055228bc334804d029e061c02482b6834f002449e41a584fa20fa0d1c10701eb0a8414d402d972207dc01680f4805700ac0ba415b834e05d208ac15b086e0e6a067c76d03c609dc08a8342810b0b7c1718176808b2a64283817c805b069c1c885150eda17ba015c515072229ea014d239072205e200ac00906ea412c1e68de71bca0eb41d786df160e1604228845d08be144c2ec87ff0f7e1f1c402801503460694001802b019e00a2015c0450109005600483ad075e2774015802d01da011400a4375806a409c0d5817503a2088c7bb427995320e440ba817904f214520c1c18300050dce01d8fdc86e316bc893436f80160d7e323800286b70cac8344353925e05da19dc7b31e550ce655b8b1918ed086e10d80070c3a3ee210dc21b000e0ce40ea8223000601042628fb28673001c30e83388437001c19d821a86970754001804102da444412a837086770cec88b843b1f710cee0ea861d02da095441885391f61086e30e8339043641b219cc1d50c863e1a199c0711f610ca63059116838b0f3c0e2852b1b4d0c9627c880f099a02fc19286f8863f44942f89138842b080426f821508390c3612c879c85fb44a4374912485cb3cb46c98f26856b203477a403180623e1c0178f02806300c425b411b86b620c4050811b0625032e06582b4859700e401e8f9880a3043c137805109a6188c19980a0857b180441940698c7201a215ac035006d08f601a85f48277095411e4065885e24ac09d806485271d0c1b08ba6851b3f1c6868fc884e709cc1cb817d02f206c4282425189c6133a11ec4b10c9d08ee02089c2809700e40254221836205d4118801a84331e1c3ae4137885a10241de8597026d07fe31c85fe8317328c1254183807222a20bdc1790b9a05da0b5c9890ad9052e18e8263041103fe3a6819101fd01ae2098b38806b00d4372806a813f062c269827d147a1a4415e82cb013d04ce00483cf0bc223cc1d6412b808200cc7a240938e62000c01e819f0f6a3b72035c093007607fc01d8035012601ac0bd86db0f3e3f547ec8bdd06563f6c0958f8a80d700ec049806b0f3e0cac7c5406b8076024c035879f1fba0bdc09991d11fb504ce01d80350432024c3cf8fd9025700d434b806b00763f7417b884b1eea04ac29d8567120e05ac7eb409380d6024c099879f1f1215047e741338d96024c01a832b02a6047e2f0819a81771a5c1be40938176024c01a806b02f604cc1458567023e0104035817b0176024c099828b0a7646d4020803500d60a2c2b3853b0f3e0c7c1fb81d103ca0ca422381cc823f1e7c08f40bb806a01ac0bd8219012616ec0c18235051607440f2853b0ace004c09e881f05d2210c035814b16123fa44838fe2812700d4035817b012602ea10cc5d30317134c13e848110c5030e13e833d0315024e2b380131592024c20a80c28127159c27f88e909521a2408180fd06b6024a061c56705a217f425784ad01861eb407e413984e20862083c23d0b3100d619d803480f31cc4001403580f200d401d913d00d609448b7403580f208ec03c803500d605ec110920f147a09f40e881990272035c0838675196e3fc209cc6751dd204e47f9422180f200d4035822101ae10ec7f78ff31fda1b7c17b8755089a21f4483422180f2002421d821f8f663ba203cc079043e09f401d82210cea3f02110c27d00d600ec33a817b1fba0bdc1a28926843f01e40feca3d033209f41e78572820f09f451e920f0d1a0bf40834079807607f40ff803b00d607f401a821f0442035c3cf8fdd1fae0bdc3c0824100f23e2a110c19f00061bcc5f38730843f45f45f38fd883fb07f401d879f0e661b847e541fd80d61e7c0ae8709200504ce1c7838d04ee07f203cc25500f1041e361896705ca041a01ac133006907f60f0876081df03bc24f40799062283c29884e10b1a165414581e1137d00d601a821f00f208840fe804104d605e40e881770332073417486b884430884186804100d609ac0f88675200615148da8ffa8443052c135817902ee087403584b9051a12e40e8826b23f2088429d8a0f13320b8c1828396851b37ac8c740798672087c15a8041052601e401a823500d60a348aa81e50a820c7c83c428da36a0a3433d4339856a01e419ac04106470bdc4e1431f85162c3c4df42b583fa0a4e10f8079074e01e401a829303e209544ad834a8527052c10f8079006a12e41a5879f046a01ac1498fe280f301ac03c821f056a01ac1868c6520050c3625c83e4856b) (ReplayFast.packedGroup 6 0x4b65c882a90d322ee4024825282530f4c30b41158096000a070c36d020502467ea8f7b08fa3fda015d239072200aa03cc053012203841e7870f096212e403c40e19fe203847f583cd0a15038602e81ab0012036410f409180ba02447e98ff101c206ac0fb801102ee3f1418b8f7881c303841a18feb0dfe194c7ef842d081219c41de40e180ba18dc13c868f0ed20e1c92c8409157e04545ff8fde812302447ed805d02a20512048c05d09da02440d581f701b2036c0bb801104aa03cc070878f23323dda070d1991f85036e0cf88f91dc90246276809115d63f52048c091049a0d0a048c4ed0d6e0ef41dd842d079602445968fe081231bfc1e18d970cce184a03cc021068500c606d8fb51b5e00c47d980e11f6204a431f812d00f20d0c25c8deb138a13a427283ed167211cc1424079825a3efc09480210962036c7da807908ce0a4a03cc1c5012203840188fb304e6220403c41c5825a3efc09480210962036c7da80e11f6200c47d9866112e502460968fbf0252008425880e11f623edc0488393006d04b606d8fb5006204b47d9415f854a0fe2094cfb901c23ec40188a6b1f65038603e80e1006e01d40fc81bc81c301f4100841d09160f2c26f80311f66036c7da80070a2e3e1c0708fb7025231147de412980fa09ec7d786a3006218040af88c105550386304853500061aec440407d806201f41a1403181b63ed40188fb105a63efc0708fb9038a04a410a8ee104ee0d0c25c864f04aa096e0898831141e14c427085db0bce15540ec80b51189085606d8fb50b0a0d0c2da810e825300c47d880db1f6a0b4c7df8f870a9247e416e40e181c200dc0188fb1038a024412d82c31f79038606d8fb500623ec400781c501c23ef413b82c306861bd47db40e18062096c7d84031842a0d0c0948fbd01b63ed41698fbf09d63dc401880f31f720be4327825501c23ebc26282d085f30b4c7df84b123c20ef43558ee08063036c7da82d31f7e3e1c49884b123c200c4770421582523ef434682f91f6e080410a842d1f710be60948fbd02be0b4e31d80db1f6a0fec77085b91f62071416983b51f7900c601888f885bb09dc1a142d381b63ed431d821d006e0b4c1db8f7085a71a7431d837d1f6e11d407042ab86863ecc155821b08aa00da155cee1110223e203ec07d1f66194c7db407d85ba3dc47d982ab1f5e0b4c01b80070e2e145c7708f8706b2046403e813f103e0ba48e742d381b63ed47d9804115ae000c8dd8f87000a08ec29d8b571dc10aae15580db1f6a087401b82d31ee2001c28b8f870c9a04b47df42d381b623f47da42ab9f7a04a606d85af1f6902467db80db1f6a04a4048834282530f3406d8fb5009a07147d981290f6e3ee44758ee084ef036c7da81c504b63ef413b8fb7073a247c7b842778e760aac7d983a304ee2e1a155c7130c02036c7da8851055622e47b84277809a19820e2c0db1f6a3ebc16981c5006e09dc2fe863b0c723efc7dc895b04aa05dc0bc819910b6277437e8fb707161c4c7de4277801209dc4f38fb684ef0b4c1d28276838b0ea47d7803d00663e1c0e28ee085a70d0c06d815d1f6909de7de825b81b60bc47da40eb84ee03ac19a825a84ef03ac0f18a6b1f8103ae0f1829b05a600d406d827701d6064c7e783430fb60be4771427785a601fc1f381e304ee3e22075c2d30b9e03aa08bd1c709a2045c4a842d380ba0e3a12dc29b14d63f72075c0eb04b600d406d829b04ee0b4c7f48a6b1fba0d3477982f98022134404e42d384b609dc17b81bf120e14ec169823b1dcd0b4e0f1829b073509de03f829b02a60cd47cc425b806a036c03f825b04ee089c0df880d1db909de03f819b1f160bcc17b8fdb189a0f7212dc29b1f322654113844d0dbe3f72075c09f068501fe14d827704b600fc07584570baa0fcc03f8fdc81d709dc12d80eb013e0d0c169854b0efd03ae13b825b01d6017406d803704ee096c01f829b06860b4c37483a906e50b4e0f1829b014e3f3a13bc2770686027c169427784ee0b4e02e837a84ef0a6c0f1827706563f3a13bc1e304ee0b4c7e38759023e3f02169c7510cf219243258ca51f820f3417d88e70e5a19b41e242778c4209544e0872484b7078c14d8fc31fd20be412d8343239e1d4401b80350c42036c12a827702e22a840e88c4b1fc1096e0f18fc3013e017406d894523a23ddc2d28fe683c7096c169837b00ba06ac0f142d386f6096c34f805d17220dd430181ab24b2006c1cf86a709220b4c0ba82a1072231721cfcb1f09261c6a1c7c03b01b5096e494823d01b601745a7823d01b60dd41a18281054e0aa42d48fd51eea096c7ed437586ea0dee11e80da86eb013402e4361879e0f4c7ea4343868600d47dd801101960d847f78f7f06ea03942cf900086eb2f34065436186ea0d847bf437589d6032a19fc0330645032e7ec833f1fde032c7dd83cf0d8215d2065c0cb1fb10cfe1b08f7f1fb20f3c072833e86c30d0c01a80111f750d0e02e823d1f750cfe1e890008667204402e4187830e0d8428a866881b7036c34f833283771b9401b40db9f5e0cfc14d8fbf01b606ec7dc8343089a06fc770854306e90d0e14d8fbf06863ef419f80db0ace2fdc7b881bb1f722e5420184fb09fe038c168c1bf1dc106ee19f80f3023e3ec206dcf8701b60cac01b40db85363efc06d8fb90376)) (q (ReplayFast.packedGroup 6 0x441402a8319216d01560239111037a022488280472222028c25883bd0776122c20580a502ea07443d2803100aa3ca429a86ba814b011c8889121014612c40449105028608fc09c86c3014a09041a383bb0796397472c8199067218643828299097e310c10982eb0fed050e25883bb0796095435483528147028c6f591268147028c894803101124414099c0390645028e89086950146493489186790b2600c2051c089220a17e40514075830201d4099911080eb01d489281512246060c88f83590366022411a91050412050c25883bb14e61cd41e580bf188a449c30084eb0f16409c15885030df617f4051414382a2448c0c1911f036608d410483591bd6449c0b19027006208441308987093e0f2c271853b077614840a1878b0b95058e0a89123030613ac88f413382c204ca076c0750c8e03b403ac407224601d485b81d502b3088c018407580ea06d2085c16502a503b647c8f288147042c076804704b2473c888895b05d244a40ac9123052212c46f5849f0d66449c29d874f0145056612c81d5104903b60858239092e42dc0769129087a14ec1cd870c8217191c794810b216e03b41919128821709642be40ed826644442d79127128600c422f8ddb224102260449111008f0f3c00483a31cba3964023911f02662a9c6d386df075a12d42598471078e13a4323881d00661f14403834b0841011e1e780091cba39640858da70dbe0eb4258858108e20f1c27185ab0a2617dc40e9105100e0b6c8928259235e2fbc894810d01da011c553410b82160b6c8924133a16e04cc892810b223e0f3c099912500123362099c3cf0012000c5db8153147a09f4323819908f6283a085c1c30d460f3c00490b722520f1c03883af021a138c34f84b12246441425482c9026607440f285a081130224494911e81130dc413d91250d321ce488f821d216e08e40e2808901f2448c794816302b1022604490b703aa060c89281f7224e08a488f409b86de3ca2044c183224a06840fb91270ea2447c31f826b030e05e40bb817b067a3ca44f7822d0496026c0448707006213b408541f7843a42dc34c80070f3600c20e2d0b7000e44a42e4864d037b13ac8134075801200148888f2902a201d20dac61d006101d603a81bc8343054c3e282fb039a07440ea91ab216d061e089826b02ee283c0bc82e3072e0c141b2824a82e300e4018410d830644440b89121021a191485b4171830e060c88881710e1d061e0c183cf222105c60c1911109620f3c0c191110c7e05c47948adb1a5505c60c191110d4605c485b87f1001e102c0c381531062178c4df418783064444007872105fa081c882417195ea44141e384e3095214ec3f5410d830644443a89121079a1df4794810d096205c463491270d2e108a0b8c4b104aa1aa4418861902a606642608170821b060c888810d2241060e49481830b3e449a0c1d105030e060c85b4187924a44a4882830d12b5060e3ce8925225213443a883bb077a0f2c205897703a205e412a83c70c1e08fa09dc69f063a04ec2bf41819e5200141af41638f5e44a488f869901f23ca414884b1126213dc0a94159a16e1a8c882912103420564891831508820f2c63b91270c2e19dc50382e703a2095493b866518e208ac3124159941242da07dc101030203ea09bc15d1faa03c47ba411582ba0d0a073c11500ba039c2a68159154204da0acc11501ce13bc02e8aa1093a12c41e383cb07760d820abc603044104b6133826d0d3204b415b818704a505162f6871b0d4d04de7f5806d1fe10456199801100ba3de47c0826b02ee06ac2c340e784d60172049c0db01260d0c06fc09f00b9036e03c80db01260d0c02e80df0c0a05640a281511532039c10a40df80ba024c1a180db0c0a056406f88eb0a79039e0d580e7055e055a06fc0930686036c302815900ba037c026816281b7024c1a1805d11d60174049834300f2036c00181f90e61037e06f83231fd1037e191860b1fb9036e049834300ba036c06f804d00663b8a06fc0d711aa0efa06dc07901260d0c02e80df035623ac000853d01b618e407989e7033d037e02e80d902ee095400881830369036e0198eea8127004408a80db00ba037c1b083c5078e11342718093026e168a049c0d70c722654049413781b60a6c0f1811501ca01740578803038a181434b813703e2036412a8199041e08fa09bc7310309037e14d86a302a204dc06f85a303ee01b42cf81c483ef3fe419f8eea822b036c14d805d0356036400881150b3e05dc0ba825503a203cc06f81831eee0fbc7c140df83c6200c06f8fc283071e3c802833f1de1045602e801103560364398805d0356036406d81f70536078c0c181151f823dd45fb8fda822b078c36f85e1022a113422b89951f863ddc5fb8fe683ef036c02e81ab01b2180c34b81ff0309036e02e80db02a21a8c03c821f026e09dc02e80db00f21a8c10f8137028a05440fb421f80ba1b8c03c805d01b6054410f801101e609dc1398fcf1f8a1e547b9427787f63b9a139c05d0d42074403c827307de3fca139c01111fa16b47c1421f8d46054409b8145042b131c0fbc2a30791058e7e78fc502c63f0a06dc05d01b6035c0f286a1042a00240fb421583ee1b843058fde83ef3f443298fd481b71cc406d86e11dd20f3c3db8fdf0c720b120e2d005066a3f9a0a2c1510a79) (q (ReplayFast.packedGroup 6 0x21c2c785df085215b2043c113011a018c033809500c20784145858f03b6079404284450ac2038c05c808701a60594507881f01d20322043c113011a018c042806103ca019c04a81e10516163c2228561002e085c20581db03a2004c043838506ca48bc0b782c7032e305c34386050f1a0f7c111837701223434055408d813a02342478138813b00d44df816303a2023c2ef85ed01e600440ac4095810a044c04e81190bca17b41438095118a15ac22281e501b21e4c4e74095823217b40888095139e04e647081748233027408980f3022202544df810d017e16542c786bb036a03f2079c085002e044c0f988c50b1a138413e8a3d141e0b8c917409d810a005c08985db0bba158c07e813f0b8e07cc3a484e111d61592042c113046a03cc08c809d0bba158c4cc80fd061204fc0428a0f04e20e5c05b831102f9027608981390a4202fc35d80d3013904e621c89d900c503ce2628067046a005c09c830f070e28cc0e88113051605ac2ef82870816023c1ae8365070a0ba40a8803501e6004460b922f04aa09040a6828c81e710c4023401780ce044c00b83fd0ace0d444cc83db01f902f64cc832f0515005e00b80bd099213342688113002603cc2b280bf021a07440a4803503b607840b8816514ea207a0b2c0b5027a1e8c5074149817a132426684d10226005c0798565017e04340e88013081e05245078255104a00da0a4c067016a207c19887f9061d03ce009840f09a6132426884b100ce044c07981d103ca079c0ef8037051615741ff806307c220dc0a4813d103e0ba41bf8345039105260f2803703be079c0e88067016e03445078255134a0b840a1c635235e14740b340f3881e019c4df8a3307fe0e1c2ae813f0d11005e02e801700560794057c3871465005e008805d081e02f426984c9099a13442588067022615943b888c5017e14ec252810d03a2076c0f0808701e60e14342922b245e1c7c12a89a5002e050c05784a7029214fc8af40af815e05241f585228293069c01141438422050c6818d0107e233fc2e08b5c802f0f7c205848f0422005c0a1c0af103246fc011c2231fa1005e1f88023002e0ec48b091670c9e458a086c9cf091e26fa079c63d24b102f641886bb05be34140338113017a06d440f8257070e1a2a05ec8310d760b7c08980bd00ba00440b78397065a0d9416385fb032d02f60338831066e074435d8013016a02f440f886305d2166c01a8164810f0c3c07d4067821a021c0cd858900ce22740d04097807603ca033c10d012e019c1c1838d04d228b417f8349016a062a04bc087021a066c11e810d030e052440f8a2d05d20c1401b80310286025c12d808904ca02dc0b1840b029a1b1c0ea91171a9a44aa04bc26f012d05b641884db141d05260a4825b0d26025a0a4c0c1021a061c12a826f0112052435d84b102da26fc205803712762ac4359416d82921aec086826f04d209540438187047207440f5818102c608b411885550b7a13840f4852f02d905260c3826904ca044c05a81b503d606041c3814901f505b6363863502da10fa0dac0b502261a2c91583870f990686043810d033708f4023418193320744174810d02cb00c40a6c0390399050e349824904b5019e043810d030e044c01d8047085e019a043c18707ce021c4dc8165030205340a1813905fe10ac2c8418182ca021c50781130d3e2aa4206825d05b202da0b2c087021a08f45078395022600c401c81650a7603f405a922e82cb36ec0b1414d810e025e1278831141e14c4227408787ce044c132826902ca025c12e80b7010e058a04bc69d049204e2043c38702ca021c1f38113012e1774069814d0bba17941ab8a96812f021c04b8181022603f405a811303e5060e20f80308303102c29d810d047a05ee018803907e90596043809702261a7c2fb80bd0659021e134826502261aec0b2869f0992097405b8163010e0ffc30a855d01f9021e13482650226059434f825d016e058c35d84cd09a212c4086823d04aa0f9c0c38445010e01840e886c702da42d460390bc82cb1aec1f3816504d209940c3811309ba16540a189bf02c609741fc81ea82cb1aec1378269030e044c0b284e1085605ec0c0806780ce058c0f54181822610e405f813f103e03f41228389019105ee086801282cb043411e8187006e0f9c35d826904ca095408985ed09ae14bc29682870286102c222825d07f202dc4e78233046e18d40b282e72229059635d852f0a4a061c236803682c7044c031822f137d050e34e8693027209241828831141e14c427085db0bce163459381d88273044c4cc881f0b7a15b42f2858d0d7602d40f9410d830e017202cc98900b10216042922a81e703cc023410b970e011a076c2bf0061029600781b4811300c40448511217d026e1fe80468113022405280470c76026c0cd9118814b026c30591188137022414a80470b72026a051c5e105e50226044803081370fec7984089840600e489c8089225a073c17482f7059e4432044c08908764462044c223063e07440ba806501e63cc40eb913480ab07543a0404780aa447c0448691224a1a6c894810d2246011c88884770301022602a911f008e1ce488840558112441402a8075216e042c02a8075216e026c02a8047222213dc02a8089220a01d410d90b680ab011c888805501da449202ad1210112) (ReplayFast.packedGroup 6 0x6a430180868193005c795402f819200bc03c40c981824472056c57708c613441138559114a0bbc2d991c6805f032479a8031005e02b2064c0c1223a10bc1dc83cb018f098401840c1887600c205fc68d057902461c28090817b1e5c05cc035008d02be0f180e6815b1b4c00140ab801a419204ec24d03f1025612a8960811f0e541c681ef0f4d020e02e90128103446c39091170ef6056402680890ea21cb439582e905f6070429d906502060404144834104163102033c0171e4d0166030804d00b10186030805980b21832030c06720ca018439b406780ce444c044896b053a447202cd0b500b200b2035cb9b1e4d019e37286c680b300f40ea87232206016439283e9223901660b086c680af162c019803d1e4e019c832402d802e4192010cf8b00fe3f5a006c23d001a02e43a4844d0c6e00844a1805900ae11bc8d3911a801b0164006802100ae18dc02e8017128606ac01686d5002205dc18b8728805b125c30e80da801b01640108057005a18dc006860300ba005c047890f0e1601ac370913b08ae0812035cf3f229e1ab48a1400d80b208f40108057005a18dc88180171e4a0034035856b0e921fd44a1840b1a9a0624886406b805a015c11e9103002e3c940068717008d0166040823d0042015c016805900d60ff4056806100ea440c3568f2480d70164040823d00ae00b4883913d002e023c0418f3b00d6452202cc0810042015c31b80590356496430180ad1186005c347808f154248e4015825500221a8400d853d0cae025429d809d0f1e45b48c08a771eb9027681e904900d63bf2047c0210356015c3fa88c90155016611e80b90c6e00844a183fd225e02040d98059059a033c09080f70ec604f48144081847a015c02e80b907fa2004306833a8043008402b823d01721d2422680811bb64452040c23d004202e4400805701021ed479640818fea102c3a4844d1a4e0b92010c0210e921fd4213805d017a48e40bf82cd0b8e11aa010c05d011e483c0ee80810041023e02e80bd013a0204047409d8a3e024a047c05300ba18dc04e8053017e2a9c029805d017e005c02b80030daa02bc3ab817900561bfc12a88bd011d02fe00b80570f86020c178812a813b02740bc40bd83ba056a04ec69b1a0a15a404e40b9802e015c32380b58e6e000a057c0051e9502ae30181ab048e1d9c317409d813203fa04ac30901c21d1a010d239005618dc34780210ed209f426c92590d8a1d143c3871c81231a5430282af0431023e1c386370bd1022e2d7910e80af015c02e823d0115015e4928057006a022e280807981da011a02cc303061203da02bc05300ae17ec34780790d4206ac04581dd02ee048c1ec8059011e0ef432c92390035023e04c8101010348e40bf407982a2015c016850100a61a3c008808100f200140c24081857e036a03ccf551ea63d5c79c8efb09e23d4202bc079057e4934029863724b200ac1c287e50a0201e41088223040607440ba818f130e2d0422f80570756460202bc9870022031a016c69d00ae4934040927d005a017202bc23d0616343c02e801713720954306808f00ae1b5c1858d0f00ba284404480c1008e025400b89b90b4e09542098f2b08fe1a7431b874b0e8a024432e83670462042202bc6d70616343c02e8017142202244dc82550c6e015c02e860d011d025636b830b1a1e017450880171372095431b840b047a02243068057011f42d42028f2680af017430680c10c8e011c4dc82550d3a0c2c1fa853b0e96023c3a7810518de14cc79581d300ad0246331865f091a1b42047c30b0201020634e924d1372169c185863701021dac0478607033a158c3a681910205023e01d869d249a0c2c2d386eb175614ec0608047002e191c8dd408181021bac3a2408d89ea0372043c7fb0c5d01f60c982bf00f9018e85a82b91e4d005e0338017139e04340318087011a207c340808e810f005c04389bf012204342c780bf00c2158429d840b00ba46fc0cd4087802e01840338509010e1aec26c88b51465021e04a881f002e021c284409580c6005c2848067015e095a048c06300ce02f2031c017137e102c030805d00c615ac11e80470a7605ea031c11301fa023411e806300c201740188017137e10bc01c840b156a011a046c017021a26fc4e78831141e14242ca80bf027e023c1ca922a80c7044c07e801700c61aec043c2df0369018e4cc83090606044c07e8017021a26fc4e7806100ce165403180b704fe08dc26c84a3017e11142e3874880c7005c1ca8a32802f019c0438383002e2664184828a802f005c2de881f05d2024403081d100ba018a00bc0170bce163c0898286802f0244030808707060e1c0f5808d061218dc40f836d0856005c3478904802f0e141c18061002e019c13f816c812301840438383070e22740f5408780ce044c04380fb06620c3c24280870226018402e81d101f60ba40314087810e02541bc8090812b018401b81d1002e0174089809504aa0b0404e839501a20b8413a81eb0d7610ac35284e10bda14b41438659028502760308095010e019c089827f016e2f0c0b1813f01c6102c030805d047a060c023408d802e019c0464095810e024605a8a0e811b15b4145408780c201740e880670226207c07e82e906620c3c2b58063847a210c0234061802e019c0898095011a018403181e10516)))) (q (q (ReplayFast.packedGroup 6 0x44fc02d803b00aa194c89d405b8076013c8a39145127e024a029c06f02c2017401d80532206003c085803b02c20174029811f2205014e027802f05ee473c0448691017900ee2cf804f0076064c029805b007601740a881930356180c350817704e204048e3405b85ae0064193809280a7004401dc03b025e01e2027c925009d006600c80e0809f070c31b869b009e496402980770032016c817914500da44fa02dc96b00b501de008804f80b600d4027896b2205016e02e800d0e420ff402d823d0d8e145c084407387fa016a025c23d0095013e00f8037003a012c01d8345162d012e00e804b006227a4074404b803a007c01b802193f6011a00fc035003a05c400e80350062000c22f8203069d00760088015809e017402580190d2e181400a81ab0b3e1a8405d81af01b2235c0be8c1706d61bec00b84e3003a10ec027805d0096006400a81ab0d42235c60b801702ee07d412a81d10536072c4ad82ca803b261c0104015803a002400a801f0096006400b807f0d2e1ce440a908480cf017411a9239004f14540be401f803a005400c804b0012167c3fe80170041007630e801d002a013c02e829b003e3f547ee8fd712b609540bb836116e9007e027804b0536005400c86050d2e17fc406863c803b187400e8015009e017400f8ff501d63f8200fc31b0031007600a80190d2e187449e80a300fd005602780930c3a0054027805d0096024c0a880190c0a1a5c926800900ee000406b801d22ce1164039401d809e0174025846903e1006600e8015009e0064090828f003e009c0c98343011a35547fc4027803e0054027801902420d84072401d802a006414784f507fa0a6c059883502a634142b48c950a4a14342e182428033013c02e804b003206ac35080d902ee009c34d801c804f013c02e8019035605dc12a801f12b6401200ec1ab0c06021c07386bf0e3212b4255855b0a1900660258019003a2034013401d8032007c7fb8fdb003a2e1c1e685fd09363f9a00fc0190c3900767fb893d1fb50066027805d00960054004801901ae05440f880d9012609540d5878f22ca12848b84019802a04cc027800900ba019c1e583d3003a006400f807b175a45c203dc1ab06421a9c416885e80cf013c004805d0096019c350807b010a03f203dc04f00ba1a840e882231fb5019e027805d00ce1a4454c81a480cf002403383fd053624942bc916480cf013c004805d009601ec03391c680f7012c11c83df22ee45ec8bf82f7002e04743a8807b0ee232b2033c80d0872132c04284d1052e051a025c239009e017400a804b021a019c08b80c3025617ec34d808f033204640998f6b1ec23d947b3875105ee0f4c094872d0cce0f12099c4f5051e02c605880e4811f023c0ba81770f42186c4e8838716cd04ae0258067022e0054004873902471b5407280050371045e2cf804b009e000402e8117009e1814025804f00ce017441c832b0caa094464a4067821a012c027805d0c0606ac03386a1011e05dc3d081d10c36274451e83010462055c60b86f30c5e1b9c64a86430ca904360258001009e01740868605032a167c08bc3230de50436025804f002a045c004810d024301740d5831702ed045e027805d0096005408b84f5023200240908bad013e1dd2090c6b500290466002804a822f012c004810d800a00047a681ad025e3d5a025c0030066012a082cc170d4207d4919404b800600e429e804b044e047c77240678326167c031c0870d41015634b860503fd013e11e8067002a013c0828055025e18e401b80e90c1a0bdc15c8063021a1a5c05d8113927a3cb202ac3e700aa3c4485e81bf02110156074805505ee0ae41c080890c46159c3218f02820b013c00a8067020a18e4089833f01d1044e07482f7189a3ccc1798110820b013c00a806701d20414113833f02230cac781410581d20bdc08280330f6a469488b410581d23c9c1e88104821b35541478f330d921eca082cd55051e3ccc0df913680d701ac88b40bd89a6189c311408393ce17f449e404f80ce203404186c7002e02f40448691176e013c83240bd901a005c08f90b507324192041c017101a020c00480f68107203400b811f176e4192033c0830082000c00a8083017a019c01a810480cf0014004803500ce03de1959064817b08f44fd80bd0d2e1a6c8608bf7005d02f65c387390d8d020e00a80b9008e071c01d80f6802b020c08680bd0106043402e81fb0646413c49280152075043608f810d00ba044406a83fd208d044602e811102663dd2088c05d01ab089c2bb84d101aa20341aa88a4821b047c1fe823d205a4094097902b037e0ad2084c04701d30ff4017408380822a9c0748083006a4094082c3350207249401740ffa07e0f4c2bc8f7481d303a404180410646304c82340e9810608ec49283e701fe1f3a041c041154e01740748083204a064c4928089070240b2074c06f01d104060f6801a81ff005c08b82bf012503f68e384d105da130c0f940fb847a440a07bc06f21a503ce00b8ef881db078c7e040e980764052073c6a713be18ba071c4910d0d0386818914b00da4542043c0870356180c00d89df028a317206ec5ed0e35021e04387fb13be1a9a06dc0eb1f91034e88b80a788ae190201fc03f014e304c017402d805a3c9a068c0712205033e3bd872c80ff3fd403f8f90810f) (q (ReplayFast.packedGroup 6 0x1c8ae800701ae0fec7a3400d802a00dc0168007001a420c014832b227900a6003800d00820f9c0148ae511320fda016c037002a003401686a103ca024c02087bd11f23c1a016c037002a00ec006802d06564214341908a80770034016923900560e0c01d88eb04fa0044083403b8472024429b823a805b00b4199800d20ea151c02083f708be024a016c00d247200ac1c1802d04d600440f88106805b41d44de914480532e4493e8a9b00f50036006826b01ea00a2006c0070126003422c8011005a0cd48b7896d208d00b600384792279005601b803b002a00b40f8803f04d603ea01fc035005a07c412a824105ee0bd4055911c805b00d479380330169005601d8037007e02e401a9117005a016488180471e4e06fc0358557223a0ba400a402d806a00b43d98f26805b00d40218bb70059011e01a801701ed00fe01d8037006a445c01f80fb00b22e1a01fc041007600dc01a9117014e001c01a91130082005c832854701dd00f601a81111e4900ee01b80350181009e0d18028802b005483240258a220092010cb910886099c013401f8c3a02ba00ec039015d006e031805c8033001c01c836302ba032a00ac00d09cd003e26f809d0fdd002e29085b30779001e00780070032053c5548015003224a4005823d0036011c0038019029e0c1c2d3869f0b06003c00e814b007e01ca00ec01b047a011c020801d003d002e00380191236006c005803b047a011c017808900420ca201dc9290031006e11e801a8043001c00c8aa904aa053c174869f0c9e3344483401b800e006448d811f000e006455482550016022400d80371252445c0308b0a8037047c1fe802f000e00645548255029e003c0058021222e006c040402180320ff4017800b101a04ec1fd8f2e803700bc3008225017e1bf456a8088803308f400c801b02c2017404d80411826006200dc019000e003c01b829b0072041400c83fd047a012c0104019847a012c00580190c7a006c010c04708ae010436f81ad2205006e007800b00ba122435080bb010d006608f823d001e012c00c910300ba1a840e8822301d9006640680ac800f08f401080070032012c881803b003602b4023401b8096001c00c803b1e4a008488181930112006c01b800b2216075444781028077008400c804b000e440c40680788043001c00c804b001608f4885811f14d6011a003c23d0b5224a400d80370032001c00580210d3e0a0488b8057223603a4066854f09c600f4257856720c9008600d8037003208f4010401b8dca006a00fc00b01a50076005866f1671006e01a80190096006c34b873901a1006e007801d0032012c01a82bb0036007c79287b5220601f42088074803f003c01a8031003e01f40328074803f00d4025843b2205007600c81750037074401a81588033003c005801900ba06ac06f801b053e0abc2cf817d003a012c0058ee301da106c7e4401d80ba003c28f86a0803301dc00c401b80ba06ac301808702b605cc16a801b003a037434340198032017200ec01b01c618ca00cc00f001606ac026808702e9005602e82630091003e005800f002a1a4434b869b0076007c00e801f00ba005434b869f009e004406a8018809f002c15f80da802b1ce400a829b08be003c141898709c60f1437786bc802b007c02e800f00161ce404f80150077013c07683431fae3f7401d8fda802b004400a807700163f048a08703227d013e101845f0f61007e11e800f0062117c101800b0ce60f1411183cb003e2eb488b401f9a16075c33c8047222a24ac796400f801e0054008801f006e01bc052401f801e007c01a803113d2117c01783fd0a36011a007c00f047a013c2d49108809f0174027800f00a23f1c22f8203002240d400b87d120f501460c6804f801e1ed400f80710d3e1a4434b869b1e7a3d7c7b08f6300771d4417b80ce801f007c01d8037001e1eec02e80c50106011a012c025006100ee00f803b115a03aa01dc01f0076004400a80090106007c2d488030e023f0a01dc035006222b408f80b8803f16a401d80350016007c8ad801d2265007e01d801f001600742878fc8803f00d4005801f221500ee01b800f00ba00ec1e68169018d00ee005861d1fe9002e005803b010a0142005c03b001601dc11e80a3008e014c092855300fe013c34f8069011a267421a82c3064a17b4243871f16020da40af822480a700ec0058077047a015401d8053006e1a7c07c812f007608f4005807700a61834161869f02263c9a046c385071a0c4c5c6400b80761a7c39c800a80ab028c023400b811a002c01d81e300761a7c02a828322c9015601d869f009e0a0c49f91668017023401d823d009e04bc00581e300aa023c017893f2235015601d81e3025e013c7a6893f1e9d002e3d9800b00a9028e12f803a811f035c02e408d8b5200ea042c03b009e043c137891b09a6046a03fc03b009e205c0db812680f70e4428a817480ef0aa4517812d00b901a6034803a80ab06ec01d40538dca00ee01d801d00a900ee02a8053007601dc01b80b9006a013c19a802e80ef00dc01a80d7006200e405a4055847a0154018804f047a01540178077127e443a03bc23d00aa00ec1e8910280ab015402dc43b0125015601d805d00b606ac06c8f370066041414080770d2e0154291913a80ef180c02e81ab228a0ecc318405b8076) (ReplayFast.packedGroup 5 0x25ac8348179005e0bec8e440158b5e08f4006804d011200147998151002e25ac89b9071053a00ba001c23d0012000c00681708023001c004800d006e00d4008801500320014064835a803300d400680050b5e3ccc00b832b20e100560038035001a022c8834011802a2edc01a800d002216bc8384015806a003400880170b5e0fec7994011800e00d40068bb720d21ecc064400f8402137c907827d001e017c050400d80ba0034008813500420cac00a8f6d002e175a00ac00709d63e3c1fd801a801b0174135801d002a01740bb800d02f1005600c801f002900860038022802b001c00880150042008e7e284eb1ee5008630e8019802a006415382b3055a019c01185af0e4d006600a801900420abc0338023000a13ac77b4023800e001479d4021800e006400a82810262456481984f50161006602e923904d60a8400c80210e21005602e896104aa489a006c1d102de29d41254009802a00dc006805b001100660158383247209ac00881f1004d00260fe80190012187408a40198022001c00c827d15321c4400b8363154d00660048003000e00cc01c80190037005c774400d802a00dc006801b004600b401481ab0022480c8178a011f8100b600d804100522a8404a810480530044011801b00521f2407f40298082000c01480f1005a1ca2014d08511f2005c7a44023800e00a4011913c8053001c199826b002245b4550903d00da45a2011c007003645ac7e983d51e8e005c19590828037006c09a80ae8037001c0148023003600fc8ae915f22c2010c01d91648087001c8ae88411fa100fe01f8043000e45a40088fd50a32261a021c00700221ff41b08fd30d823dd201fc60510f200fc8b989e91fa900fe3fe8fd70c0a1a3433c8aeb07a6138c30986fd0de21bdc1b38281008a35541fd8f4e807719e4346860515d60f4c1fd84e309de184c37e86f10dee00441b380451df1008e011802980360044817913f000e03c489e40238022006c011803b065600a201dc017033e000c09187288047006c011803b05ee45cc3fe8fdc8077090412a800702f207440e68039019604dc7e9402380360cac0148017007645847a281d7004500ee0a087f50e92120c2354029a10a421c33c85931f15006e003860300521b8c490801b0022410481e903b205e410c43c90470f0206fc079900a805b005c80540298356480c01486a103a2088c7e040298052067c00b8528805300a409081ab0d4207443018cfb0c86005c29b908b10f2054a014c1ab02ee09543d086a113a2258460b400d802a00dc0068093005200b427780110a3240ec302833310f240bc4f49046805b00544c380928053))) (q (ReplayFast.packedGroup 2 0x410e8003006205040038001001221e43a480a908d5001e0048037001a2bdc01e4005806e003c0044003800e00dc004842f041a17f449591e10a5a003400985b90b62000400b82350ae20a1c1f1800b013205dc0d8862b036602dc1588154800300240088003006e001c000823d001a005400280c904d6) (q (ReplayFast.packedGroup 1 0x6004800d07ce025c01b803500120034000821d000600c4002802f000e27a43288f24800f00dc01a8009001a2bdc7974005806e00d4004800d000a) (ReplayFast.packedGroup 0 0x8f40128009006e003400082950171)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38638 : (runProg 6 (evenMask 217) (s38638,get4 s38638 0) p38638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h35 h50 h51 h53 h55 h57 h67 h71 h74 h85 h99 h114 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s38638 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R Z7170 u71 71),(R u1 Z4 1)⟩,⟨(R u55 (R u21 Z1163 21) 55),Z5083,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R Z1918 u97 97),Z5543,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2603 113),Z6298,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u4 Z366 4),Z4763,Z7445,(R u4 Z366 4)⟩,⟨Z1360,Z5202,Z1360,Z1360⟩,⟨(R u48 Z2050 48),Z5681,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2878,Z6512,Z2878,Z2878⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4897,Z7566,(R (R Z669 u69 69) u73 73)⟩,⟨Z1499,Z5310,Z1499,Z1499⟩,⟨Z2231,Z5793,Z2231,Z2231⟩,⟨Z3055,Z6932,Z3055,Z3055⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z4981,Z7801,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1642 32),Z5411,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),Z6048,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u55 Z3228 55),(R Z7066 u71 71),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3761,Z7318,(R u4 Z158 4)⟩,⟨(R u32 Z1218 32),Z5128,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1948,Z5568,Z1948,Z1948⟩,⟨Z2663,Z6326,Z2663,Z2663⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4791,Z7472,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1397,Z5233,Z1397,Z1397⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z5708,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2942,Z6566,Z2942,Z2942⟩⟩,⟨⟨Z724,Z4923,Z7606,Z724⟩,⟨(R u32 Z1523 32),Z5342,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),Z5826,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3105,Z6957,Z3105,Z3105⟩⟩,⟨⟨(R u4 Z1005 4),Z5007,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u96 Z1658 96),Z5454,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,(R Z6106 u71 71),Z2401,Z2401⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7087 u71 71),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3873,Z7357,(R u21 (R u1 Z213 1) 21)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5154,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1969,Z5586,Z1969,Z1969⟩,⟨Z2748,Z6372,Z2748,Z2748⟩⟩,⟨⟨(R u67 Z555 67),Z4827,Z7499,(R u67 Z555 67)⟩,⟨Z1413,Z5266,Z1413,Z1413⟩,⟨(R Z2159 u10 10),Z5739,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2991,Z6666,Z2991,Z2991⟩⟩,⟨⟨Z766,Z4939,Z7692,Z766⟩,⟨(R u96 Z1561 96),Z5367,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2306,Z5849,Z2306,Z2306⟩,⟨Z3151,Z6990,Z3151,Z3151⟩⟩,⟨⟨(R u21 Z1044 21),Z5033,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),Z5487,(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2433 112),(R Z6139 u71 71),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3433,(R Z7118 u71 71),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4737,Z7409,(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1333 u10 10),Z5184,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u55 Z1997 55),Z5647,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R Z2783 u114 114),Z6422,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z627,Z4863,Z7540,Z627⟩,⟨(R u96 Z1452 96),Z5291,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2183,Z5766,Z2183,Z2183⟩,⟨Z3032,(R Z6888 u71 71),Z3032,Z3032⟩⟩,⟨⟨Z883,Z4958,Z7743,Z883⟩,⟨(R u96 Z1602 96),Z5390,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2336,Z5872,Z2336,Z2336⟩,⟨Z3180,Z7025,Z3180,Z3180⟩⟩,⟨⟨Z1138,Z5061,Z1138,Z1138⟩,⟨(R (R Z1868 u68 68) u99 99),Z5524,(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R u112 Z2475 112),Z6250,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3530,(R Z7146 u71 71),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3677,Z7296,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5092,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5547,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2628,Z6306,Z2628,Z2628⟩⟩,⟨⟨(R (R Z400 u68 68) u71 71),Z4768,Z7450,(R (R Z400 u68 68) u71 71)⟩,⟨Z1372,Z5206,Z1372,Z1372⟩,⟨(R u112 Z2065 112),Z5687,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2891 u119 119),Z6530,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R Z692 u10 10),Z4903,Z7582,(R Z692 u10 10)⟩,⟨Z1508,Z5319,Z1508,Z1508⟩,⟨Z2238,Z5801,Z2238,Z2238⟩,⟨Z3073,Z6938,Z3073,Z3073⟩⟩,⟨⟨(R u67 Z968 67),Z4992,Z7807,(R u67 Z968 67)⟩,⟨(R u96 Z1646 96),Z5417,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),Z6060,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3253,(R Z7071 u71 71),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u132 132),Z3826,Z7325,(R (R u4 (R Z163 u3 3) 4) u132 132)⟩,⟨(R u96 Z1232 96),Z5134,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1954,Z5573,Z1954,Z1954⟩,⟨Z2673,Z6338,Z2673,Z2673⟩⟩,⟨⟨Z519,Z4804,Z7477,Z519⟩,⟨Z1401,Z5242,Z1401,Z1401⟩,⟨(R (R Z2131 u73 73) u97 97),Z5713,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2962,Z6608,Z2962,Z2962⟩⟩,⟨⟨Z738,Z4927,Z7611,Z738⟩,⟨(R u32 Z1533 32),Z5347,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2274 112),Z5833,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3121,Z6963,Z3121,Z3121⟩⟩,⟨⟨Z1017,Z5015,Z1017,Z1017⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5463,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2405 48),(R Z6113 u71 71),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3331,(R Z7092 u71 71),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z258,Z3877,Z7370,Z258⟩,⟨Z1287,Z5165,Z1287,Z1287⟩,⟨Z1974,Z5607,Z1974,Z1974⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z6384,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R Z561 u73 73),Z4848,Z7515,(R Z561 u73 73)⟩,⟨(R u32 Z1420 32),Z5270,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2166 74),Z5745,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z2997 u114 114),Z6680,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z773,Z4943,Z7705,Z773⟩,⟨(R u32 Z1574 32),Z5372,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2314,Z5858,Z2314,Z2314⟩,⟨Z3155,Z6995,Z3155,Z3155⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5041,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),Z5503,(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2437 112),(R Z6146 u71 71),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3451,(R Z7123 u71 71),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4743,Z7416,(R Z299 u66 66)⟩,⟨(R u74 Z1339 74),Z5189,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R Z2027 u71 71) u119 119),Z5653,(R (R Z2027 u71 71) u119 119),(R (R Z2027 u71 71) u119 119)⟩,⟨(R u55 Z2796 55),Z6440,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z634,Z4870,Z7546,Z634⟩,⟨Z1466,Z5296,Z1466,Z1466⟩,⟨(R u35 Z2200 35),Z5772,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3041,(R Z6894 u71 71),Z3041,Z3041⟩⟩,⟨⟨(R (R (R Z906 u17 17) u50 50) u146 146),Z4968,Z7748,(R (R (R Z906 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1606 96),Z5395,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2340,Z5930,Z2340,Z2340⟩,⟨Z3189,Z7035,Z3189,Z3189⟩⟩,⟨⟨(R Z1142 u85 85),Z5065,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1873,Z5529,Z1873,Z1873⟩,⟨(R u112 Z2479 112),Z6264,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3566,(R Z7151 u71 71),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3713,Z7306,(R u67 (R u65 Z128 65) 67)⟩,⟨(R (R (R Z1200 u71 71) u85 85) u119 119),Z5101,(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R (R Z1200 u71 71) u85 85) u119 119)⟩,⟨Z1930,Z5557,Z1930,Z1930⟩,⟨Z2648,Z6311,Z2648,Z2648⟩⟩,⟨⟨(R Z405 u68 68),Z4775,Z7462,(R Z405 u68 68)⟩,⟨Z1379,Z5217,Z1379,Z1379⟩,⟨(R u112 Z2073 112),Z5694,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2927 113),Z6542,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z697 u10 10),Z4909,Z7589,(R Z697 u10 10)⟩,⟨Z1515,Z5330,Z1515,Z1515⟩,⟨Z2242,Z5811,Z2242,Z2242⟩,⟨Z3078,Z6946,Z3078,Z3078⟩⟩,⟨⟨(R u67 Z972 67),Z4996,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R u96 Z1650 96),Z5427,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),Z6074,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3260,(R Z7076 u71 71),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3830,Z7345,(R u1 Z199 1)⟩,⟨(R u96 Z1242 96),Z5142,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1958,Z5577,Z1958,Z1958⟩,⟨(R Z2677 u114 114),Z6346,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4811,Z7488,(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1405,Z5253,Z1405,Z1405⟩,⟨Z2136,Z5720,Z2136,Z2136⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z6628,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z742,Z4931,Z7617,Z742⟩,⟨(R u96 Z1547 96),Z5357,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2281 112),Z5838,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z6968,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1028,Z5019,Z1028,Z1028⟩,⟨(R (R (R Z1737 u33 33) u50 50) u162 162),Z5470,(R (R (R Z1737 u33 33) u50 50) u162 162),(R (R (R Z1737 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2409 48),(R Z6118 u71 71),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3339,(R Z7097 u71 71),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z263,Z3881,Z7398,Z263⟩,⟨(R (R Z1305 u73 73) u81 81),Z5172,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u55 (R u35 Z1983 35) 55),Z5612,(R u55 (R u35 Z1983 35) 55),(R u55 (R u35 Z1983 35) 55)⟩,⟨Z2764,Z6400,Z2764,Z2764⟩⟩,⟨⟨(R u74 Z594 74),Z4853,Z7521,(R u74 Z594 74)⟩,⟨(R u32 Z1431 32),Z5274,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2171 74),Z5749,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3006,Z6688,Z3006,Z3006⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4947,Z7710,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1578 32),Z5376,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2319,Z5862,Z2319,Z2319⟩,⟨Z3163,Z7009,Z3163,Z3163⟩⟩,⟨⟨Z1095,Z5049,Z1095,Z1095⟩,⟨(R u35 (R u4 Z1827 4) 35),Z5508,(R u35 (R u4 Z1827 4) 35),(R u35 (R u4 Z1827 4) 35)⟩,⟨(R u48 Z2458 48),(R Z6160 u71 71),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3456,(R Z7129 u71 71),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z320,Z4753,Z7421,Z320⟩,⟨(R u74 Z1347 74),Z5194,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2032 48),Z5665,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),Z6448,(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨(R (R Z644 u9 9) u141 141),Z4882,Z7551,(R (R Z644 u9 9) u141 141)⟩,⟨(R u21 Z1480 21),Z5301,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2205,Z5776,Z2205,Z2205⟩,⟨Z3046,(R Z6899 u71 71),Z3046,Z3046⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4972,Z7757,(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1627 32),Z5401,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2344,(R Z6030 u71 71),Z2344,Z2344⟩,⟨Z3205,(R Z7055 u71 71),Z3205,Z3205⟩⟩,⟨⟨(R Z1146 u85 85),Z5069,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z5534,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2483 112),Z6276,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3589,(R Z7156 u71 71),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z3741,Z7313,(R u4 Z154 4)⟩,⟨(R u32 Z1209 32),Z5109,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1941,Z5562,Z1941,Z1941⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6321,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u74 Z504 74),Z4780,Z7467,(R u74 Z504 74)⟩,⟨Z1385,Z5227,Z1385,Z1385⟩,⟨Z2084,Z5704,Z2084,Z2084⟩,⟨(R u113 Z2934 113),Z6552,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z706,Z4915,Z7594,Z706⟩,⟨Z1519,Z5337,Z1519,Z1519⟩,⟨(R u48 Z2253 48),Z5816,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3092,Z6952,Z3092,Z3092⟩⟩,⟨⟨Z989,Z5001,Z989,Z989⟩,⟨(R u96 Z1654 96),Z5441,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),Z6092,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7081 u71 71),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3860,Z7352,(R u21 (R u1 Z206 1) 21)⟩,⟨Z1254,Z5149,Z1254,Z1254⟩,⟨Z1963,Z5582,Z1963,Z1963⟩,⟨(R u113 Z2713 113),Z6360,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z545,Z4817,Z7494,Z545⟩,⟨Z1409,Z5259,Z1409,Z1409⟩,⟨Z2144,Z5732,Z2144,Z2144⟩,⟨Z2982,Z6648,Z2982,Z2982⟩⟩,⟨⟨Z748,Z4935,Z7631,Z748⟩,⟨(R u96 Z1557 96),Z5362,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2292,Z5842,Z2292,Z2292⟩,⟨Z3141,Z6984,Z3141,Z3141⟩⟩,⟨⟨(R Z1038 u68 68),Z5029,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5479,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2429 112),(R Z6130 u71 71),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3394,(R Z7102 u71 71),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z287,Z3886,Z7404,Z287⟩,⟨Z1316,Z5179,Z1316,Z1316⟩,⟨(R u35 Z1990 35),Z5631,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2776,Z6417,Z2776,Z2776⟩⟩,⟨⟨Z620,Z4857,Z7528,Z620⟩,⟨(R u96 Z1445 96),Z5286,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2178 74),Z5758,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z6712,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4951,Z7716,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1582 32),Z5380,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2332,Z5867,Z2332,Z2332⟩,⟨Z3175,Z7015,Z3175,Z3175⟩⟩,⟨⟨Z1121,Z5056,Z1121,Z1121⟩,⟨Z1858,Z5519,Z1858,Z1858⟩,⟨(R u48 Z2471 48),Z6234,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3463,(R Z7134 u71 71),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 Z354 4),Z4757,Z7437,(R u4 Z354 4)⟩,⟨Z1351,Z5198,Z1351,Z1351⟩,⟨(R u48 Z2044 48),Z5670,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u55 Z2841 55),Z6504,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z660,Z4888,Z7559,Z660⟩,⟨Z1485,Z5305,Z1485,Z1485⟩,⟨Z2218,Z5785,Z2218,Z2218⟩,⟨Z3050,Z6922,Z3050,Z3050⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4976,Z7762,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1634 32),Z5405,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2348,Z6042,Z2348,Z2348⟩,⟨Z3211,(R Z7061 u71 71),Z3211,Z3211⟩⟩,⟨⟨(R u55 Z1155 55),Z5076,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1899,Z5539,Z1899,Z1899⟩,⟨(R u113 Z2511 113),Z6292,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3615,(R Z7162 u71 71),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),Z3620,(R Z7171 u71 71),(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129)⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5086,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5544,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2605 113),Z6299,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u4 Z372 4),Z4764,Z7446,(R u4 Z372 4)⟩,⟨Z1362,Z5203,Z1362,Z1362⟩,⟨(R u112 Z2058 112),Z5684,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2879,Z6516,Z2879,Z2879⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4899,Z7578,(R (R Z670 u69 69) u73 73)⟩,⟨Z1502,Z5311,Z1502,Z1502⟩,⟨Z2234,Z5794,Z2234,Z2234⟩,⟨Z3056,Z6933,Z3056,Z3056⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z4983,Z7802,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1643 96),Z5413,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),Z6050,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3234,(R Z7067 u71 71),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3762,Z7319,(R u4 Z159 4)⟩,⟨(R u32 Z1219 32),Z5131,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1950,Z5569,Z1950,Z1950⟩,⟨Z2664,Z6328,Z2664,Z2664⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4795,Z7473,(R u74 (R Z511 u66 66) 74)⟩,⟨Z1398,Z5234,Z1398,Z1398⟩,⟨Z2110,Z5710,Z2110,Z2110⟩,⟨Z2946,Z6568,Z2946,Z2946⟩⟩,⟨⟨Z735,Z4924,Z7607,Z735⟩,⟨(R u32 Z1530 32),Z5344,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2261 48),Z5827,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3108,Z6958,Z3108,Z3108⟩⟩,⟨⟨(R u4 Z1008 4),Z5008,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1712,Z5455,Z1712,Z1712⟩,⟨(R u48 Z2402 48),(R Z6108 u71 71),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7088 u71 71),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z247,Z3874,Z7359,Z247⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5156,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1970,Z5588,Z1970,Z1970⟩,⟨Z2749,Z6376,Z2749,Z2749⟩⟩,⟨⟨(R u67 Z556 67),Z4837,Z7500,(R u67 Z556 67)⟩,⟨(R u32 Z1414 32),Z5267,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2161 u10 10),Z5742,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R Z2993 u114 114),Z6668,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z769,Z4940,Z7694,Z769⟩,⟨Z1570,Z5368,Z1570,Z1570⟩,⟨Z2307,Z5851,Z2307,Z2307⟩,⟨Z3152,Z6991,Z3152,Z3152⟩⟩,⟨⟨(R u21 Z1045 21),Z5034,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),Z5499,(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163)⟩,⟨(R u112 Z2434 112),(R Z6140 u71 71),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3434,(R Z7120 u71 71),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4739,Z7410,(R (R Z295 u66 66) u69 69)⟩,⟨Z1335,Z5185,Z1335,Z1335⟩,⟨(R (R Z2024 u99 99) u119 119),Z5648,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R Z2785 u114 114),Z6424,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z628,Z4864,Z7541,Z628⟩,⟨(R u96 Z1456 96),Z5292,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2189,Z5767,Z2189,Z2189⟩,⟨Z3033,(R Z6890 u71 71),Z3033,Z3033⟩⟩,⟨⟨Z897,Z4960,Z7745,Z897⟩,⟨(R u96 Z1603 96),Z5391,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2337,Z5879,Z2337,Z2337⟩,⟨Z3181,Z7026,Z3181,Z3181⟩⟩,⟨⟨Z1139,Z5062,Z1139,Z1139⟩,⟨(R (R Z1869 u68 68) u99 99),Z5525,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u112 Z2476 112),Z6254,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3531,(R Z7147 u71 71),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3708,Z7297,(R u1 Z41 1)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u119 119),Z5093,(R (R (R Z1197 u71 71) u85 85) u119 119),(R (R (R Z1197 u71 71) u85 85) u119 119)⟩,⟨Z1924,Z5548,Z1924,Z1924⟩,⟨Z2645,Z6307,Z2645,Z2645⟩⟩,⟨⟨(R (R Z401 u68 68) u71 71),Z4769,Z7451,(R (R Z401 u68 68) u71 71)⟩,⟨Z1374,Z5211,Z1374,Z1374⟩,⟨(R u112 Z2067 112),Z5689,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2892,Z6532,Z2892,Z2892⟩⟩,⟨⟨(R Z693 u10 10),Z4904,Z7583,(R Z693 u10 10)⟩,⟨Z1511,Z5327,Z1511,Z1511⟩,⟨(R Z2239 u99 99),Z5807,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3074,Z6939,Z3074,Z3074⟩⟩,⟨⟨Z969,Z4993,Z7809,Z969⟩,⟨(R u96 Z1647 96),Z5420,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),Z6062,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3256,(R Z7072 u71 71),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u132 132),Z3827,Z7327,(R (R u4 (R Z164 u3 3) 4) u132 132)⟩,⟨(R u96 Z1236 96),Z5137,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1955,Z5574,Z1955,Z1955⟩,⟨Z2674,Z6340,Z2674,Z2674⟩⟩,⟨⟨Z522,Z4805,Z7481,Z522⟩,⟨Z1402,Z5248,Z1402,Z1402⟩,⟨(R (R Z2133 u73 73) u97 97),Z5714,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2965,Z6612,Z2965,Z2965⟩⟩,⟨⟨Z739,Z4928,Z7613,Z739⟩,⟨(R u32 Z1534 32),Z5353,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2275 112),Z5834,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z6964,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1019,Z5016,Z1019,Z1019⟩,⟨(R (R Z1734 u33 33) u162 162),Z5464,(R (R Z1734 u33 33) u162 162),(R (R Z1734 u33 33) u162 162)⟩,⟨(R u48 Z2406 48),(R Z6114 u71 71),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3333,(R Z7093 u71 71),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z259,Z3878,Z7371,Z259⟩,⟨(R (R Z1301 u73 73) u81 81),Z5166,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1976,Z5608,Z1976,Z1976⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z6392,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z565,Z4849,Z7516,Z565⟩,⟨(R u32 Z1425 32),Z5271,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2167,Z5746,Z2167,Z2167⟩,⟨(R Z2998 u114 114),Z6682,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z774 u71 71),Z4944,Z7706,(R Z774 u71 71)⟩,⟨(R u32 Z1575 32),Z5373,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2315,Z5859,Z2315,Z2315⟩,⟨Z3156,Z6998,Z3156,Z3156⟩⟩,⟨⟨(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),Z5042,(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149)⟩,⟨Z1818,Z5504,Z1818,Z1818⟩,⟨Z2453,(R Z6148 u71 71),Z2453,Z2453⟩,⟨Z3452,(R Z7125 u71 71),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z308,Z4744,Z7417,Z308⟩,⟨(R u74 Z1341 74),Z5191,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R (R Z2028 u71 71) u99 99) u119 119),Z5658,(R (R (R Z2028 u71 71) u99 99) u119 119),(R (R (R Z2028 u71 71) u99 99) u119 119)⟩,⟨(R u55 Z2797 55),Z6442,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z638,Z4875,Z7547,Z638⟩,⟨(R u21 Z1471 21),Z5297,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2202,Z5773,Z2202,Z2202⟩,⟨Z3043,(R Z6895 u71 71),Z3043,Z3043⟩⟩,⟨⟨(R (R (R Z907 u17 17) u50 50) u146 146),Z4969,Z7749,(R (R (R Z907 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1607 96),Z5396,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2341,Z5934,Z2341,Z2341⟩,⟨Z3192,Z7036,Z3192,Z3192⟩⟩,⟨⟨(R Z1143 u85 85),Z5066,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1875,Z5530,Z1875,Z1875⟩,⟨(R u112 Z2480 112),Z6268,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3572,(R Z7152 u71 71),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u67 Z139 67) u68 68) u71 71) u99 99),Z3719,Z7307,(R (R (R (R u67 Z139 67) u68 68) u71 71) u99 99)⟩,⟨Z1201,Z5105,Z1201,Z1201⟩,⟨Z1931,Z5558,Z1931,Z1931⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6312,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u74 Z497 74),Z4777,Z7463,(R u74 Z497 74)⟩,⟨Z1380,Z5220,Z1380,Z1380⟩,⟨(R u112 Z2074 112),Z5697,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2928 113),Z6546,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u74 Z702 74),Z4910,Z7590,(R u74 Z702 74)⟩,⟨(R Z1516 u85 85),Z5333,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2243 48),Z5813,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3080,Z6948,Z3080,Z3080⟩⟩,⟨⟨(R u67 Z979 67),Z4997,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u96 Z1651 96),Z5429,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),Z6076,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3261 u119 119),(R Z7077 u71 71),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3831,Z7346,(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1244 96),Z5143,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1959,Z5579,Z1959,Z1959⟩,⟨(R Z2678 u114 114),Z6348,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4812,Z7490,(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1406,Z5256,Z1406,Z1406⟩,⟨Z2138,Z5724,Z2138,Z2138⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z6632,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z743,Z4932,Z7618,Z743⟩,⟨(R u96 Z1548 96),Z5358,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2285 112),Z5839,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3132,Z6969,Z3132,Z3132⟩⟩,⟨⟨Z1030,Z5020,Z1030,Z1030⟩,⟨Z1749,Z5472,Z1749,Z1749⟩,⟨(R u48 Z2410 48),(R Z6120 u71 71),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3341,(R Z7099 u71 71),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z267,Z3882,Z7400,Z267⟩,⟨(R (R Z1306 u73 73) u81 81),Z5173,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u35 Z1984 35),Z5616,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2768,Z6408,Z2768,Z2768⟩⟩,⟨⟨(R u74 Z595 74),Z4854,Z7523,(R u74 Z595 74)⟩,⟨(R u32 Z1432 32),Z5275,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2172 74),Z5750,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3009,Z6704,Z3009,Z3009⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4948,Z7711,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1579 32),Z5377,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2326,Z5864,Z2326,Z2326⟩,⟨Z3165,Z7010,Z3165,Z3165⟩⟩,⟨⟨(R u21 Z1101 21),Z5052,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u35 (R u4 Z1828 4) 35),Z5511,(R u35 (R u4 Z1828 4) 35),(R u35 (R u4 Z1828 4) 35)⟩,⟨(R u48 Z2461 48),(R Z6162 u71 71),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3458,(R Z7130 u71 71),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u135 135),Z4754,Z7422,(R (R Z323 u3 3) u135 135)⟩,⟨Z1348,Z5195,Z1348,Z1348⟩,⟨(R u48 Z2035 48),Z5666,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),Z6494,(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨Z647,Z4883,Z7552,Z647⟩,⟨(R u21 Z1481 21),Z5302,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2208,Z5777,Z2208,Z2208⟩,⟨Z3047,(R Z6900 u71 71),Z3047,Z3047⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4973,Z7758,(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1628 32),Z5402,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2345,(R Z6032 u71 71),Z2345,Z2345⟩,⟨Z3207,(R Z7057 u71 71),Z3207,Z3207⟩⟩,⟨⟨Z1147,Z5071,Z1147,Z1147⟩,⟨(R (R (R Z1894 u33 33) u53 53) u165 165),Z5536,(R (R (R Z1894 u33 33) u53 53) u165 165),(R (R (R Z1894 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2484 112),Z6284,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3591,(R Z7157 u71 71),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),Z3758,Z7314,(R u4 Z155 4)⟩,⟨(R u32 Z1210 32),Z5113,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1943,Z5563,Z1943,Z1943⟩,⟨Z2659,Z6322,Z2659,Z2659⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4782,Z7468,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1389,Z5229,Z1389,Z1389⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z5705,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u113 Z2936 113),Z6558,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 Z714 74),Z4916,Z7595,(R u74 Z714 74)⟩,⟨(R u32 Z1520 32),Z5338,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2254 48),Z5819,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3101,Z6953,Z3101,Z3101⟩⟩,⟨⟨(R u4 Z992 4),Z5002,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u96 Z1655 96),Z5451,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),Z6094,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7082 u71 71),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3861,Z7354,(R u1 Z207 1)⟩,⟨Z1255,Z5151,Z1255,Z1255⟩,⟨Z1966,Z5583,Z1966,Z1966⟩,⟨(R u113 Z2724 113),Z6362,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u67 Z546 67),Z4818,Z7495,(R u67 Z546 67)⟩,⟨Z1410,Z5262,Z1410,Z1410⟩,⟨Z2150,Z5733,Z2150,Z2150⟩,⟨Z2984,Z6652,Z2984,Z2984⟩⟩,⟨⟨Z749,Z4936,Z7689,Z749⟩,⟨(R u96 Z1558 96),Z5363,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2295,Z5846,Z2295,Z2295⟩,⟨Z3146,Z6985,Z3146,Z3146⟩⟩,⟨⟨(R Z1039 u68 68),Z5030,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5480,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2430 112),(R Z6132 u71 71),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3395,(R Z7104 u71 71),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z288,Z4733,Z7405,Z288⟩,⟨Z1325,Z5181,Z1325,Z1325⟩,⟨(R u55 Z1993 55),Z5637,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2780,Z6418,Z2780,Z2780⟩⟩,⟨⟨Z621,Z4858,Z7529,Z621⟩,⟨(R u96 Z1446 96),Z5287,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2179,Z5759,Z2179,Z2179⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z6885 u71 71),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4952,Z7718,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1599 96),Z5381,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2333,Z5869,Z2333,Z2333⟩,⟨Z3176,Z7019,Z3176,Z3176⟩⟩,⟨⟨Z1133,Z5057,Z1133,Z1133⟩,⟨(R Z1865 u99 99),Z5520,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u112 Z2472 112),Z6236,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3465,(R Z7135 u71 71),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z356,Z4760,Z7438,Z356⟩,⟨(R u74 Z1352 74),Z5199,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2045 48),Z5671,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u55 Z2843 55),Z6506,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4892,Z7560,(R (R Z665 u69 69) u73 73)⟩,⟨(R u21 Z1486 21),Z5306,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2219,Z5787,Z2219,Z2219⟩,⟨Z3051,Z6924,Z3051,Z3051⟩⟩,⟨⟨Z936,Z4977,Z7766,Z936⟩,⟨(R u32 Z1635 32),Z5406,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2349 48),Z6043,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u55 Z3222 55),(R Z7062 u71 71),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R u21 Z1160 21),Z5078,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1900,Z5540,Z1900,Z1900⟩,⟨(R u113 Z2512 113),Z6294,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3616,(R Z7164 u71 71),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3672,(R Z7172 u71 71),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u55 Z1167 55),Z5087,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5545,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2616 113),Z6300,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z377,Z4766,Z7447,Z377⟩,⟨Z1363,Z5204,Z1363,Z1363⟩,⟨(R u112 Z2061 112),Z5685,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2888 u119 119),Z6524,(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z671,Z4900,Z7580,Z671⟩,⟨Z1504,Z5312,Z1504,Z1504⟩,⟨(R Z2236 u99 99),Z5795,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3067,Z6935,Z3067,Z3067⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z4985,Z7803,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1644 96),Z5414,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),Z6052,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3249,(R Z7068 u71 71),Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3763,Z7322,(R u4 Z160 4)⟩,⟨(R u32 Z1221 32),Z5132,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1951,Z5570,Z1951,Z1951⟩,⟨Z2671,Z6330,Z2671,Z2671⟩⟩,⟨⟨Z512,Z4799,Z7474,Z512⟩,⟨Z1399,Z5236,Z1399,Z1399⟩,⟨Z2115,Z5711,Z2115,Z2115⟩,⟨Z2958,Z6604,Z2958,Z2958⟩⟩,⟨⟨Z736,Z4925,Z7609,Z736⟩,⟨(R u32 Z1531 32),Z5345,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2269 112),Z5831,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3109,Z6960,Z3109,Z3109⟩⟩,⟨⟨(R u4 Z1009 4),Z5013,(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨Z1723,Z5459,Z1723,Z1723⟩,⟨(R u48 Z2403 48),(R Z6110 u71 71),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7089 u71 71),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z251,Z3875,Z7360,Z251⟩,⟨Z1281,Z5160,Z1281,Z1281⟩,⟨Z1971,Z5597,Z1971,Z1971⟩,⟨Z2750,Z6380,Z2750,Z2750⟩⟩,⟨⟨Z557,Z4839,Z7512,Z557⟩,⟨(R u32 Z1418 32),Z5268,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2162 u10 10),Z5743,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2994 u114 114),Z6670,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z771 u71 71),Z4941,Z7695,(R Z771 u71 71)⟩,⟨Z1572,Z5369,Z1572,Z1572⟩,⟨Z2312,Z5852,Z2312,Z2312⟩,⟨Z3153,Z6993,Z3153,Z3153⟩⟩,⟨⟨(R u21 Z1050 21),Z5035,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),Z5501,(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2435 112),(R Z6142 u71 71),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3437,(R Z7121 u71 71),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4740,Z7413,(R (R Z296 u66 66) u69 69)⟩,⟨(R u74 Z1336 74),Z5186,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R Z2025 u71 71) u99 99),Z5649,(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨(R Z2786 u114 114),Z6428,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z632,Z4867,Z7544,Z632⟩,⟨(R u96 Z1457 96),Z5293,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u35 Z2191 35),Z5770,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z3034,(R Z6891 u71 71),Z3034,Z3034⟩⟩,⟨⟨Z900,Z4966,Z7746,Z900⟩,⟨(R u96 Z1604 96),Z5393,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2338,Z5895,Z2338,Z2338⟩,⟨Z3182,Z7029,Z3182,Z3182⟩⟩,⟨⟨Z1140,Z5063,Z1140,Z1140⟩,⟨(R Z1870 u68 68),Z5526,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u112 Z2477 112),Z6261,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3533,(R Z7149 u71 71),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3710,Z7299,(R u1 Z42 1)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u119 119),Z5097,(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119)⟩,⟨Z1925,Z5549,Z1925,Z1925⟩,⟨Z2646,Z6308,Z2646,Z2646⟩⟩,⟨⟨(R Z403 u71 71),Z4773,Z7452,(R Z403 u71 71)⟩,⟨Z1375,Z5212,Z1375,Z1375⟩,⟨(R u112 Z2070 112),Z5691,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2921 113),Z6538,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z694 u10 10),Z4905,Z7585,(R Z694 u10 10)⟩,⟨(R Z1513 u85 85),Z5328,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R Z2240 u99 99),Z5809,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3075,Z6940,Z3075,Z3075⟩⟩,⟨⟨(R u67 Z970 67),Z4994,Z7811,(R u67 Z970 67)⟩,⟨(R u96 Z1648 96),Z5423,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),Z6064,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3258 u119 119),(R Z7074 u71 71),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u132 132),Z3828,Z7331,(R (R u4 (R Z165 u3 3) 4) u132 132)⟩,⟨(R u96 Z1238 96),Z5138,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1956,Z5575,Z1956,Z1956⟩,⟨(R Z2675 u114 114),Z6342,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z531,Z4807,Z7486,Z531⟩,⟨Z1403,Z5250,Z1403,Z1403⟩,⟨(R (R Z2134 u73 73) u97 97),Z5715,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z6620,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z740,Z4929,Z7615,Z740⟩,⟨(R u32 Z1535 32),Z5355,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2279 112),Z5836,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z6965,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1022,Z5017,Z1022,Z1022⟩,⟨(R (R (R Z1735 u33 33) u50 50) u162 162),Z5466,(R (R (R Z1735 u33 33) u50 50) u162 162),(R (R (R Z1735 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2407 48),(R Z6115 u71 71),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3335,(R Z7094 u71 71),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z261,Z3879,Z7375,Z261⟩,⟨(R Z1302 u81 81),Z5168,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z1977,Z5610,Z1977,Z1977⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z6396,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u4 Z574 4),Z4850,Z7517,(R u4 Z574 4)⟩,⟨(R u32 Z1426 32),Z5272,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2169 74),Z5747,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2999,Z6684,Z2999,Z2999⟩⟩,⟨⟨(R Z775 u71 71),Z4945,Z7707,(R Z775 u71 71)⟩,⟨(R u32 Z1576 32),Z5374,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2317,Z5860,Z2317,Z2317⟩,⟨Z3157,Z6999,Z3157,Z3157⟩⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),Z5044,(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149)⟩,⟨(R u35 Z1821 35),Z5505,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u48 Z2456 48),(R Z6150 u71 71),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3454,(R Z7126 u71 71),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z309,Z4745,Z7418,Z309⟩,⟨Z1342,Z5192,Z1342,Z1342⟩,⟨(R (R (R Z2029 u71 71) u99 99) u119 119),Z5659,(R (R (R Z2029 u71 71) u99 99) u119 119),(R (R (R Z2029 u71 71) u99 99) u119 119)⟩,⟨(R u55 Z2807 55),Z6444,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R (R Z639 u9 9) u141 141),Z4877,Z7549,(R (R Z639 u9 9) u141 141)⟩,⟨(R u21 Z1475 21),Z5298,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u35 Z2203 35),Z5774,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3044,(R Z6896 u71 71),Z3044,Z3044⟩⟩,⟨⟨(R (R (R Z908 u17 17) u50 50) u146 146),Z4970,Z7752,(R (R (R Z908 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1608 96),Z5397,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2342,Z5942,Z2342,Z2342⟩,⟨Z3193,(R Z7053 u71 71),Z3193,Z3193⟩⟩,⟨⟨(R Z1144 u85 85),Z5067,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1880,Z5531,Z1880,Z1880⟩,⟨(R u112 Z2481 112),Z6270,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3575,(R Z7153 u71 71),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3733,Z7310,(R u4 Z152 4)⟩,⟨(R u32 Z1203 32),Z5107,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1934,Z5560,Z1934,Z1934⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6318,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u74 Z498 74),Z4778,Z7465,(R u74 Z498 74)⟩,⟨Z1381,Z5223,Z1381,Z1381⟩,⟨(R u112 Z2076 112),Z5701,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2930 113),Z6548,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 Z703 74),Z4911,Z7591,(R u74 Z703 74)⟩,⟨(R Z1517 u85 85),Z5334,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2248 48),Z5814,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3081,Z6949,Z3081,Z3081⟩⟩,⟨⟨Z980,Z4999,Z980,Z980⟩,⟨(R u96 Z1652 96),Z5430,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),Z6078,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3262 u119 119),(R Z7079 u71 71),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3858,Z7347,(R u1 Z201 1)⟩,⟨(R u96 Z1245 96),Z5146,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1960,Z5580,Z1960,Z1960⟩,⟨(R Z2680 u114 114),Z6350,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R u67 Z543 67),Z4814,Z7491,(R u67 Z543 67)⟩,⟨Z1407,Z5257,Z1407,Z1407⟩,⟨Z2141,Z5728,Z2141,Z2141⟩,⟨Z2976,Z6636,Z2976,Z2976⟩⟩,⟨⟨Z746,Z4933,Z7624,Z746⟩,⟨(R u96 Z1549 96),Z5360,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2286 112),Z5840,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3133,Z6970,Z3133,Z3133⟩⟩,⟨⟨(R Z1036 u68 68),Z5021,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5476,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2411 48),(R Z6126 u71 71),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3392,(R Z7100 u71 71),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z270 u134 134),Z3883,Z7401,(R Z270 u134 134)⟩,⟨Z1307,Z5174,Z1307,Z1307⟩,⟨(R u35 Z1988 35),Z5623,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨Z2774,Z6410,Z2774,Z2774⟩⟩,⟨⟨(R Z616 u68 68),Z4855,Z7524,(R Z616 u68 68)⟩,⟨(R u96 Z1440 96),Z5280,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2176,Z5751,Z2176,Z2176⟩,⟨Z3018,Z6708,Z3018,Z3018⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4949,Z7713,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1580 32),Z5378,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2330,Z5865,Z2330,Z2330⟩,⟨Z3166,Z7013,Z3166,Z3166⟩⟩,⟨⟨(R u21 Z1102 21),Z5053,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u4 Z1834 4),Z5513,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u48 Z2463 48),(R Z6164 u71 71),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3460,(R Z7131 u71 71),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u135 135),Z4755,Z7434,(R (R Z326 u3 3) u135 135)⟩,⟨(R u74 Z1349 74),Z5196,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2038 48),Z5667,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),Z6496,(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨Z648,Z4885,Z7555,Z648⟩,⟨(R u21 Z1483 21),Z5303,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u35 Z2209 35),Z5778,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3048,Z6919,Z3048,Z3048⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4974,Z7760,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1629 32),Z5403,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2346,Z6038,Z2346,Z2346⟩,⟨Z3208,(R Z7058 u71 71),Z3208,Z3208⟩⟩,⟨⟨Z1148,Z5072,Z1148,Z1148⟩,⟨(R (R (R Z1896 u33 33) u53 53) u165 165),Z5537,(R (R (R Z1896 u33 33) u53 53) u165 165),(R (R (R Z1896 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2485 112),Z6286,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3596,(R Z7158 u71 71),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),Z3759,Z7315,(R u4 Z156 4)⟩,⟨(R u32 Z1215 32),Z5116,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1945,Z5564,Z1945,Z1945⟩,⟨Z2660,Z6323,Z2660,Z2660⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4787,Z7469,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1390,Z5230,Z1390,Z1390⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z5706,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2937 113),Z6560,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u74 Z715 74),Z4921,Z7596,(R u74 Z715 74)⟩,⟨(R u32 Z1521 32),Z5339,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2255 48),Z5824,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3103,Z6954,Z3103,Z3103⟩⟩,⟨⟨Z993,Z5004,Z993,Z993⟩,⟨(R u96 Z1656 96),Z5452,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),Z6096,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7084 u71 71),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3863,Z7355,(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5152,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z1967,Z5584,Z1967,Z1967⟩,⟨(R (R Z2731 u85 85) u119 119),Z6363,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨(R u67 Z547 67),Z4820,Z7496,(R u67 Z547 67)⟩,⟨Z1411,Z5263,Z1411,Z1411⟩,⟨Z2153,Z5737,Z2153,Z2153⟩,⟨Z2985,Z6656,Z2985,Z2985⟩⟩,⟨⟨Z762,Z4937,Z7690,Z762⟩,⟨(R u96 Z1559 96),Z5365,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2300,Z5847,Z2300,Z2300⟩,⟨Z3147,Z6986,Z3147,Z3147⟩⟩,⟨⟨(R Z1040 u68 68),Z5031,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5484,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2431 112),(R Z6137 u71 71),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3397,(R Z7105 u71 71),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z289,Z4734,Z7406,Z289⟩,⟨(R Z1328 u10 10),Z5182,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u55 (R u35 Z1994 35) 55),Z5642,(R u55 (R u35 Z1994 35) 55),(R u55 (R u35 Z1994 35) 55)⟩,⟨(R Z2781 u114 114),Z6419,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z622,Z4860,Z7530,Z622⟩,⟨(R u96 Z1450 96),Z5288,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2180 74),Z5764,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3030,(R Z6886 u71 71),Z3030,Z3030⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4955,Z7741,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1600 96),Z5382,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2334,Z5870,Z2334,Z2334⟩,⟨Z3177,Z7020,Z3177,Z3177⟩⟩,⟨⟨Z1134,Z5058,Z1134,Z1134⟩,⟨(R (R Z1866 u68 68) u99 99),Z5521,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u112 Z2473 112),Z6238,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3467,(R Z7136 u71 71),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z359 4),Z4761,Z7441,(R u4 Z359 4)⟩,⟨(R u74 Z1353 74),Z5200,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2047 48),Z5679,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u55 Z2844 55),Z6508,(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4894,Z7564,(R (R Z666 u69 69) u73 73)⟩,⟨Z1489,Z5308,Z1489,Z1489⟩,⟨Z2227,Z5788,Z2227,Z2227⟩,⟨Z3052,Z6925,Z3052,Z3052⟩⟩,⟨⟨Z941,Z4978,Z7767,Z941⟩,⟨(R u32 Z1636 32),Z5407,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2351 48),Z6044,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u55 Z3225 55),(R Z7063 u71 71),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z5080,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨Z1905,Z5541,Z1905,Z1905⟩,⟨(R u113 Z2515 113),Z6296,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3617,(R Z7165 u71 71),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3675,Z7293,(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5091,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5546,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R Z2626 u99 99) u119 119),Z6305,(R (R Z2626 u99 99) u119 119),(R (R Z2626 u99 99) u119 119)⟩⟩,⟨⟨Z395,Z4767,Z7448,Z395⟩,⟨Z1371,Z5205,Z1371,Z1371⟩,⟨(R u112 Z2064 112),Z5686,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2890 u119 119),Z6528,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z680,Z4902,Z7581,Z680⟩,⟨Z1505,Z5317,Z1505,Z1505⟩,⟨(R Z2237 u99 99),Z5796,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3068,Z6936,Z3068,Z3068⟩⟩,⟨⟨Z967,Z4991,Z7805,Z967⟩,⟨(R u96 Z1645 96),Z5416,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),Z6058,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3250,(R Z7069 u71 71),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3764,Z7324,(R u4 Z161 4)⟩,⟨(R u96 Z1229 96),Z5133,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1953,Z5571,Z1953,Z1953⟩,⟨Z2672,Z6332,Z2672,Z2672⟩⟩,⟨⟨Z518,Z4802,Z7476,Z518⟩,⟨Z1400,Z5237,Z1400,Z1400⟩,⟨Z2121,Z5712,Z2121,Z2121⟩,⟨Z2959,Z6606,Z2959,Z2959⟩⟩,⟨⟨Z737,Z4926,Z7610,Z737⟩,⟨(R u32 Z1532 32),Z5346,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2273 112),Z5832,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3115,Z6961,Z3115,Z3115⟩⟩,⟨⟨Z1016,Z5014,Z1016,Z1016⟩,⟨Z1730,Z5462,Z1730,Z1730⟩,⟨(R u48 Z2404 48),(R Z6112 u71 71),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7090 u71 71),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z257,Z3876,Z7361,Z257⟩,⟨Z1284,Z5164,Z1284,Z1284⟩,⟨Z1972,Z5603,Z1972,Z1972⟩,⟨Z2754,Z6382,Z2754,Z2754⟩⟩,⟨⟨(R u67 Z558 67),Z4843,Z7514,(R u67 Z558 67)⟩,⟨(R u32 Z1419 32),Z5269,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2164,Z5744,Z2164,Z2164⟩,⟨(R Z2996 u114 114),Z6672,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z772 u71 71),Z4942,Z7696,(R Z772 u71 71)⟩,⟨(R u32 Z1573 32),Z5371,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2313,Z5857,Z2313,Z2313⟩,⟨Z3154,Z6994,Z3154,Z3154⟩⟩,⟨⟨(R u21 Z1056 21),Z5036,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),Z5502,(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2436 112),(R Z6144 u71 71),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3439,(R Z7122 u71 71),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4741,Z7415,(R (R Z298 u66 66) u69 69)⟩,⟨Z1338,Z5188,Z1338,Z1338⟩,⟨(R (R (R Z2026 u71 71) u99 99) u119 119),Z5651,(R (R (R Z2026 u71 71) u99 99) u119 119),(R (R (R Z2026 u71 71) u99 99) u119 119)⟩,⟨(R u55 Z2795 55),Z6432,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z633,Z4868,Z7545,Z633⟩,⟨(R u96 Z1458 96),Z5294,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2193,Z5771,Z2193,Z2193⟩,⟨Z3035,(R Z6893 u71 71),Z3035,Z3035⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z4967,Z7747,(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1605 96),Z5394,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2339,Z5922,Z2339,Z2339⟩,⟨Z3184,Z7034,Z3184,Z3184⟩⟩,⟨⟨Z1141,Z5064,Z1141,Z1141⟩,⟨Z1871,Z5528,Z1871,Z1871⟩,⟨(R u112 Z2478 112),Z6263,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3564,(R Z7150 u71 71),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3712,Z7300,(R u1 Z45 1)⟩,⟨(R (R Z1199 u71 71) u119 119),Z5100,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨Z1929,Z5550,Z1929,Z1929⟩,⟨Z2647,Z6310,Z2647,Z2647⟩⟩,⟨⟨(R (R Z404 u68 68) u71 71),Z4774,Z7461,(R (R Z404 u68 68) u71 71)⟩,⟨Z1376,Z5213,Z1376,Z1376⟩,⟨(R u112 Z2071 112),Z5692,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2924 113),Z6540,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z695,Z4907,Z7586,Z695⟩,⟨(R Z1514 u85 85),Z5329,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R Z2241 u99 99),Z5810,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3077,Z6944,Z3077,Z3077⟩⟩,⟨⟨Z971,Z4995,Z7817,Z971⟩,⟨(R u96 Z1649 96),Z5425,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),Z6070,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3259 u119 119),(R Z7075 u71 71),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3829,Z7343,(R u1 Z195 1)⟩,⟨(R u96 Z1241 96),Z5139,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1957,Z5576,Z1957,Z1957⟩,⟨(R Z2676 u114 114),Z6344,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4808,Z7487,(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1404,Z5252,Z1404,Z1404⟩,⟨(R (R Z2135 u73 73) u97 97),Z5716,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z6624,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z741,Z4930,Z7616,Z741⟩,⟨(R u96 Z1546 96),Z5356,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2280 112),Z5837,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z6966,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1024,Z5018,Z1024,Z1024⟩,⟨(R (R (R Z1736 u33 33) u50 50) u162 162),Z5467,(R (R (R Z1736 u33 33) u50 50) u162 162),(R (R (R Z1736 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2408 48),(R Z6117 u71 71),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3337,(R Z7096 u71 71),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z262,Z3880,Z7376,Z262⟩,⟨(R (R Z1304 u73 73) u81 81),Z5170,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u35 Z1978 35),Z5611,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z6398,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R Z588 u10 10),Z4852,Z7520,(R Z588 u10 10)⟩,⟨(R u32 Z1430 32),Z5273,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2170,Z5748,Z2170,Z2170⟩,⟨Z3005,Z6686,Z3005,Z3005⟩⟩,⟨⟨Z777,Z4946,Z7709,Z777⟩,⟨(R u32 Z1577 32),Z5375,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2318,Z5861,Z2318,Z2318⟩,⟨Z3158,Z7000,Z3158,Z3158⟩⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),Z5046,(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149)⟩,⟨(R u35 (R u4 Z1822 4) 35),Z5507,(R u35 (R u4 Z1822 4) 35),(R u35 (R u4 Z1822 4) 35)⟩,⟨(R u48 Z2457 48),(R Z6152 u71 71),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3455,(R Z7127 u71 71),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z310,Z4751,Z7420,Z310⟩,⟨(R u74 Z1343 74),Z5193,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2030,Z5662,Z2030,Z2030⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),Z6446,(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨(R (R Z643 u9 9) u141 141),Z4881,Z7550,(R (R Z643 u9 9) u141 141)⟩,⟨(R u21 Z1477 21),Z5299,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u35 Z2204 35),Z5775,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3045,(R Z6898 u71 71),Z3045,Z3045⟩⟩,⟨⟨Z920,Z4971,Z7753,Z920⟩,⟨Z1624,Z5399,Z1624,Z1624⟩,⟨Z2343,Z5946,Z2343,Z2343⟩,⟨Z3202,(R Z7054 u71 71),Z3202,Z3202⟩⟩,⟨⟨(R Z1145 u85 85),Z5068,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1886,Z5533,Z1886,Z1886⟩,⟨(R u112 Z2482 112),Z6272,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3579,(R Z7155 u71 71),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3735,Z7312,(R u4 Z153 4)⟩,⟨(R u32 Z1206 32),Z5108,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1936,Z5561,Z1936,Z1936⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6320,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u74 Z501 74),Z4779,Z7466,(R u74 Z501 74)⟩,⟨Z1383,Z5225,Z1383,Z1383⟩,⟨Z2083,Z5702,Z2083,Z2083⟩,⟨(R u113 Z2933 113),Z6550,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 Z704 74),Z4913,Z7592,(R u74 Z704 74)⟩,⟨(R Z1518 u85 85),Z5336,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2249 48),Z5815,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3087,Z6951,Z3087,Z3087⟩⟩,⟨⟨(R Z984 u81 81),Z5000,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u96 Z1653 96),Z5439,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),Z6084,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3264,(R Z7080 u71 71),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3859,Z7351,(R u1 Z205 1)⟩,⟨(R u96 Z1247 96),Z5147,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1962,Z5581,Z1962,Z1962⟩,⟨(R u113 Z2712 113),Z6352,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z544,Z4816,Z7493,Z544⟩,⟨Z1408,Z5258,Z1408,Z1408⟩,⟨Z2142,Z5731,Z2142,Z2142⟩,⟨Z2979,Z6644,Z2979,Z2979⟩⟩,⟨⟨Z747,Z4934,Z7625,Z747⟩,⟨(R u96 Z1556 96),Z5361,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),Z5841,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3140,Z6982,Z3140,Z3140⟩⟩,⟨⟨Z1037,Z5028,Z1037,Z1037⟩,⟨(R (R Z1760 u66 66) u97 97),Z5478,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2428 112),(R Z6128 u71 71),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3393,(R Z7101 u71 71),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z272 u134 134),Z3885,Z7403,(R Z272 u134 134)⟩,⟨Z1312,Z5177,Z1312,Z1312⟩,⟨(R u55 (R u35 Z1989 35) 55),Z5624,(R u55 (R u35 Z1989 35) 55),(R u55 (R u35 Z1989 35) 55)⟩,⟨Z2775,Z6412,Z2775,Z2775⟩⟩,⟨⟨Z618,Z4856,Z7525,Z618⟩,⟨(R u96 Z1444 96),Z5284,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2177 74),Z5757,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z6710,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4950,Z7715,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1581 32),Z5379,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2331,Z5866,Z2331,Z2331⟩,⟨Z3167,Z7014,Z3167,Z3167⟩⟩,⟨⟨(R u21 Z1105 21),Z5055,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1856,Z5514,Z1856,Z1856⟩,⟨(R u48 Z2465 48),(R Z6168 u71 71),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3462,(R Z7132 u71 71),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z353,Z4756,Z7436,Z353⟩,⟨(R u74 Z1350 74),Z5197,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2039 48),Z5669,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2840,Z6502,Z2840,Z2840⟩⟩,⟨⟨Z654,Z4887,Z7556,Z654⟩,⟨(R u21 Z1484 21),Z5304,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2212,Z5784,Z2212,Z2212⟩,⟨Z3049,Z6921,Z3049,Z3049⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4975,Z7761,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1632 32),Z5404,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2347,Z6040,Z2347,Z2347⟩,⟨Z3210,(R Z7060 u71 71),Z3210,Z3210⟩⟩,⟨⟨(R u21 Z1149 21),Z5074,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R (R Z1897 u33 33) u53 53) u165 165),Z5538,(R (R (R Z1897 u33 33) u53 53) u165 165),(R (R (R Z1897 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2487 112),Z6288,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3614,(R Z7161 u71 71),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),Z3760,Z7317,(R u4 Z157 4)⟩,⟨(R u32 Z1216 32),Z5122,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1946,Z5565,Z1946,Z1946⟩,⟨Z2662,Z6324,Z2662,Z2662⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4789,Z7471,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1395,Z5231,Z1395,Z1395⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z5707,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2939 113),Z6564,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z721,Z4922,Z7605,Z721⟩,⟨(R u32 Z1522 32),Z5340,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),Z5825,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3104,Z6956,Z3104,Z3104⟩⟩,⟨⟨(R u4 Z999 4),Z5006,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R u96 Z1657 96),Z5453,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),Z6100,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7085 u71 71),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3864,Z7356,(R u1 Z212 1)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5153,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1968,Z5585,Z1968,Z1968⟩,⟨Z2734,Z6364,Z2734,Z2734⟩⟩,⟨⟨Z548,Z4825,Z7498,Z548⟩,⟨Z1412,Z5264,Z1412,Z1412⟩,⟨(R Z2158 u10 10),Z5738,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2988,Z6664,Z2988,Z2988⟩⟩,⟨⟨Z763,Z4938,Z7691,Z763⟩,⟨(R u96 Z1560 96),Z5366,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2301,Z5848,Z2301,Z2301⟩,⟨Z3150,Z6989,Z3150,Z3150⟩⟩,⟨⟨(R Z1041 u68 68),Z5032,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u35 Z1770 35),Z5486,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2432 112),(R Z6138 u71 71),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3399,(R Z7106 u71 71),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z293,Z4735,Z7408,Z293⟩,⟨(R Z1330 u10 10),Z5183,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u55 (R u35 Z1996 35) 55),Z5646,(R u55 (R u35 Z1996 35) 55),(R u55 (R u35 Z1996 35) 55)⟩,⟨(R Z2782 u114 114),Z6420,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z626,Z4861,Z7539,Z626⟩,⟨(R u96 Z1451 96),Z5290,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2182 74),Z5765,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3031,(R Z6887 u71 71),Z3031,Z3031⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4956,Z7742,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1601 96),Z5389,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2335,Z5871,Z2335,Z2335⟩,⟨Z3179,Z7024,Z3179,Z3179⟩⟩,⟨⟨Z1137,Z5060,Z1137,Z1137⟩,⟨(R (R Z1867 u68 68) u99 99),Z5522,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u112 Z2474 112),Z6244,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3528,(R Z7145 u71 71),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z360 4),Z4762,Z7442,(R u4 Z360 4)⟩,⟨Z1355,Z5201,Z1355,Z1355⟩,⟨(R u48 Z2048 48),Z5680,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2866,Z6510,Z2866,Z2866⟩⟩,⟨⟨(R Z668 u69 69),Z4896,Z7565,(R Z668 u69 69)⟩,⟨Z1498,Z5309,Z1498,Z1498⟩,⟨Z2228,Z5792,Z2228,Z2228⟩,⟨Z3054,Z6931,Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z4979,Z7768,(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1639 32),Z5410,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2352 48),Z6046,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u55 Z3226 55),(R Z7065 u71 71),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R u21 Z1162 21),Z5081,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1911,Z5542,Z1911,Z1911⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6297,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3618,(R Z7166 u71 71),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38638 ok38638)
