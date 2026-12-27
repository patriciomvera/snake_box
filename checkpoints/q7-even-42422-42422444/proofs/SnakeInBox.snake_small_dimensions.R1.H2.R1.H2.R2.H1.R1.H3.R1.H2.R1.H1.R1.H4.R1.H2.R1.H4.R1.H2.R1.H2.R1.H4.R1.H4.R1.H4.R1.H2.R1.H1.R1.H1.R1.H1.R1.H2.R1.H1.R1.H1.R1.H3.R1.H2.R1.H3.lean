import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s19611 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 7527109338470707314718) (lf 286731) (lf 286731)) (node (lf 3288703017) (lf 6124958620587021942796) (lf 3288703017) (lf 3288703017)) (node (lf 8120901657) (lf 13556957258) (lf 8120901657) (lf 8120901657)) (lf 3342663)) (node (node (lf 17043571204107) (lf 9298122896727891165262) (lf 17043571204107) (lf 17043571204107)) (node (lf 9150418326558640242840) (lf 8707610878401625505806) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1826977) (lf 963849490866135056)) (node (node (lf 7969822190145161576584) (lf 10805690382) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105521) (lf 129750157590548) (lf 2105521) (lf 2105521)) (lf 66528440393833) (lf 954875276826345507)) (node (node (lf 819750800968704134) (lf 1044943976006484038) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1062970472298815690) (lf 909818389697478694) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 3277077) (lf 9298140881439586730008))) (node (node (node (lf 13355835527) (lf 7600878305864728363048) (lf 13355835527) (lf 13355835527)) (node (lf 12550856885) (lf 675616914483101708) (lf 12550856885) (lf 12550856885)) (node (lf 122060556427466) (lf 999540) (lf 122060556427466) (lf 122060556427466)) (lf 3440993)) (node (node (lf 927837191354310790) (lf 725156514947497992) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12685107381) (lf 1044913185855520782) (lf 12685107381) (lf 12685107381)) (lf 136905372803273) (lf 981870486713819164)) (node (node (lf 85837127663781805736230924) (lf 127554154201108) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468220762355195970) (lf 91269531746326) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 68727732084845) (lf 1117012562409111587)) (node (node (lf 97318121824393) (lf 10805477458) (lf 97318121824393) (lf 97318121824393)) (node (lf 1712209) (lf 91267653337126) (lf 1712209) (lf 1712209)) (lf 3293467) (lf 7822194192156302082076))) (node (node (node (lf 6198790635083801870468) (lf 9372062977818008420398) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 103366442524836) (lf 909804096046317580) (lf 103366442524836) (lf 103366442524836)) (lf 14832853197) (lf 3482023)) (node (node (lf 46732801155093) (lf 725157614727577612) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243487) (lf 10066509844) (lf 4228243487) (lf 4228243487)) (lf 62129722466349) (lf 1134993975837745182)) (node (node (lf 999903581619609742) (lf 1157554856673509398) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 57729796874249) (lf 10067296278) (lf 57729796874249) (lf 57729796874249)) (lf 1056889) (lf 7379454313390888255504)) (node (node (lf 1523884) (lf 6051171642093026263048) (lf 1523884) (lf 1523884)) (node (lf 14027399313) (lf 127551134302276) (lf 14027399313) (lf 14027399313)) (lf 3457321) (lf 9150422815860589019164))) (node (node (node (lf 24740957921293) (lf 9372062982216054931510) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655833) (lf 78070828662798) (lf 3825655833) (lf 3825655833)) (lf 14967070927) (lf 3416479)) (node (node (lf 6715326495144419672198) (lf 88520215658510) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499761) (lf 5503483924) (lf 499761) (lf 499761)) (lf 1153054011597586640) (lf 963869282075574307)) (node (node (lf 1315079681447600162) (lf 91270270304294) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 99740291233317385788735498) (lf 11006525476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3350935) (lf 8043483061248158040088)) (node (node (lf 130303739076749) (lf 891787498513547272) (lf 130303739076749) (lf 130303739076749)) (node (lf 14765719765) (lf 1044943972986585158) (lf 14765719765) (lf 14765719765)) (lf 3375425) (lf 9372080982320913285148)))) (node (node (node (node (lf 1204359) (lf 8855274911780210950174) (lf 1204359) (lf 1204359)) (node (lf 7583703081) (lf 8707502790911056789516) (lf 7583703081) (lf 7583703081)) (node (lf 14564384921) (lf 15570108498) (lf 14564384921) (lf 14564384921)) (lf 3260747)) (node (node (lf 43433863553039) (lf 9371909876321398472788) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564859) (lf 9530015758) (lf 1564859) (lf 1564859)) (lf 1810593) (lf 702645107102547992)) (node (node (lf 6107160605) (lf 88520216494094) (lf 6107160605) (lf 6107160605)) (node (lf 581699) (lf 8188231700) (lf 581699) (lf 581699)) (lf 140754200232120) (lf 954876376337989667)) (node (node (lf 1384489) (lf 108862456627270) (lf 1384489) (lf 1384489)) (node (lf 1062970472298815628) (lf 909818392113397798) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 3277079) (lf 7379409283991684235292))) (node (node (node (lf 1122313) (lf 7822320299542938452008) (lf 1122313) (lf 1122313)) (node (lf 1482899) (lf 747674509460684812) (lf 1482899) (lf 1482899)) (lf 14899962058) (lf 3539297)) (node (node (lf 82209907429036952849072140) (lf 725162012505718792) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058221) (lf 78073245089806) (lf 12685058221) (lf 12685058221)) (lf 136355549880520) (lf 1144000075715076124)) (node (node (lf 990895282853224588) (lf 17247928340) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 118210990497927) (lf 82471291486230) (lf 118210990497927) (lf 118210990497927)) (lf 140754468700348) (lf 1135043453861691427)) (node (node (lf 97318121808009) (lf 141302814392424) (lf 97318121808009) (lf 97318121808009)) (node (lf 7583965261) (lf 108859436351556) (lf 7583965261) (lf 7583965261)) (lf 3359007) (lf 8043564128240474112028))) (node (node (node (lf 7379454317793767399558) (lf 9298140896832749518900) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11437260579666835849238) (lf 909804098730672140) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832803997) (lf 3309941)) (node (node (lf 1243039680132513813) (lf 1157515273583230988) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819325103) (lf 11006148628) (lf 12819325103) (lf 12819325103)) (lf 139104396091597) (lf 1116985074618007587)) (node (node (lf 270365) (lf 141297311465494) (lf 270365) (lf 270365)) (node (lf 1044953874766045382) (lf 747687703600218148) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 2105593) (lf 7379517363785671557136)) (node (node (lf 11068316686594672459788) (lf 9126969352) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1522266157712302146) (lf 966724) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 3359023) (lf 7822320292945868685340))) (node (node (node (lf 9887797121270329483274) (lf 8043708259921224646714) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8120639529) (lf 78073513017358) (lf 8120639529) (lf 8120639529)) (lf 17114587351) (lf 3359103)) (node (node (lf 7896026205551489900678) (lf 738678859104550926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564857) (lf 13288128532) (lf 1564857) (lf 1564857)) (lf 68727597867093) (lf 1144013269854748707)) (node (node (lf 98967590600869) (lf 91270270599206) (lf 98967590600869) (lf 98967590600869)) (node (lf 14631420107) (lf 11006804004) (lf 14631420107) (lf 14631420107)) (lf 3547567) (lf 8043492068447412797464)) (node (node (lf 1360121175547961382) (lf 909801899438981128) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 65426781003847) (lf 13288554566) (lf 65426781003847) (lf 65426781003847)) (lf 3506497) (lf 7895963155152276619294)))) (node (node (node (node (lf 11074117765) (lf 8043681222930297585694) (lf 11074117765) (lf 11074117765)) (node (lf 11879702673) (lf 891789696731086860) (lf 11879702673) (lf 11879702673)) (node (lf 16711884953) (lf 950354) (lf 16711884953) (lf 16711884953)) (lf 3490127)) (node (node (lf 9961593105864873598986) (lf 9372081013107238862932) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4094124061) (lf 891790799464349710) (lf 4094124061) (lf 4094124061)) (lf 2105553) (lf 963853888912646168)) (node (node (lf 6107160587) (lf 91270269943828) (lf 6107160587) (lf 6107160587)) (node (lf 11953868503918762827842) (lf 738672807764066326) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 69827377979483) (lf 981901273039798307)) (node (node (lf 26940786647049) (lf 141300800831562) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912858300615) (lf 91267250405414) (lf 114912858300615) (lf 114912858300615)) (lf 3408153) (lf 9150296715071022415900))) (node (node (node (lf 40134926082057) (lf 7822230229749414133804) (lf 40134926082057) (lf 40134926082057)) (node (lf 1532051) (lf 747674511876603916) (lf 1532051) (lf 1532051)) (lf 8389369947) (lf 3260771)) (node (node (lf 97316511015049) (lf 88519813398536) (lf 97316511015049) (lf 97316511015049)) (node (lf 16980091053) (lf 9530408974) (lf 16980091053) (lf 16980091053)) (lf 1117024664621220008) (lf 819741997224189982)) (node (node (lf 4228112399) (lf 747686058896179222) (lf 4228112399) (lf 4228112399)) (node (lf 117661167575174) (lf 891795197779296278) (lf 117661167575174) (lf 117661167575174)) (lf 115457138711704186634616894) (lf 8043465042451602014224)) (node (node (lf 128105521160329) (lf 999457) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027448525) (lf 111058459639876) (lf 14027448525) (lf 14027448525)) (lf 3326245) (lf 6863008536317934354460))) (node (node (node (lf 5033271307) (lf 7896134305132256542774) (lf 5033271307) (lf 5033271307)) (node (lf 101717107859607) (lf 76973733462028) (lf 101717107859607) (lf 101717107859607)) (lf 1826911) (lf 3408249)) (node (node (lf 47832447000599) (lf 88520081833996) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292319) (lf 91264028819476) (lf 12819292319) (lf 12819292319)) (lf 138554573168844) (lf 981879282806915107)) (node (node (lf 1319069) (lf 90170758676516) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 909817289648930852) (lf 1663051) (lf 1663051)) (lf 3195139) (lf 8043618164838932889616)) (node (node (lf 11879686285) (lf 90169080578056) (lf 11879686285) (lf 11879686285)) (node (lf 46734814781461) (lf 909835981883523142) (lf 46734814781461) (lf 46734814781461)) (lf 3506479) (lf 7896161312436369653788))) (node (node (node (lf 112711552835717) (lf 9298122885732774887482) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416639129) (lf 6125057700878335901710) (lf 12416639129) (lf 12416639129)) (lf 17114587295) (lf 3539327)) (node (node (lf 31337759301641) (lf 88520216051726) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548473) (lf 13556596756) (lf 1548473) (lf 1548473)) (lf 1675407238955171892) (lf 1116992771199516707)) (node (node (lf 1368103) (lf 10805198916) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 90168141725732) (lf 59928551710733) (lf 59928551710733)) (lf 3326221) (lf 7822194189957278826520)) (node (node (lf 11745419407) (lf 74774575988744) (lf 11745419407) (lf 11745419407)) (node (lf 122060287959238) (lf 13556662346) (lf 122060287959238) (lf 122060287959238)) (lf 3195205) (lf 6862972508620426952734)))) (node (node (node (node (lf 11208302727) (lf 9150566932148176764958) (lf 11208302727) (lf 11208302727)) (node (lf 16174686381) (lf 9395404812) (lf 16174686381) (lf 16174686381)) (node (lf 6107586635) (lf 15570255976) (lf 6107586635) (lf 6107586635)) (lf 3277139)) (node (node (lf 783713206245908614) (lf 88519813898248) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8389107765) (lf 111060204470286) (lf 8389107765) (lf 8389107765)) (lf 194620672196642) (lf 900805692213190684)) (node (node (lf 1270064576834273290) (lf 108862456250388) (lf 1270064576834273290) (lf 1270064576834273290)) (node (lf 1630279) (lf 738672810179985430) (lf 1630279) (lf 1630279)) (lf 69827243630683) (lf 981902372551442467)) (node (node (lf 97318121824421) (lf 111061479931978) (lf 97318121824421) (lf 97318121824421)) (node (lf 122609439694991) (lf 1062940779310055462) (lf 122609439694991) (lf 122609439694991)) (lf 3522841) (lf 7379454319987958022172))) (node (node (node (lf 92918464454789) (lf 7896026214343152943150) (lf 92918464454789) (lf 92918464454789)) (node (lf 11363464596172608667668) (lf 9395798028) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8389369933) (lf 3178861)) (node (node (lf 7674638256168252833928) (lf 10805641224) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341883) (lf 78073513803790) (lf 8523341883) (lf 8523341883)) (lf 1941613) (lf 954849988058570782)) (node (node (lf 86441664369572614550765582) (lf 891795198249058326) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729259987013) (lf 909809596288811030) (lf 57729259987013) (lf 57729259987013)) (lf 140754602934462) (lf 8043483056850111528976)) (node (node (lf 12550791341) (lf 10805526644) (lf 12550791341) (lf 12550791341)) (node (lf 14027432137) (lf 671812) (lf 14027432137) (lf 14027432137)) (lf 3309863) (lf 7527109337371195686940))) (node (node (node (lf 1155085) (lf 8043744286519220420662) (lf 1155085) (lf 1155085)) (node (lf 855785096552431766) (lf 9396240396) (lf 855785096552431766) (lf 855785096552431766)) (lf 6376054815) (lf 3187075)) (node (node (lf 1252047979033116695) (lf 10805673996) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 17114325151) (lf 91267384262676) (lf 17114325151) (lf 17114325151)) (lf 138554371571884) (lf 963865983540641827)) (node (node (lf 319523) (lf 90170758955044) (lf 319523) (lf 319523)) (node (lf 58829979607051) (lf 108862657576996) (lf 58829979607051) (lf 58829979607051)) (lf 3260675) (lf 6198808653873847435288)) (node (node (lf 15906218149) (lf 74772294172680) (lf 15906218149) (lf 15906218149)) (node (lf 14765719765) (lf 909835984567877702) (lf 14765719765) (lf 14765719765)) (lf 3424567) (lf 8855419025868775440412))) (node (node (node (lf 918828891648401540) (lf 9298140900131284402234) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16711622837) (lf 90169483231246) (lf 16711622837) (lf 16711622837)) (lf 1827037) (lf 783705503086960656)) (node (node (lf 101715094462601) (lf 88520216166414) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515697) (lf 671764) (lf 1515697) (lf 1515697)) (lf 69826975031351) (lf 981886979388497978)) (node (node (lf 1324087980348203042) (lf 10805477444) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 114912724082829) (lf 91267250290726) (lf 114912724082829) (lf 114912724082829)) (lf 3457297) (lf 8043618169236979400728)) (node (node (lf 3288719405) (lf 9127755784) (lf 3288719405) (lf 3288719405)) (node (lf 122060220711062) (lf 129755928952906) (lf 122060220711062) (lf 122060220711062)) (lf 3342661) (lf 7896026205547059920926))))) (node (node (node (node (node (lf 141841429446666) (lf 7600896314765679738910) (lf 141841429446666) (lf 141841429446666)) (node (lf 3288702993) (lf 639588117464072204) (lf 3288702993) (lf 3288702993)) (node (lf 14564384981) (lf 13556990026) (lf 14564384981) (lf 14564384981)) (lf 3457353)) (node (node (lf 25839664226315) (lf 9371909873022863589454) (lf 25839664226315) (lf 25839664226315)) (node (lf 1531963) (lf 91268994875406) (lf 1531963) (lf 1531963)) (lf 1810649) (lf 981863889644052496)) (node (node (lf 972878685320454280) (lf 17248141326) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105505) (lf 950292) (lf 2105505) (lf 2105505)) (lf 113643749955257345633878072) (lf 981896874993221667)) (node (node (lf 95668787273862) (lf 1062958374515998790) (lf 95668787273862) (lf 95668787273862)) (node (lf 990906280989769868) (lf 8707773021182350671910) (lf 990906280989769868) (lf 990906280989769868)) (lf 3293461) (lf 9372080980121890029592))) (node (node (node (lf 11208417415) (lf 7896026211044618059816) (lf 11208417415) (lf 11208417415)) (node (lf 12282405011) (lf 7305586270103599759372) (lf 12282405011) (lf 12282405011)) (node (lf 14899970267) (lf 999542) (lf 14899970267) (lf 14899970267)) (lf 3473761)) (node (node (lf 9346855575561) (lf 725157614459142152) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107373) (lf 1062927584633438222) (lf 12685107373) (lf 12685107373)) (lf 136905372803241) (lf 981870486714081308)) (node (node (lf 103364831715468) (lf 1318932) (lf 103364831715468) (lf 103364831715468)) (node (lf 1468220762757849154) (lf 747680009434742806) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 114852675792889672121417788) (lf 1135026961187029027)) (node (node (lf 101716168335497) (lf 17247928402) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436465225) (lf 91267653353510) (lf 5436465225) (lf 5436465225)) (lf 3391773) (lf 8043555121041219354652))) (node (node (node (lf 7379382255801213173892) (lf 8043618184630142189620) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1499191) (lf 111060070252556) (lf 1499191) (lf 1499191)) (lf 16980353243) (lf 3506545)) (node (node (lf 46732801187861) (lf 88520081440780) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341871) (lf 747687700647411732) (lf 8523341871) (lf 8523341871)) (lf 68726792233005) (lf 1144001175226703902)) (node (node (lf 8191210140627843072142) (lf 10805755926) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485861384) (lf 10067329046) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1056881) (lf 7895963147455695224848)) (node (node (lf 1523886) (lf 78074452492296) (lf 1523886) (lf 1523886)) (node (lf 16174948497) (lf 15838576708) (lf 16174948497) (lf 16174948497)) (lf 3391789) (lf 9297996768450533867548))) (node (node (node (lf 42333143965709) (lf 9372080996614564446262) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639543) (lf 9529622542) (lf 8120639543) (lf 8120639543)) (lf 17114587355) (lf 3441021)) (node (node (lf 7895918115861830975622) (lf 725162012908371982) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 466993) (lf 129749620391956) (lf 466993) (lf 466993)) (lf 1153054011597390000) (lf 981883680853491747)) (node (node (lf 99517413531813) (lf 1044926383820439590) (lf 99517413531813) (lf 99517413531813)) (node (lf 120410416455883) (lf 90167872995364) (lf 120410416455883) (lf 120410416455883)) (lf 3416479) (lf 6198817661073102192664)) (node (node (lf 8707709976289488437388) (lf 108860778528776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761367) (lf 129755660517446) (lf 1761367) (lf 1761367)) (lf 3408193) (lf 6715371534432717832222)))) (node (node (node (node (lf 9798992004) (lf 9150422816960100646942) (lf 9798992004) (lf 9798992004)) (node (lf 7583703057) (lf 78074720927756) (lf 7583703057) (lf 7583703057)) (node (lf 14564368585) (lf 127551134302290) (lf 14564368585) (lf 14564368585)) (lf 3342667)) (node (node (lf 25840603750411) (lf 9298140914424935563348) (lf 25840603750411) (lf 25840603750411)) (node (lf 1548349) (lf 7453376396575170412558) (lf 1548349) (lf 1548349)) (lf 1777873) (lf 711652306357305368)) (node (node (lf 6107144203) (lf 88520752545812) (lf 6107144203) (lf 6107144203)) (node (lf 614467) (lf 6125057705276382412822) (lf 614467) (lf 614467)) (lf 1153058409375531192) (lf 963883575726948387)) (node (node (lf 22542605918217) (lf 108862456643654) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 909818392381833254) (lf 1695823) (lf 1695823)) (lf 3293463) (lf 7526983236581629083676))) (node (node (node (lf 22541666230281) (lf 8043681228427855724584) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550856851) (lf 8707610877302113878028) (lf 12550856851) (lf 12550856851)) (lf 1810525) (lf 3162467)) (node (node (lf 82209907429036952849072136) (lf 1157507576733286408) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058205) (lf 127552879132686) (lf 12685058205) (lf 12685058205)) (lf 136355549880488) (lf 756691601501478942)) (node (node (lf 2080563215) (lf 17247944724) (lf 2080563215) (lf 2080563215)) (node (lf 117661570236615) (lf 7453376400973216923670) (lf 117661570236615) (lf 117661570236615)) (lf 1153060608667254972) (lf 1144050653250650147)) (node (node (lf 101716168319113) (lf 17248911468) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436448785) (lf 108859839004740) (lf 5436448785) (lf 5436448785)) (lf 3490079) (lf 6862999529118679597084))) (node (node (node (lf 7379454317793767399556) (lf 9372080995515052818484) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11437512784544570728486) (lf 1062926485121810444) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 16980353229) (lf 3211639)) (node (node (lf 1237015) (lf 747674506507853836) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 90167738400788) (lf 12819325087) (lf 12819325087)) (lf 139104396091565) (lf 918828887084204067)) (node (node (lf 270361) (lf 747687708901818404) (lf 270361) (lf 270361)) (node (lf 972891882211819656) (lf 91270471270436) (lf 972891882211819656) (lf 972891882211819656)) (lf 2105585) (lf 7896026197850478526480)) (node (node (lf 11068532865974057410596) (lf 74774575480840) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1522266157846519874) (lf 999492) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 3408175) (lf 8043681221830785957916))) (node (node (node (lf 9887797121271134789642) (lf 7896161328929044070458) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 8120639513) (lf 6051207674188580175886) (lf 8120639513) (lf 8120639513)) (lf 14967038111) (lf 3383707)) (node (node (lf 7896026205551422750854) (lf 738668412871671822) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564849) (lf 108859436351508) (lf 1564849) (lf 1564849)) (lf 68727597867061) (lf 954863182198259747)) (node (node (lf 94569275629700) (lf 108862456250436) (lf 94569275629700) (lf 94569275629700)) (node (lf 1679437) (lf 11006820388) (lf 1679437) (lf 1679437)) (lf 3178761) (lf 6715371531134182948888)) (node (node (lf 11879702695) (lf 909801899707416584) (lf 11879702695) (lf 11879702695)) (node (lf 47834326425623) (lf 108859839381574) (lf 47834326425623) (lf 47834326425623)) (lf 3522881) (lf 8043537107742221467678)))) (node (node (node (node (lf 90169349832837) (lf 8043699237328807100446) (lf 90169349832837) (lf 90169349832837)) (node (lf 16174686383) (lf 909804095509004300) (lf 16174686383) (lf 16174686383)) (node (lf 1794139) (lf 966738) (lf 1794139) (lf 1794139)) (lf 3162451)) (node (node (lf 113809185431687) (lf 9298140915524447191126) (lf 113809185431687) (lf 113809185431687)) (node (lf 8389107771) (lf 891790799732785166) (lf 8389107771) (lf 8389107771)) (lf 1712289) (lf 981868287690563608)) (node (node (lf 6107389983) (lf 141298384551956) (lf 6107389983) (lf 6107389983)) (node (lf 1459208065542299714) (lf 8707601875600417259542) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 69827377979451) (lf 1117009263874179107)) (node (node (lf 57727112224777) (lf 13557309514) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858300559) (lf 91267384623142) (lf 114912858300559) (lf 114912858300559)) (lf 3424537) (lf 9297870667660967264284))) (node (node (node (lf 1188989886728962057) (lf 8043618180232095678508) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 102266796671122) (lf 747674512145039372) (lf 102266796671122) (lf 102266796671122)) (lf 6241869853) (lf 3309923)) (node (node (lf 6493974569610265067656) (lf 891801246032773128) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16980091037) (lf 9530425358) (lf 16980091037) (lf 16980091037)) (lf 8255283307) (lf 837756396002107422)) (node (node (lf 6375596047) (lf 88520752922646) (lf 6375596047) (lf 6375596047)) (node (lf 117661570228358) (lf 111060741341206) (lf 117661570228358) (lf 117661570228358)) (lf 14093889002893577273406) (lf 5829873768000938803216)) (node (node (lf 6789194545579406164104) (lf 1319034) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448521) (lf 111058593857604) (lf 14027448521) (lf 14027448521)) (lf 3162407) (lf 7379517370382741323804))) (node (node (node (lf 122891) (lf 8855364996966898057270) (lf 122891) (lf 122891)) (node (lf 12819292327) (lf 76974001897484) (lf 12819292327) (lf 12819292327)) (lf 6376087631) (lf 3449251)) (node (node (lf 47832447049751) (lf 891801246301208588) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325175) (lf 91264968343572) (lf 17114325175) (lf 17114325175)) (lf 138554573168812) (lf 1080958476085461027)) (node (node (lf 1319065) (lf 1044925284308811812) (lf 1319065) (lf 1319065)) (node (lf 58829979623499) (lf 11006410788) (lf 58829979623499) (lf 58829979623499)) (lf 3219847) (lf 7527172381168909221904)) (node (node (lf 15906250925) (lf 738665113598590984) (lf 15906250925) (lf 15906250925)) (node (lf 64327135158293) (lf 111063962566726) (lf 64327135158293) (lf 64327135158293)) (lf 3391797) (lf 8043735265026314502172))) (node (node (node (lf 112711552966797) (lf 9371909862027747311674) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622839) (lf 7453223274187839537166) (lf 16711622839) (lf 16711622839)) (lf 761937) (lf 702640709056036880)) (node (node (lf 84628054252200188107210772) (lf 141296774184974) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548465) (lf 111058459639828) (lf 1548465) (lf 1548465)) (lf 69827109511255) (lf 1135007169977434147)) (node (node (lf 10846928735012546469922) (lf 127554154201156) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 59928551661581) (lf 91264968589350) (lf 59928551661581) (lf 59928551661581)) (lf 3211535) (lf 7379481339386699038744)) (node (node (lf 12819226767) (lf 74774710206472) (lf 12819226767) (lf 12819226767)) (node (lf 999917878962077846) (lf 111058862358602) (lf 999917878962077846) (lf 999917878962077846)) (lf 3227973) (lf 7379508364282998194206)))) (node (node (node (node (lf 13355786375) (lf 9298140884738121613342) (lf 13355786375) (lf 13355786375)) (node (lf 11879653521) (lf 76973598736396) (lf 11879653521) (lf 11879653521)) (node (lf 8255135827) (lf 127551268618344) (lf 8255135827) (lf 8255135827)) (lf 3293523)) (node (node (lf 927828394321764486) (lf 88520082333708) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4094009373) (lf 909805197839646734) (lf 4094009373) (lf 4094009373)) (lf 1908841) (lf 918820090991108124)) (node (node (lf 1270064576834289674) (lf 111061479538708) (lf 1270064576834289674) (lf 1270064576834289674)) (node (lf 12027664488512367419458) (lf 738672810448420886) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 69827243630651) (lf 1117010363385823267)) (node (node (lf 101716168335525) (lf 127554154201170) (lf 101716168335525) (lf 101716168335525)) (node (lf 999913480378728646) (lf 1062940779712708646) (lf 999913480378728646) (lf 999913480378728646)) (lf 3195163) (lf 8043537106642709839900))) (node (node (node (lf 110510650499205) (lf 9150404811357684154414) (lf 110510650499205) (lf 110510650499205)) (node (lf 11363716799950966136868) (lf 76973733347340) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 6241755165) (lf 3285391)) (node (node (lf 1237139) (lf 88519813791752) (lf 1237139) (lf 1237139)) (node (lf 4228309039) (lf 78073513820174) (lf 4228309039) (lf 4228309039)) (lf 68726792478797) (lf 963857187447529502)) (node (node (lf 855771900802154638) (lf 88520753037334) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 40136939708425) (lf 10067001366) (lf 40136939708425) (lf 40136939708425)) (lf 140754602934462) (lf 6862900443329807499280)) (node (node (lf 12483674284) (lf 630578715964833800) (lf 12483674284) (lf 12483674284)) (node (lf 16174948557) (lf 7785300036) (lf 16174948557) (lf 16174948557)) (lf 3326247) (lf 7822257242551085383708))) (node (node (node (lf 15944059559947) (lf 8855401025763917086774) (lf 15944059559947) (lf 15944059559947)) (node (lf 1515577) (lf 738668406630416398) (lf 1515577) (lf 1515577)) (lf 8523604047) (lf 3219847)) (node (node (lf 118209782161559) (lf 88520082227212) (lf 118209782161559) (lf 118209782161559)) (node (lf 516157) (lf 91267652698132) (lf 516157) (lf 516157)) (lf 13577380161132188794928) (lf 981880382318559267)) (node (node (lf 1351717) (lf 91270270189606) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918146) (lf 111061680865316) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 3293443) (lf 6346382606463792283672)) (node (node (lf 12684992653) (lf 9127362568) (lf 12684992653) (lf 12684992653)) (node (lf 14765719765) (lf 13288226886) (lf 14765719765) (lf 14765719765)) (lf 3473719) (lf 9150566931048665137180))) (node (node (node (lf 918828892453732493) (lf 9371927876426256826426) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416524441) (lf 738668411999256590) (lf 12416524441) (lf 12416524441)) (lf 1827033) (lf 900799095143686160)) (node (node (lf 119309428007049) (lf 1044923633766301710) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515681) (lf 15570108436) (lf 1515681) (lf 1515681)) (lf 1684415537923154006) (lf 1135009369000722467)) (node (node (lf 100617059377319) (lf 17247928388) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306960629963) (lf 91267652943910) (lf 130306960629963) (lf 130306960629963)) (lf 3490065) (lf 7822320290746845429784)) (node (node (lf 3288719401) (lf 9127772168) (lf 3288719401) (lf 3288719401)) (node (lf 5973385289) (lf 1062960570653573194) (lf 5973385289) (lf 5973385289)) (lf 3162439) (lf 8043600158137004769310))))) (node (node (node (node (node (lf 1106053) (lf 7822257243650597011486) (lf 1106053) (lf 1106053)) (node (lf 7583703085) (lf 7453124193896525578252) (lf 7583703085) (lf 7583703085)) (node (lf 14564384969) (lf 111058862637130) (lf 14564384969) (lf 14564384969)) (lf 3162443)) (node (node (lf 25840603766799) (lf 9372062995410194464846) (lf 25840603766799) (lf 25840603766799)) (node (lf 1414197357364871227) (lf 747675611656667150) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 1810641) (lf 1080943082922598416)) (node (node (lf 2080612363) (lf 88520216444942) (lf 2080612363) (lf 2080612363)) (node (lf 9445588753034933305504) (lf 966676) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 136904835801273) (lf 1080976068271767587)) (node (node (lf 100066833784966) (lf 13288874054) (lf 100066833784966) (lf 100066833784966)) (node (lf 1062963875027697804) (lf 111061815083046) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3326229) (lf 6346391615862070296604))) (node (node (node (lf 13355901063) (lf 7379535391378320605224) (lf 13355901063) (lf 13355901063)) (node (lf 12550840467) (lf 6125057699778824273932) (lf 12550840467) (lf 12550840467)) (lf 122060556427466) (lf 3490145)) (node (node (lf 26939175854093) (lf 1157503178686709768) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685107357) (lf 9530130446) (lf 12685107357) (lf 12685107357)) (lf 132506789159081) (lf 1080949679992365084)) (node (node (lf 120958896832669) (lf 2105364) (lf 120958896832669) (lf 120958896832669)) (node (lf 118211393167559) (lf 747680009703178262) (lf 118211393167559) (lf 118211393167559)) (lf 114852675792886373586534460) (lf 1144034160575987747)) (node (node (lf 128105521160359) (lf 10805526610) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436465169) (lf 909835981346619460) (lf 5436465169) (lf 5436465169)) (lf 3473693) (lf 9297933718055750565916))) (node (node (node (lf 7379454313395251101828) (lf 7822320306140008218676) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 34638307581975) (lf 909804098328018956) (lf 34638307581975) (lf 34638307581975)) (lf 14832853149) (lf 3539313)) (node (node (lf 1243022086335823893) (lf 725162012774154252) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8523341855) (lf 90164517175316) (lf 8523341855) (lf 8523341855)) (lf 13429788193594314407980) (lf 963862685005709347)) (node (node (lf 1318945) (lf 17248206870) (lf 1318945) (lf 1318945)) (node (lf 128106595147913) (lf 82471560314902) (lf 128106595147913) (lf 128106595147913)) (lf 2105599) (lf 7379481334988652527632)) (node (node (lf 1417261) (lf 74771354255368) (lf 1417261) (lf 1417261)) (node (lf 12470404365078758056002) (lf 129750157590596) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 3457325) (lf 9371783744745506291740))) (node (node (node (lf 42334217707533) (lf 8043681238323460374586) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639465) (lf 78073110364174) (lf 3825639465) (lf 3825639465)) (lf 14967070879) (lf 3506557)) (node (node (lf 7896026205551489900690) (lf 1157507577135939598) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 96718788214909369626001440) (lf 557076) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1153054011328954544) (lf 1116991671687872547)) (node (node (lf 95119098552453) (lf 11141390374) (lf 95119098552453) (lf 95119098552453)) (node (lf 13826097355) (lf 90168141430820) (lf 13826097355) (lf 13826097355)) (lf 3482023) (lf 6862900447727854010392)) (node (node (lf 1433647) (lf 909801897023062024) (lf 1433647) (lf 1433647)) (node (lf 65426915254355) (lf 1062958371630317638) (lf 65426915254355) (lf 65426915254355)) (lf 3440961) (lf 6862945487022662680606)))) (node (node (node (node (lf 9463472261) (lf 9297996769550045495326) (lf 9463472261) (lf 9463472261)) (node (lf 11879702701) (lf 747674506507747340) (lf 11879702701) (lf 11879702701)) (node (lf 16711885001) (lf 15838576722) (lf 16711885001) (lf 16711885001)) (lf 3457357)) (node (node (lf 43433863667727) (lf 9298239993616737894484) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124085) (lf 891790797048430606) (lf 4094124085) (lf 4094124085)) (lf 2105561) (lf 900803493190197272)) (node (node (lf 6107389981) (lf 90170758299668) (lf 6107389981) (lf 6107389981)) (node (lf 680003) (lf 7305649325995941199894) (lf 680003) (lf 680003)) (lf 1153058409375531192) (lf 981897974504865827)) (node (node (lf 57727112241189) (lf 108862456676422) (lf 57727112241189) (lf 57727112241189)) (node (lf 43435743043599) (lf 1062940778772971558) (lf 43435743043599) (lf 43435743043599)) (lf 3326231) (lf 8043492070646436053020))) (node (node (node (lf 40133852274697) (lf 7896134297435675148328) (lf 40133852274697) (lf 40133852274697)) (node (lf 1532087) (lf 91268860657676) (lf 1532087) (lf 1532087)) (lf 6241869909) (lf 3195235)) (node (node (lf 82209907429036952849055752) (lf 738678858701897736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091061) (lf 129751902421006) (lf 16980091061) (lf 16980091061)) (lf 131957033337000) (lf 774706000279396382)) (node (node (lf 4228112407) (lf 738678859641421846) (lf 4228112407) (lf 4228112407)) (node (lf 963883583378350214) (lf 8707754997987748134934) (lf 963883583378350214) (lf 963883583378350214)) (lf 1153060608667254972) (lf 1144052852273938467)) (node (node (lf 128105521160357) (lf 2105460) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436416017) (lf 111056177938500) (lf 5436416017) (lf 5436416017)) (lf 3178789) (lf 7379508363183486566428))) (node (node (node (lf 1006739467) (lf 8043618185729653817398) (lf 1006739467) (lf 1006739467)) (node (lf 12416639143) (lf 9395912716) (lf 12416639143) (lf 12416639143)) (lf 14832738461) (lf 3252619)) (node (node (lf 30238650343447) (lf 747686058225090572) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325179) (lf 90167872618516) (lf 17114325179) (lf 17114325179)) (lf 132507057627309) (lf 954857684640038947)) (node (node (lf 270353) (lf 90170758561828) (lf 270353) (lf 270353)) (node (lf 8560262142083443769480) (lf 747687706016137252) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 3162371) (lf 9150404794865009737744)) (node (node (lf 11068532865974057410572) (lf 74774709698568) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 64327403610195) (lf 7919796292) (lf 64327403610195) (lf 64327403610195)) (lf 3440943) (lf 8043699236229295472668))) (node (node (node (lf 95118293082253) (lf 8043735281518988918842) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639157) (lf 7453160223793056235534) (lf 12416639157) (lf 12416639157)) (lf 17114587343) (lf 3473791)) (node (node (lf 1253401) (lf 747686058359308302) (lf 1253401) (lf 1253401)) (node (lf 1564833) (lf 108859570569236) (lf 1564833) (lf 1564833)) (lf 66528305913909) (lf 963870381587218467)) (node (node (lf 98967322140804) (lf 111055641018401) (lf 98967322140804) (lf 98967322140804)) (node (lf 59928551710789) (lf 11006853156) (lf 59928551710789) (lf 59928551710789)) (lf 3211529) (lf 7379454317788934766616)) (node (node (lf 11879702671) (lf 1062924286098554888) (lf 11879702671) (lf 11879702671)) (node (lf 65426781003799) (lf 108859839397958) (lf 65426781003799) (lf 65426781003799)) (lf 3547567) (lf 6862963501421172195358)))) (node (node (node (node (lf 9597689991) (lf 7896161313535881281566) (lf 9597689991) (lf 9597689991)) (node (lf 11879686313) (lf 76971317035020) (lf 11879686313) (lf 11879686313)) (node (lf 52232909905995) (lf 999506) (lf 52232909905995) (lf 52232909905995)) (lf 3195219)) (node (node (lf 113811198713999) (lf 9371927891819419615318) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094074925) (lf 909805195557945358) (lf 4094074925) (lf 4094074925)) (lf 9445732885817342951584) (lf 1134990677302861848)) (node (node (lf 1270046982769180682) (lf 10805084180) (lf 1270046982769180682) (lf 1270046982769180682)) (node (lf 1459212463588810818) (lf 90170020102166) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 68727732002875) (lf 1135023662652096547)) (node (node (lf 89462576903014139050622984) (lf 17248632906) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 122609439695047) (lf 91267653058598) (lf 122609439695047) (lf 122609439695047)) (lf 3473689) (lf 9371657643955939688476))) (node (node (node (lf 92918464454791) (lf 9298140892434703007788) (lf 92918464454791) (lf 92918464454791)) (node (lf 1482805) (lf 909804095509397516) (lf 1482805) (lf 1482805)) (lf 8389369941) (lf 3342691)) (node (node (lf 7674638256168252850316) (lf 88519813513224) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228341815) (lf 9530458126) (lf 4228341815) (lf 4228341815)) (lf 7315742795) (lf 900806791724818462)) (node (node (lf 6375858207) (lf 891795194289332246) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 909809595886157846) (lf 1646665) (lf 1646665)) (lf 14093889002893308837950) (lf 6862891436130552741904)) (node (node (lf 8560118009301034123428) (lf 2105466) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16174948559) (lf 111058862293060) (lf 16174948559) (lf 16174948559)) (lf 3211559) (lf 8043600157037493141532))) (node (node (node (lf 5033287691) (lf 9150512902146787754038) (lf 5033287691) (lf 5033287691)) (node (lf 12282290327) (lf 129751768203276) (lf 12282290327) (lf 12282290327)) (lf 8523604059) (lf 3539321)) (node (node (lf 1252047977422454807) (lf 88520081948684) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819226783) (lf 11140382740) (lf 12819226783) (lf 12819226783)) (lf 131957301805228) (lf 1135001672419213347)) (node (node (lf 1319057) (lf 11007172644) (lf 1319057) (lf 1319057)) (node (lf 50032947060747) (lf 90167738662948) (lf 50032947060747) (lf 50032947060747)) (lf 3227907) (lf 7822320286348798918672)) (node (node (lf 12684992677) (lf 91268592222216) (lf 12684992677) (lf 12684992677)) (node (lf 64327135043605) (lf 909835984165224518) (lf 64327135043605) (lf 64327135043605)) (lf 3359031) (lf 9298113862040845713436))) (node (node (node (lf 774704907479523460) (lf 8855419042361449857082) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416622761) (lf 738668409717555214) (lf 12416622761) (lf 12416622761)) (lf 1056849) (lf 711647908310794256)) (node (node (lf 84628054252200188107210760) (lf 891801246435426318) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548449) (lf 111058862293012) (lf 1548449) (lf 1548449)) (lf 69827109511223) (lf 954865381221548067)) (node (node (lf 1324083581899038754) (lf 1318980) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 100344827939109294114947084) (lf 1062940778772856870) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3244303) (lf 7379508360984463310872)) (node (node (lf 855780697969049742) (lf 74774978641928) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122060287959190) (lf 127556905664586) (lf 122060287959190) (lf 122060287959190)) (lf 3260741) (lf 7822230222052832739358)))) (node (node (node (node (lf 10134610055) (lf 9371927861033094037534) (lf 10134610055) (lf 10134610055)) (node (lf 16174686377) (lf 76973732954124) (lf 16174686377) (lf 16174686377)) (node (lf 8255135819) (lf 15838691436) (lf 8255135819) (lf 8255135819)) (lf 3342675)) (node (node (lf 927837190414786694) (lf 10805583892) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8389107757) (lf 909805197973864462) (lf 8389107757) (lf 8389107757)) (lf 66528037642281) (lf 954848888546943004)) (node (node (lf 1946329101) (lf 10805198868) (lf 1946329101) (lf 1946329101)) (node (lf 12027664488512367419458) (lf 7305658333195195957270) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 69827243499579) (lf 1144031961552699427)) (node (node (lf 92919941079177) (lf 1318994) (lf 92919941079177) (lf 92919941079177)) (node (lf 999913480378728590) (lf 11141021734) (lf 999913480378728590) (lf 999913480378728590)) (lf 3244315) (lf 6641602571436743295004))) (node (node (node (lf 92919001391241) (lf 9150548926545760272430) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416622757) (lf 891789697536802828) (lf 12416622757) (lf 12416622757)) (lf 8389369885) (lf 3375473)) (node (node (lf 29139004497941) (lf 88519813808136) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309023) (lf 738672804676943892) (lf 4228309023) (lf 4228309023)) (lf 68727060930637) (lf 981871586225446942)) (node (node (lf 999887088878010510) (lf 1044923634303172630) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 57729259986953) (lf 129752439291926) (lf 57729259986953) (lf 57729259986953)) (lf 1056895) (lf 7379409277394614468624)) (node (node (lf 12483674284) (lf 630578720125583368) (lf 12483674284) (lf 12483674284)) (node (lf 14027432081) (lf 8187953220) (lf 14027432081) (lf 14027432081)) (lf 3375401) (lf 8043618171436002656284))) (node (node (node (lf 42332338626571) (lf 9150548930943806783542) (lf 42332338626571) (lf 42332338626571)) (node (lf 3825655861) (lf 891790796242714638) (lf 3825655861) (lf 3825655861)) (lf 8523603999) (lf 3309947)) (node (node (lf 118209782145171) (lf 88520082243596) (lf 118209782145171) (lf 118209782145171)) (node (lf 516153) (lf 108856349327380) (lf 516153) (lf 516153)) (lf 13577380161131920359472) (lf 1135002771930857507)) (node (node (lf 1315075283132653602) (lf 891803996489564198) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 99740291179273090748661770) (lf 909817292601770020) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3318163) (lf 6862891440528599253016)) (node (node (lf 15906349229) (lf 74774575874056) (lf 15906349229) (lf 15906349229)) (node (lf 1769685) (lf 108859436449862) (lf 1769685) (lf 1769685)) (lf 3391803) (lf 9298140883638609985564))) (node (node (node (lf 918828892453707908) (lf 8043744299713359953998) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16711622825) (lf 738668412133474318) (lf 16711622825) (lf 16711622825)) (lf 1827025) (lf 927820693310300176)) (node (node (lf 828750302635278472) (lf 1157552657113350158) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2105529) (lf 127551134302228) (lf 2105529) (lf 2105529)) (lf 1684412239320891446) (lf 1144016568389681187)) (node (node (lf 96218610196615) (lf 10805493828) (lf 96218610196615) (lf 96218610196615)) (node (lf 121509793849485) (lf 108862791794726) (lf 121509793849485) (lf 121509793849485)) (lf 3522833) (lf 7896107267041817853976)) (node (node (lf 3288719377) (lf 9127804936) (lf 3288719377) (lf 3288719377)) (node (lf 5973385241) (lf 1062960570922008650) (lf 5973385241) (lf 5973385241)) (lf 3211591) (lf 9150404802561591132190))))) (node (node (node (node (node (lf 1204357) (lf 8043618172535514284062) (lf 1204357) (lf 1204357)) (node (lf 3288670225) (lf 639588118403596300) (lf 3288670225) (lf 3288670225)) (node (lf 16711885015) (lf 111058862653514) (lf 16711885015) (lf 16711885015)) (lf 3244363)) (node (node (lf 43432789811215) (lf 9298122900026426048596) (lf 43432789811215) (lf 43432789811215)) (node (lf 1548475) (lf 891790796243107854) (lf 1548475) (lf 1548475)) (lf 2105565) (lf 1134986279256350736)) (node (node (lf 3959676957) (lf 141296774594574) (lf 3959676957) (lf 3959676957)) (node (lf 565315) (lf 999444) (lf 565315) (lf 565315)) (lf 140754200363192) (lf 1135019264605519907)) (node (node (lf 100067236438150) (lf 17248600134) (lf 100067236438150) (lf 100067236438150)) (node (lf 1062970472097464460) (lf 909818391979180070) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3211543) (lf 6862900449926877265948))) (node (node (node (lf 13356032135) (lf 8043618178033072422952) (lf 13356032135) (lf 13356032135)) (node (lf 1532085) (lf 90169349013516) (lf 1532085) (lf 1532085)) (lf 14765744330) (lf 3514795)) (node (node (lf 82208726765350394861289480) (lf 88519813005320) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16980091067) (lf 78073110872078) (lf 16980091067) (lf 16980091067)) (lf 136904835670185) (lf 1134992876326117404)) (node (node (lf 990895282853224588) (lf 10805477396) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 113812943986823) (lf 10066886678) (lf 113812943986823) (lf 113812943986823)) (lf 140754468831420) (lf 1135039055815114787)) (node (node (lf 128104447402121) (lf 17248878696) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436448841) (lf 13288128580) (lf 5436448841) (lf 5436448841)) (lf 3490077) (lf 7379481341585722294300))) (node (node (node (lf 7379454317793297612932) (lf 9298113875234985246772) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 65424633159703) (lf 909804098462236684) (lf 65424633159703) (lf 65424633159703)) (lf 14832804045) (lf 3277173)) (node (node (lf 1243039680132481045) (lf 738678858970333196) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819325111) (lf 909817289648668692) (lf 12819325111) (lf 12819325111)) (lf 13429788191944845393964) (lf 981877083783626787)) (node (node (lf 270367) (lf 141297311449110) (lf 270367) (lf 270367)) (node (lf 128107668906121) (lf 7453232293481722200100) (lf 128107668906121) (lf 128107668906121)) (lf 2105597) (lf 7379508356586416799760)) (node (node (lf 59926403915789) (lf 74772293779464) (lf 59926403915789) (lf 59926403915789)) (node (lf 1522263958689046594) (lf 950340) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 3506477) (lf 7527172387765978988572))) (node (node (node (lf 42334217805837) (lf 8043699252721969889338) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825541145) (lf 78073244581902) (lf 3825541145) (lf 3825541145)) (lf 14967038159) (lf 3539325)) (node (node (lf 7896026202252887867526) (lf 738668406630522894) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564861) (lf 909835981346619412) (lf 1564861) (lf 1564861)) (lf 9445818463007429755056) (lf 1135006070465789987)) (node (node (lf 99517145063557) (lf 17248337958) (lf 99517145063557) (lf 99517145063557)) (node (lf 14631403723) (lf 129753378816036) (lf 14631403723) (lf 14631403723)) (lf 3514795) (lf 7379409281792660979736)) (node (node (lf 11142112670088899641358) (lf 111059801817096) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 65427317907539) (lf 13288521798) (lf 65427317907539) (lf 65427317907539)) (lf 3473729) (lf 7379454321087469649950)))) (node (node (node (node (lf 11074084997) (lf 9371783745845017919518) (lf 11074084997) (lf 11074084997)) (node (lf 11879702697) (lf 76970377510924) (lf 11879702697) (lf 11879702697)) (node (lf 14564270233) (lf 129750157590610) (lf 14564270233) (lf 14564270233)) (lf 3490125)) (node (node (lf 9961593097067841052682) (lf 9298276022413756923988) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4094124077) (lf 108861181181966) (lf 4094124077) (lf 4094124077)) (lf 1777825) (lf 954846689523687448)) (node (node (lf 3959676939) (lf 141298250317844) (lf 3959676939) (lf 3959676939)) (node (lf 46734412161093) (lf 7453223278585886048278) (lf 46734412161093) (lf 46734412161093)) (lf 69827377979499) (lf 963886874261880867)) (node (node (lf 57727112241161) (lf 111061479604298) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322848423588720590862) (lf 11140743206) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 3375385) (lf 8855148809891132719132))) (node (node (node (lf 40134926016521) (lf 9298113868637915480104) (lf 40134926016521) (lf 40134926016521)) (node (lf 1499283) (lf 747674511742386188) (lf 1499283) (lf 1499283)) (lf 6241869901) (lf 3228003)) (node (node (lf 79724190736521) (lf 747686057956655112) (lf 79724190736521) (lf 79724190736521)) (node (lf 12684992669) (lf 1062927585573175310) (lf 12684992669) (lf 12684992669)) (lf 136355079848104) (lf 783713199668355102)) (node (node (lf 6375596055) (lf 738672810918182934) (lf 6375596055) (lf 6375596055)) (node (lf 113263121064070) (lf 108861718052886) (lf 113263121064070) (lf 113263121064070)) (lf 2089087) (lf 7379382255796850196496)) (node (node (lf 128104447385737) (lf 2105462) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965201) (lf 13556596804) (lf 7583965201) (lf 7583965201)) (lf 3309861) (lf 8043591149838238384156))) (node (node (node (lf 106507) (lf 9297996782744185028662) (lf 106507) (lf 106507)) (node (lf 12416639127) (lf 76973599244300) (lf 12416639127) (lf 12416639127)) (lf 16980353181) (lf 3309943)) (node (node (lf 47830836387863) (lf 747674512614801420) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292335) (lf 90168141053972) (lf 12819292335) (lf 12819292335)) (lf 139104127393965) (lf 963864884028997667)) (node (node (lf 1319071) (lf 891802896977936420) (lf 1319071) (lf 1319071)) (node (lf 1044953874766045320) (lf 747687706284572708) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 3187075) (lf 7379535378184181071888)) (node (node (lf 11879686309) (lf 6125057697579801018376) (lf 11879686309) (lf 11879686309)) (node (lf 64327135158341) (lf 8188248132) (lf 64327135158341) (lf 64327135158341)) (lf 3457327) (lf 8043708243428550230044))) (node (node (node (lf 112711552868493) (lf 8043744288718243676218) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639145) (lf 82472901722126) (lf 12416639145) (lf 12416639145)) (lf 14966972575) (lf 3506559)) (node (node (lf 13745439023113) (lf 747675612126429198) (lf 13745439023113) (lf 13745439023113)) (node (lf 2105535) (lf 108859839004692) (lf 2105535) (lf 2105535)) (lf 68727329169461) (lf 981884780365135907)) (node (node (lf 98967590576260) (lf 111059332055108) (lf 98967590576260) (lf 98967590576260)) (node (lf 42336231399437) (lf 90168141709348) (lf 42336231399437) (lf 42336231399437)) (lf 3244301) (lf 6641602569237720039448)) (node (node (lf 12819226791) (lf 9127477256) (lf 12819226791) (lf 12819226791)) (node (lf 65426780905495) (lf 1062960569982271562) (lf 65426780905495) (lf 65426780905495)) (lf 3178821) (lf 8043555122140730982430)))) (node (node (node (node (lf 10134560903) (lf 8855419026968287068190) (lf 10134560903) (lf 10134560903)) (node (lf 11879686289) (lf 1044912086343385100) (lf 11879686289) (lf 11879686289)) (node (lf 67626072694859) (lf 7919796306) (lf 67626072694859) (lf 67626072694859)) (lf 3227987)) (node (node (lf 113811198828687) (lf 9372081032898448162936) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094074909) (lf 8707773007988211138574) (lf 4094074909) (lf 4094074909)) (lf 876579) (lf 711654505380560924)) (node (node (lf 1270064574955225098) (lf 17247535124) (lf 1270064574955225098) (lf 1270064574955225098)) (node (lf 1459212463857246274) (lf 738672810045767702) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 68727731871803) (lf 1144030862041055267)) (node (node (lf 89464347826477860678582308) (lf 111061479882826) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 113813078204559) (lf 129753513033766) (lf 113813078204559) (lf 113813078204559)) (lf 3490073) (lf 6862945485923151052828))) (node (node (node (lf 110510650499207) (lf 7379508373079091216430) (lf 110510650499207) (lf 110510650499207)) (node (lf 64324987297813) (lf 76971317428236) (lf 64324987297813) (lf 64324987297813)) (lf 6241820701) (lf 3211625)) (node (node (lf 7674638256168252850312) (lf 1044923633363648520) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341791) (lf 78073245368334) (lf 4228341791) (lf 4228341791)) (lf 8255266891) (lf 927828389891694622)) (node (node (lf 34636696838159) (lf 891801246972297238) (lf 34636696838159) (lf 34636696838159)) (node (lf 44535120453701) (lf 909809596020375574) (lf 44535120453701) (lf 44535120453701)) (lf 17181958334) (lf 7379400270195359711248)) (node (node (lf 8560118009301034123400) (lf 17247944820) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027448465) (lf 129749620506692) (lf 14027448465) (lf 14027448465)) (lf 3260711) (lf 7379535384781250838556))) (node (node (node (lf 614411) (lf 9371900852629469298742) (lf 614411) (lf 614411)) (node (lf 105015642742935) (lf 9396207628) (lf 105015642742935) (lf 105015642742935)) (lf 6376087583) (lf 3162491)) (node (node (lf 1252047979033067543) (lf 1044923633632083980) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 17114325167) (lf 91267250044948) (lf 17114325167) (lf 17114325167)) (lf 1135039063399170220) (lf 927837185984806947)) (node (node (lf 303139) (lf 17248321572) (lf 303139) (lf 303139)) (node (lf 58829040082955) (lf 891802891676336164) (lf 58829040082955) (lf 58829040082955)) (lf 3252619) (lf 5829873772398985314328)) (node (node (lf 11611185293) (lf 891787497708224520) (lf 11611185293) (lf 11611185293)) (node (lf 14765719765) (lf 909835984299442246) (lf 14765719765) (lf 14765719765)) (lf 3408183) (lf 8043744272225569259548))) (node (node (node (lf 918820095555379332) (lf 9150566947541339553850) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416622745) (lf 8707601871202370748430) (lf 12416622745) (lf 12416622745)) (lf 106390194915959185433296928) (lf 774698303698001936)) (node (node (lf 84628054252200188107194376) (lf 909815644944941070) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105533) (lf 129749620506644) (lf 2105533) (lf 2105533)) (lf 66528440148023) (lf 981886979388424227)) (node (node (lf 1324087979945549858) (lf 2105412) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 130306155323595) (lf 11140628518) (lf 130306155323595) (lf 130306155323595)) (lf 3440913) (lf 7379535382582227583000)) (node (node (lf 1450033) (lf 129751499767816) (lf 1450033) (lf 1450033)) (node (lf 118761685827734) (lf 1044946172009840714) (lf 118761685827734) (lf 118761685827734)) (lf 3293509) (lf 6863008537417445982238)))) (node (node (node (node (lf 11208351879) (lf 7379508369780556333096) (lf 11208351879) (lf 11208351879)) (node (lf 16174686353) (lf 76974001389580) (lf 16174686353) (lf 16174686353)) (node (lf 122060556427466) (lf 966772) (lf 122060556427466) (lf 122060556427466)) (lf 3318163)) (node (node (lf 927837191354318991) (lf 10805583988) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107741) (lf 909805198242299918) (lf 8389107741) (lf 8389107741)) (lf 1621361843598065704) (lf 963856087935901724)) (node (node (lf 4093878285) (lf 17247649812) (lf 4093878285) (lf 4093878285)) (node (lf 1468216364308684866) (lf 7453232285785140805654) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 13946297033705294348346) (lf 1080983764853276707)) (node (node (lf 128104447402149) (lf 2105426) (lf 128104447402149) (lf 128104447402149)) (node (lf 999913480378695822) (lf 11141070886) (lf 999913480378695822) (lf 999913480378695822)) (lf 3277083) (lf 6862963500321660567580))) (node (node (node (lf 110512261243017) (lf 9371909855430677545006) (lf 110512261243017) (lf 110512261243017)) (node (lf 12685058213) (lf 108861046964236) (lf 12685058213) (lf 12685058213)) (lf 14832853205) (lf 3457393)) (node (node (lf 46731190542357) (lf 141296371941384) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341879) (lf 747680004065902612) (lf 8523341879) (lf 8523341879)) (lf 68727060930605) (lf 1116979577059827742)) (node (node (lf 999903581619609750) (lf 1157552657650221078) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 57729259970569) (lf 10067279894) (lf 57729259970569) (lf 57729259970569)) (lf 1056893) (lf 8043492064049366286352)) (node (node (lf 1425580) (lf 76974940848136) (lf 1425580) (lf 1425580)) (node (lf 16174948553) (lf 15570108484) (lf 16174948553) (lf 16174948553)) (lf 3424553) (lf 8855274910680699322396))) (node (node (node (lf 42333143932939) (lf 9298140897932261146678) (lf 42333143932939) (lf 42333143932939)) (node (lf 3825655849) (lf 909805195020632078) (lf 3825655849) (lf 3825655849)) (lf 14967070935) (lf 3391869)) (node (node (lf 118209782210711) (lf 88520082276364) (lf 118209782210711) (lf 118209782210711)) (node (lf 499769) (lf 111055641018388) (lf 499769) (lf 499769)) (lf 111225898279994892218925104) (lf 954862082686615587)) (node (node (lf 1315079681179164706) (lf 909818394999078950) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 99740291233316286277107722) (lf 909817292870205476) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 3326211) (lf 7379400274593406222360)) (node (node (lf 15906218125) (lf 74774710091784) (lf 15906218125) (lf 15906218125)) (node (lf 1802453) (lf 108859839103046) (lf 1802453) (lf 1802453)) (lf 3350935) (lf 9371927859933582409756))) (node (node (node (lf 1171471) (lf 9150548944137946316878) (lf 1171471) (lf 1171471)) (node (lf 16711622809) (lf 738668412401909774) (lf 16711622809) (lf 16711622809)) (lf 2105567) (lf 954842291477176336)) (node (node (lf 972878685320454294) (lf 1062938032275816462) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1450145) (lf 15838576660) (lf 1450145) (lf 1450145)) (lf 2039929) (lf 981894675969933347)) (node (node (lf 100617059360903) (lf 108862456348742) (lf 100617059360903) (lf 100617059360903)) (node (lf 130305886871693) (lf 891803993603883046) (lf 130305886871693) (lf 130305886871693)) (lf 3178773) (lf 8043699234030272217112)) (node (node (lf 7583703087) (lf 74774978936840) (lf 7583703087) (lf 7583703087)) (node (lf 5973286937) (lf 13556940874) (lf 5973286937) (lf 5973286937)) (lf 3293511) (lf 7379535385880762466334))))))
set_option maxRecDepth 524288 in
private def p19611 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x240a181c30308fe121c1cd885f88460da21cdc38b10fe26d2181c49108fe0e6c42f888510a20c0c23f82ef04aa04fa428c1f1003e02823fec7fd0a921514428485d8046217244ac1df0381224e01180ea910b07c400f8186910707c400f822d030d21ce0fa81be90bf217c43947f987de0c8a3a5c7f9010e1d2a025c05300951ff62a485450ffa221432c47fd89e613e442a474d8ffa021c3a6416182ae0582428c8511105217e42f89ae910313cc4d7483b8a96152441d487d8e9602143fc487188fe124403f839f136a261c4ca885f071a21c242fc98707d2267a18fc309063d20d620d897a8aeb20d42ba85470cb220d4289885e90e70c244b3899f185226540ac83cb00ae1562438c5470a8a2204441851110f9213e2a38545109e15d4439851110e121fe4d78c55133d213e2a38545109e21ba428c85109ea21fa42ec25501d5216e1848c2e907f18c41e545b58b6a05da41dc85b1046127442e48398a92151441d883f09ea13cc41c483f8a8a152441d865909ee20fa427c8930a26225231ac635093120d62a38659109a144442745758a3a145c09245559066144c41a409182b23172025c12b0122000c2aa85748093012c0028048908300b41018061191920f610b80b48a77118c29d483b9076210441e48918786087c05b484b856614aa1dcc3b90882125226ec54309b91f861e080b48fbf151c13c85088253054409447c581d6039400b827702051e0e14f85228b77000c2dd81148af309ac20084770af203ca2bdc0171905049617b82fd090e123418185450a8e1f14092878307c215ec44b889102521f840618c951095049644b85470a8a04922bdc5470a8a15ec64587de8af70034008857a8fbf1f842a38545091a121c1f08891112e02fc3ef48978a8e15142468487112d245e0f881c28af7151c2a28303091a121c17e82f70482040c2bd83e110961e0c49480c111211f162a38545091a121c3e2889792520f8448b8891079e247a3e2c5470a8a0c0c17e848d02061e0c2438c8b0f89174e05f84370ba515ee2a385450a92225c246848705fa0bdc12083e1109613b444840378c4e15ea01ac54b0a920c0c2488301016e00dc01a84b090f7082c1d780a88fbf18643c141258606123424382f7024a1f163f080bf07b222422d3c6270b4d1e5643d87df0f8a044c3ca487b992e203c084887a99330e5c1b44c6198c2137a64bc10d020e207264ac619001e0902325c14b087a02f432545c18c8217022e9c14b0ba5324e17280f50bca164e3298592992317941724c8f86020bbc0be81f4991b052c07b80ad0aef164c32985768bab19ac2ea45978c4e165a616c01f0015192e14f81208a4b13ac292462188ee15e62c986530c4115962b285788b5319ac2d445d381ee168c090457d8cb6192a2b4c5690af90c6e18d8c2d0931158e2b185d30475322e181848705ee0492315c62b0931168e2d186610b2118fe2b2863e8c0719043014c898022002a643c035001532160078c30835f06bc0b54619891a0c0c17e80ff0c32320e05d800a934700940054991986e17ea4bdc41d1321218e10583af09bd149614c85248ca30a7c21e85030a4a194432fc6610cbd21862d785f78c3e17da42bc163048119662a2854910c2151c431848d090e0f5c42b84e9134619644bd45998ad2166232cc3d1125117be24c85ef0cb218aa30cc48d06060bf407f80170205156600186190c761562640c5b30ad719642b54c7f846e0582286c4a30a1931f610a816303651e9663e8293051e1e9263ec79f053a1f0a63dc2ab18f305440924c77859e31d60bd825898e7102c1ed44e78a96139a487c90f121a0c122f1c5e305c931c663882e498db0c9c00546258ad218a22e1c6610b85049e15a8c6c80e705442268073024d159e2b3862508ed183e313860e98e31784334c66b0cd1161e32d858698db0a3412e82e518da08e2637c6610ba531b62e986610bc51676326859c9193129c28648c79192231c1824c6b8552085418240fd82a603f209dc14f0275244e4888913060914b6225852c881f053c0a987628203054c207810098d3054c0804c67829e0b2c09d4c658c0e185a29ac64d0ae9116e29e845b0a69318e29e853498c30b9431f86410bcd317e0eb80748c73196431c4c5d8b6a05d2316c62d093116de2db85898c76162262dc48708fe108a62ac41b18ad17fe30f85fe8bfb005404d45bb8aaa16722b0c5610b75154e2a983090bfa0c8a2cdc30d18a915ce095811b0122166c32d857298b315640014c57861a0fa462ac3230796314e2fe865b0c29181e326860698a3013c627c3170a9f17bc2a7854d8a9a000a2d8c5610b610f2618683c8989b30dc3094c33800630cc0b0457f8cb215fa625c04f023a0462624c0170015186e30f861a8c6318c424c4c4789320f24318c631188b18ec30c45b5893216d432d862c988704740644c418c6212622d6c6590b5930fe18584b50aad15563268554987b02bc00a809c908313e4420488589ee2212613cc2706c130ee010800a8aaf0d7c3038557187315540014c27984e181a61bc6590bdd157624c86330ab715742ad8002986b02ec00e800a986716b432c854c986300540054c2f864617f42a985518aa2000a616c62d1857196c2fe4c29932a10644cf4c278aae18be3178498984b196c2da417982b205e21e2c30d0789) (ReplayFast.packedGroup 6 0x12ae3c287ef021a1fb220fc1570bdd0d6e0ac85b4806b249401a89aa86530c2c317860718823114194835a806b121c23f841f106a267c4ca84b70a8e00d43918521135900d61818035132a0c2c620862f188a181c1e583e306660e2c671835a86570c2c6234329871633941994035860600d40138966806b152c2a4832b095612a4181802500420c9c1948035191e26bc17e82ef02e2096423f81430ffa20e44a28903048e196443e432b860605c44ca8491091a11fc18082fd05de009400d802118d2050c05b81b706560cd4193832904b21d2c27b88e5114a241c0c782470fc6208c067876a89ef0bf4177817104b213dc41d86c9031e22fc12388aa8d931fa441680870e8513de17e82ef02e209642468c69061624942a4874d0ec625044558949096a063c27b86c88ec7091c06980d1117e063c3b1474d8a96152432c88531042127442a46598cb21524440874c8e970bf4177817104b211fc0a1854906020bdc47e893d13521ff412386590e9613cc3a6432b804a123423f83f5004211fc248839d06551f7643c81070fb9332612a80e0908f003442349a788320f224bbc05706c1223e01381848d931b24664488d8bee0c52417c54b0a92151c4bb89ad134e0f3c290888d111e12744174cf388460d9a678c1e5037d33be0118182907f0fb441f457380a615ca407c511101d19ae120866a99db0e241b3431b89e60c6a675c027066133a60eb801102d5339e00c800f033a011a66fc00f19bd33961f183ca994324944d544c79942131a671c36d12ed33860c6817499bf06740b54cdd846e057a66dc30b0aad3366246847f01760fd2665c1571995335e629832298ef31dc1b444fb8a0213ea66ac3971989334e1b5831299a332ac18a4ccf879e0f12666c1df037d332e2f7831492af105c1e54069809a01a2492c5470a9613444bb84d3038a0dac4d6899f079e0c5c2fc85b103b2255c44b89248707077c1c14cc98c5a179c24f4cc7833a330a662c37f06c9330e00c818299830ce42fdc31f193a17ea65fc21309c532f6013818691e70b540a048f191e223cc24a49878142026c10880b8927f07944c3493d927e24f41824cbb8cbe178a65cc24702ed32de2378140996b0aa41068304942b28541ea8a4e86bb0c2c1ae4ad7879e2b5a10cc21909c5320e1f68c8299670fa41904cb1876a0cba638cc710a65191e19f86469253181c1af464192521902657c413079132b61e38cab866a32a61f1833086bb30e464d860706b9329e1398508994b0c4c430815c99470ce4189460383ca05e21aec33506b90d0e1a186030abd328631c862a993f16b463f4c9d986e0c4a64dc54f0625325e0d28251030932561da84e2991b0d8463283c899170f4c1e34c83848e03622b8c5710bf131fe0c5815c98fb091c0bc4c7b8b560b9263bc413079531ae27e84fb0a7a0afc337c66f0a651986330849898a7314c1e34c5f81de317606b858918b130fe1c6885a985f0cec1904b5587d20fb4586435d86ba0cba562c3cf07a62b12565cb5507a22b2a614c36d07a20c5a4c3c243030d25ee0c4815c92530f8c1c58332923f1064197833107160f8c1b08c650c8115be1e8865280d3028c61c856f00d1232611a81c502dd19be2b3866e90830c34001478386da0c5a1aec38b06b9198630d83c68cb731941af4653878e194662683168c9b006c021464786da0c4a320c419079518ee26d86378c7e157a319c3ad108115e60a585788c5314fc328462784de31da2e9c3fd0ba5188e29f87828a4b1504292450d8a92143230fc27518d518462a488c8862f0c1c18b45038a82140a090c149024114c629e85308a6714f429940a7829a029a188c30706210c56183831486270c1c189415d82ae057218ec30906390c86184832082bf055c0af40ad829a02b2054c14d0151137e2a184de81ef052c07b40f3829603ca07ac14b01e9148e29f852286bb0c2c1ae435f86160d7a1adc30b06b50d86185836089b7150c26d45df8c4e18422d5c6270b55000e2ef80028b1b177c2c645858bbe16122b8c5df0ae1168630f85a08b17187c2c545838c3e160a306c6410c19173e32085ce8b8b19042e245d98ca617622eec6610bb917a631d86468b3f18ec2cf45818c7616022b7c64d0add179e32d86368adb196c2b644998c66126223bc62908ed157e311847685cb17a417245458bce0b92001c55f00050f1e18683c687970c341e540ab829a02aa0bbc15902ed05ce0ac817282eb05640ba432386120c8a09cc147027114ee2a2853a9097151c425483d82aa20f23f0c1550fc121ee0a6887a90c7150c431489782ae31fa448c27518f921fe0088c5e8a5b151c29640b982aa02e2059c155016502de0aa80b6816b055405a412382a2048a0a1c14f028504fe0a7813e89cb152c27244e38a96138a270c54b09c1040e0a9810281ff054c07f450b8a92142a284c5490a11141e2a48506827b053c09e4141829e050229cc5450a7114de2a285368a57151c29545298a8e14a2293c5470a4d21c60aa88908c4b111463d4073855e01ca2f2c2e50bca16fe32985be8bd70b9423b86250bd517862f082e48bdb0b942f685ea908f02bc03c466b8a8e26d44ab89ab12ee26b4492852107aa08dc42345c980ae0db461f439b8cd61722181c98708fe1244181839f090e217c243847f083e12341f889af10e2)) (q (ReplayFast.packedGroup 6 0x3bc41c405f8f3204143f3405d82aa054402e805f0e6d33d619f8339116533b61388184936b0edc4da4ce784ea09b40c24ce5802207840b74ce388360f2a66cc445025133261a2801b065d32d60958a5a8aef082c1d784dc87f309ac20080f50aee02aa1fbc3f908f60fda658c41b0791102e205840306613286114816e993f11142114c8f878e31366268314990b0e5c1b243bf877e32c42724405804e240c1998405069d31ce109861f077e240a12bc02304ae061a636c3eb078d16162c285f898d30edc62dc461073d1f862278c788daf00441bf81e100f11abe00c800f0d5e09dc0b646b783ae0702357c0410fc2339a33ec2d908e205022fdc33b0bf519e633c86b70d5e19d233cc6d70cf2023433e46d7810a1abc36b472783d606e43934c278382070c0ea81cf129307bc1824727833e06fc0e0872702d207bc1368948936f075c0df81c1091a1a124dac211012a02d24d7c3cf0f0926b6289851d0e4526ae0eb81d9071126a61b2899f86d20cbc19983b988be0ee24cac1d909b1259e23588f28d5f022404386ae927b12340fa46858022075c6748685127a05ba4a4c2a1060925060028911838206fc0b5816f12220a844a0494789a6187c0df493d854224f24a2c1c1037e2506164893d841e0c12495c44d025124962f88314922305bc13a816a920f003c0d5816c8d0b075c0088ce904ea05ba33bc6770d0e12fc3424903804e0cba1dfc3bf09c91cae007819d0e5523f629088e58daa1a9c03086868e5705ac154816c8e4f067c0b58705800a0612369c02706651b2e0ea81c0870f0a840e04385870e12141c244c189821c1436584bf0e0d130636984c1097a1b52369c6d309861c9a38dc6f109ea13cc37646f18de21c6c27c872a917f09ec07046fd8d52041c37e42a383860a8c0df48ab88da14e2452c2af0381222e0ab81590056099c2f2c5e5032922061e1821f10fb02d466684e2877310141dc48618d82144c361485f83be225403d8855854a31e2163c027030609bc0e182c7105f20bc0e1485385a2037c2358142909f07bc0dd483b83de070a417c1bf10470854151830490430f5418a47ef833e12ba352c6a500c21b4a3f6c3c90b0a18723f1c181058e070a3e1c1cf037d1a2600f87808ce7123c2408155029e05440a9815702b219cc003800901761f0c488894b126221fc466811d0d121a5c07780cf025622bc34f88ed00860fcc192809a8f87123c0a781510912054c0ab87dd0fc61fb43e1890d11d204ac34b868b017e0f6435c47ed925a1a6445447e38fba05540a881570fc624b448588e310fe208446247e38fba053c0a981570f8624343f788e88d3305540a980190fc519ce0aa815102b21fb443f8823105e1a6441c8673107622bc424c00f001520ee0aa81530fd21f8c4544839919a1fa4462467382aa05440ac80a30ce620b43f4811d121520b608e89108d331fb40a8815510fe208c417848f029e124c0a9815910722444466893111da20b408e80e3013600a43448673005a1a64192834a90731f7441ac7e911c520be0a8815510fe053c0a981590f862444466811d0d121a5c077812b10591f0e0a8815510fe054c3ee87c30fc7003c3f1482d82b223b464288ae904705540a7815102a605644118911119a047434486730d2e20b449880ef025622bc00a88ec905b001400e857b11da028c457482382aa054400f802300321f0c471890b118a22a4410c11d014619ca3e1c15102a61f0c46088a311c2047407786888f87053c0a8812b0d2e1f0c45087fd823a229a3e1c14f02a604ac34587c301de230a3f6c14f02a6055c0ac894b121a1fb400f8023003223a449688ad0fdf04ac077868a8fdb002c0ab890d02b2252c17d814f02a20bd417f82ed02a600143ee88e90fd224b409586970d16047407788c7001a22b23f4c14f02a633223f1c19d00811f760aa814f0f011f0e0aa814f0256028c33a47858ec60c5a3c0c1f101311dae1b583168ec731341e4474d866a01223a5c3eb0b351b260c58175193e16ca335c4d309aa0ab432cc44b0a51187e1da821309c9186626983bb87761392308c46b0279168e23383d68aeb0b2c232813e8a9f12dc20e83608a970c2c6134549817208440df44e188060fd2254c27d0c2107362e181cc892b0ac4267852a8923104407f40e98b4603ca072c0e5001203a2246c1bf05920702243c07d00ee085c05b4035806a32d21dcc035077111fe01a861e87af00d424a4305806a0c12181c3e906390c0627284e104260bf60e981be85df153c18a412586d60e2c1b24035933e00d418082ef024a0c0c1eb81f5037e121c23f842306ce19640e1823106d231b4246800b00360bf41ed854b0a9212a40db8ca1105e26d21ebc0350606121c23f839710bd0bde2098368824b0c0c0138035024a002c17b89250922121c23f842319d90bde492848d090e0bf417b801107ae19aa092ccd904620c0c01383310d9204944cf45478fba206a092c125000e26d42a3848718b61864117822918e6213c2ba84f91256106c3a546c9933e32844da85210176316c1188cd9136e1b244a3474b9116212406087808e8704243e146c987da213a32cc9250922121c03883888c9313c41e4861b0c91194e18a886102bd18be1c5831e8bdf0c1c2ae4035806a26d22dac3cf0ca5107e20f831689ef1f34409810710cd) (ReplayFast.packedGroup 6 0x2402040c081026d059e458894d0d92256a040c15502a20164247849312e2020403b8c85001a0d2c4bf80e9116902060aa815112e221fc4a8808103e225840b38173038a053c1b5836300e2026c6188021116a25fc122c33b0323062c652416782aa053c0a880070012059c03b417382aa053c0a8807500f600140b3c363013504de02b899281d30cec01940a79152062c49640838a42131a040c155029e054404c809f000a0d8c03b4033891e05540a8848902a600cc39b872f010202fc640408182aa00cc0a9872f02a21cdc0b3800d00220bec17a82ff05da229c44e8915121e33fc0408755086e0ff407481550cf6053c39e81530e5e054439b8145020a020c053826703220a5c07980f18b263242074c2db05ba03a40904081800a0bec0b382f505da0bfc008890f001a229c01989150102062c489819102aa053c39e81530e5e03c444e867b02a21cdc0a28cff0eaa10dc0b980a7052e04842d382e5026e0bba0b9c151029e0554019873d020a1cda040c155029e1cf40a9872f019a1d2417a82fb05fe0bb44878741010606cc0bd80990e8a022c4704033800a001c0b38011001a00cc0b98245114e00ac17d814f02a20bfc0a987890f3206cc040817b01c21ecc066890a810305440a7878902aa026404087a6848b059c0068033114e05cc01582f505f6004417f82ed121e2454002814f048a1f9c0d9808302aa053c02982ef8f022382122c91505ea0bec17f82ed121e0414041c3070ce605540a8854d193616b41b5808302b905ce0b38033122a054c0a8875f029e1d9c08281070eee00140b983070ce605540dc807b06d6326a0b9c153029e1d9c0aa80990ee6020604288e08067054c0a780810ece05443af8167020a00140038011001a00cc0a981510ebe1a34339817301860bba0b9c2fb05ea054c1208774814f19cc2a685ad02aa054464d816106d6020e0e2807a8067054c34686731162253404180a7126615342b580330312062c4ad81850486317c1f1833112d60fbc4be40a782a605443af814f01c233fc3bd80c304421dd2041c153029e1d9c0a8875f020e1dda040c167001a00440038005010222c4077802b12661fa424782fb02a2122417f81b30f3202fc4144081800a001c0b38011001a05cc0a78153010200ac27080bf062a17c461280a711520384121856d010609140bc88ae814f059c0028007002200340b980810056029c457856d048b05540a780530ca5029e2708005000e059c008800d02e602f405f83150bf216c40b0829b0be2309404082070056099c2b6808300a622640a280a7006e0b941228178810705540a781e50106026445144e1800a001c0b38011001a0204015817309c2123c0a884890e8e08843d680c107b21f223a3c14f02a21e243db810f0ad9194e3c088a28adb0c1c339815502a2000c2a68c9b0bf216b41b5831500f603040e2816089c305440a7878902a603843d980cd1151020618381730ce60bec0a7815105fe054c329877d0f121e640d984e102f603843d980cd0a9a020444288e289c305440a7878902aa02643d38085114603bc41a417385f605540a7815105fe054c45680ef005624b407081730f121e640d9817b013213843d3417382a6053c45680ef125a038401582fb02aa0bfc05e8173103e1fcc0d9817b013220dc270c08511d105ce0a9814f01c20bec17f87e9044206cc41281070fcd059e17d8155029e054417a82ff05da234427081730e7a1e243b687e7118602f432987f302ce231a0b9c4e111a20c1c33982fb02aa054417a82ff05da230c0b981070e6e22343b688a1021e003c46e854c82e7230c270815502a205cc39b874f0ada02f43a482210e8d05ce46184e111a20bec17a82ff05da33f43b68839119a211467d888d048622840b9800f0b6623763be88c6907313843b688c311a20bec0aa82f505fe0bb40a9883911421a6402488c70ca633e40bd8cfa907305c44618cf709c11df661b85ad062a03040af476d82aa054c0c4802b00922282270c15302a21d7c4228171000e001424087e9107223743be84e10ed91df60a9877d06620fbc469476d82a623443bd8d01118515b64228005048615b40c481848adb00140038153029e090c07088c50eda21144688d03033a059c45088c301de00cc3ba856d01862492681c153029e211446883070ce60bec0aa82f505fe0bb446388c30ca61cbc3b38cff0ef6030c0af85af0ab6020468188c08ca702fc05e86529a0700143ee476d829e054c3f380cd0ed9211642288c299fb00140aa814f19f92116422815311a233fc3bd8d0187aa236a67fc48f09120f62422c84502aa054c02488a1091e122405f8cff005620a61ec882899ff123c0aa848919030f843aa4845919a001c002814f02a6230c422824301c2231412388dc908b06240028155029e054c422872f0ece320467ec1e5010a02644604c8191a20bec17a82ff05da3204450800f118e05cc2dc85b30bee16b418a80c302bd32060198c8102e521160c488d1091e0bec17a848905fe0bb405f80bd0ca6231c0b383d91089223601488d105f605540a882ff02a61cdc3af802b0f3233e40f28cfb048605ec0d988cd02ce05cc46187ad0b7203044464cfb82a605443af814f0f12001c00280e10f6603344624cf982a2053c3c481550e6e001404c87a7010a230267bc007000a))) (q (q (ReplayFast.packedGroup 6 0x3c40798107029e1fac408812f0972124c17f84db0c76073625284e4823f05540a780f3020e1cfc148812f097205441d583af09ee18ec26684ab00c20732079c1530ef20904253854102aa1d440a78807028a0bd4244811f10ea03cc39e411f829e201c240815105da047c16281218a721e5208fc1530ef2090425384010242047c14f81550ea204bc0a2849305fe0e7424d84e4873b150425c86290a0621e432a84cb0bda080c41942418242047c14f81550ea2054c3bc812f0972123c17d81450df2227c285849b0e6e21d428684a1104e012401588ba8243054c3bc826b094e09843468596823f0bd4244873d023e0904253411f82aa1d4409088330406047c43a853f053e054c3bc848f05f6051428586f90a1a1284413886504ce17f41724241891e122427483e110d904860aa8751091e0bec17a81210a8e0904103820b104e21d428684a709d6215c42142418242151c21e81550ea2053c403812f09721204249811f10ea133443383ab00c609042b2860d01520dd403f8087073909060aa8751025e04842a3811f10ea1334433806302a61de417d82f50b4a192c1208842823f10f429f81550ea2054c3bc814f100e04bc25c848f05f605140a880f3075e129c28586f90936218c32186450c7e00dc08f8827095215dc432879507fe11742af4121853e05543a881530ef204bc26584cf10ea219c031843b0e8216940908743017a210a3a1c12f05f60bd4120474182aa1d441d7820b025e12e431f84da873b0d441ce8868853f0bd4244829f0e7b14a443c473784160ebc630472f82a2055439c87bd025e080c10587a3099618ea31bc3af0c6e218a31dc14f02a21f6408388168bd7053c0a8879b020e1faa08fc02b04ce02b408f85ec894f129c43b4547829e05442a3459983b206f22bfcc430afe1532253c14f02a2129a2cbc14f02a221343fb81090f6109060ec82408af307640e0451784160ebc31d421986fe0d9a09ac3e919ad020e2598082826304c428b8513103904c6407880681ef16642b480f6825f08644d940f384161004135829f026204d4099812f05ca00dc2cb80f282630a7c21e83af0416100413585eb08ee04c4096856910f604742bc46f9829e201c0a882c50ce117f62cb803707fe17f233dc48f05f614222d3c14f02a219ea078c267040e00ac17280f1006e169a346c48f194d19ee15c86718aee1e522fec02d075a03de07b85a7823a02b2078c02b040e03c407b457789020bb429c421989020bb429c82188aab05540a7873b04162022279c14f02a2202c08487c089cf053c0a885a689bb053c0a881530eba04243b240f390f6047407944a78fb6041c40c431b829e05440a98769020e1d8210cc48905ea14ac0aa814f02a2124c3ca85fd0be21d4418d82030416155410c8874863705443de848905ea14ac43c843d053e053c403845d058a054c3bc81550ea214f40a2849305fe129c17285ed0ce2195463184dd10ea139c24d831b10ee128443283ad07fe17aa18dc1510f7a122417a852b10f210f4287814f100e11740a9877902aa1d4437c853d0ce60514279840110de159c28183ad074a1484432831b10d20c944c144dd828a17b432281530ef205543a8848f05f60ebc2bb85eb093610042858876894f053c403845d02a61de40aa87510a7a123c17d814504ce09ac41388770cf621d41d7850b0936129c26e88650c860ffc2b3467b89260bfc25184e68ca703341308c7b027117f60a781510a3a144c2a345f1829e054428885a78e8620322cdc3e91915102e20583d68adb030c18b456b888a31e22acc009065e0ccc19a83e3191d154e65a8abc89c32b1456544718ab20f2208bc59d022d10860f8818281bf037c235813e8173085c05c441f80a6000a1d8c15900050d861b3834d87620da219ec3b509c90b6e3058360848b11c429c417383e607b4182416787a20f22071c00d1861026e183841e80bf0c34623403380661224240842080bb154c30a40338136017c1b1805d0826059c027838b02aa053c0a881530b360f8c1f5803300ee231400e80bb01c500ce18c848f029e124c0a98005000e038c4628933001a0d2c454833b0065059e249848100be026c18c839e814f05540a786888137261402f8363190a0b6a02fc2db02aa053c04d801d003e027c0f2808105de0d941b5805d02a20914270805f10fe05cc0e2816719ea0c4c2f88c2b06420fac49880a70679017e16d82ef02aa053c04d8081069a007c02f44e1848a0b6c0aa814f0136007c04082ef06ca0dac1a6895d00be0bbc459815502a221fc0b9896b129e071467a8190848b0b6c0aa814f01360d3400f8963010222dc177898106ca0dac0a8805f10fe05cc4b98953038a091202dc3d1124100ce02d8032898f0f3c6268cce81cb0384072802507e110de027805311810d3602e834d06ca0dac209804f11b626bc468434d891e0bec284836506d60d340aa815110fe331424782fb029e124c17f82ef01021a241a581b309c612c21a6c05d08260d344bc892707a21e121a6c48900ba123c2408493082626bc02988f0867b24cc652892c810305540a785fc80bb02041fe405b82aa054402e875300b61f1a02fc04f119a234c46b848f05f6053c0a8849305fe22840db834d031e0cf402f43fd809e2362177c155029e0b7601083970135020604082db80a6) (ReplayFast.packedGroup 6 0xb2434243b182ae156a1d6c3ff0c650eae18483b0873b07bc3f1434f81721522163c2c719790cf60f587c286370c243fc42e5803e1082171c00719410b860ec894085bf015c2a742d1887a188a06fc2d101bd0b6616c8244853f09fc248426b859a14ea120c44b092907360118c968333113c4254145879e32cc1f48c5282670cfc18a4131830a061c0cd8199129104be13d80fe82430edc05a411f850e05ca087c42908f2109a07bc3d300bd03d6221852881e70a9c29440f1802207840b540ab82a2053c33880f301e202ac086814f02a60544089875704d610040aa87330a8204bc25c81450a3a115415c80f50f2610c414985230cca199c2b385ed07560ebc101878b0f1e133425540f581560ae407884550a3a03cc086814f02a60544089875704d605543998541025e051407a842f0f161324267878f0956082c1478c7081eb04bc07880ab021a044c07a82b908aa1474079814f02a605443ab84010a82051433740f582a205540a7873307560ebc3c584c90f1d02ae07880ab01ee04240a8842d19fe1eea055c15502a203c407b81090e6a02ac3df845701e613742008541025e12e40a285168157054407880f70212115c07984dd080215040978481029e0514176813101561e5c07a84770ace15a433281330f3e04843dc84c9023e043c27341338262054425c82fb05ea132c273852510ae1eaa090c15502a21cd42478493040601940568029005a1edc252834e823f04c425c8151099a13243d2852309cd03d607880f702120544055879702aa1cd41d687b7094a047a055c12f01e20424098815502a21cd422b80f309ba09ac20085410902053c0a282ed01560eac3dc84c909ce03d4087c511024103d6084815102aa1cd40a284dd08ae04c405583ab0f72132427384cd0f4a00ac10384b9021e148c09686630b2603d2098c151086210bc27384c90f7102ae0158207026211dc2b480aa821f05540a887350972051423983ab0f72133426487a509ce17b4333852281ef03cc07884dd04d604bc2478155029e0544244873b0f0e03dc3f2802b0aee09041d583af1002202426684ab053601842e9810e81ef053c0aa873b025e054407b8555040612ac2668801075615dc12040f781e2053c0a887870866055439d80f309ba09ac2008541025e12e40a285770f2a115407b87ff0266073412083ab075e0e94400880910061334264861f0956139c3f8829b0a460b0c65d424181e2053c0a88795039a11543c3843301e613742008541025e12e40a282f50912159c33286230a52139a0e6c2f5091214a42f84133829e055439d81450936129409940f7805a0eb407b8476826718dc404411f89260bfc27240f381e203cc086814f021219ec405410f87c22012079c0f10cf6053c0a884f302261e42078c48f05f605540a880f10f7a1ce4087820704161e6c31d80f30a1a129a079c0f1021e05443de81550e72082c31d811f040e1e6c0fe87a905c6053c3c681530ec20bec176840101e603d406580cd18ea1ed2079c0f1021e1cbc2a3815102aa1ce410187a3025e1ef4105863b099a1f3421c82e10972164432f80f30a4504c609581330c4203d208fc15102aa1ce4103879b02a61d8424982ff005a07343e5410f829e0544078878d02a61d840aa87390f7a0bec17a829f05ca04ac12082df051e0a343d187af023e129c200810f01ea00ac42b879a821f04bc0a880f1053e0b9403f814f0f1a055439c80850f5215dc3de8241051a1ebc08f84a7051e1e8c265863b0f2a043c0998131056e12e42c785950cd218fc1ce84df093a17aa120c14f02a203c4172878d0aee1e5429e812b0f7a0adc0a98761091e0bec0a2831b048210041358c928637043c0a880f1029e1e340aa87390f7a0adc0a98761028a00ac016879b0f960c6c253854104d60cf21cec15105fe0bb429884f50f6a05ec0fa410f82a203c40a7878d0f7a043c351867307390b960a880f10f7a053c3c6810f0d4619cc172839d8aee1e5428d855c85cb054407887bd029e1e3408781530ec2055439c86a30ce60b94014802b0f36156c2d7839d051e0a343d1815d0f5e22440b1891711d10e760a9815101e21d840aa873905ca00ac3cd802d0f960c6c253826b0a821ef40a7878d056e051419ec5e10cd2054407887bd029e1e3415b85770f2a1174299431b891e12a2172c48f05f609040a8815501e21ce4098814f0f1a054c3b0848f09020fe406580cf07ea1f5a14fc151053e03c42a3843519fe1f4a14fc547053e03ce24082ed029e05442a380f101e61ef214fc15101e21ef4149853f029e1e3415b81530ec204bc25c848f05f6051429186670bda09ac120c509094d04c60a880f10f7a053c3c682b702a61d840aa8739025e12e40a282ff08ea11cc1d583af074a13dc31d87cf099a13242a387a50262148c33385ed04ce09ac3cd84a709460cf2098c481029e054417680f38a260482078c0f3026209042d380f0848305540a780f3020e1cfc09781510a8614fc31d881b0992132c409807b00c6226a098c48105da14e40aa814f01e6041c39f820b0c7604bc0a882030956133440980630996151c098889511bd03c6079831b01e2100433d84a681e3053c0798107063603c4130826b0ff61a34253411f891e1f7a078c155029e03cc083873f05220c6c0a285450bc60b9431f85fd023e)) (q (ReplayFast.packedGroup 6 0x19cc163823111e60f74089c6b90dea044c0838711193e1a7226ec133087a088c188806b00120c1c20f8654880b162406c4223959201ae0998329087a088c20283d100d625944db8a2c880b04cc1948ad50447001c0048569044610141ca8472880b1014249865e88e708bc118847286230f443374133887a0ca409984dc80d7001c027806a826718940998009000e2b542b4822306da12d420c860d0a0618143048c37188a0c444e586470bd918960998af08ad31a643b041338ad22e141e88223180632c43098c370012001c4c98bf50ec204cc4f344dd887a00243128ac7096a0db426e4625887a0f4428b8b5a89bb19c42814329887a189426e83288edb0f442ac44dd801219a426e8159124626dc50c86450b0b0f3c58144dd82b21372035c585119201aa26ec3d1060e19143b68053000613723b6c901136e282a3b3c04f00a6282a188c00906210ca63128159087a002419487670ed312cc601476782b21da41e787670c8a246c4db8a128ed3056457983d10c8a265c4db8a448ecf056439a476583ae05ba312c62515911d8e2aa8332865312d41b683288a070db4281473587a200241838735093118960ac8763097210f42d383d100120c1c2f586690c4a29fa3b1c43d07a2145c0ac85eb16bd037606e81848aaf12d42ab42238012001c0cf8185044605b23b0c72b198e067466f818502da08341678ce70609155e00485568ebf339c01a443d887a2be2166c2cd0a711d764db81d70a8d1d5600487538fba07c4163475181762cea21ec43d0966305221ec43d16c21d16117823108af12242408456887b1d1400483070cd21d4421e81590ce626dc31f8a2907ba15c45c8443d860e189447c89b7087a19145034751969229d43a7c1590c491d2602b85ee8e8b1d143a3c4b3096a2fca3a2c00917e22d844ce855702b22e3c117c009045e0b8c0ea81308e87139c5ae474181762b0239dc3d1026621042fc451d87a215641c5873a84a3094428e4645860e191219fc33f084d1cfe0f2824319791cf605780788aaf015c2ab43df8bee186c1ef473b883225dc63281668e730c1c238473782ae17ba39ac4290bee3342254c18d09511cce0278a428e5f013c502406b86e6047403583168df316e40bb46a3819601fc09586a30d710f1609586b886230c4465583c48d5f002433446a388de04f2346c0af00ed1a161838c4e8b9310642e4467b8b3e046a194c419065119c62108605066a3272337c0090ccd19a61cb82ef1351199e30e85f90cc732b418a466187da10a232fc36907720d9232aca7912aa195232dc11107950ee61b1890307721b4a32acc85072e267a306c4b50c19140e02b85028ca70f4c1e4460d86da194a16dc057071a17cc16d45b587d616d22afc60d0abd194e02b84190cb60f3c4d3458586e61614621462f8c5e30f22b8c11d07aa1a72035c57100d5192e237813e8aff013c0ab82370afd19161b98c508c87013c001463f82460a9615288a48c770f441e78b008bdb0f442f6463787a20f3c50d4633989e000c1b5861d195e0d9a314c04f0ab50eae1ea823707551896029855c8c470ce430085f9063e0494651462189662f2a2fec18d0b5e16e4254c15d095233822f9c309083d1376627861d06d613740b345f1815e01d22f6c3cf15f917ae20d84b300bd17a6300861d099d174e21c8ac88b4f2d9c2598b6c82bf064c0af450d879e1432020c04300820cd40c48ca48b4b0ac429545698832015c25a836d0ad230a22d1c33b1041159619d83d10ac9165e1ea8c0e88e3106402b8470825f04bc02240c7846e0f5406385858b0a0c5a2cac4b31819164e2598be28b230fac191458f879e0f44575405d87d60174636443987a210e22bbc1df108d15a649485f28acf0f4419c8565862a26441f5832080f301d403c844d18f1155e1b6835c8aab0da41b2845f0882108a2a3c15102aa01d2154c2ab0552151c17982ab055202dc03a454f86ca1184211438785520e1a0e8c28903a1147e290851e8a93189403e454780fa0ef403a447586f211d2299c2a70fc114c61b483610b4514960118251117e0612291c019030914760d18184875712cc1d5451b842202da0e8c28703a207ac18241d1850e06fc0e883048a2f1e0c2fa8c45134d14363b183148a170c5c21983c88a0710641af44f782ae18d42d8818b18fe12a4048435587d210a2195c4990c6a17dc195831706aa2102279c5af19b913c61bf8cc5043211841cf8485076e217a23bc307093217dc02f841308ed13b621f844706cd139e02b800289bf24141ea88e088ab11542188aa688ab0f3c22a44dd88260d9a267c32309970e2c63b44c9837e07940ba44c3801a3122255c18b18fe05d4254c1c519e1129e00d83450661129620c80570aad128e305835e87bf0c5c1aa83c887bb0f7c24183dc893f0794666415f82be13b424f43ab82ae0c1c6208635013617a42d884f1098605821abc3ab0c690d4e1a9835708e1128625084b709662a5a250ca9f096a2aba24ac417096e017a248c4130bee11de3b5836688eb0df41eb44738912115e21180aa88ab0f54530443d94c20f54553443b88f6108a21cc36506d20dac2098784886b1874658443388260dac1b34431879e0f44532442f8296194a214c30d0cc1109e1838c9a8843015c48f440180aa30fa1ffc14d11150fe60ce86ae87c3) (q (ReplayFast.packedGroup 6 0x1cac34c819d19be073c1ba432b860e0caa1bac39d0609022e2c6856101150cde1f483c6865317e430e850a85a30ca45a64133860e190a086c4830875035e259851e80bb11ec1ec404782662c14023813300ba1814087810d01760fdc1e88307066e159c1f5856501ae301c168841b0e3104d61e8863280bb04cc582843907160f44099813500ba0cde0868be6826b1814099c133021a02ec1fb8307026a043c3a083ed066e1c6420d841915e90cde1f68b0719c61824318413587a204cc0878047021a02ec1fb8307026a0fa41e386150c2630ac61b8c2f062a0ce406b82d107ba1c3a168c3c70c3a17cc4f38bf51532069c172413587a20434183813507da0b4438c80d70607106c5ec42d187da10a4135cbe9044712dc5e9413587a204345958135126e145c0ab8b2d0cb62c32099c133008e043405d83f70e820b441118303160e0fb420d8c550e320e2c1b2844108461194428826b0d750c0e1e78b0907da338c62a861d07160da41b285f30882108c232885114c50b46099874107da0c1c1e386150c2630ac61b82230ff20e2c3b5836484d704ac5314223821a2ba2099c43907160f441a8810d01760fdc183822307d215bc1e3836b0c2a31141b38c2b08c20c0c2118337085613b422184450265088e111843907a20d4408680bb07ee0c1c5988939126a32c43098c37062e0c541b583a706ce1184211842b09da110c22282d119623114099826b07ce0f942af42d1926e055c34e8b0d023a26dc511426b9962185c2ce8c45083617ac6208375023a312c28a87d482671c3c44387d118820474099422388720f4408680bb07ee0fb42b7836b06ce1184211842b09da110c22288870fa20f4408680bb07ee1c3c2b783c70c2630dc18a83a706d60d9c1a8811d08ee04ce25d83750c1e1994168850f0a2a2224135886a82230fa46714047808e044458280bb158216141f683c70c2a309463e81e50462070a088cad5008f0f4408680bb07ee0c1c023813302b2044411184710aad088e0ac83d1021a0c1c111856518da0fac30e856f0852000c1b58353180e27a42f5841f009e2fec54e8577148d088e2388bd68223056408783d101760434088813507d21834214413596621254595411182b20f44183824707da0f1c30a861d0b0e30940018c8318fa07940e1822b02222162099c047021e0f4408680bb07ee0c1c09a813316fe2e241f580d6826b02ec023810f07a204341fb813507da0c1c1e880d7170904d608780bb164a088c58e8417096e0fa438c805e81af106438c8470808f10e41c583d10176043428e804717ce01745a0404787a202ec086804701ae04d459840d78836315c597404787a204340048007048e0fb402e83c70c2a184c2c38c25186e035c0bb831501da03bc0c48335008e278a28ec4390716043405d851d06d60d9c2098b210e962df228ec3d10ade0c5c2fa8c450a3a0fb46588b248a3b32c45d144e1984a16b425444dd8ad2156a239c1590623055c5a5410d801202ec27083d108e6043433484dd0eee0e54118838b07ba07040e181c503ca044c1838009062216c4334851d112e2cfc0258ab08a3b2c540258654821b1384087851d0462225431f83dd07a2152437a869d021a1c422a4c0bb09c211cc11881c1038a162418885b10eda0e2c0e181e507a20c1c025867b0e6a225c54d854915711cd653f8a730a93015c2a4467b817613842398231038207142c483110ac216c40e181e50eaa1cd433d88970e72300463e8b868e7312dc610467b89c202ec23982310eaa07040e28589062215840e181e507a201ac183874318fa11c433d4589862216c42c48897168a1dec59a458996361dec587447389c202ec03580090ab2162433484dd072a08c423983dd03861adc0f28b3d00d60e2c1e8830706221ce40ac86a315011ce60258003009e28222c4c5590a3a13822acc1d905c5147603586af0a3a2fe2270c30700121dcc11883dd038207643a085590cd2162426e815709c21a8c52d45598ee608c40e081d90e72125c0008157159e13842ac8ac68e732c0c57883cf0e711dee25b851c8c670c1c3194549896e15620f0c21906fe07842a48ce48c830edc10d80b68c53106430e860b0c8225da2c5c3070c5115a61f6858b0c3615a23bcc1df06fe1352328c3d1072e32141b4836b082619423bbc611027a0e5419946518ca2059a3bac0ef01ad1dce0358afe8cf719ec5c1476180ae014c54a46af97f212dc60e467b92be196c5a3467186ce02ac1bd83d68cdf2c1c304c4b715e1156630485588cc70f3c331465b800e07644884647879e017a286c41b0a19189620c8b8a8c1b2d0c25b8b328c13105c1c58c8c8c0b02ec5a0455781762cda281c5610b6212a223bc3d108ed01ae2ab806b02ae0c1c00480bb0a0619a411884dd03860e2c0f28b3b00962a92281c5570a0601ac0ab830707a21db418883970bd6107c55a45578aae2fc42ab850300d6055c1e885eb180517261e8850a8a072be40358157060e1d0428185898d5e08c426e81c3071607940258a628a07140c578455780d6055c2ab45698cb6320a202c0530256101462c450380d6055c2e444dd80121d8a21ec053025619ec62c432992d226dc518422381762c7a099c0bb1645022e6418c7d0116000a035c329026601ac5a54133826610f4004866904460f443b6839509ba) (ReplayFast.packedGroup 6 0x11fc18282af03b61a84032823302f629c40528a2480cb02ec09d81070d7900f60ab82e905e209ec13a826f0d261b8c11980bb02761af42a980bd01821a84388844918f100e601580370d06081c363802f00720ba40cd81f4807300dc34182030da207640ea802b03721bdc105871f005e19cc0ac8305184e0b5416b86bd197e325439284850e1a14ac04389ad150900de015802f0ce6056401b871f040a082436886c7007207540b1816503ae1b8c05a80b3090a11f401e857b03560674349813d060a04a435e82cf0d421bbc05e80cd157d00e601581b9005e19cc0ab803902f607bc23f86e3046602ec09d86bd0aa6019401e81a30d260c1405e82af0d41019605980b700da121424586a107b6030c3884039805e055c0ac8039016606cc448806d04f61b8c3508693017a2b0a01cc15702b229c401580390af62c2c09586bd05aa04ea01bc02f078602d401b889509c500de438802f078602d4006857b005619cc0ab8159050e0a240dc8c67060a1b4435e82010d8e00f413781a303561a4c37780cd161500ae36d802b03fe07f438f80750d0500ae36d80a3005e19cc0ab8159006e1a0c04486bd010a079c2e685bf0bb201941438289060a096c09c86ef04de09c436386930056065209cc25b02b2092412580d3019a1c64349827f0e4213d439284690599019636d8159014600dc34180890d7a02140f3839b029a00bc33986f7020e1a8409c81990e4614fc14985e104b601941824139855e06f2032c6db0146022435e8159006e1a0c04281e70dee041c35085cd0bb20e6c0a682e700ca1bbc09c86f703321c8c29f82930bc2098c13081cb8e420a7c34941998332113c44a812880cb1bdc36d80a3006e1a0c04486bd010a055c0ac82d304a61c945388a850b32041c03289ac81131b6c05180370d0602240e141398dde0564065824904c609843908693015310442844089814600bc3398159050e0a2463383050282032c12d824f08de1bbc38682490112176c2e781e681470b0c16087250cfa1af201bc6db02b200dc0f44075805e0f0c43e4037873618f401781bf006e02d4666806f03b61c0c440871f073618f41d484db097a149c3914037890a0e841de83c30e061c7c26d84b9097a1694391402f82ae056417581f705e601d436d802f0d06087c10b821b01461af409d85650cfa02ec677846f0e4a0da438682c3170a2a0c5a581e9071a00dc5be80111345028e36886db02ae056416081e90b9600dc2e18059199a072414e829b0e4601960cc86a0806f1c7c36881570b96170c01b86a1053607240e58067097212fc381852d0e4500de368815702521134227872309820a740e5402f80ea1b6c17981f702b200bc3638215043a1b4438f80a90d7a021416081e70ba200dc43d805900c20194350892b0e0500be17580a302760be4051802f031201d436d815702b21af4042813914e2330c4e0402f805600bc349413980ea1b6c0ac81f70d7a021416081e70736053417981cf0da20cf447781390dde097c1d285e082731b4403a86db02b207dc35e80850582079c1cd814d11de04e411086e3052a09942f0413980ea06ea051c18900ea1b6c17981f702ae0564677813914e2073c36880a90d7a23bc051413980ea1b6c04280a90d79028e1d280a2815301d436d82eb0cfa0504392845108de11ac1c7870d0e3202a435040a3819605340ac80850582079c05685d107361a4c2d585e10272097c22c86ef01b61c6203ac2eb00ea028c29c872484d3048c35040a385d601d410682110d06083c36382130e3e150c0a086bd058a1b4405180cb04d21a4c06683ff0dde0a5414783af0dc509a610682110d06083c36382130e3e150c0a686d105f20bcc0fb83a5005e0404134829f0e4104060ab81590bc900be014802f02021bfa051c45d058a1a0c0a686d105e607dc0ab8159074a116c37182650bc215142d485c10b8a04e40ca80a30391116e17986d103ee1a0c16280ad0d260e9417c845b0d4231e4091848300f20034081445b858a05340ab80610392170c2f1825f020e1bbc1d7c2210ded0e9614e829b04cf1c8c3f086a0815b055c0ac802b04ce0ffc0ca8295051e16f437186f70baa088412486ee80eb11ec23c82110d06084c38f83af041e1b1c10681eb05f20bcc0568c790d06055c0ac887f00ea00341d289ce815b11ec23c86d10d8e0be417981f702ae04a43508061053607242e38037015a00a41d2c02b02061a4a1c7c47905e631e2054c3a503ee055c0ac8089058607a42e885cf006e177c33680a9071e116c03083e90da2073c53a456585d605022abc21f016914c616782130609100e201853086bf01441b7835e8863106c21e408b87ce022c18381590aae10c22afc3d1159110c618381590ece000c21883288aaf0134001839d183e0fb412384048117282c183815914ae022c31b8328885f0af4217437580320dd22a4c1590e75139e18584e687ff081c1ff43f985f20fe2291c1591081094600b8250808b003405780150089147e008875c8a3b049418945179992129c1a281a708ce12bc28ac40707e9143e01387528a17069c29144bb8b0e18541e544778b1e32c2238c1d903821354269837b01e510ae1e883cf15e50f9e0108668874f0fa41d3843883c3001c0f043e590d61f440838814874f0e2c66b439d8c3a17e41e7850a86eb))))) (q (q (q (ReplayFast.packedGroup 6 0x154a0a1c12d027713bc27486e4827310fc21d83da825b1bd4289871681bf19cc06f81ef03d602240948304811308f4126808881bf056409186cb0d6e33641ee80de824f05641ee80df0247048c5b98b7907a62b42091c12315ae2b4a091c3d507a22e4206fc6b90d3a041c37a40a587a60f1201ec0610386007c33981f1014a048c093803d0d9605cc365852f0176001c08786b719b205b4137827d07ce0fdc38d80de807b00f40e14127803e070c03081f303e211cc36586b719b214ec37e86c28247070c0f88122814b07c4052812388e619cc365823d02e502960f681f303e2048c0528472824707cc11981f104b20bc423986b719b20f7408783e707ee056406f8b21173a2b545c783ed01fb0f4c1f240df87ee055c0ac82d116462b645c98b7f023a0fac34f40618386007c23282d500c207b4068803d014a04fa068c0bb027d02ce0878423015311041b240a58ce61b2c182823d049e08ca030c1c305aa01b400f846502860184051c67304aa008c0f5823319ce0292030c1c305aa07d410681c0805f11f423080b9013d00ae5bd852116e9007e03081c30056007c03086cb005e19cc0f881f302e608f413987210382076437186f702b214dc29387250e4626b42758ba0813b0264325809c80c308b4017401f88e600ac0f881c3005607c400f802f04aa0934129867302ae0a1c1828b1516d6018406f809900eb086c172406182ae1c641f68b60805f00ac442802f08e500f60ab815903e22d2a01cc289038500de00f8180805f1bbc015807f0ce6055c0ac802f047e08f40b986db057600dc0f385cd0b7e176401c86c704be06540cb8249049600a424d80cb01fa141c3498721019a01d201cc02b0ce608fc11e817302c606fa01bc1fb03f21b1c0b186d0805f1bbc015807f0ce6028c0178289007200dc34980610b9a00f436d8173037209ec0b4403d8ce605640f3803d03ee0c12030c0370d261bbc01780390dc609740ac85d90496018413f81390e4201d635e84f505b21c92030c6ef005e00e40ac86e304ba176412480cb006e1a4c14480a30ce60c140e78169035203f201bc6ef005e00e414486e304ba028c015807f0ce605640a5803702e60c1436d81f7039e079c368816907360a5410e85e10a861c7a01bc6ef005e00e4371825d005601fc0ab80370bb6175c2e78c6f007a1b6c0dc86d102d20a5413e823904761c8405e84eb0d4214cc391403d85f205640f381fb03fe07f4363871f0d0606b41e184e480730a2415f82bd0e4a091435e40378512056409c82490d7a032c068813f08d61c62017c0a30dc61bbc015867302b208cc044800703861adc0b6817303e6048c13d827d0a6e1a8434987210e4a02f427a8ad8805700e401e802b047e028a015c03d0dde00e401b802b005e19cc0ac80610dee0ad403a823d060a0b5416b86bd0e4a051c29e80a90d26098406680b3049102a629e81470dde1bdc15a815901521c8413184f5049602ce2ea85e1020e0a4c1334075807a1bbc03086f7056a00e401b867302ae1b8c119825d0cb602ec35b852702461c8c350853f0292049c05680bd0395018601c802b005e19cc14481b9060a08f40b4819b04f61a4c017867305120c1401c802b037208f40b481ab0dc61b440ac83e101661a0c09186a100c202f4506403d807a08b437b403d805e00ac1678673007204a418282730e421504127803d0d7a0adc03a4129850e1b2a051c28703aa0b8c11940898ce608bc11940758d7a051c01582cf007200dc0178673060a096c11e82730dc61c840568723045a1af437b86b7020e1a842278128807b0b3c09d403982ae056401e8a710072022442982550e3229ac53e83ed14e900e60ab8159007a29c401c802f0ce61af403a8a6b0176095405182870a4a0c1203ac03d02ae1af4475815914e2239c01c8037005600bc339812d00ea0c1412d824d0dde0334349827f04ee09ec39086e30d8e053414682950dee06e4368414d82ae05642a285e31922170463785d9032e08ec280824a815b055c14c84eb0ac6178a03ac6bd050e1bdc08382a50d4100f601c802f0ce601d401e824d060a0e1c01780390ce601d401e824d060a00ac0bd86c704aa00dc371826502760a1c37b828b02ae1af40a382b7015a178c2ee8107050a1a841598537135a1c92056c12b125d00f601c8037005600bc33981570dde022435e82bd007a0a1c0dc83050da2096c09c85db0bae17042e28c6f015a1b8c14a81c90472016408e8268815b096c15e815702b209dc13c82750d261c8436380cd0a8206540cb80ad0052127434188710e3d00f603a80890d7a00e401b802f0ce6028c004814d060a00f40c2414d8dde053429b8724829b0a2c35e82bd028e056429e814d0dc6097464885d9025609220a6c6f7029a1af2051c6f70dde19cc11985370e4a028c182814d8556041c35040a5870e0c12051c15704ee09e467386930e42008c00c84f513a62c640778acc81131bbc015815712ce19f438c872509f22daa03ac039005600bc0fa406d817604ea032c387046500e6015815702b20b9c14482d503de0b5c37b86bd0e4a041c3508199135a2d3a01bc02b005e055c0ac80370d06082c101871f0da200e403282d503de1af453880a5010e289438681df1929019601b8683040e1b1c01582030da206e401c803d0dee00bc339815702b2) (ReplayFast.packedGroup 6 0x245c0f580a300e609040a0839f07ea009c2038409001601c405a875f0466189c06c814b030204ec089403d851220ea018c6b10d7e13d4361402f88e600ae03e8031007a00bc0158075047a00040e0885507ba019a03ec031007a00bc000841302b201f40ec81d713560d341c2403d81be0222017c02b005e01d4018823d0002104c0ac803d06ce13b4039806782b2048c38a869d0dbe13ac389827f0d1e02f456d841b15a500be03f80750002104c0ac806706d20d9c27681bf06fa11344da802f083628cc5bd857115b501fe03a8031047a00040ac81d9132a05a41bd819b007901d6018823d05e2149c29481d900fe066c0b440318ce600c403a828705120c1419e852900ff00042098159089601f61b3803c80eb00c436585790a4d00c601880750ce6309a03ac03100ea11f423c80010826056401e836713560702018c0010ce605641438289060a0cf401e82890ce60a1c182833d0056073c01881bf0426134a03ac001082619cc0ac8075039e07541828289007205cc47981ef007a0d9c039812680eb04a4339807d00ea134c0df8213091a0c1203ec673067a0c14144884e80eb00040ac802b006200f2033c00102b200f601e8b95083a2e0201ec41b0c4900c600084130ce605641b38361038206fc14483050422084c03a8389089a13b4017841b173628cc5bd867711ca0f3c35284bf0d9900be0ac8b8d172a23f4514402b800205645d0841b1721007e2768402800300f4143801f01ea00c400f802f010e00ac000807d020226540ac8423087e28bc5cc8b7906e6048c380402b8062037c01e4001807a0a1c00f80f500fa336401780870202056400081070056019c290808502b20dcc5bd40678d4e1c1c03386d4805700c401e8289050e19cc0e78305047a0004083801f005e021c08080f5132a01f466c802b00fe0edc48380b880570564290802b06e6021634d811d15b501fe353870700c61a1a000c031003e00f4017808702020a1c07a899500fa336414482830ce600040ac84971196233c5198a2b01ae148432e86570d4e168431c811b026207140dc81cf098a1b7418282c103fe096c11e86e7052e15142e781e700fe02140908686826300c400f802f010e04044ca84c1037e0ed465f407d803e00f40178087020200c414381d7002215ac03e4107806200f4143801f02b200bc043810101ea26545cb410188820d8c2124087805e02cc00f4075802201e2018c15902ae2d2c017803d0512007c0188575028209544424031807a0a24143867300621a24043824d00ea0c12043c885006300bc01e8289050e0a0c00f867302ae00c40f281b903d60c1412680ff010e009c0c281a5077e043c211865f0772110c1c584c109ae29dc2b98b1281ff02ec2924087805e007c0438422815b1ae435686750d6a1a2c34b80bf075902960ab8a78810f1214220839f06ca043a018c673010e0b1c0184087807a0a2414386730176095401180e119de09ec0834031810e00c401783f2810f00bc00f81570906122c212839f06ca06fc53c80a50cf100c6017867302ae0334043808d076e0ecc675803102ae1aec36c8681010a29e2046c2c7073d021e06681570da60234018cb1516d60fbc5ac402f803e1194230847d007a056408783650062037c043823d020206ac05681b903ae02e433c802f150502b623d803108f219cc01e801f021e0f64043846106ca08f4080827d0356096c06f846508c611f41438159136e03d41a781230d9a1ae438a86df0e2e19fc38981470a7e0b1410180ac810f00f400f810f08c20d94018813101be117c232847b08a211e414482870ce6056418281f7039e06fc4a283d9042205a41128c790f8a048c07a80ff0d9a1ae434e87150d1e19fc3758709053614fc043842e82630a24143867304420404137810790462512080c47d08f226ac0b440df85120a1c339833d060a093414482870ce604c40028227128205b40dc819b105d00c600f847308c219cc087865f02ae2d840ab8b6b003e119422f80cd08c221440ab803116aa0232066c0bb10b902360ab86bb0e161b640468a788063007c22f846508c600f414482870ce6055c0dc81eb060a096c12680df16aa0f2c35d871d0d9e1bb430a81470a7a0b1427a8c2b0de209e413e827f0dc21b14348829504020404066803106422c3206fc0bb11250296037883c80c30f4c089403d82b2007c0e1806101be00f4188406582ae1cb437986950e5203340a6403d838607bc0f5867300ca0c14126801f00c200f406f815702f608cc29b827919ce149409c80a501ea058c013855303020fdc096856b020d04b60ab812c82f7070c0f781eb0ce60194182801f00c200f406f8009017605ec09c80f519ce0652096c12d07a613a43788b62832b09340ab8537030a058c13e827b0aa606040a186e70d2a030438a418194f604ac58b417b8176070c00f8061007a037c052414d89ea2c6206cc6b30d861a5c355868b0cea0ae429e829107fd01960e1801f00c200f406f80d9029a019405d80a582ae29fc5b28b6f163604e40528ace82cb29e40958b14820f041c353416390c21aca06cc1c3003e09541218061007a037c0ab814d14fe2d945b88b1b02560fb425d80d8829b07040ee8157029a2da42908b66829b070415782b10d4e1b04083c1070df5052e0ab86c10d4e1c5437381498186)) (q (ReplayFast.packedGroup 6 0x6dc0da801b001e010a0f3c0e5128504861b68120832f0c340cb41e3896a1aba0edc04f011103960ed80ab0176123c240814f02a608b407241db8902122421141d780a6106c0d541d587a2323a0e9c0bb134507460aa8151001a01da0e5c919023a234a0e4c0010b7106ae18681aa837b311406c41bb98560332074c48f09260c6407441ab80e20f2a060c79d0eb603043d041059896167408040e9869603a2018c031063902d6027800080e3000c30e40698006128a020c36f010900ce18f80318006180200bc36b092612244d5801701760714018803305fe0bec0d98047060e05440a988b512a224744b0893b01de062c63f840f0eb216bc08283b08067011c18381c502aa053c0a881530d1222d44a8891d11f224ec077814b00a604ac2fc81490ada1d5a018c0470012001c0208950802f01c42498489135607141b5814f02a601a401980ab06d206e4018822d002d00c6141830702aa053c0d58005001a026421b8031086e0bec17a82ff05da23a4496890d118e04ac08e80b483571204249800b1862006c1cf4085860e0f540a1403380d207141b58033010a00c6183815502a6023408383350b5a25ec0244001800200c20d4c00106a90666000832a826b000409a4133800204ca0cbc00109b90656000858a832700041ab4191800217ba0c7c00109290606000874882ff000419f417b800219820b2c0010c8d058e000883e82b300042024157800219120a6c00105b5052e000841e829300046194147800217ca0a1c001189d050600084a4827f000427340f7800203da09dc00106a504e6000855c82630004200405f8002017a096c0010a95049e00084288247000466d412180020d72089c00118b904260008550820f00042a64101800230e207ec00118b1037e000863481b3000462040d7800218aa068c00109310336000862c80070004001404b8002012a05bc00110b502d600085ba810b124c24489ab12a901a6038806906c60212052c8f5126e022e000843c810b1204059408386760232038c49309120e0c1c04069892612244d581c500d201c40ef836b0016020c1b480ab050602140128943133a0c1c48080ad136502162408493073d020e1b4838b02aa053c17786891172020c2fd895c8107020c2fd894e8107000418381910676260c4c48083131901a61b4838b029e124c24489ab038a0dac24782fb02aa0bd417f81e3099a01a41778689069606cc04284ad0115021617f82fb0366124c247834b095a0bfc17d81b30926123c1a5814f02a2021405a80a50fce1e64084882a816b254c0c88962814b064c0c7894a80d302d41b58068811722dc66088b280d302ac1b48001086e0c1c247848105f6053c24982ff02a608b428480e5073e009c19381b3095e029404580691171022e46288d50116233205ac013001502b60008430814b23b445188e111f6152447c40a386d602360008426811300042ad408780021a12042ccf5116e0cec4c0407f88260a0c055404182aa054c020407d833608f4382816c80eb119c1fa4073855a14a2036c01d01cd005e00b80e080cf019c1818bd080cf106420e8bde80cb0f0c2ab406183ae06ea01ac1cf035205aa018c30d0ab500ae1e987ed1885007e00f841908362ed200fcbbd083a2eb2000c01f005600040ab802f96da10745ad401f803e00bc01e800108260da402e8031196e0332018c02f00ba00d4018405d9106245a01ac02f007a000420988ab06d100c6017803d0ce60004209836906c200d402e8061060a093409f802b073e009c0c2827d00610186339802f0002104c1b48361006a017400f803d027e0d9c0158287070e070403380730482076c0ee8389088e01840a5405d83d6023201ac001082600bc01e836106ce0da4015867308f211ec237846d073200d4143805d060a07440f581bf03a60e2202ec24d006209e407983db02ae31e4052814b00ba14445b28b1b16de2b3c1e986a280bb055c36187170dd20524354403182ae00c201ac01f005e0004209836908da0e64237847b08f2017401e836106ce00ac3398157038607040f58073048201b40bf801902fa08cc05b803504f209dc03a80d907b6154c0c0812d00c901b6000841306ce070401781c303d611e402e803d06c219cc005875f00e208cc126830503ba0e2202ec001082600bc1b083690ce60024118891700da13b402e840b073d01b600480010826007c017803d06ce0da4015867302ae070c0e0891703d601cc120875f00da22ac0a5807d00fe01845b88b6516de2b3c1ca8b5501f901f6033847b0a12329c13e818480cf0d841cf8ceb081a11d433881e305e2142200fc02f007a0004209836706d200ac3398467003e019c00480bb01a201f40e181c1122e01cc120875f1156052c28a806182ae01fc5b28b6f00c22b3a03fc15702c6050c0c0407d8002104c1b4802f007a019c004822b050e119c06880bb000e19cc00f836106ce00ac0c38885030a07ac0dc839f060a0c9412d827b034602dc03c892b015a055c0b24067805e19cc033822d00fa0b1c0c3802307ed01f6000841306d2119c017803d00ce08b44428141050e14e4339802b02ae07ac18280ff07ea101c018c07508362c445b1803114e901d60ab8b71163629fc018c12b0061019e017803d0002104c1b484670a7219cc1b3801f06c200ac0ab81c30382) (q (ReplayFast.packedGroup 6 0x54a03cc20d042201e2019c309006502f605e80c0816f028c05b417f86a2078a01ac00f006903ce22180f282770c2c09d41738612064a096cc73025905ae00d884880e30c340384163808e2dda0adc04715c90556108893c82a706f41e5415187a206a20a7c30d02c5050e2fb861b0cc5050600880f103c2321c36b4081912a02046664137802a02bc04e412d804e060a091c9db13920f544fc411f80a2048a062c0510189047619c81d48143001423084650141046e18680d6805b0c34016411986120342087c3d3046e1922082c04f020904261c9836480eb0cc403a832e81bb006c675803f030902ae25b80aa804b009406e8cea812b0edc04a40d58212161c06a407d849a01f2054c4650232108c08780970151046623288f2822f0c34084407180e20f1a08ac4190792015c186807081d733343bc861f1989025604a851a81d323cc07540e58b2a3052069c5ff0bee147418f407b846601ec0e040cf84aa32f2018c3090061030e02b804f142502fe153806e817b02f43b780bf106102f606180bd0ee101a61de8068818f0a84164806e818b0c2c09c40b9818a02e431d8596818b2edc5e283d315c502e6571863b15ed02de2ac800a815b06840d1806e8157105c0964017802e14c2052c017023d028e00b82e0811f005c0b9408d802e1c9a045c017105d020600b83e080ff005c163407b802e11fa03bc01707ad01be00b830480d301bc05c4063860e0c5c02dcc3701ad00b60dd8590802f005c0ad80a5005a016c072848f09020bec17f850907ea12bc2538ceb0365005e052802d00b601ec177806312ea005c24782fb05fe0bb403485090fde21ca034c06300fe25d4183836b12b225441e78142805b01ec031802d06fe016c177807f12ea0c1c03b88d711f601a408e892080ef01ec031802d06fe016c177807f12ea0c1c1b5817f00ee0cd4040808b02aa054c326408192ea018c1b5807f02fe01ec016837f00b60bbc18380810117228445187fd00d1020603b833512ea079c02d830702aa054c024800f031206d44818ceb07160f8c040804b0e7e0562040c06300f6016c177897506d6238447480810b5e17dc26f831681033374482407780c601fc0518974805b25d403d84890926018c1c4801700b60bbc03f836b011a0cd418381090b0e040429a81430a8e00140f3807701162384095832f01020e2c016808e811701ec177897503ce03bc040812b09bd020619a81e71952035203bc06306d601fc4ba849309120e240e888a7010a22ea02dc07f00c625d400b830706d6124c244805b071201640e88547036e01dc0748143114e0f4445a4077923222cc045894e80b7079c03f807b00c625d400b830706fe016c040807702d605a40078235116624640e580ef01fa16040624077810201ec031837f00b6234c03f897506d6062405588b302fe26040cf8077131502ae4ba8063002e0c1c24781550926054c053800f0692010c00a88f5039601a2040c05b00fe02044a740a580fe25d4031836b03e502064ba807b00c60dfc1b5815502a6262c052818901022574046818b0e9a22ca052c97511a601dc040c07b00c625d400b830701ca12040aa814f092607043448283014a0e7c17b407783ce25740ca82470df1016e03f8975060e05540a9805b000617e40558077015a0cd402481a702aa054c0f3807f12ea0c1c00186010bf202b419a80490312042461280b706360e2c0408cb911da20b403440b780c625d400b84c912d102b64ba8cd300c5029e00781ae80ef079c4ba807f00c60dac03b833b014d02ae4ba807b00c60dfc1b588c3010a236a02dc06312ea0c1c1b580030bf2328c4ba830700c60dac0a1805b133501fe029890112ea013c029807b07fa074403180170a8e06dc0fd807f05de25d4031836b03ce022c45980a7917616d445a408b92ea018c1b581e701de03a4063898880ff014c027807b00c625d400b88c311c207442a382ef114e03a448c407b826e01ec4ba8063060e0dac0428143079e247203dc06312ea0c1c1b589b9132e05044d0407792ea028c031406983ce03f42cf812b022a01fc08b4063890205540a78151091207e44ba806303d2109405588d900f6077c03b81b9000a02641838069015a23dc20e890880d30c1c0f3808b11ee23fc250805706da01a2031c04f014e07e44ba814f09021224212830703ce054c03180cf01a6269420c80b681a712dc06940cf83f225d40538481091210940318999131e079c0a78153083602de0d58813019e1dfa031c1e7060e05540a9836f133204042ce898f083606ac08c811b00c6033c39840ad83ce02b44c780b7134902b60f3808b015a10644cc4141896e0502069c41d00d102de20e808a814f07f405381f912ea013c18381010b3a0d9c2098119105a0d941c58975060e013c080859d032a16e4099860103fa0d9c02c81f9016e180c0aa814f013200540f382ef082604640e5831b063e0cec45e40b792ea0c1c02781e7020216740fe82ef03f20d9c209811b01a602dc4c241fd83ce016421b8975060e07e41b38413011607f20ffc3ed035507f608288e083f723a445682ef01d2253a0fcc28308ad045e0958117020107de1f581aa83d312042448cf280ef05540a8807683a300340f481d083e70cd4046407780ee07a600b8546836f05440aa887e836b0bec0aa82ff02a6) (ReplayFast.packedGroup 6 0x8c465e888f03de0694100403d8046014c07f403187a22b9a011c03d154a00c401e8751006200f40118b3a806300f4026804b18260fbc029814b02b200c4311824313de142c604404b807a01340658c11009600241ee8bdb15f204ac09e83d5046e08a43fa404b800a2f6a01ec03d009a01c455983e9156a0c640d0841b027607dc537808b009501c601e804d028e014c038861d03c6059c582407188360824611404b95560474531403d807a2a3c02680711576009c023807b0ec60e5420d8ab7135e012c2864071809a011c038807b14dd01c601380cb07da2ad43b1839508362ac44d784c700970dac19a807519e500f6038804d00962cbc023802384aa008c0c3803d030901fe20d816480f7095444780cf004e00f601e807b00fe039a038c04d009601c203fc149036501c6013804d008e08840138b3f019e0954073803d111e0524100404b809608745f6827907a22bb2002c0270009012e1f68053035601c420d83d115de009c025838b0ec501365dc8a8900fe013400f814700a6078c3058bb3034e2f3a026cbb9151201fc026808b043e051c2f4404d848a18840cf804d01d5067e001819f17910926072825b0492281a12dc05301ca04e2119c083009a099201fc0e7111e00fc21041cd957602ac54e407f80fe2a22045c03d0176008c12a808b039a08040c2415f97d22f4c11180d100aa000203fcba700fe2ee4013825b175d045e0298c23025e300207fc3ed03fe045c001808900e2179c2be85af01be03fc25b851917ea13ec5ff40ff885a300c60c89b113fa308420a815f0a020f341a08c6a80ff08cc013803d00fe1d8c1ca8b2711e602ec12a80ff0402223a14ac02701d302ec12a80e8852312cc5a14233804e08ca132c29514a908e611c8a98815b00640c280ad030d049613280d081072ad42598aac80630cec04181250061069e1c682de827712cc55684f10ecd040e0278a0681d3061c0738149020611ec20480e881b70a445ee406580aa04ea012c4a7034e142c1a28517004a036c02484ad09860192075ca3901d62f0a14ac4b314b10a4e25989fc8443014c1104291808e2ea2147ca8d008e2a1a146c05517a5079e0f385ae8517013c019c33b0066020a113c057044d097612e8bf0850b09dc5ab427f97aa105c5f5427d84ee2d6213dc41900ae078a13cc14b086908760138047000b0014005417b87a205ea096c027025a08741df427796d62d8413b8b5b01822db213bcb6b04ee0e2c5b083e916a6157c66b427796c2174c5a9425781a20f3c248816482ab077c1bf8ccd02aa217a045c1cd04ae022c67740f381e6225213ac41b009e078a139c37f03be1362138c43300c503ce1bf821903be03cc26c426f883603da016c0d10c360fac265802c84d30cec06980d084cf12dc4fe426580ae0002131c25d0e6d01460288736831f0f440c74221879e0882130c441088a1a3212fc193160d097625b8c1484b7054c12cc4b71795094e0088764847708ec5ad422f845e2e12126cb9709662e7a125c65909a509260278138800b0014119c76300fe0e2c11942458296037a025c159127e012a120c4b7184508fe3068138847712dc5b64239896e2ad2119c1e5009508c6121815880830144020407985e601e20d9c1ef036500ee1e0803a845f12dc5cf422d811203ba113c04f146908860018666843f0fa41f58b288423084442341c9839231f20eac19703a9086e0c58cdc80eb120c03a414d88320532015c2370055085e02b80530e5d00ce09280328233046430d85ff07d2133a10ac33b01a5084619a81c512f60112105c3d1074d08260a3819e840f281c1b98aa2840b006c05f41e987aa07a2101c0890bf908060d9807a815b07bc05641fd8796311406c413b896e02ae05580d10716186c09d86d283f708cc0ee866a83f3050c0684121896a04820f9c315000617e2085c0cd09c2035a06ac10b01a904de0858136820b042c08241db8216076a0acc10b02b107ae085874e8297042c0a541e9821615fa089c10b0225079e08583b0820f042c08341018216040207ec10b01f9037e08580de81b3042c06c40d78216035a068c10b01a1033608580cc8007042c001404b8216012a0f1c3e9035507562dc8c7c83a3042c27b40c1821612dc0604199894e04ee1f1895681830fa4060408982160222043c1990276021c1ac878481cf03844b380e683470fb412387750b6e32e2052c0a50512068a0e5c3e3094d060e085835a828b0cec0a2412f8216060a021c12f0085047e25b8417023d02460858090838f042c6654139821604e203bc39300ed03d626a84d1056203d20dec021065906ee2268854837300f4037410b860e042a0dbcc850882326202dc30700b60c4a0dac3d500c505fe144806e816305fc3b486ae807700ec1a7409d80a6280200ac06f011e0054058809c836707ac143806e83530e440d441af879e0fb403841a986ee0d920d1c28705fa01ba0d0c3e90232186c671419f87d217a20c9c3d1022903be2d785b9095502fe006800a813f0b2405f4069837e01a404f4077873201da06ac12b00a603bc06a4183896e04e209ec611027a11bc199410f95622ad455685210836043a0a4c27b19d904de027813682170c345dc40c98b06186c1e986530192042c0004137838e052204cc009015e04dc165809882a704fc31440c1882e)))) (q (q (ReplayFast.packedGroup 6 0x129c0538a1881ab005455a8053014a03545e540dd81022ddc5c7813515a900ae01880a5049a00545cf8027011628b456a8b8f083600ac5ce40d5982a04d458340a5814a031e25b825d04be2f2a052c01515e208e412e8c0304f20f445d7409d84462f6204cc65116a500560188099002a27f414989f7011626fc1f389e313de09d44fd4015813a026400a8c3101c600ec13e80a5160e2be4053cae904ea2c12052c099002a30c4071803b013a029c05280c1974e2f2c027841b03c62f22053c0a7177100ee0db83971932155421181bd08ca00ec16e40a581320f441948133013b026400a80e31472293450c8a590872194420d838b147e315c52b40998cde026425b80a3047602c404e8a43001a22540ef8847037617c204ec4b704ba106c0158bfe8133300c047cbcb0326097201ec0a50382070c0ee808e802b02ec018809d007a011c5bb8bc9164e091c1f68047017607540cb81e50b72193c0e182a3013205dc27e8225051208ac00a818909fe0a040768103022500f605d8031007a2d8407280b595f2022c5dc8a4d014f07a4608403d84ba18340238baf007a0902051c26713cd02764f7804713b5025600c8276810f306c6058be10bda021c1058bf681270d9c62d83648123153c1b3408b999a09cc1bf8219198a110c42f8155015e0252040c04f013901fe06f850303d62a8203dcaf91822086c4f7406581be16c404d81c706d60842031c637142901160668183185630940c48179008a079419a862e8083006413e403982b62be200fc14100c900660b8801903b2007c0df81c1051200d401c8169041e07d201cc23d018e19aa01ac12903b206fc0f6808f047a05a40d6847106020eec084401f8032008c04080a30072085c00f8035008210ac08380fd186e31146588c0515ea27ac54f85a304422f62020c4190202045430383cf07a218dc58484b706bd00d610b825d0271008e0ec800f006a029c039816e803f006401c80410102085c00f80228083020410b8bad025e2ef201cc01903b202042bc81bf050602940f2823d02d2062401c804102ea16e430d8195000218dc02b8cb11491010612e80908073007c01c8227004703fc12c8adf00462ec201cca37020a2b8200cc1170032003c01a80e70a3e00e4078857b02520794037808f05120704020804702d601ec2098063018208cc0e481f700fd018e09c805f009e18da020c0e500c500e608b80390081018e0f58455040e018a01cc01901ce00d4094806f011e00e200cc1170a3e037404582490032024c30e85f906520e742e4863b09662c22049c13304c900660f584550031022e06e851f022e0f9c04583e701260994067804f000600cc19482930c75024e06b80d1186e186c2e480b501d1022e07280d103b6024a020c0410116085c250811d085603540ab827917f9047625a863b0229037608b851f016201040688139015618dc1ef80dc8083010406f811d015704cc06f40418e8e02ac57b8bef0082303a08ec13f148103c609480f1037d03ae07589c4822f147c05681390207013c51c40ff81a2089c04440f1839e00e403740658022078403286d701e2331461d864081d727744eb859b13bd01560b3865300aa2ea2074ca1b141e28444dd81451439039e11e890681bb29045248a4504de284a06aca4114922914509841b0045031e10980c6819f164c5f440cb852627da060c291167902b63108bc28157294c2598a4a812726f41348a3c8117037c10b800280ff2fb42598be480e701cc335407b86d20d9c1b089ab08f20e7a039c4e507761214039899480eb0dbc08f406580ca07846448cc501261b5a038c053009e280a032ccc50dae31a410c4055843e0f2a026c0530205012e0278172807f0034130400587f20012018c05d0009009e53c8b6116da2b245a9802587a209e2011c5230c3a194a00cc27100bd00160118a79004609dc5ac802316c2009400c8023000a2d6c11d8152800b008c5a980470046001403d8b14804b008c13b8b59004e03a401189d1162a2dac5b083ed01aa2b22011c025154a008c02a802504c60132011c02500462fc2012c04d004a00c401f804b1576063c533404b81822ad201fc031004a008c54f8a9d04720682018c025009600c40268023007e2a4c0c78a5c809701340118025006200fc02b8023004a08e40268031007e02ac01381f9157100fe5458a6d004e09540c281891536050c2798a5e807b015c20c81fe806300c40128023047200f45488057039900f60118025047200c4012804d02f6053c20b8a68806300940268023153a08e40bd8a5e804b009401e80310482053201ec03d0063009401183e903ae04c46014025804a00c201ec023180100c60118116804b00f401880250a1609540388b2e806300f40268023006200fc5f4826b01b2311423b403f803201340238023025a012c01f80750c1a054a01fc04b009a008c00c80470162019412a803f019d019602a81211679012e0268023025a011c025806500eb095412880cf015a06cc0fd40658c1a2ce403f8b34809701340238023003202c45998255019e039c06e83e30856049a018c3ed009609ac09c812700aa00c2025c04b00aa01940d78c2080970fb400c81d70442301201ec03d0046057c011829500a608fa01ec03d009a008c025828d035e09fc0ff407187da08c2025c3ed008e) (ReplayFast.packedGroup 6 0x1ec02981e6806b00341f38011006a010c029810e8087002c0c58089000616bc30e85f919ba17245e34035938627f40918278801b003400fc01117b62fa420d805f07a22e9a006c01f00c60044005801904ee0c640b88043012600a401a836b0b5a30942558037001a071444b80c0806f01e46228029186e01842e4803680c7007c005801904ee0c640088047005201e401a85ad186e311461284ab00c217244f889ed075627d2030c0eb13b1017628284b0808712141bc8090803f0044005806b010600a403c8c37188a172400f8a3a8063021c5e0401d8016006461a801d008603e4009402d801601e46228029186e0044038804f005a1724526402d946e00b4510401180222bec005801915922be45838b05013a01e401a85ad188a309425589c90222338c0e58ae8804700840054011801600640588ac88017003c034803100d20cf4036837500460044674825300c6002c154817d00de0a24030402380d2008c02e821680db01f4034402b8056225a034c073004604fc5c24005800a02fa032c00500d9018e0028c2c80b30014102404d800a30ea023c00501c501160028c3080870014070400b800a002a01fc0f506cd008e01f8023171d00fe011806516ed00e60348364801300142614007812e02a41b44005817600140038047164d001e3a88005807202ac00c8b61000a00e45dc4005810a00e405d800700120dac1b28367012211842228483090a001464283f5007e129c0078487009900fe01c8085000a02ac004836b190a01fa002c039010a02ac004836b06ca0e2c0488367001e0084012809b009e17fc0218005147a00fc1474005804a17fc1b583650716034c18d830f14a20014554404393c20c6c4f94009815600e4004802113dd00de4e380a713e100260558085007202ec022836506ce02442308483001232141fa84a700fd0026042804501220d94004805900c5002601c80ab09060e2c05d8009000e00dc04d808d066a0a3c51e80af008502360558039017600240038025006e026c2ff83350636010c52880af155101160428039008a0dfc035c00f009e2932031c00f011a013c031404580722be402280b700d602e404640b7814e036a022c0ab0072007c046809b07aa018c22a8c17048e0112055c0b7018d021605b8039018a00642ac8b8d170a02ac00c83710109031e01c8b8e818b00e45b08bf100ae00e402d8bb88073011c0638039018a2f3201cc0c70032011c01c8b53004a08dc06440c7816e058a062c1970049030604d8ab0816f1d14018409f87d6106c04f408595a62dcc0278085173902ae28f8a2880cb02ac5ce4005800a019203fc00500fd02d600280c48163001408540ad800a0542055c00504ad0116002804480a3001402840a7800a06d2052c0050249027e00281fc813b001408d409b800a07aa047c00501ed0236002809a80bf001402f4079800a0362006c00d037e07042468079050e1cf40fa402d800a00b2041c0050231020600280aa80e7001406f4071800a05ca02dc0050e6d012e0028180808300140c84037800a016a01ac005019900ae2d68029800a035a012c00501a1008600281d0803f0014025401580ae003e09c8005803e00c400780150116001200fc015001e007c0398005800a2b545bb8a2d009e00d200ac00f002a0014039822e802b0014018822e800b00140208057006d001600a8005004a2bd200ac005004a1822002c0810082003c07980050ece00da002c041002a003c0028029004233541cb8c990056261c2ba81c3038207940e2809e8083006401380a507ce0102012c019004a009c13e8b6101320294012c025000a03bc30d85f7006e00640b8800f0116020c1f38033809a17240384025804a12dc047402584ba00140c580151802068c3064015814e00cc1178033002a02b4046800515e22ebc6018025013a0cec0f983d104b90096287825d004a08e2053c0a7015b00cc06340a7806600645ad800503162bc405385ad19ba2ffa053c00f0b66041c0ba849f0119029600c823a811b015c3994033801e00cc05b808d0105028e0e182fd02fd02360e98033801e02340458005005200cc1f380130032037201ac135171d00ce0078033006a020e007808d0116020a019c00f011a022c01980818032028a019c00516fa02040198b768107020c051c27d006e003c046808b0146013c51f40a3801e0234045800504ee03bc01b82150205020e0418004813f1b24002408d801e01cc018408396fa28b41458b76806f08b4002402b8352003e007802380620cf4094807d0371003e1268023000a02c400780ef01ca0004029808307ce033a011c0050162003c07782150159003e00c85a6800b003c002802b045d003e0028031001e076466f80a2801f02c4002c005001e005628f8030801f00ac126808b000b003c002802b13a9003e00780230029003e002802b049900160188073019606741ba800f02da001413681f1006d01ce19e81d9037e070404680a5013e066c0398168814b076430c89948057006400ac02b01aa165400a8027014a00c405a802b814a0054018802b0106022c3b38a89026a298a015c0d5083600ac0528015004e00c402980a7026a06ac10183e313b602b45df808b094e030451c40a780a600ac06a80a5002a009c01882031392014c20d81ab07c612cc57f8afb0116)) (q (ReplayFast.packedGroup 4 0x760018017003a064c008401d803a009430d806702ce2b9a00ec0ad0021005e0018017008e2f240258081148d005e00189e913fe27340c789de80270fa42ff861b19660c8c19b83cb07f60e8c229842d0685003604a800a800f0f4420d805e8007004400580190006009c13e809916c1000e0018017007a0bc40058011005205c4045800706ce0da41b5837b0cb224ac03b800d01f6004c0e281bf128e26d41a381b10091004e01580fb07ba01cc2d8816102ba08d40c4818d017a1334018834700b900360058021006d001e00b8007001a02cc0508465008a00e2006c00b000e04340df81c50826000c00b803d05e20ba40148171011600641cc83f1003a30d400980f9001a019200ec00b0006004400b802902e2022c015802500e6186c02a8bbb0266293a003c4130006005c01e82f105d2002c0b8808b000e00b4006801c805b002c0018011002e00a40b8808b0066023c0168bda8067002c0018011002e00a40b8808b004a00b430d805517b900a60058171011600ec0264017801605c40018011011600a4012800f186e186c019400d849e028c0378017041a092c01f40038016006400683e7004e00341f38011006a01643b380030c3a17e402985c9182230340218a4c80a72f1c5e18a39008708dc09b4035801a0f9c0058035154a) (q (ReplayFast.packedGroup 3 0x2d40c9802500e6186c2d88561003600140058a1f033212a450b400780360014007804f0186001c5244009803e006c0028015002d000600180110632004c000876100b500060398025028e00040258217153e002404f8a6c802327bc00180250c3600440b3841b083227aa006c023001a002c00e8019005e006402f804107a2015c563400d8016003400f801907ce008c013401d8046002c00c8b60801b002c010800c8027002c00980031772007400c828500a227bc0238a4c803b27945d68047002f020452040138032000c00b801d00522e945a8896f12da009405880128053005c13d801d1756105c56e808f1751) (ReplayFast.packedGroup 1 0xc0008bb88007000c0528baf0003003400180110002002c00c8027008e2d845ad8b6d00ea289a000c0030022000400f8009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19611 : (runProg 6 (evenMask 217) (s19611,get4 s19611 0) p19611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h50 h51 h55 h57 h69 h74 h77 h85 h89 h98 h117 h119 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have good : Claims4 f s19611 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z5259,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z1212 32),Z6888,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2261 48),(R (R (R Z7813 u55 55) u119 119) u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3651⟩,⟨⟨Z302,Z5826,Z302,Z302⟩,⟨Z1463,Z7102,Z1463,Z1463⟩,(R u112 Z2476 112),Z4025⟩,⟨⟨Z616,(R (R Z6154 u55 55) u119 119),Z616,Z616⟩,⟨(R u96 Z1656 96),(R (R Z7284 u74 74) u122 122),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z3054,Z4593⟩,⟨⟨(R Z983 u81 81),Z6578,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1971 u98 98),(R Z7605 u105 105),(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z3417,Z5049⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5355,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u89 Z1281 89),(R Z6922 u98 98),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2343 u77 77) u105 105),(R (R (R (R Z7850 u55 55) u119 119) u122 122) u125 125),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3760⟩,⟨⟨(R Z352 u69 69),Z5954,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1546 96),(R Z7152 u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2671,Z4169⟩,⟨⟨Z697,(R Z6210 u74 74),Z697,Z697⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7328 u55 55) u119 119),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,Z3163,Z4697⟩,⟨⟨Z1021,(R (R Z6642 u105 105) u122 122),Z1021,Z1021⟩,⟨Z2030,(R (R Z7631 u122 122) u125 125),Z2030,Z2030⟩,Z3447,Z5095⟩⟩,⟨⟨⟨Z188,Z5585,Z188,Z188⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z7009 u105 105),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,(R u112 Z2376 112),Z3830⟩,⟨⟨Z475,Z6030,Z475,Z475⟩,⟨(R u32 Z1580 32),(R (R (R Z7184 u55 55) u74 74) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2750,Z4245⟩,⟨⟨(R Z774 u77 77),Z6276,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1837,(R (R (R Z7393 u55 55) u119 119) u123 123),Z1837,Z1837⟩,(R u48 (R u32 Z3283 32) 48),Z4789⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z6734,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2074 112),(R (R Z7756 u98 98) u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3512,Z5145⟩⟩,⟨⟨⟨Z261,Z5706,Z261,Z261⟩,⟨(R u32 Z1419 32),(R (R Z7046 u74 74) u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2429 112),Z3875⟩,⟨⟨Z559,(R Z6102 u74 74),Z559,Z559⟩,⟨(R u32 Z1633 32),(R (R (R Z7250 u74 74) u98 98) u105 105),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R Z2887 u119 119),Z4445⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R Z6422 u105 105),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1897,(R (R (R Z7548 u55 55) u105 105) u119 119),Z1897,Z1897⟩,Z3328,Z4916⟩,⟨⟨Z1140,(R Z6849 u105 105),Z1140,Z1140⟩,⟨(R (R (R Z2188 u74 74) u98 98) u122 122),(R Z7784 u122 122),(R (R (R Z2188 u74 74) u98 98) u122 122),(R (R (R Z2188 u74 74) u98 98) u122 122)⟩,Z3614,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5264,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1219 32),Z6896,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2275 112),(R (R (R Z7819 u55 55) u105 105) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3666⟩,⟨⟨Z310,Z5842,Z310,Z310⟩,⟨(R u89 (R u85 Z1503 85) 89),(R (R (R Z7133 u55 55) u98 98) u119 119),(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,(R u112 Z2480 112),Z4049⟩,⟨⟨(R u13 Z622 13),(R Z6166 u125 125),(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7291 u74 74) u122 122) u125 125),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z3101 u122 122) u123 123),Z4621⟩,⟨⟨Z989,(R Z6590 u122 122),Z989,Z989⟩,⟨(R Z1976 u98 98),(R Z7610 u123 123),(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z3427,Z5063⟩⟩,⟨⟨⟨Z141,Z5375,Z141,Z141⟩,⟨(R u121 (R u89 Z1290 89) 121),(R Z6964 u105 105),(R u121 (R u89 Z1290 89) 121),(R u121 (R u89 Z1290 89) 121)⟩,(R (R (R Z2347 u77 77) u105 105) u125 125),Z3764⟩,⟨⟨Z377,Z5966,Z377,Z377⟩,⟨(R u96 Z1556 96),(R (R Z7156 u105 105) u123 123),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R Z2675 u114 114) u115 115),Z4185⟩,⟨⟨(R Z723 u74 74),(R (R Z6224 u74 74) u122 122),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1800,(R (R Z7360 u98 98) u123 123),Z1800,Z1800⟩,(R (R Z3207 u122 122) u125 125),Z4721⟩,⟨⟨Z1027,(R Z6668 u123 123),Z1027,Z1027⟩,⟨(R u48 Z2044 48),(R (R Z7738 u98 98) u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3460,Z5110⟩⟩,⟨⟨⟨Z192,Z5645,Z192,Z192⟩,⟨(R Z1381 u25 25),(R Z7015 u125 125),(R Z1381 u25 25),(R Z1381 u25 25)⟩,(R u112 Z2387 112),Z3848⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6048,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1600 96),(R (R (R Z7211 u55 55) u74 74) u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2774,Z4301⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6288 u123 123),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1865 u98 98),(R Z7494 u105 105),(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u112 (R u96 Z3309 96) 112),Z4839⟩,⟨⟨(R Z1116 u21 21),(R (R (R Z6760 u55 55) u74 74) u119 119),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R (R (R Z7764 u55 55) u98 98) u119 119) u123 123),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3536,Z5150⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5727,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1431 32),(R (R Z7052 u74 74) u125 125),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2433 112),Z3880⟩,⟨⟨Z563,Z6114,Z563,Z563⟩,⟨(R u96 Z1644 96),(R (R (R Z7261 u55 55) u74 74) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2958,Z4465⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6442 u123 123),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z7561 u55 55) u119 119) u122 122),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z3339,Z4932⟩,⟨⟨(R (R Z1170 u21 21) u55 55),(R Z6861 u123 123),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z2203,(R (R (R Z7793 u55 55) u119 119) u125 125),Z2203,Z2203⟩,Z3618,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5272,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1235 96),(R Z6908 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2287 112),(R (R (R (R Z7827 u55 55) u105 105) u119 119) u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3686⟩,⟨⟨(R Z326 u3 3),Z5852,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1522 32),(R Z7143 u123 123),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2484 112),Z4097⟩,⟨⟨(R u13 Z633 13),(R Z6182 u74 74),(R u13 Z633 13),(R u13 Z633 13)⟩,⟨(R Z1734 u2 2),(R Z7313 u105 105),(R Z1734 u2 2),(R Z1734 u2 2)⟩,Z3108,Z4653⟩,⟨⟨Z1001,(R Z6604 u105 105),Z1001,Z1001⟩,⟨Z2004,(R (R Z7615 u105 105) u122 122),Z2004,Z2004⟩,Z3433,Z5070⟩⟩,⟨⟨⟨Z161,Z5436,Z161,Z161⟩,⟨(R u121 (R u89 Z1299 89) 121),(R Z6969 u123 123),(R u121 (R u89 Z1299 89) 121),(R u121 (R u89 Z1299 89) 121)⟩,(R u48 Z2351 48),Z3771⟩,⟨⟨Z385,(R Z5990 u98 98),Z385,Z385⟩,⟨(R u96 Z1560 96),(R (R (R Z7167 u55 55) u119 119) u122 122),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z2680 u114 114),Z4205⟩,⟨⟨(R u13 Z738 13),Z6242,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z7369 u125 125),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,Z3234,Z4746⟩,⟨⟨Z1035,(R (R (R Z6697 u55 55) u119 119) u125 125),Z1035,Z1035⟩,⟨(R u112 Z2058 112),(R (R Z7745 u98 98) u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3496,Z5127⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5681,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1394,(R (R Z7020 u105 105) u123 123),Z1394,Z1394⟩,Z2401,Z3859⟩,⟨⟨Z522,(R Z6062 u98 98),Z522,Z522⟩,⟨(R u96 Z1604 96),(R (R Z7217 u74 74) u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R Z2781 u114 114) u117 117),Z4349⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6374 u105 105),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1871,(R Z7523 u98 98),Z1871,Z1871⟩,Z3319,Z4854⟩,⟨⟨(R u85 Z1124 85),(R (R Z6802 u55 55) u119 119),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2145,(R Z7769 u105 105),Z2145,Z2145⟩,Z3542,Z5172⟩⟩,⟨⟨⟨Z292,Z5741,Z292,Z292⟩,⟨(R u96 Z1445 96),Z7082,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2437 112),Z3886⟩,⟨⟨Z573,(R Z6130 u98 98),Z573,Z573⟩,⟨(R u96 Z1648 96),(R (R (R Z7268 u55 55) u74 74) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z2971 u50 50) u57 57),Z4501⟩,⟨⟨Z936,(R (R Z6542 u98 98) u105 105),Z936,Z936⟩,⟨Z1934,(R (R Z7566 u123 123) u125 125),Z1934,Z1934⟩,Z3380,Z4959⟩,⟨⟨(R u85 Z1186 85),(R (R Z6866 u105 105) u122 122),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2236 u105 105) u123 123),(R (R (R Z7799 u55 55) u105 105) u119 119),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3633,Z5224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5304,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1242 96),(R (R (R Z6913 u55 55) u74 74) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u13 Z2313 13),(R (R (R Z7839 u55 55) u119 119) u125 125),(R u13 Z2313 13),(R u13 Z2313 13)⟩,Z3703⟩,⟨⟨(R Z347 u69 69),Z5875,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u32 Z1532 32),(R (R Z7148 u55 55) u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z4149⟩,⟨⟨(R u13 (R Z643 u9 9) 13),(R Z6198 u74 74),(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,⟨Z1765,(R Z7318 u123 123),Z1765,Z1765⟩,Z3119,Z4673⟩,⟨⟨Z1016,(R Z6626 u125 125),Z1016,Z1016⟩,⟨Z2018,(R Z7624 u122 122),Z2018,Z2018⟩,Z3439,Z5078⟩⟩,⟨⟨⟨Z179,Z5526,Z179,Z179⟩,⟨(R Z1328 u25 25),(R (R (R Z6997 u55 55) u98 98) u119 119),(R Z1328 u25 25),(R Z1328 u25 25)⟩,(R u48 Z2362 48),Z3810⟩,⟨⟨Z405,(R (R Z6014 u55 55) u119 119),Z405,Z405⟩,⟨(R u32 Z1576 32),(R (R Z7171 u122 122) u125 125),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2734,Z4225⟩,⟨⟨Z749,Z6259,Z749,Z749⟩,⟨Z1821,(R Z7376 u125 125),Z1821,Z1821⟩,(R (R Z3260 u123 123) u125 125),Z4763⟩,⟨⟨(R u85 Z1070 85),(R (R Z6706 u122 122) u125 125),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u112 Z2067 112),(R (R (R (R Z7750 u55 55) u98 98) u105 105) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3505,Z5139⟩⟩,⟨⟨⟨Z247,Z5693,Z247,Z247⟩,⟨(R Z1411 u123 123),(R (R (R Z7033 u55 55) u119 119) u125 125),(R Z1411 u123 123),(R Z1411 u123 123)⟩,(R u48 Z2408 48),Z3866⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z6086 u55 55) u119 119),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1608 96),(R (R Z7225 u74 74) u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R Z2785 u114 114) u117 117),Z4397⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6390 u122 122),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1891,(R (R Z7535 u55 55) u119 119),Z1891,Z1891⟩,Z3323,Z4905⟩,⟨⟨(R u85 Z1128 85),(R (R Z6841 u98 98) u105 105),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R (R Z2184 u74 74) u98 98) u105 105),(R Z7775 u125 125),(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R (R Z2184 u74 74) u98 98) u105 105)⟩,Z3575,Z5183⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5745,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1452 96),(R (R Z7091 u55 55) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2472 112),Z3993⟩,⟨⟨Z599,(R Z6142 u105 105),Z599,Z599⟩,⟨(R u96 Z1652 96),(R (R (R (R Z7274 u55 55) u74 74) u105 105) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3018,Z4535⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R Z6558 u98 98) u122 122),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1954,(R (R Z7594 u98 98) u122 122),Z1954,Z1954⟩,Z3395,Z5007⟩,⟨⟨(R u32 Z1203 32),(R (R (R Z6878 u55 55) u119 119) u122 122),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2241 u105 105) u123 123),(R (R Z7808 u55 55) u119 119),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3641,Z5252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z5260,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u32 Z1215 32),(R Z6891 u98 98),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2269 112),(R (R (R Z7814 u55 55) u119 119) u125 125),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3656⟩,⟨⟨Z303,Z5827,Z303,Z303⟩,⟨Z1466,(R (R Z7103 u55 55) u119 119),Z1466,Z1466⟩,(R u112 Z2477 112),Z4029⟩,⟨⟨(R Z617 u74 74),(R (R Z6156 u55 55) u119 119),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1657 96),(R (R (R (R Z7287 u55 55) u74 74) u119 119) u122 122),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z3078,Z4601⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z6582,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R Z1972 u98 98),Z7607,(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z3418,Z5056⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5357,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u89 Z1283 89),Z6923,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R (R (R Z2344 u77 77) u105 105) u125 125),(R (R (R (R Z7851 u55 55) u119 119) u123 123) u125 125),(R (R (R Z2344 u77 77) u105 105) u125 125),(R (R (R Z2344 u77 77) u105 105) u125 125)⟩,Z3761⟩,⟨⟨Z354,Z5958,Z354,Z354⟩,⟨(R u96 Z1547 96),(R Z7153 u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2672,Z4171⟩,⟨⟨(R (R Z718 u74 74) u77 77),(R (R (R Z6218 u55 55) u74 74) u119 119),(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z7330 u123 123),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,Z3182,Z4701⟩,⟨⟨Z1023,(R (R Z6644 u105 105) u122 122),Z1023,Z1023⟩,⟨(R u48 Z2035 48),(R (R Z7632 u123 123) u125 125),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3452,Z5097⟩⟩,⟨⟨⟨Z189,Z5603,Z189,Z189⟩,⟨Z1360,(R (R Z7012 u55 55) u119 119),Z1360,Z1360⟩,(R u112 Z2377 112),Z3831⟩,⟨⟨Z478,(R Z6034 u74 74),Z478,Z478⟩,⟨(R u32 Z1581 32),(R Z7202 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2754,Z4249⟩,⟨⟨Z775,(R (R Z6278 u55 55) u119 119),Z775,Z775⟩,⟨Z1844,(R (R (R Z7394 u55 55) u119 119) u125 125),Z1844,Z1844⟩,(R u48 (R u32 Z3284 32) 48),Z4793⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R Z6744 u55 55) u119 119),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2076 112),(R (R (R Z7759 u55 55) u98 98) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3528,Z5146⟩⟩,⟨⟨⟨Z262,Z5707,Z262,Z262⟩,⟨(R u32 Z1420 32),(R (R (R Z7049 u55 55) u74 74) u119 119),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2430 112),Z3876⟩,⟨⟨Z560,Z6106,Z560,Z560⟩,⟨(R u32 Z1636 32),(R (R Z7252 u74 74) u98 98),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R Z2890 u119 119),Z4449⟩,⟨⟨Z920,Z6426,Z920,Z920⟩,⟨Z1899,(R (R Z7550 u105 105) u123 123),Z1899,Z1899⟩,Z3331,Z4921⟩,⟨⟨Z1147,(R (R Z6852 u55 55) u119 119),Z1147,Z1147⟩,⟨Z2189,(R (R Z7787 u55 55) u119 119),Z2189,Z2189⟩,Z3615,Z5196⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z5265,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u32 Z1221 32),(R (R Z6897 u55 55) u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2279 112),(R (R Z7820 u105 105) u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3670⟩,⟨⟨Z314,Z5845,Z314,Z314⟩,⟨Z1519,Z7137,Z1519,Z1519⟩,(R u112 Z2481 112),Z4053⟩,⟨⟨(R u13 Z627 13),(R Z6170 u74 74),(R u13 Z627 13),(R u13 Z627 13)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7307,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z3103 u123 123),Z4625⟩,⟨⟨Z992,(R Z6594 u123 123),Z992,Z992⟩,⟨Z1977,(R Z7611 u125 125),Z1977,Z1977⟩,Z3428,Z5064⟩⟩,⟨⟨⟨Z158,Z5377,Z158,Z158⟩,⟨(R u89 Z1292 89),Z6966,(R u89 Z1292 89),(R u89 Z1292 89)⟩,Z2348,Z3765⟩,⟨⟨Z378,Z5968,Z378,Z378⟩,⟨(R u96 Z1557 96),(R (R Z7159 u55 55) u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R Z2676 u114 114) u115 115),Z4189⟩,⟨⟨(R u13 Z735 13),(R (R Z6228 u74 74) u123 123),(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R (R Z1812 u97 97) u115 115),Z7362,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R Z3208 u125 125),Z4725⟩,⟨⟨Z1029,(R (R Z6676 u55 55) u119 119),Z1029,Z1029⟩,⟨(R u48 Z2045 48),(R (R Z7740 u98 98) u125 125),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3465,Z5116⟩⟩,⟨⟨⟨Z193,Z5652,Z193,Z193⟩,⟨(R Z1382 u25 25),(R Z7017 u105 105),(R Z1382 u25 25),(R Z1382 u25 25)⟩,(R u112 Z2388 112),Z3852⟩,⟨⟨Z512,Z6049,Z512,Z512⟩,⟨(R u96 Z1601 96),(R (R Z7212 u74 74) u122 122),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2775,Z4333⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6350,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1866 u98 98),(R (R Z7497 u55 55) u119 119),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u112 (R u96 Z3310 96) 112),Z4843⟩,⟨⟨(R Z1117 u21 21),(R (R Z6761 u74 74) u122 122),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R (R (R Z7765 u55 55) u98 98) u119 119) u125 125),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3538,Z5152⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5732,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1432 32),Z7054,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2434 112),Z3881⟩,⟨⟨Z564,Z6115,Z564,Z564⟩,⟨(R u96 Z1645 96),(R (R Z7262 u74 74) u122 122),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2959,Z4485⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6534 u98 98),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1924,(R (R (R Z7562 u55 55) u119 119) u123 123),Z1924,Z1924⟩,Z3351,Z4940⟩,⟨⟨(R u85 Z1175 85),(R Z6862 u125 125),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2204,(R (R Z7795 u122 122) u125 125),Z2204,Z2204⟩,Z3619,Z5203⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z5280,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u96 Z1236 96),(R Z6909 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2295,(R (R (R (R Z7828 u55 55) u105 105) u119 119) u123 123),Z2295,Z2295⟩,Z3697⟩,⟨⟨Z333,Z5855,Z333,Z333⟩,⟨(R u32 Z1523 32),(R Z7144 u125 125),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2485 112),Z4101⟩,⟨⟨(R u13 Z634 13),(R Z6184 u74 74),(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R (R Z1735 u2 2) u50 50),Z7315,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,Z3109,Z4661⟩,⟨⟨Z1005,(R (R Z6614 u55 55) u119 119),Z1005,Z1005⟩,⟨Z2007,(R (R Z7616 u105 105) u123 123),Z2007,Z2007⟩,Z3434,Z5071⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5459,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u89 (R Z1301 u81 81) 89),(R Z6970 u125 125),(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,(R u48 Z2352 48),Z3773⟩,⟨⟨Z400,Z5994,Z400,Z400⟩,⟨(R u96 Z1561 96),(R (R (R Z7168 u55 55) u119 119) u123 123),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u49 Z2686 49),Z4209⟩,⟨⟨(R u13 Z739 13),(R Z6254 u98 98),(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z7373 u55 55) u119 119),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R Z3235 u55 55),Z4751⟩,⟨⟨Z1036,(R (R (R Z6698 u55 55) u119 119) u125 125),Z1036,Z1036⟩,⟨(R u112 Z2061 112),(R (R Z7746 u98 98) u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3498,Z5128⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z5683,(R u13 (R u1 Z205 1) 13),(R u13 (R u1 Z205 1) 13)⟩,⟨(R u89 Z1397 89),(R (R Z7021 u105 105) u125 125),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u48 Z2403 48),Z3861⟩,⟨⟨Z531,Z6066,Z531,Z531⟩,⟨(R u96 Z1605 96),(R (R Z7220 u74 74) u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z2782 u114 114) u117 117),Z4353⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6378,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1879,(R (R (R Z7527 u55 55) u98 98) u119 119),Z1879,Z1879⟩,Z3320,Z4859⟩,⟨⟨(R u85 Z1125 85),(R Z6804 u123 123),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2146,(R (R Z7772 u55 55) u119 119),Z2146,Z2146⟩,Z3564,Z5173⟩⟩,⟨⟨⟨Z293,Z5742,Z293,Z293⟩,⟨(R u96 Z1446 96),Z7087,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2462 48),Z3977⟩,⟨⟨Z588,(R Z6132 u98 98),Z588,Z588⟩,⟨(R u96 Z1649 96),(R (R Z7269 u74 74) u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3005,Z4505⟩,⟨⟨(R Z958 u51 51),(R Z6546 u98 98),(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1943,(R (R Z7590 u98 98) u105 105),Z1943,Z1943⟩,Z3384,Z4969⟩,⟨⟨(R u85 Z1188 85),(R (R Z6867 u105 105) u123 123),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2237 u105 105),(R (R Z7802 u105 105) u125 125),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3635,Z5237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5305,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1244 96),(R (R Z6914 u74 74) u122 122),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u13 Z2314 13),(R (R Z7840 u122 122) u123 123),(R u13 Z2314 13),(R u13 Z2314 13)⟩,Z3704⟩,⟨⟨(R Z348 u69 69),Z5879,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1533 32),(R Z7149 u122 122),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2628,Z4153⟩,⟨⟨(R u13 (R Z644 u9 9) 13),(R Z6202 u74 74),(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,⟨(R Z1786 u51 51),(R Z7319 u125 125),(R Z1786 u51 51),(R Z1786 u51 51)⟩,Z3120,Z4681⟩,⟨⟨Z1017,(R Z6630 u105 105),Z1017,Z1017⟩,⟨(R Z2024 u119 119),(R Z7626 u125 125),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3443,Z5083⟩⟩,⟨⟨⟨Z180,Z5529,Z180,Z180⟩,⟨(R Z1329 u25 25),(R (R Z6999 u98 98) u123 123),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R u48 Z2363 48),Z3823⟩,⟨⟨(R u89 (R u65 Z446 65) 89),(R Z6018 u122 122),(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u32 Z1577 32),(R (R Z7172 u123 123) u125 125),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2742,Z4229⟩,⟨⟨(R Z771 u77 77),(R Z6266 u105 105),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1822,(R (R (R Z7379 u55 55) u105 105) u119 119),Z1822,Z1822⟩,(R (R Z3262 u119 119) u123 123),Z4773⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z6714 u74 74),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u112 Z2070 112),(R (R (R Z7751 u98 98) u105 105) u122 122),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3506,Z5141⟩⟩,⟨⟨⟨Z249,Z5694,Z249,Z249⟩,⟨Z1413,(R Z7039 u74 74),Z1413,Z1413⟩,(R u48 Z2409 48),Z3868⟩,⟨⟨Z548,(R Z6090 u122 122),Z548,Z548⟩,⟨(R u32 Z1627 32),(R (R Z7226 u74 74) u125 125),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R Z2864 u55 55),Z4401⟩,⟨⟨Z883,(R Z6410 u98 98),Z883,Z883⟩,⟨Z1892,(R (R Z7542 u55 55) u119 119),Z1892,Z1892⟩,Z3325,Z4906⟩,⟨⟨(R u85 Z1129 85),(R (R (R Z6844 u55 55) u98 98) u119 119),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z7778 u55 55) u105 105) u119 119),(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,Z3577,Z5184⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5746,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1456 96),(R Z7092 u122 122),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2473 112),Z4011⟩,⟨⟨Z611,Z6146,Z611,Z611⟩,⟨(R u96 Z1653 96),(R (R (R Z7279 u55 55) u74 74) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z3020 u51 51) u57 57),Z4545⟩,⟨⟨Z967,(R (R Z6560 u98 98) u122 122),Z967,Z967⟩,⟨Z1958,(R (R Z7596 u98 98) u125 125),Z1958,Z1958⟩,Z3397,Z5014⟩,⟨⟨(R u32 Z1206 32),(R (R (R Z6879 u55 55) u119 119) u123 123),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2253 48),(R Z7810 u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3642,Z5253⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5261,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z1216 32),Z6893,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2273 112),(R (R Z7816 u122 122) u125 125),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3661⟩,⟨⟨Z308,Z5836,Z308,Z308⟩,⟨(R (R Z1488 u21 21) u25 25),(R Z7106 u125 125),(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,(R u112 Z2478 112),Z4033⟩,⟨⟨(R u13 Z620 13),(R Z6158 u122 122),(R u13 Z620 13),(R u13 Z620 13)⟩,⟨(R u96 Z1658 96),(R (R (R (R Z7288 u55 55) u74 74) u119 119) u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z3098,Z4605⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R (R Z6586 u55 55) u119 119),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R Z1973 u98 98),(R (R Z7608 u55 55) u119 119),(R Z1973 u98 98),(R Z1973 u98 98)⟩,Z3420,Z5058⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5363,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u89 Z1286 89),Z6946,(R u89 Z1286 89),(R u89 Z1286 89)⟩,(R (R Z2345 u77 77) u125 125),Z3762⟩,⟨⟨Z356,Z5960,Z356,Z356⟩,⟨(R u96 Z1548 96),(R (R (R Z7154 u55 55) u105 105) u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2673,Z4173⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R (R (R Z6220 u55 55) u74 74) u119 119),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1796,(R Z7331 u125 125),Z1796,Z1796⟩,Z3184,Z4705⟩,⟨⟨Z1024,(R (R Z6650 u105 105) u125 125),Z1024,Z1024⟩,⟨(R u48 Z2039 48),(R Z7733 u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3455,Z5100⟩⟩,⟨⟨⟨Z190,Z5610,Z190,Z190⟩,⟨Z1377,(R Z7013 u122 122),Z1377,Z1377⟩,(R u112 Z2378 112),Z3832⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z6038,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1582 32),(R (R Z7205 u74 74) u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2756 u50 50),Z4289⟩,⟨⟨Z777,(R (R Z6280 u55 55) u119 119),Z777,Z777⟩,⟨Z1854,(R (R Z7396 u122 122) u125 125),Z1854,Z1854⟩,(R u112 (R u96 Z3300 96) 112),Z4816⟩,⟨⟨Z1095,(R (R Z6754 u74 74) u98 98),Z1095,Z1095⟩,⟨(R Z2105 u9 9),(R (R Z7760 u98 98) u122 122),(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z3531,Z5147⟩⟩,⟨⟨⟨Z263,Z5712,Z263,Z263⟩,⟨(R u32 Z1424 32),(R (R Z7050 u74 74) u122 122),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2431 112),Z3878⟩,⟨⟨Z561,Z6108,Z561,Z561⟩,⟨(R u32 Z1642 32),(R (R (R (R Z7253 u55 55) u74 74) u98 98) u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z2891 u119 119),Z4457⟩,⟨⟨Z921,(R (R Z6434 u55 55) u119 119),Z921,Z921⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z7551 u105 105) u125 125),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z3335,Z4926⟩,⟨⟨Z1148,(R Z6856 u105 105),Z1148,Z1148⟩,⟨Z2192,(R Z7789 u123 123),Z2192,Z2192⟩,Z3616,Z5197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5266,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1229 96),(R Z6904 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2285 112),(R (R (R Z7823 u55 55) u105 105) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3675⟩,⟨⟨Z320,Z5848,Z320,Z320⟩,⟨(R u32 Z1520 32),(R Z7138 u105 105),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2482 112),Z4083⟩,⟨⟨(R u13 Z628 13),(R Z6178 u74 74),(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7311,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z3104 u122 122),Z4629⟩,⟨⟨Z993,(R Z6598 u125 125),Z993,Z993⟩,⟨Z1990,(R Z7613 u105 105),Z1990,Z1990⟩,Z3430,Z5068⟩⟩,⟨⟨⟨Z159,Z5391,Z159,Z159⟩,⟨(R u121 (R u89 Z1293 89) 121),(R (R Z6967 u55 55) u119 119),(R u121 (R u89 Z1293 89) 121),(R u121 (R u89 Z1293 89) 121)⟩,(R u48 Z2349 48),Z3767⟩,⟨⟨Z379,Z5974,Z379,Z379⟩,⟨(R u96 Z1558 96),(R (R Z7163 u55 55) u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z2677 u114 114) u115 115),Z4193⟩,⟨⟨(R u13 Z736 13),Z6238,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R Z1813 u97 97),Z7365,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R Z3210 u122 122),Z4729⟩,⟨⟨Z1030,(R (R (R Z6692 u55 55) u119 119) u122 122),Z1030,Z1030⟩,⟨(R u48 Z2048 48),(R (R Z7741 u98 98) u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3488,Z5117⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5658,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u89 Z1388 89),(R (R (R Z7018 u55 55) u105 105) u119 119),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u112 Z2389 112),Z3854⟩,⟨⟨Z518,Z6050,Z518,Z518⟩,⟨(R u96 Z1602 96),(R (R Z7213 u74 74) u123 123),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2776,Z4341⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6362 u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1869,(R Z7499 u123 123),Z1869,Z1869⟩,Z3317,Z4846⟩,⟨⟨(R Z1119 u21 21),(R (R Z6762 u74 74) u123 123),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2139,(R (R (R Z7766 u98 98) u122 122) u123 123),Z2139,Z2139⟩,Z3539,Z5160⟩⟩,⟨⟨⟨Z287,Z5733,Z287,Z287⟩,⟨(R u96 Z1440 96),Z7060,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2435 112),Z3884⟩,⟨⟨Z565,Z6118,Z565,Z565⟩,⟨(R u96 Z1646 96),(R (R Z7263 u74 74) u123 123),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2962,Z4489⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6537 u98 98),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1930,(R (R (R Z7563 u55 55) u119 119) u125 125),Z1930,Z1930⟩,Z3352,Z4942⟩,⟨⟨(R u85 Z1177 85),(R Z6864 u105 105),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2205,(R (R Z7796 u123 123) u125 125),Z2205,Z2205⟩,Z3620,Z5211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5292,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1238 96),(R (R Z6910 u74 74) u105 105),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2306,(R (R (R (R Z7829 u55 55) u105 105) u119 119) u125 125),Z2306,Z2306⟩,Z3699⟩,⟨⟨Z336,Z5856,Z336,Z336⟩,⟨(R u32 Z1530 32),(R Z7145 u105 105),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2487 112),Z4113⟩,⟨⟨(R u13 (R Z639 u9 9) 13),(R (R Z6194 u74 74) u98 98),(R u13 (R Z639 u9 9) 13),(R u13 (R Z639 u9 9) 13)⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R Z7316 u55 55) u119 119),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,Z3114,Z4665⟩,⟨⟨Z1010,(R (R Z6616 u55 55) u119 119),Z1010,Z1010⟩,⟨Z2014,(R (R Z7617 u105 105) u125 125),Z2014,Z2014⟩,Z3436,Z5072⟩⟩,⟨⟨⟨Z173,Z5501,Z173,Z173⟩,⟨Z1307,(R Z6993 u98 98),Z1307,Z1307⟩,(R u48 Z2360 48),Z3774⟩,⟨⟨Z403,(R Z6002 u105 105),Z403,Z403⟩,⟨(R u32 Z1573 32),(R (R (R Z7169 u55 55) u119 119) u125 125),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u49 Z2687 49),Z4213⟩,⟨⟨(R u13 Z740 13),Z6257,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨Z1818,(R Z7374 u122 122),Z1818,Z1818⟩,(R Z3236 u55 55),Z4757⟩,⟨⟨Z1037,(R (R (R Z6700 u55 55) u119 119) u125 125),Z1037,Z1037⟩,⟨(R u112 Z2064 112),(R (R Z7747 u98 98) u125 125),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3500,Z5133⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5684,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u89 Z1400 89),(R (R Z7027 u55 55) u119 119),(R u89 Z1400 89),(R u89 Z1400 89)⟩,(R u48 Z2404 48),Z3864⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z6074 u105 105),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1606 96),(R (R (R Z7223 u55 55) u74 74) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2783 u114 114) u117 117),Z4361⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6386 u55 55) u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1880,(R (R Z7528 u98 98) u122 122),Z1880,Z1880⟩,Z3321,Z4861⟩,⟨⟨(R u85 Z1126 85),(R (R Z6814 u55 55) u119 119),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2156,(R Z7773 u122 122),Z2156,Z2156⟩,Z3572,Z5176⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5743,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1450 96),(R Z7088 u105 105),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2468 48),Z3981⟩,⟨⟨Z590,Z6134,Z590,Z590⟩,⟨(R u96 Z1650 96),(R (R Z7271 u74 74) u125 125),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z3006,Z4525⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R (R Z6554 u55 55) u98 98) u119 119),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1948,(R Z7592 u98 98),Z1948,Z1948⟩,Z3385,Z4981⟩,⟨⟨(R Z1199 u119 119),(R (R Z6868 u105 105) u125 125),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2238 u105 105) u123 123),(R (R Z7804 u55 55) u119 119),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3637,Z5240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z5306,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u96 Z1245 96),(R (R Z6915 u74 74) u123 123),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u13 Z2315 13),(R (R (R Z7845 u55 55) u119 119) u125 125),(R u13 Z2315 13),(R u13 Z2315 13)⟩,Z3706⟩,⟨⟨(R Z349 u69 69),(R Z5887 u74 74),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u32 Z1534 32),(R Z7150 u123 123),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2646,Z4161⟩,⟨⟨(R u13 Z676 13),(R (R Z6206 u74 74) u105 105),(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R Z1787 u3 3),Z7323,(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z3121,Z4689⟩,⟨⟨Z1018,(R (R (R Z6638 u55 55) u105 105) u119 119),Z1018,Z1018⟩,⟨(R Z2027 u119 119),(R (R (R Z7627 u55 55) u119 119) u122 122),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3445,Z5089⟩⟩,⟨⟨⟨Z184,Z5574,Z184,Z184⟩,⟨(R u89 Z1335 89),(R Z7002 u105 105),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u48 Z2364 48),Z3826⟩,⟨⟨Z471,(R Z6022 u123 123),Z471,Z471⟩,⟨(R u32 Z1578 32),(R Z7174 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2748,Z4233⟩,⟨⟨(R Z772 u77 77),Z6270,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1828,(R (R Z7388 u55 55) u119 119),Z1828,Z1828⟩,(R u48 (R u32 Z3274 32) 48),Z4774⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R Z6724 u105 105),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u112 Z2071 112),(R (R (R Z7753 u98 98) u105 105) u125 125),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3508,Z5143⟩⟩,⟨⟨⟨Z251,Z5695,Z251,Z251⟩,⟨(R u32 Z1414 32),(R Z7044 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2411 48),Z3871⟩,⟨⟨Z554,(R Z6094 u123 123),Z554,Z554⟩,⟨(R u32 Z1628 32),(R (R Z7248 u74 74) u98 98),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R Z2865 u55 55),Z4413⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z6414,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1894,(R Z7544 u123 123),Z1894,Z1894⟩,Z3326,Z4910⟩,⟨⟨(R u85 Z1130 85),(R (R Z6845 u98 98) u122 122),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R (R (R Z2186 u74 74) u98 98) u105 105) u122 122),(R (R Z7779 u105 105) u122 122),(R (R (R (R Z2186 u74 74) u98 98) u105 105) u122 122),(R (R (R (R Z2186 u74 74) u98 98) u105 105) u122 122)⟩,Z3591,Z5185⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5823,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1457 96),(R Z7093 u123 123),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2474 112),Z4017⟩,⟨⟨(R Z612 u74 74),Z6148,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1654 96),(R (R Z7280 u74 74) u122 122),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z3023 u51 51) u57 57),Z4549⟩,⟨⟨Z968,(R (R Z6562 u98 98) u123 123),Z968,Z968⟩,⟨Z1959,(R (R Z7601 u55 55) u119 119),Z1959,Z1959⟩,Z3399,Z5015⟩,⟨⟨(R u32 Z1209 32),(R (R (R Z6880 u55 55) u119 119) u125 125),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2255 48),(R Z7811 u125 125),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3644,Z5255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5263,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1218 32),(R Z6894 u105 105),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2274 112),(R (R Z7817 u123 123) u125 125),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3665⟩,⟨⟨Z309,Z5841,Z309,Z309⟩,⟨(R u89 (R u85 Z1497 85) 89),(R Z7128 u98 98),(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,(R u112 Z2479 112),Z4041⟩,⟨⟨(R u13 Z621 13),(R Z6164 u123 123),(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z7289 u55 55) u74 74) u119 119) u125 125),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z3100 u122 122) u123 123),Z4613⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R (R Z6588 u55 55) u119 119),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R Z1975 u98 98),(R Z7609 u122 122),(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z3424,Z5062⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5368,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u89 Z1287 89) 121),(R (R Z6955 u55 55) u119 119),(R u121 (R u89 Z1287 89) 121),(R u121 (R u89 Z1287 89) 121)⟩,(R (R (R Z2346 u77 77) u105 105) u125 125),Z3763⟩,⟨⟨Z374,(R Z5962 u74 74),Z374,Z374⟩,⟨(R u96 Z1549 96),(R (R Z7155 u105 105) u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2674,Z4181⟩,⟨⟨(R Z721 u77 77),(R (R Z6222 u74 74) u122 122),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1798,(R (R (R Z7358 u55 55) u98 98) u119 119),Z1798,Z1798⟩,(R (R Z3206 u122 122) u125 125),Z4713⟩,⟨⟨Z1025,(R (R Z6660 u55 55) u119 119),Z1025,Z1025⟩,⟨(R u48 Z2041 48),(R (R (R Z7737 u55 55) u98 98) u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3456,Z5105⟩⟩,⟨⟨⟨Z191,Z5636,Z191,Z191⟩,⟨Z1380,(R Z7014 u123 123),Z1380,Z1380⟩,(R u112 Z2385 112),Z3847⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6046,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1599 96),(R Z7207 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2759 u50 50),Z4293⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6284 u122 122),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1864,Z7493,Z1864,Z1864⟩,(R u112 (R u96 Z3306 96) 112),Z4828⟩,⟨⟨Z1114,(R (R Z6757 u74 74) u105 105),Z1114,Z1114⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R (R (R Z7763 u55 55) u98 98) u119 119) u122 122),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3533,Z5148⟩⟩,⟨⟨⟨Z267,Z5720,Z267,Z267⟩,⟨(R u32 Z1430 32),(R (R Z7051 u74 74) u123 123),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2432 112),Z3879⟩,⟨⟨Z562,Z6113,Z562,Z562⟩,⟨(R u96 Z1643 96),(R Z7257 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2892,Z4461⟩,⟨⟨Z923,(R (R Z6436 u55 55) u119 119),Z923,Z923⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z7557 u55 55) u119 119),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z3337,Z4927⟩,⟨⟨(R Z1169 u21 21),(R (R Z6859 u55 55) u119 119),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2201,(R (R (R Z7792 u55 55) u119 119) u123 123),Z2201,Z2201⟩,Z3617,Z5198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5267,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1232 96),(R (R Z6907 u74 74) u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2286 112),(R (R Z7824 u105 105) u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3677⟩,⟨⟨(R Z322 u3 3),Z5850,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1521 32),(R (R Z7141 u55 55) u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2483 112),Z4093⟩,⟨⟨(R u13 Z632 13),(R Z6180 u74 74),(R u13 Z632 13),(R u13 Z632 13)⟩,⟨Z1723,Z7312,Z1723,Z1723⟩,Z3107,Z4649⟩,⟨⟨Z999,(R Z6602 u105 105),Z999,Z999⟩,⟨(R Z2002 u55 55),(R (R (R Z7614 u55 55) u105 105) u119 119),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3432,Z5069⟩⟩,⟨⟨⟨Z160,Z5401,Z160,Z160⟩,⟨(R u121 (R u89 Z1296 89) 121),(R Z6968 u122 122),(R u121 (R u89 Z1296 89) 121),(R u121 (R u89 Z1296 89) 121)⟩,(R u48 Z2350 48),Z3769⟩,⟨⟨Z380,Z5978,Z380,Z380⟩,⟨(R u96 Z1559 96),(R Z7166 u125 125),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R (R Z2678 u114 114) u115 115),Z4197⟩,⟨⟨(R u13 Z737 13),Z6239,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z7366 u55 55) u119 119),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,Z3211,Z4741⟩,⟨⟨Z1031,(R (R (R Z6696 u55 55) u119 119) u123 123),Z1031,Z1031⟩,⟨(R u48 Z2050 48),(R (R (R Z7744 u55 55) u98 98) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3495,Z5122⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z5661,(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,⟨(R u89 Z1389 89),(R (R Z7019 u105 105) u122 122),(R u89 Z1389 89),(R u89 Z1389 89)⟩,(R u112 Z2390 112),Z3856⟩,⟨⟨Z519,Z6051,Z519,Z519⟩,⟨(R u96 Z1603 96),(R (R Z7214 u74 74) u125 125),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2780,Z4345⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6366,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1870 u98 98),(R Z7500 u125 125),(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z3318,Z4849⟩,⟨⟨(R u85 Z1122 85),Z6793,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2144,(R (R (R Z7768 u98 98) u123 123) u125 125),Z2144,Z2144⟩,Z3540,Z5167⟩⟩,⟨⟨⟨Z289,Z5738,Z289,Z289⟩,⟨(R u96 Z1444 96),(R (R Z7064 u55 55) u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2436 112),Z3885⟩,⟨⟨Z567,Z6119,Z567,Z567⟩,⟨(R u96 Z1647 96),(R (R Z7264 u74 74) u125 125),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2965,Z4493⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6539 u98 98),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1931,(R (R Z7565 u122 122) u125 125),Z1931,Z1931⟩,Z3375,Z4953⟩,⟨⟨(R u85 Z1185 85),(R (R (R Z6865 u55 55) u105 105) u119 119),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2209,(R Z7798 u105 105),Z2209,Z2209⟩,Z3632,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5303,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u96 Z1241 96),(R Z6911 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2312,(R (R (R Z7830 u105 105) u122 122) u123 123),Z2312,Z2312⟩,Z3701⟩,⟨⟨Z346,Z5872,Z346,Z346⟩,⟨(R u32 Z1531 32),Z7147,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u49 Z2501 49),Z4121⟩,⟨⟨(R u13 (R Z640 u9 9) 13),(R (R Z6196 u74 74) u98 98),(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,⟨(R (R Z1737 u2 2) u50 50),(R Z7317 u122 122),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,Z3115,Z4669⟩,⟨⟨Z1011,(R Z6618 u122 122),Z1011,Z1011⟩,⟨Z2016,(R (R Z7623 u55 55) u119 119),Z2016,Z2016⟩,Z3437,Z5077⟩⟩,⟨⟨⟨Z174,Z5511,Z174,Z174⟩,⟨Z1327,(R (R Z6994 u98 98) u105 105),Z1327,Z1327⟩,(R u48 Z2361 48),Z3794⟩,⟨⟨Z404,Z6006,Z404,Z404⟩,⟨(R u32 Z1575 32),(R (R Z7170 u122 122) u123 123),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u49 Z2698 49),Z4221⟩,⟨⟨Z741,Z6258,Z741,Z741⟩,⟨Z1819,(R Z7375 u123 123),Z1819,Z1819⟩,(R (R (R Z3259 u119 119) u123 123) u125 125),Z4758⟩,⟨⟨Z1040,(R (R Z6704 u122 122) u123 123),Z1040,Z1040⟩,⟨(R u112 Z2065 112),(R (R Z7749 u98 98) u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3503,Z5138⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z5692,(R u13 (R u1 Z212 1) 13),(R u13 (R u1 Z212 1) 13)⟩,⟨Z1403,(R (R (R Z7032 u55 55) u119 119) u123 123),Z1403,Z1403⟩,(R u48 Z2405 48),Z3865⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6078,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1607 96),(R (R Z7224 u74 74) u122 122),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R Z2784 u117 117),Z4389⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6388 u55 55) u119 119),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1881,(R Z7532 u105 105),Z1881,Z1881⟩,Z3322,Z4904⟩,⟨⟨(R u85 Z1127 85),(R Z6839 u98 98),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R (R Z2183 u98 98) u105 105) u122 122),(R Z7774 u123 123),(R (R (R Z2183 u98 98) u105 105) u122 122),(R (R (R Z2183 u98 98) u105 105) u122 122)⟩,Z3574,Z5178⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5744,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1451 96),Z7090,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2471 48),Z3989⟩,⟨⟨Z591,Z6138,Z591,Z591⟩,⟨(R u96 Z1651 96),(R (R Z7273 u74 74) u105 105),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z3009,Z4533⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R (R Z6556 u55 55) u98 98) u119 119),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1953,(R (R (R Z7593 u55 55) u98 98) u119 119),Z1953,Z1953⟩,Z3394,Z5002⟩,⟨⟨Z1201,(R (R Z6874 u55 55) u119 119),Z1201,Z1201⟩,⟨(R (R Z2239 u105 105) u123 123),(R Z7805 u122 122),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3639,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5342,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1247 96),(R (R Z6916 u74 74) u125 125),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2342 u105 105) u125 125),(R (R (R (R Z7849 u55 55) u119 119) u122 122) u123 123),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3756⟩,⟨⟨(R Z350 u69 69),(R Z5943 u122 122),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1535 32),(R Z7151 u125 125),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2652 u50 50) u51 51),Z4165⟩,⟨⟨(R u13 Z679 13),(R (R Z6208 u74 74) u105 105),(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R (R Z1788 u3 3) u51 51),Z7324,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R Z3130 u57 57),Z4693⟩,⟨⟨Z1019,(R (R (R Z6640 u55 55) u105 105) u119 119),Z1019,Z1019⟩,⟨(R Z2028 u119 119),(R (R (R Z7629 u55 55) u119 119) u125 125),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3446,Z5091⟩⟩,⟨⟨⟨Z187,Z5576,Z187,Z187⟩,⟨(R u89 Z1338 89),(R (R Z7005 u55 55) u119 119),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u112 Z2375 112),Z3829⟩,⟨⟨Z472,(R Z6024 u123 123),Z472,Z472⟩,⟨(R u32 Z1579 32),(R Z7175 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2749,Z4241⟩,⟨⟨(R Z773 u77 77),Z6272,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1834,(R (R (R Z7392 u55 55) u119 119) u122 122),Z1834,Z1834⟩,(R u48 (R u32 Z3280 32) 48),Z4779⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R Z6727 u55 55) u119 119),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2073 112),(R (R (R Z7755 u55 55) u98 98) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3510,Z5144⟩⟩,⟨⟨⟨Z256,Z5700,Z256,Z256⟩,⟨(R u32 Z1418 32),(R Z7045 u74 74),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2428 112),Z3874⟩,⟨⟨Z557,(R Z6098 u125 125),Z557,Z557⟩,⟨(R u32 Z1632 32),(R (R Z7249 u74 74) u98 98),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2866,Z4441⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z6418,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1896,(R Z7545 u125 125),Z1896,Z1896⟩,Z3327,Z4911⟩,⟨⟨(R u85 Z1131 85),(R (R Z6846 u98 98) u123 123),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R (R (R Z2187 u74 74) u98 98) u105 105) u122 122),(R (R Z7781 u105 105) u125 125),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u122 122),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u122 122)⟩,Z3613,Z5186⟩⟩,⟨⟨⟨Z300,Z5825,Z300,Z300⟩,⟨(R u96 Z1458 96),(R Z7094 u125 125),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2475 112),Z4021⟩,⟨⟨(R Z614 u74 74),Z6150,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1655 96),(R (R (R Z7283 u55 55) u74 74) u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z3052,Z4569⟩,⟨⟨Z979,(R Z6574 u105 105),Z979,Z979⟩,⟨Z1960,(R Z7603 u123 123),Z1960,Z1960⟩,Z3412,Z5024⟩,⟨⟨(R u32 Z1210 32),(R (R Z6883 u123 123) u125 125),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2260 48),(R (R (R Z7812 u55 55) u119 119) u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3649,Z5258⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19611 ok19611)
