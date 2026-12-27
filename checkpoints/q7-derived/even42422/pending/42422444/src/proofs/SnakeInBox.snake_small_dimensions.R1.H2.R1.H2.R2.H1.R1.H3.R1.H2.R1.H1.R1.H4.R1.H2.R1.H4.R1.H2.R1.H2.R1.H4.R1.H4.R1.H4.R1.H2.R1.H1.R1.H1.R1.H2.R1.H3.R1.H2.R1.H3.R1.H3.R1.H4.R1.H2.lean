import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s26260 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 963849490866135056) (lf 286731) (lf 286731)) (node (lf 12685058213) (lf 9371846805035894243374) (lf 12685058213) (lf 12685058213)) (node (lf 135804250415303) (lf 7453223273088327909388) (lf 135804250415303) (lf 135804250415303)) (lf 9372063017957968232630)) (node (node (lf 82209907429036952849072140) (lf 981897974504865827) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1548349) (lf 9150548940839411433544) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 9002920913168100835342) (lf 6241820749) (lf 6241820749)) (lf 2105473)) (node (node (lf 34636696870927) (lf 8043618169236979400728) (lf 34636696870927) (lf 34636696870927)) (node (lf 178126521466952) (lf 1157560353560641548) (lf 178126521466952) (lf 178126521466952)) (node (lf 1990851) (lf 9076707901557701165092) (lf 1990851) (lf 1990851)) (lf 3506479)) (node (node (lf 1450157) (lf 8043591150937750011934) (lf 1450157) (lf 1450157)) (node (lf 5302181903) (lf 1157536166854606898) (lf 5302181903) (lf 5302181903)) (lf 1648386739964330030) (lf 3162467))) (node (node (node (lf 5033271307) (lf 963856087935901724) (lf 5033271307) (lf 5033271307)) (node (lf 1499315) (lf 9372026952319524274228) (lf 1499315) (lf 1499315)) (node (lf 8120901717) (lf 9002902897670079692812) (lf 8120901717) (lf 8120901717)) (lf 2056315)) (node (node (lf 116558702772356) (lf 1144050653250650147) (lf 116558702772356) (lf 116558702772356)) (node (lf 12685058205) (lf 8855419053356566134862) (lf 12685058205) (lf 12685058205)) (node (lf 6376087639) (lf 8560027925209495666714) (lf 6376087639) (lf 6376087639)) (lf 3318163)) (node (node (lf 1319071) (lf 9150296715071022415900) (lf 1319071) (lf 1319071)) (node (lf 1035941177416278210) (lf 1157540562485264398) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 66528037642281) (lf 7748542335944778924082) (lf 66528037642281) (lf 66528037642281)) (lf 3375425)) (node (node (lf 12819226767) (lf 7896134291938117009438) (lf 12819226767) (lf 12819226767)) (node (lf 7583965261) (lf 1107994370789785670) (lf 7583965261) (lf 7583965261)) (lf 16309182643) (lf 3441009))) (node (node (node (lf 95117487743109) (lf 981877083783626787) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416639157) (lf 8043681238323460374586) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905947) (lf 9224470992137856385036) (lf 52232909905947) (lf 52232909905947)) (lf 139105067229371)) (node (node (lf 1269787) (lf 8043492064049366286352) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 9298239996915272777818) (lf 17114325179) (lf 17114325179)) (node (lf 14966972575) (lf 9224263834251578359834) (lf 14966972575) (lf 14966972575)) (lf 3244303)) (node (node (lf 1026915284316102788) (lf 9371765730346996776988) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127557846040777) (lf 945844442769276954) (lf 127557846040777) (lf 127557846040777)) (node (lf 9150666052579048063176) (lf 9002920943954426413126) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260743)) (node (node (lf 11879653521) (lf 8855256902879259574312) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157846528083) (lf 1108000967859552338) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 139104664461525) (lf 3506553))) (node (node (node (lf 43433863553039) (lf 981884780365135907) (lf 43433863553039) (lf 43433863553039)) (node (lf 11585104751532957909018) (lf 9371909862027747311674) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138003676356811) (lf 9076536752677232869390) (lf 138003676356811) (lf 138003676356811)) (lf 16980599029)) (node (node (lf 981886983952629915) (lf 9150485859658302554128) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564849) (lf 801729253753634828) (lf 1564849) (lf 1564849)) (node (lf 1810641) (lf 7305712384087305895972) (lf 1810641) (lf 1810641)) (lf 3408159)) (node (node (lf 11879653541) (lf 9298140883638609985564) (lf 11879653541) (lf 11879653541)) (node (lf 119860593516738) (lf 1157522971775352868) (lf 119860593516738) (lf 119860593516738)) (node (lf 138554573095116) (lf 9224471026222716846154) (lf 138554573095116) (lf 138554573095116)) (lf 3277139)) (node (node (lf 133053390700723) (lf 9298086847040151207976) (lf 133053390700723) (lf 133053390700723)) (node (lf 7852499029) (lf 7748272099076415275020) (lf 7852499029) (lf 7852499029)) (lf 1684412239320891446) (lf 3383707)))) (node (node (node (node (lf 1155205) (lf 1135014318145765392) (lf 1155205) (lf 1155205)) (node (lf 65424767508531) (lf 9150512897748741242926) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804116164807) (lf 9076536751577721241612) (lf 135804116164807) (lf 135804116164807)) (lf 2039929)) (node (node (lf 936845490254913676) (lf 1144030862041055267) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8389107771) (lf 9371927884122838220872) (lf 8389107771) (lf 8389107771)) (node (lf 6241755165) (lf 9076743918260092289038) (lf 6241755165) (lf 6241755165)) (lf 1056881)) (node (node (lf 10551960982613844549646) (lf 9372062965723380514840) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 21743960140) (lf 1157509776159227918) (lf 21743960140) (lf 21743960140)) (node (lf 15638241445) (lf 9224317882944665042980) (lf 15638241445) (lf 15638241445)) (lf 3309875)) (node (node (lf 12684992653) (lf 7379535385880762466334) (lf 12684992653) (lf 12684992653)) (node (lf 122609439695047) (lf 1098976176418750514) (lf 122609439695047) (lf 122609439695047)) (lf 13577380161131920359472) (lf 3309923))) (node (node (node (lf 1155085) (lf 1135014318951071772) (lf 1155085) (lf 1155085)) (node (lf 16577454263) (lf 8855337975369133785142) (lf 16577454263) (lf 16577454263)) (node (lf 8120901657) (lf 8560199054298754662412) (lf 8120901657) (lf 8120901657)) (lf 68727732002907)) (node (node (lf 14429708441) (lf 9371630615761105649680) (lf 14429708441) (lf 14429708441)) (node (lf 4228341815) (lf 9372062995410194464846) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 7305712378589747757082) (lf 6376054863) (lf 6376054863)) (lf 3449251)) (node (node (lf 303139) (lf 7379454319987958022172) (lf 303139) (lf 303139)) (node (lf 5973286983) (lf 1107963581577830414) (lf 5973286983) (lf 5973286983)) (node (lf 1621361844068098088) (lf 9224281861844227407922) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3506497)) (node (node (lf 3288703017) (lf 8043744273325080887326) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 1126008767151816774) (lf 7583965201) (lf 7583965201)) (lf 68727597867061) (lf 3178869))) (node (node (node (lf 112711552966797) (lf 918828887084204067) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622761) (lf 9371846811632964010042) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694811) (lf 7453178238191565750286) (lf 67626072694811) (lf 67626072694811)) (lf 1144052860663513306)) (node (node (lf 50029725442059) (lf 8855220860888101011472) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819226783) (lf 9298276037806919712880) (lf 12819226783) (lf 12819226783)) (node (lf 761945) (lf 9076707896060143026202) (lf 761945) (lf 761945)) (lf 3490065)) (node (node (lf 15503581353) (lf 8855274910680699322396) (lf 15503581353) (lf 15503581353)) (node (lf 58829979623499) (lf 1157552657918656538) (lf 58829979623499) (lf 58829979623499)) (node (lf 9150666052579047833768) (lf 9002956972751445442630) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3195211)) (node (node (lf 32439284441139) (lf 7600896320263237877800) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953392339) (lf 1157559260223012968) (lf 120410953392339) (lf 120410953392339)) (lf 9298276040563618513076) (lf 3219847))) (node (node (node (lf 9961593105864873598986) (lf 1144021519950659638) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16845873339) (lf 9371927876426256826426) (lf 16845873339) (lf 16845873339)) (node (lf 138003407855771) (lf 7748434229762512535566) (lf 138003407855771) (lf 138003407855771)) (lf 9445872513900345000124)) (node (node (lf 51129237069837) (lf 9372026932528314974224) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548449) (lf 909815644810723340) (lf 1548449) (lf 1548449)) (node (lf 2105561) (lf 9002812838871671652388) (lf 2105561) (lf 2105561)) (lf 3260709)) (node (node (lf 15637881001) (lf 9372080982320913285148) (lf 15637881001) (lf 15637881001)) (node (lf 12249052440094493458444) (lf 1157536165915082788) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 138553767592108) (lf 3424597)) (node (node (lf 64324987412517) (lf 9298140890235679752232) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443449557) (lf 9224011624975863758860) (lf 16443449557) (lf 16443449557)) (lf 140204444672215) (lf 112163272884259)))) (node (node (node (node (lf 4899151889) (lf 1116976278524944408) (lf 4899151889) (lf 4899151889)) (node (lf 12416639155) (lf 9371765743541136310324) (lf 12416639155) (lf 12416639155)) (node (lf 14967038151) (lf 7748434228663000907788) (lf 14967038151) (lf 14967038151)) (lf 113643749955257345633878072)) (node (node (lf 12147957893) (lf 1144031961552699427) (lf 12147957893) (lf 12147957893)) (node (lf 4094009373) (lf 9372062992111659581512) (lf 4094009373) (lf 4094009373)) (node (lf 16980353243) (lf 9224416950041839468558) (lf 16980353243) (lf 16980353243)) (lf 2105585)) (node (node (lf 12819095695) (lf 6715326497336932417564) (lf 12819095695) (lf 12819095695)) (node (lf 179225630408775) (lf 1157522970298957838) (lf 179225630408775) (lf 179225630408775)) (node (lf 16577798375) (lf 9224471005331995918372) (lf 16577798375) (lf 16577798375)) (lf 3359031)) (node (node (lf 4228243471) (lf 8043618172535514284062) (lf 4228243471) (lf 4228243471)) (node (lf 8191291231262545068174) (lf 1157562555134066738) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16846332147) (lf 3309929))) (node (node (node (lf 42333143932939) (lf 927828389891694622) (lf 42333143932939) (lf 42333143932939)) (node (lf 3825655849) (lf 7896134305132256542774) (lf 3825655849) (lf 3825655849)) (node (lf 14564384921) (lf 8560235083095773691916) (lf 14564384921) (lf 14564384921)) (lf 69827243630651)) (node (node (lf 14362591384) (lf 7600761199080276983824) (lf 14362591384) (lf 14362591384)) (node (lf 4228309023) (lf 9372062998708729348180) (lf 4228309023) (lf 4228309023)) (node (lf 14967070935) (lf 9002812833374113513498) (lf 14967070935) (lf 14967070935)) (lf 3178761)) (node (node (lf 1315075283132653602) (lf 9297933718055750565916) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 860233) (lf 1157562552718147598) (lf 860233) (lf 860233)) (node (lf 132506789404841) (lf 9224317890641246437426) (lf 132506789404841) (lf 132506789404841)) (lf 3195205)) (node (node (lf 7583703081) (lf 9371927861033094037534) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 1157552661139882058) (lf 14027448465) (lf 14027448465)) (lf 1675405039931916340) (lf 3211639))) (node (node (node (lf 918828892453732493) (lf 981880382318559267) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622825) (lf 9150512904345811009594) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439179) (lf 9076491716680959082510) (lf 121510733439179) (lf 121510733439179)) (lf 1144052310303523002)) (node (node (lf 50031738740763) (lf 9371765723749927010320) (lf 50031738740763) (lf 50031738740763)) (node (lf 516153) (lf 88520082333708) (lf 516153) (lf 516153)) (node (lf 1056849) (lf 9076743924857162055706) (lf 1056849) (lf 1056849)) (lf 3473689)) (node (node (lf 126456052433064) (lf 7527172387765978988572) (lf 126456052433064) (lf 126456052433064)) (node (lf 58829979607051) (lf 1107974029354909722) (lf 58829979607051) (lf 58829979607051)) (node (lf 8255266891) (lf 9076897071433748742214) (lf 8255266891) (lf 8255266891)) (lf 3342667)) (node (node (lf 1378133375436873762) (lf 9297996775047603634216) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1089988771796639938) (lf 1157562559563251828) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 9298276040562678857908) (lf 3375485))) (node (node (node (lf 113260302041231) (lf 981891933633462330) (lf 113260302041231) (lf 113260302041231)) (node (lf 12819325083) (lf 9372062984415078187066) (lf 12819325083) (lf 12819325083)) (node (lf 9224371956933029675162) (lf 7453376396575170412558) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8523833407)) (node (node (lf 10478164998020239958028) (lf 6862891440528599253016) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1450145) (lf 1157540562351046668) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 7748524313849688014884) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391789)) (node (node (lf 12483674284) (lf 6862963501421172195358) (lf 12483674284) (lf 12483674284)) (node (lf 13758980237) (lf 1157559255659610148) (lf 13758980237) (lf 13758980237)) (lf 8523751503) (lf 3318163)) (node (node (lf 134702591025331) (lf 9372062974519473537064) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106587207) (lf 7453178237092054122508) (lf 48934106587207) (lf 48934106587207)) (lf 140204310421719) (lf 711647908310794256)))) (node (node (node (node (lf 145140367032336) (lf 878304192388087836) (lf 145140367032336) (lf 145140367032336)) (node (lf 16577405111) (lf 9371873829932193398836) (lf 16577405111) (lf 16577405111)) (node (lf 5973401673) (lf 9224173754562449391628) (lf 5973401673) (lf 5973401673)) (lf 9445854497302812360920)) (node (node (lf 14295474309) (lf 1144034160575987747) (lf 14295474309) (lf 14295474309)) (node (lf 12685107373) (lf 8855401038958056620110) (lf 12685107373) (lf 12685107373)) (node (lf 16980353229) (lf 6567779565245240213530) (lf 16980353229) (lf 16980353229)) (lf 3227907)) (node (node (lf 270367) (lf 7600770212876601507868) (lf 270367) (lf 270367)) (node (lf 127007486189767) (lf 1157533965415399438) (lf 127007486189767) (lf 127007486189767)) (node (lf 2023655) (lf 8560181060790966075442) (lf 2023655) (lf 2023655)) (lf 3522871)) (node (node (lf 11879702671) (lf 9371783745845017919518) (lf 11879702671) (lf 11879702671)) (node (lf 999912930287337614) (lf 1157540566243360838) (lf 999912930287337614) (lf 999912930287337614)) (lf 16577880275) (lf 3260783))) (node (node (node (lf 42334217707533) (lf 1080950779503992862) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639541) (lf 9150666024534118629430) (lf 8120639541) (lf 8120639541)) (node (lf 14564270233) (lf 9003056020057410568204) (lf 14564270233) (lf 14564270233)) (lf 13946306041455445884986)) (node (node (lf 1253401) (lf 6862900443329807499280) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 9150666042126304673878) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 7748524308352129875994) (lf 14967038159) (lf 14967038159)) (lf 3178765)) (node (node (lf 95119098552453) (lf 6862999529118679597084) (lf 95119098552453) (lf 95119098552453)) (node (lf 118761216090310) (lf 1157522971104264218) (lf 118761216090310) (lf 118761216090310)) (node (lf 136905372803273) (lf 9076897060438632464434) (lf 136905372803273) (lf 136905372803273)) (lf 3342661)) (node (node (lf 11879702673) (lf 8855220874082240544808) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 1126010966175072330) (lf 16174948553) (lf 16174948553)) (lf 139104933028053) (lf 3408249))) (node (node (node (lf 25839664226315) (lf 981883680853491747) (lf 25839664226315) (lf 25839664226315)) (node (lf 67624193450035) (lf 9150539925943575281722) (lf 67624193450035) (lf 67624193450035)) (node (lf 121510733373595) (lf 7453223274187839537166) (lf 121510733373595) (lf 121510733373595)) (lf 14020102025499227619388)) (node (node (lf 120407194837147) (lf 9371783738148436525072) (lf 120407194837147) (lf 120407194837147)) (node (lf 1056825) (lf 1157503178955145228) (lf 1056825) (lf 1056825)) (node (lf 1827025) (lf 9224416956638909235226) (lf 1827025) (lf 1827025)) (lf 3391773)) (node (node (lf 1384489) (lf 8043708243428550230044) (lf 1384489) (lf 1384489)) (node (lf 12175328519692063694858) (lf 1157562553523453978) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16980418765) (lf 9224317903835385970762) (lf 16980418765) (lf 16980418765)) (lf 3539277)) (node (node (lf 102266796671155) (lf 9371846801737359360040) (lf 102266796671155) (lf 102266796671155)) (node (lf 5973385299) (lf 6051171644292049518604) (lf 5973385299) (lf 5973385299)) (lf 66528440148023) (lf 3473789))) (node (node (node (lf 1140973581) (lf 1144024264971190307) (lf 1140973581) (lf 1140973581)) (node (lf 16845856947) (lf 9150512912042392404040) (lf 16845856947) (lf 16845856947)) (node (lf 1810525) (lf 9076689875064563744782) (lf 1810525) (lf 1810525)) (lf 1153061709118619838)) (node (node (lf 121508719730843) (lf 6862900447727854010392) (lf 121508719730843) (lf 121508719730843)) (node (lf 1630403) (lf 1157552656979132428) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 9224263839749136498724) (lf 1990885) (lf 1990885)) (lf 3359023)) (node (node (lf 1417261) (lf 7895990176750040891422) (lf 1417261) (lf 1417261)) (node (lf 5436465167) (lf 1157562554194542628) (lf 5436465167) (lf 5436465167)) (lf 8523472943) (lf 3473761)) (node (node (lf 12148170917) (lf 8043618181331607306286) (lf 12148170917) (lf 12148170917)) (node (lf 65427317907527) (lf 9076491715581447454732) (lf 65427317907527) (lf 65427317907527)) (lf 140204310192311) (lf 810727101253836816))))) (node (node (node (node (node (lf 17314365450) (lf 963877532305375248) (lf 17314365450) (lf 17314365450)) (node (lf 16443154597) (lf 7896134300734210031662) (lf 16443154597) (lf 16443154597)) (node (lf 14564384967) (lf 7748371178268217606156) (lf 14564384967) (lf 14564384967)) (lf 9150697582724241866934)) (node (node (lf 792721505079378060) (lf 1080977167783411747) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 4094124085) (lf 9371909869724328706120) (lf 4094124085) (lf 4094124085)) (node (lf 8389369941) (lf 9076707889463073259534) (lf 8389369941) (lf 8389369941)) (lf 1056895)) (node (node (lf 52228882915343) (lf 8043681219631762702360) (lf 52228882915343) (lf 52228882915343)) (node (lf 178126521466952) (lf 1125988426924900364) (lf 178126521466952) (lf 178126521466952)) (node (lf 133056343867586) (lf 9224281854147646013476) (lf 133056343867586) (lf 133056343867586)) (lf 3162419)) (node (node (lf 12684992677) (lf 6863008537417445982238) (lf 12684992677) (lf 12684992677)) (node (lf 6375989263) (lf 945853789087875122) (lf 6375989263) (lf 6375989263)) (lf 1974385) (lf 3195235))) (node (node (node (lf 1812062219) (lf 963877533110681628) (lf 1812062219) (lf 1812062219)) (node (lf 16577388723) (lf 9372062981116543303732) (lf 16577388723) (lf 16577388723)) (node (lf 5973385241) (lf 9076689873965052117004) (lf 5973385241) (lf 5973385241)) (lf 69827377979499)) (node (node (lf 116560313417880) (lf 1144050657881211000) (lf 116560313417880) (lf 116560313417880)) (node (lf 16980091061) (lf 9298140911126400680014) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 9002749782979330211866) (lf 6376087631) (lf 6376087631)) (lf 3326211)) (node (node (lf 1319069) (lf 9297870667660967264284) (lf 1319069) (lf 1319069)) (node (lf 1035945575462789314) (lf 1044923633766301710) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 62129453998121) (lf 8560199075189475590194) (lf 62129453998121) (lf 62129453998121)) (lf 3408193)) (node (node (lf 1450033) (lf 8043708244528061857822) (lf 1450033) (lf 1450033)) (node (lf 5436448785) (lf 1157560357452955718) (lf 5436448785) (lf 5436448785)) (lf 9224480056519836713138) (lf 3457393))) (node (node (node (lf 112709673787525) (lf 1080956277062172707) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416639145) (lf 8855337977568157040698) (lf 12416639145) (lf 12416639145)) (node (lf 52232909840411) (lf 6051225688587089690638) (lf 52232909840411) (lf 52232909840411)) (lf 139105067032763)) (node (node (lf 17044376608779) (lf 8855148803294062952464) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819292335) (lf 9298276025712291807322) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 7748542322750639390746) (lf 17114587295) (lf 17114587295)) (lf 3260687)) (node (node (lf 1026919682362613892) (lf 7379535384781250838556) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1663051) (lf 1157540563290570778) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 9076707920249398837318) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293511)) (node (node (lf 16174686377) (lf 9150404808059149271080) (lf 16174686377) (lf 16174686377)) (node (lf 185823237144659) (lf 1157560358258262098) (lf 185823237144659) (lf 185823237144659)) (lf 139104664461493) (lf 3539321))) (node (node (node (lf 43433863667727) (lf 1080963973643681827) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685107379) (lf 8855419042361449857082) (lf 12685107379) (lf 12685107379)) (node (lf 122610245001371) (lf 9224110705267177717774) (lf 122610245001371) (lf 122610245001371)) (lf 139105067245789)) (node (node (lf 119859250954395) (lf 7896134284241535614992) (lf 119859250954395) (lf 119859250954395)) (node (lf 1564833) (lf 891801246301208588) (lf 1564833) (lf 1564833)) (node (lf 2105565) (lf 7453286336677250744356) (lf 2105565) (lf 2105565)) (lf 3490079)) (node (node (lf 12416524453) (lf 9371927859933582409756) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 891802896977936420) (lf 1679437) (lf 1679437)) (node (lf 138554573095084) (lf 9224480033421971603530) (lf 138554573095084) (lf 138554573095084)) (lf 3293523)) (node (node (lf 1482805) (lf 9371873823335123632168) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230546) (lf 8559928838321111941132) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1684415537855774774) (lf 3539327)))) (node (node (node (node (lf 11074117765) (lf 1143993478645309456) (lf 11074117765) (lf 11074117765)) (node (lf 65425170161715) (lf 9298086850338686091310) (lf 65425170161715) (lf 65425170161715)) (node (lf 14430134471) (lf 9224110704167666089996) (lf 14430134471) (lf 14430134471)) (lf 66528440393833)) (node (node (lf 10537345157) (lf 1080981565829988387) (lf 10537345157) (lf 10537345157)) (node (lf 4094074925) (lf 9298239987019668127816) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 9224317870850037137422) (lf 8389369885) (lf 8389369885)) (lf 2105599)) (node (node (lf 10671579279) (lf 9372080980121890029592) (lf 10671579279) (lf 10671579279)) (node (lf 1630279) (lf 738678859104550926) (lf 1630279) (lf 1630279)) (node (lf 2007269) (lf 9076843009546522525732) (lf 2007269) (lf 2007269)) (lf 3326259)) (node (node (lf 1548461) (lf 7527109338470707314718) (lf 1548461) (lf 1548461)) (node (lf 113813078204559) (lf 1107983375673507890) (lf 113813078204559) (lf 113813078204559)) (lf 16175145137) (lf 3342691))) (node (node (node (lf 15944059559947) (lf 1144000075715076124) (lf 15944059559947) (lf 15944059559947)) (node (lf 2023607) (lf 9150485880549023481910) (lf 2023607) (lf 2023607)) (node (lf 14564384981) (lf 9002920912068589207564) (lf 14564384981) (lf 14564384981)) (lf 68727732002875)) (node (node (lf 14429905049) (lf 5829873768000938803216) (lf 14429905049) (lf 14429905049)) (node (lf 4228341807) (lf 9372081009808703979598) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 7453286331179692605466) (lf 8523604055) (lf 8523604055)) (lf 3482023)) (node (node (lf 417827) (lf 8043537106642709839900) (lf 417827) (lf 417827)) (node (lf 7047028807) (lf 1107974028549603342) (lf 7047028807) (lf 7047028807)) (node (lf 1621357445551554600) (lf 8560235103986494619698) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3522881)) (node (node (lf 3288702993) (lf 8855419026968287068190) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 1157562556476244038) (lf 14027448525) (lf 14027448525)) (lf 66528305913909) (lf 3277173))) (node (node (node (lf 774704907479523460) (lf 963877534184423468) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416622745) (lf 8043699252721969889338) (lf 12416622745) (lf 12416622745)) (node (lf 67626072629275) (lf 7748326143371455447054) (lf 67626072629275) (lf 67626072629275)) (lf 1144052860663513274)) (node (node (lf 50031738724379) (lf 9371729694952907980816) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 9372063014101892137072) (lf 17114325167) (lf 17114325167)) (node (lf 761937) (lf 9224281848650087874586) (lf 761937) (lf 761937)) (lf 3375385)) (node (node (lf 15503646889) (lf 9150422815860589019164) (lf 15503646889) (lf 15503646889)) (node (lf 50032947060747) (lf 1098966830100152346) (lf 50032947060747) (lf 50032947060747)) (node (lf 9150666052578913616040) (lf 9224317901636362715206) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3244363)) (node (node (lf 11289668611578937106466) (lf 8043618178033072422952) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 133605092925651) (lf 1157560359734657128) (lf 133605092925651) (lf 133605092925651)) (lf 9298276040563618382004) (lf 3244411))) (node (node (node (lf 113811198713999) (lf 927843783054671907) (lf 113811198713999) (lf 113811198713999)) (node (lf 138001394393243) (lf 9150666026733141884986) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003407790235) (lf 8560090969007209201678) (lf 138003407790235) (lf 138003407790235)) (lf 2089087)) (node (node (lf 10478020867438799962124) (lf 9372062961325334003728) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 2105533) (lf 945832893064945676) (lf 2105533) (lf 2105533)) (node (lf 1777825) (lf 9076599815166644076580) (lf 1777825) (lf 1777825)) (lf 3309861)) (node (node (lf 1044936280432255140) (lf 6862945487022662680606) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14027432139) (lf 1157540563961659428) (lf 14027432139) (lf 14027432139)) (lf 8523751531) (lf 3359063)) (node (node (lf 11363464596172608782372) (lf 9371927866530652176424) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16443482325) (lf 6051225687487578062860) (lf 16443482325) (lf 16443482325)) (lf 140204444672183) (lf 113262784528419)))) (node (node (node (node (lf 4899282961) (lf 878288799225069596) (lf 4899282961) (lf 4899282961)) (node (lf 12416639155) (lf 8043618184630142189620) (lf 12416639155) (lf 12416639155)) (node (lf 16577650887) (lf 8560090967907697573900) (lf 16577650887) (lf 16577650887)) (lf 136905775554793)) (node (node (lf 14295441541) (lf 1080983764853276707) (lf 14295441541) (lf 14295441541)) (node (lf 8389107757) (lf 9372081006510169096264) (lf 8389107757) (lf 8389107757)) (node (lf 14832853149) (lf 9076897040647423164430) (lf 14832853149) (lf 14832853149)) (lf 3162371)) (node (node (lf 14966579343) (lf 6862900449926877265948) (lf 14966579343) (lf 14966579343)) (node (lf 179226167279687) (lf 891790796242821134) (lf 179226167279687) (lf 179226167279687)) (node (lf 15638257863) (lf 9224480012531250675748) (lf 15638257863) (lf 15638257863)) (lf 3408183)) (node (node (lf 1360121175547961358) (lf 8855274911780210950174) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 936862535504150670) (lf 909835987185123398) (lf 936862535504150670) (lf 936862535504150670)) (lf 16443662547) (lf 3162479))) (node (node (node (lf 42334217674763) (lf 963857187447529502) (lf 42334217674763) (lf 42334217674763)) (node (lf 3825655833) (lf 9150512902146787754038) (lf 3825655833) (lf 3825655833)) (node (lf 14564368585) (lf 9002956940865608237068) (lf 14564368585) (lf 14564368585)) (lf 69827243499579)) (node (node (lf 117659959279768) (lf 8043483056850111528976) (lf 117659959279768) (lf 117659959279768)) (node (lf 8523341879) (lf 9372081013107238862932) (lf 8523341879) (lf 8523341879)) (node (lf 14967070927) (lf 9076599809669085937690) (lf 14967070927) (lf 14967070927)) (lf 3211529)) (node (node (lf 1315079681179164706) (lf 6862972507520915324956) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 128107132035271) (lf 738678859909857306) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608430249) (lf 9003056040948131495986) (lf 128108608430249) (lf 128108608430249)) (lf 3227973)) (node (node (lf 7583703057) (lf 9372026940224896368670) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 1157559258209747018) (lf 14027432137) (lf 14027432137)) (lf 1675407238955171892) (lf 3252619))) (node (node (node (lf 918828892453707908) (lf 1080959575597105187) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16711622809) (lf 9298086856935755857978) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139091) (lf 9224065669270903930894) (lf 138003542139091) (lf 138003542139091)) (lf 2072701)) (node (node (lf 50031738707979) (lf 7379535378184181071888) (lf 50031738707979) (lf 50031738707979)) (node (lf 516145) (lf 141303619682337) (lf 516145) (lf 516145)) (node (lf 106390194915959185433296928) (lf 9224317877447106904090) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490073)) (node (node (lf 15436464296) (lf 8043681221830785957916) (lf 15436464296) (lf 15436464296)) (node (lf 12175256455500821782538) (lf 1107970179386490906) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16980517069) (lf 9224471024023693590598) (lf 16980517069) (lf 16980517069)) (lf 3391821)) (node (node (lf 102816619602099) (lf 9371783751342576058408) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970819895490) (lf 1126035157578367094) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 2023543) (lf 3391869))) (node (node (node (lf 113261375783055) (lf 1144016568389681187) (lf 113261375783055) (lf 113261375783055)) (node (lf 16845889723) (lf 9372080998813587701818) (lf 16845889723) (lf 16845889723)) (node (lf 9224371956933029609626) (lf 7748524301755060109326) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8523800671)) (node (node (lf 10537361549) (lf 7379400274593406222360) (lf 10537361549) (lf 10537361549)) (node (lf 2105521) (lf 1044912086343491596) (lf 2105521) (lf 2105521)) (node (lf 876579) (lf 8560181053094384680996) (lf 876579) (lf 876579)) (lf 3440941)) (node (node (lf 1425580) (lf 8043555122140730982430) (lf 1425580) (lf 1425580)) (node (lf 990906280989769868) (lf 1107975679092113444) (lf 990906280989769868) (lf 990906280989769868)) (lf 8523751471) (lf 3375457)) (node (node (lf 103915996995749) (lf 9372080988917983051816) (lf 103915996995749) (lf 103915996995749)) (node (lf 65426915254355) (lf 7748326142271943819276) (lf 65426915254355) (lf 65426915254355)) (lf 135805995245751) (lf 756683904920084496)))) (node (node (node (node (lf 145140367032344) (lf 900827138327379996) (lf 145140367032344) (lf 145140367032344)) (node (lf 16577405111) (lf 8043735278220454035508) (lf 16577405111) (lf 16577405111)) (node (lf 8120901719) (lf 7453376395475658784780) (lf 8120901719) (lf 8120901719)) (lf 9445854497302812229816)) (node (node (lf 14295670941) (lf 1117024657037197347) (lf 14295670941) (lf 14295670941)) (node (lf 12685107357) (lf 9150548944137946316878) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 7305649328194964455450) (lf 14832738461) (lf 14832738461)) (lf 3252619)) (node (node (lf 270365) (lf 7895918118056491204636) (lf 270365) (lf 270365)) (node (lf 127008023060679) (lf 909815644944941070) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892551) (lf 9002902918560800620594) (lf 1892551) (lf 1892551)) (lf 3391803)) (node (node (lf 1564847) (lf 8043681222930297585694) (lf 1564847) (lf 1564847)) (node (lf 5436465229) (lf 1044943976006484038) (lf 5436465229) (lf 5436465229)) (lf 16577880243) (lf 3285391))) (node (node (node (lf 42334217805837) (lf 1144001175226703902) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825541145) (lf 9372026953419035902006) (lf 3825541145) (lf 3825541145)) (node (lf 16711884953) (lf 9076842996352382992396) (lf 16711884953) (lf 16711884953)) (lf 13946306040904549089338)) (node (node (lf 1261056277933719577) (lf 7379409277394614468624) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12819325111) (lf 9372026971011221946454) (lf 12819325111) (lf 12819325111)) (node (lf 17114587351) (lf 8560181047596826542106) (lf 17114587351) (lf 17114587351)) (lf 3244301)) (node (node (lf 125905692598437) (lf 8043591149838238384156) (lf 125905692598437) (lf 125905692598437)) (node (lf 127557309112518) (lf 891801247240732698) (lf 127557309112518) (lf 127557309112518)) (node (lf 136905372803241) (lf 9224471013028577312818) (lf 136905372803241) (lf 136905372803241)) (lf 3162439)) (node (node (lf 16174686383) (lf 9150368779262130241576) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 1157562556744679498) (lf 16174948497) (lf 16174948497)) (lf 139104933028021) (lf 3424633))) (node (node (node (lf 43431850270731) (lf 900819985864507427) (lf 43431850270731) (lf 43431850270731)) (node (lf 67623924949019) (lf 9298113878533520130106) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003542139035) (lf 7748371179367729233934) (lf 138003542139035) (lf 138003542139035)) (lf 114852675792889672658288700)) (node (node (lf 120409073901723) (lf 7527172381168909221904) (lf 120409073901723) (lf 120409073901723)) (node (lf 96718788214909369626001440) (lf 725164211797442572) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105567) (lf 9076897047244492931098) (lf 2105567) (lf 2105567)) (lf 3440925)) (node (node (lf 3288670245) (lf 8043735265026314502172) (lf 3288670245) (lf 3288670245)) (node (lf 120410416455883) (lf 801730896981164065) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980418733) (lf 9003056054142271029322) (lf 16980418733) (lf 16980418733)) (lf 3162451)) (node (node (lf 1089973376620331187) (lf 7896134297435675148328) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 6241820755) (lf 6567680478356856487948) (lf 6241820755) (lf 6241820755)) (lf 69826975031351) (lf 3506557))) (node (node (node (lf 3288473615) (lf 1144024269602144328) (lf 3288473615) (lf 3288473615)) (node (lf 138001260109979) (lf 9298086864632337252424) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241869901) (lf 9224263827654508593166) (lf 6241869901) (lf 6241869901)) (lf 9445881521099733975230)) (node (node (lf 12684861581) (lf 7379409281792660979736) (lf 12684861581) (lf 12684861581)) (node (lf 1663171) (lf 1157559254048997388) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 7748542328248197529636) (lf 1876163) (lf 1876163)) (lf 3408175)) (node (node (lf 1351112876781576204) (lf 8043564129339985739806) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 5302214727) (lf 891810593559330866) (lf 5302214727) (lf 5302214727)) (lf 1648386740367212622) (lf 3490145)) (node (node (lf 134702322573477) (lf 7600959373956556062766) (lf 134702322573477) (lf 134702322573477)) (node (lf 12617996333166656897094) (lf 9224065668171392303116) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 135805189939383) (lf 837748699420712976))))) (node (node (node (node (node (lf 1597573) (lf 981863889644052496) (lf 1597573) (lf 1597573)) (node (lf 9002857885867424759972) (lf 8043708253324154880046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631495) (lf 8560027917512914272268) (lf 122609976631495) (lf 122609976631495)) (lf 9372063017957162926262)) (node (node (lf 7674638256168252850316) (lf 1117005965339246627) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124077) (lf 9150566955237920948296) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 9224281842053018107918) (lf 6241820701) (lf 6241820701)) (lf 1056893)) (node (node (lf 52231030431771) (lf 9371846792941266337816) (lf 52231030431771) (lf 52231030431771)) (node (lf 21743894600) (lf 1157562552583929868) (lf 21743894600) (lf 21743894600)) (node (lf 1908965) (lf 8560235096289913225252) (lf 1908965) (lf 1908965)) (lf 3195187)) (node (node (lf 11611185293) (lf 7379517371482252951582) (lf 11611185293) (lf 11611185293)) (node (lf 114912858300615) (lf 1157540564901183538) (lf 114912858300615) (lf 114912858300615)) (lf 7584161873) (lf 3228003))) (node (node (node (lf 5033287691) (lf 981870486713819164) (lf 5033287691) (lf 5033287691)) (node (lf 16577388723) (lf 9372080995515052818484) (lf 16577388723) (lf 16577388723)) (node (lf 8120901705) (lf 9224263826554996965388) (lf 8120901705) (lf 8120901705)) (lf 69827377979483)) (node (node (lf 116560313385092) (lf 1144052852273938467) (lf 116560313385092) (lf 116560313385092)) (node (lf 12684992669) (lf 9371927887421373104206) (lf 12684992669) (lf 12684992669)) (node (lf 8523604059) (lf 9076536759274302636058) (lf 8523604059) (lf 8523604059)) (lf 3350935)) (node (node (lf 1319065) (lf 9371657643955939688476) (lf 1319065) (lf 1319065)) (node (lf 1035945575865442498) (lf 1157552657113350158) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66527500509225) (lf 9002920932959310135346) (lf 66527500509225) (lf 66527500509225)) (lf 3440961)) (node (node (lf 3288719377) (lf 9371873817837565493278) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 1126008766681628705) (lf 7583965257) (lf 7583965257)) (lf 2007157) (lf 3482023))) (node (node (node (lf 112711552868493) (lf 1135014319756378152) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639129) (lf 9150485882748046737466) (lf 12416639129) (lf 12416639129)) (node (lf 67626072694859) (lf 6567734522651896659982) (lf 67626072694859) (lf 67626072694859)) (lf 140204578660539)) (node (node (lf 32437673631771) (lf 7379472327789397770256) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292319) (lf 9372063002007264231514) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 8560199061995336056858) (lf 778333) (lf 778333)) (lf 3293455)) (node (node (lf 1026919682631049348) (lf 7527109337371195686940) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 50033081294923) (lf 1044919782924886042) (lf 50033081294923) (lf 50033081294923)) (node (lf 8855486620552901755048) (lf 9224281872839343685702) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342663)) (node (node (lf 16174686353) (lf 9371765736944066543656) (lf 16174686353) (lf 16174686353)) (node (lf 185823505580115) (lf 1126015366369067090) (lf 185823505580115) (lf 185823505580115)) (lf 139104664330421) (lf 3187075))) (node (node (node (lf 9961448981879765196810) (lf 1116992771199516707) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 103916399648923) (lf 9150566947541339553850) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855819) (lf 7305712371992677990414) (lf 138003407855819) (lf 138003407855819)) (lf 16980549821)) (node (node (lf 119859250970779) (lf 8043708236831480463376) (lf 119859250970779) (lf 119859250970779)) (node (lf 2105535) (lf 891789700690919436) (lf 2105535) (lf 2105535)) (node (lf 1810593) (lf 7748434241857140441124) (lf 1810593) (lf 1810593)) (lf 3178789)) (node (node (lf 15637749925) (lf 9372026939125384740892) (lf 15637749925) (lf 15637749925)) (node (lf 5167996941) (lf 1157533966891794468) (lf 5167996941) (lf 5167996941)) (node (lf 131956697825452) (lf 9003056058540317540434) (lf 131956697825452) (lf 131956697825452)) (lf 3342675)) (node (node (lf 31339638579237) (lf 8855401018067335692328) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564368595) (lf 9002650696090946486284) (lf 14564368595) (lf 14564368595)) (lf 136905775538359) (lf 107212047671312)))) (node (node (node (node (lf 1351813) (lf 837753097467224088) (lf 1351813) (lf 1351813)) (node (lf 1396149973103861810) (lf 9371873826633658515502) (lf 1396149973103861810) (lf 1396149973103861810)) (node (lf 16577650899) (lf 7305712370893166362636) (lf 16577650899) (lf 16577650899)) (lf 113643749955258445950812216)) (node (node (lf 12147990681) (lf 1117010363385823267) (lf 12147990681) (lf 12147990681)) (node (lf 4094074909) (lf 9372026963314640552008) (lf 4094074909) (lf 4094074909)) (node (lf 14832853205) (lf 9003056021156922195982) (lf 14832853205) (lf 14832853205)) (lf 2105597)) (node (node (lf 12819095707) (lf 6198817663272125448220) (lf 12819095707) (lf 12819095707)) (node (lf 1468220762757857351) (lf 1157515273717448718) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1876133) (lf 9224416962136467374116) (lf 1876133) (lf 1876133)) (lf 3391797)) (node (node (lf 1417357) (lf 7600896314765679738910) (lf 1417357) (lf 1417357)) (node (lf 122609439694991) (lf 1157560356110778418) (lf 122609439694991) (lf 122609439694991)) (lf 1153054011328954544) (lf 3178857))) (node (node (node (lf 24740152582155) (lf 783713199668355102) (lf 24740152582155) (lf 24740152582155)) (node (lf 1515577) (lf 9371846809433940754486) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 9076707888363561631756) (lf 14564384969) (lf 14564384969)) (lf 68727731871803)) (node (node (lf 14429905055) (lf 6862891436130552741904) (lf 14429905055) (lf 14429905055)) (node (lf 4228341791) (lf 9150666041026793046100) (lf 4228341791) (lf 4228341791)) (node (lf 6375989279) (lf 7748434236359582302234) (lf 6375989279) (lf 6375989279)) (lf 3514795)) (node (node (lf 29140078370853) (lf 6862963500321660567580) (lf 29140078370853) (lf 29140078370853)) (node (lf 598087) (lf 1157560353694859278) (lf 598087) (lf 598087)) (node (lf 1621361843598065704) (lf 9002956961756329164850) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3547567)) (node (node (lf 7583703085) (lf 9150566932148176764958) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 945866983227408458) (lf 14027448521) (lf 14027448521)) (lf 68727329169461) (lf 3309941))) (node (node (node (lf 918820095555379332) (lf 981879282806915107) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16711622837) (lf 7896134307331279798330) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357961290) (lf 8559982882616152113166) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1144052860663316666)) (node (node (lf 32437673615371) (lf 7379508356586416799760) (lf 32437673615371) (lf 32437673615371)) (node (lf 17114325151) (lf 9372081028500401651824) (lf 17114325151) (lf 17114325151)) (node (lf 729169) (lf 8560235090792355086362) (lf 729169) (lf 729169)) (lf 3408153)) (node (node (lf 15503646895) (lf 9297996768450533867548) (lf 15503646895) (lf 15503646895)) (node (lf 58829040082955) (lf 1157559254988521498) (lf 58829040082955) (lf 58829040082955)) (node (lf 1007723) (lf 9003056051943247773766) (lf 1007723) (lf 1007723)) (lf 3260747)) (node (node (lf 1378131176279400482) (lf 8855274917277769089064) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 133605361377491) (lf 1157562558757945448) (lf 133605361377491) (lf 133605361377491)) (lf 9150688575524852891828) (lf 3277179))) (node (node (node (lf 113811198828687) (lf 963872580610506787) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819325107) (lf 9298239979323086733370) (lf 12819325107) (lf 12819325107)) (node (lf 9224371956933029675210) (lf 9076599803072016171022) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8523833463)) (node (node (lf 10478164998020239958042) (lf 9372080975723843518480) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1515681) (lf 945844441829752844) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 9224173767756588924964) (lf 2105553) (lf 2105553)) (lf 3326245)) (node (node (lf 12550791341) (lf 7379454321087469649950) (lf 12550791341) (lf 12550791341)) (node (lf 14832738507) (lf 1157552658589745188) (lf 14832738507) (lf 14832738507)) (lf 7584178255) (lf 3359067)) (node (node (lf 101716973740197) (lf 9298239969427482083368) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854716114) (lf 6567734521552385032204) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 136905775440055) (lf 684626310546522128)))) (node (node (node (node (lf 4899282969) (lf 774704900767768604) (lf 4899282969) (lf 4899282969)) (node (lf 135802102669491) (lf 9150485879449511854132) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 9002812825677532119052) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905775554777)) (node (node (lf 14295670937) (lf 1117012562409111587) (lf 14295670937) (lf 14295670937)) (node (lf 8389107741) (lf 8043708269816829296716) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 9224470993237368012814) (lf 14832804045) (lf 14832804045)) (lf 3187075)) (node (node (lf 8191210140627843104910) (lf 7379409283991684235292) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179226167328839) (lf 891801246435426318) (lf 179226167328839) (lf 179226167328839)) (node (lf 1908967) (lf 7453376416366379712562) (lf 1908967) (lf 1908967)) (lf 3424567)) (node (node (lf 1450159) (lf 9150422816960100646942) (lf 1450159) (lf 1450159)) (node (lf 999913480378728590) (lf 1157536168196784198) (lf 999913480378728590) (lf 999913480378728590)) (lf 16443662515) (lf 3211631))) (node (node (node (lf 24740957921293) (lf 981871586225446942) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639543) (lf 9371900852629469298742) (lf 8120639543) (lf 8120639543)) (node (lf 16711885013) (lf 9076743917160580661260) (lf 16711885013) (lf 16711885013)) (lf 67627146502203)) (node (node (lf 14362787992) (lf 9371648630159615164432) (lf 14362787992) (lf 14362787992)) (node (lf 4228243487) (lf 9298140915524447191126) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 9224173762259030786074) (lf 17114587355) (lf 17114587355)) (lf 3293449)) (node (node (lf 1315079681447600162) (lf 7379481341585722294300) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 128107668906183) (lf 1157515274522755098) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835899561) (lf 9076843017243103920178) (lf 136904835899561) (lf 136904835899561)) (lf 3260741)) (node (node (lf 11879702701) (lf 9372080983420424912926) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 1157560357721391178) (lf 16174948557) (lf 16174948557)) (lf 139104664576213) (lf 3277175))) (node (node (node (lf 1171471) (lf 1144009971319816227) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 9371873833230728282170) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 6567779558648170446862) (lf 121510733439131) (lf 121510733439131)) (lf 68727732084797)) (node (node (lf 10404369013426501148682) (lf 8043618164838932889616) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 499769) (lf 134151224172660) (lf 499769) (lf 499769)) (node (lf 1827037) (lf 9003056027753991962650) (lf 1827037) (lf 1827037)) (lf 3522841)) (node (node (lf 15436529832) (lf 9371846795140289593372) (lf 15436529832) (lf 15436529832)) (node (lf 12175328513094859710474) (lf 1157560354500165658) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16980517037) (lf 8560235117180634153034) (lf 16980517037) (lf 16980517037)) (lf 3457357)) (node (node (lf 133603213615283) (lf 7600959370658021179432) (lf 133603213615283) (lf 133603213615283)) (node (lf 1089990970954113218) (lf 1157562559697469558) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 69827109511255) (lf 3416479))) (node (node (node (lf 113261375897743) (lf 1117002666804314147) (lf 113261375897743) (lf 113261375897743)) (node (lf 138001528610971) (lf 9150503904843137646664) (lf 138001528610971) (lf 138001528610971)) (node (lf 9224362949183415074970) (lf 8560181040999756775438) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 115457138711704186634616894)) (node (node (lf 12684861595) (lf 8043483061248158040088) (lf 12684861595) (lf 12684861595)) (node (lf 2105505) (lf 1044923633632083980) (lf 2105505) (lf 2105505)) (node (lf 23757406242) (lf 9002902910864219226148) (lf 23757406242) (lf 23757406242)) (lf 3506477)) (node (node (lf 1523884) (lf 6862972508620426952734) (lf 1523884) (lf 1523884)) (node (lf 1695823) (lf 1157560355171254308) (lf 1695823) (lf 1695823)) (lf 7583948847) (lf 3408225)) (node (node (lf 12685058227) (lf 8043618180232095678508) (lf 12685058227) (lf 12685058227)) (node (lf 65427317907539) (lf 8559982881516640485388) (lf 65427317907539) (lf 65427317907539)) (lf 140204310323415) (lf 774698303698001936)))) (node (node (node (node (lf 1006739467) (lf 918820090991108124) (lf 1006739467) (lf 1006739467)) (node (lf 12819292339) (lf 9150539922645040398388) (lf 12819292339) (lf 12819292339)) (node (lf 5973401625) (lf 7748524300655548481548) (lf 5973401625) (lf 5973401625)) (lf 9445854497302006923448)) (node (node (lf 14295670917) (lf 1144046255204073507) (lf 14295670917) (lf 14295670917)) (node (lf 16980091067) (lf 9298122896727891165262) (lf 16980091067) (lf 16980091067)) (node (lf 16980353181) (lf 7453223280784909303834) (lf 16980353181) (lf 16980353181)) (lf 3260675)) (node (node (lf 270361) (lf 8043492070646436053020) (lf 270361) (lf 270361)) (node (lf 127008023109831) (lf 1157536164438687758) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 9076689894855773044786) (lf 1908841) (lf 1908841)) (lf 3440955)) (node (node (lf 1433743) (lf 9150485867354883948574) (lf 1433743) (lf 1433743)) (node (lf 7583965263) (lf 1157552660871446598) (lf 7583965263) (lf 7583965263)) (lf 16846315731) (lf 3309935))) (node (node (node (lf 9887797121270329483274) (lf 837761893560287267) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8120639529) (lf 9372062982216054931510) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 9224416948942327840780) (lf 1794139) (lf 1794139)) (lf 140204713140467)) (node (node (lf 1515673) (lf 7600770206279531741200) (lf 1515673) (lf 1515673)) (node (lf 12819325103) (lf 9372062999808240975958) (lf 12819325103) (lf 12819325103)) (node (lf 14967038111) (lf 9002902905366661087258) (lf 14967038111) (lf 14967038111)) (lf 3162383)) (node (node (lf 99517145063557) (lf 6863008536317934354460) (lf 99517145063557) (lf 99517145063557)) (node (lf 127557845983430) (lf 909815645750247450) (lf 127557845983430) (lf 127557845983430)) (node (lf 132506789159081) (lf 7748542346939895201862) (lf 132506789159081) (lf 132506789159081)) (lf 3211591)) (node (node (lf 11879686313) (lf 9150395800859894513704) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 1157552661676752978) (lf 1728595) (lf 1728595)) (lf 136905641205973) (lf 3449251))) (node (node (node (lf 25840603766799) (lf 927841584031383587) (lf 25840603766799) (lf 25840603766799)) (node (lf 11584834534455804051482) (lf 8043744288718243676218) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122610245066955) (lf 8560027918612425900046) (lf 122610245066955) (lf 122610245066955)) (lf 14020102025499227422780)) (node (node (lf 102265185861787) (lf 7822320286348798918672) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564861) (lf 738678858970333196) (lf 1564861) (lf 1564861)) (node (lf 1826977) (lf 9224470999834437779482) (lf 1826977) (lf 1826977)) (lf 3473693)) (node (node (lf 7046766629) (lf 8855419025868775440412) (lf 7046766629) (lf 7046766629)) (node (lf 113263389532354) (lf 801730904430362660) (lf 113263389532354) (lf 113263389532354)) (node (lf 15369609389) (lf 9224416983027188301898) (lf 15369609389) (lf 15369609389)) (lf 3195219)) (node (node (lf 133053122248883) (lf 8855364989270316662824) (lf 133053122248883) (lf 133053122248883)) (node (lf 7852433491) (lf 7305550241306580729868) (lf 7852433491) (lf 7852433491)) (lf 1684415537923154006) (lf 3539325))) (node (node (node (lf 5435957263) (lf 981896874993221667) (lf 5435957263) (lf 5435957263)) (node (lf 16845856923) (lf 9371873840927309676616) (lf 16845856923) (lf 16845856923)) (node (lf 8389369947) (lf 7748542316153569624078) (lf 8389369947) (lf 8389369947)) (lf 1153061709118423230)) (node (node (lf 8117414157133615939724) (lf 8043492068447412797464) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 1107962482066202636) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 8560199067492894195748) (lf 1990887) (lf 1990887)) (lf 3440943)) (node (node (lf 11879686309) (lf 8855220868584682405918) (lf 11879686309) (lf 11879686309)) (node (lf 43435743043599) (lf 1157533967831318578) (lf 43435743043599) (lf 43435743043599)) (lf 1648386740367212590) (lf 3514795)) (node (node (lf 16443154611) (lf 8855337970971087274030) (lf 16443154611) (lf 16443154611)) (node (lf 119311441748167) (lf 6567779557548658819084) (lf 119311441748167) (lf 119311441748167)) (lf 9372063017957968363734) (lf 918813493921341456))))) (node (node (node (node (node (lf 1589380) (lf 1116971880478433296) (lf 1589380) (lf 1589380)) (node (lf 1499191) (lf 8855364992568851546158) (lf 1499191) (lf 1499191)) (node (lf 14967038163) (lf 9002749775282748817420) (lf 14967038163) (lf 14967038163)) (lf 9372058511608756486326)) (node (node (lf 936845490254913678) (lf 1144027563506122787) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4094124061) (lf 9298140907827865796680) (lf 4094124061) (lf 4094124061)) (node (lf 8389369933) (lf 9002956941965119864846) (lf 8389369933) (lf 8389369933)) (lf 1056889)) (node (node (lf 10551960982613844549658) (lf 9372026936926361485336) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 21743960136) (lf 725164211931660302) (lf 21743960136) (lf 21743960136)) (node (lf 16443580645) (lf 9076743930354720194596) (lf 16443580645) (lf 16443580645)) (lf 3277107)) (node (node (lf 1417381) (lf 8043600158137004769310) (lf 1417381) (lf 1417381)) (node (lf 114912858300559) (lf 1157552659529269298) (lf 114912858300559) (lf 114912858300559)) (lf 7584161841) (lf 3260771))) (node (node (node (lf 5033385995) (lf 981891931620196380) (lf 5033385995) (lf 5033385995)) (node (lf 1564855) (lf 8043618185729653817398) (lf 1564855) (lf 1564855)) (node (lf 5973286937) (lf 7748542315054057996300) (lf 5973286937) (lf 5973286937)) (lf 69827377979451)) (node (node (lf 12282224793) (lf 1144052856904466556) (lf 12282224793) (lf 12282224793)) (node (lf 16980091053) (lf 9150666037728258162766) (lf 16980091053) (lf 16980091053)) (node (lf 6376087583) (lf 9224110711864247484442) (lf 6376087583) (lf 6376087583)) (lf 3416479)) (node (node (lf 1319057) (lf 6862945485923151052828) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 1157559254183215118) (lf 1646665) (lf 1646665)) (node (lf 1621361844068098120) (lf 9076707909254282559538) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3473729)) (node (node (lf 7583703087) (lf 8043735266125826129950) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 1126008769299300422) (lf 5436416017) (lf 5436416017)) (lf 68727597867093) (lf 3539313))) (node (node (node (lf 112711552835717) (lf 1144006672784883747) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711622839) (lf 9298059835337991585850) (lf 16711622839) (lf 16711622839)) (node (lf 50033349713947) (lf 7305604285601620901902) (lf 50033349713947) (lf 50033349713947)) (lf 138005018534075)) (node (node (lf 50029859676187) (lf 7895990169053459496976) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325175) (lf 9372081016405773746266) (lf 17114325175) (lf 17114325175)) (node (lf 778329) (lf 9002920919765170602010) (lf 778329) (lf 778329)) (lf 3457297)) (node (node (lf 12282355881) (lf 8043618171436002656284) (lf 12282355881) (lf 12282355881)) (node (lf 58829174317131) (lf 1044919784603189274) (lf 58829174317131) (lf 58829174317131)) (node (lf 9150634525732254580904) (lf 8560235114981610897478) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162443)) (node (node (lf 1466419) (lf 7379535391378320605224) (lf 1466419) (lf 1466419)) (node (lf 185823505596499) (lf 1157562557281550418) (lf 185823505596499) (lf 185823505596499)) (lf 9298276040563618513108) (lf 3195259))) (node (node (node (lf 9961593105863934074890) (lf 1144014369366392867) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12685107355) (lf 9298140900131284402234) (lf 12685107355) (lf 12685107355)) (node (lf 120410684874907) (lf 7453286324582622838798) (lf 120410684874907) (lf 120410684874907)) (lf 139104664395965)) (node (node (lf 1286173) (lf 9371873810140984098832) (lf 1286173) (lf 1286173)) (node (lf 1548465) (lf 909804095509110796) (lf 1548465) (lf 1548465)) (node (lf 1777873) (lf 8560090981101837107236) (lf 1777873) (lf 1777873)) (lf 3195173)) (node (node (lf 15637815465) (lf 9372062967922403770396) (lf 15637815465) (lf 15637815465)) (node (lf 6241755149) (lf 909817295487451172) (lf 6241755149) (lf 6241755149)) (node (lf 138554572898476) (lf 9076897090125446414440) (lf 138554572898476) (lf 138554572898476)) (lf 3391829)) (node (node (lf 33538661834789) (lf 9150548923247225389096) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443416787) (lf 9076437672385918910476) (lf 16443416787) (lf 16443416787)) (lf 140204444672231) (lf 107212852977692)))) (node (node (node (node (lf 2751668241) (lf 981868287690563608) (lf 2751668241) (lf 2751668241)) (node (lf 1396180759832100919) (lf 9150666020136072118318) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 135804653068487) (lf 7453286323483111211020) (lf 135804653068487) (lf 135804653068487)) (lf 113643749955258445145505848)) (node (node (lf 14295474329) (lf 1135024766928781398) (lf 14295474329) (lf 14295474329)) (node (lf 8389107765) (lf 9298276015816687157320) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 9076842997451894620174) (lf 14832853197) (lf 14832853197)) (lf 2105593)) (node (node (lf 14966579355) (lf 6346391615862070296604) (lf 14966579355) (lf 14966579355)) (node (lf 1468220762757857351) (lf 801729253887852558) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16443547813) (lf 9076897052742051069988) (lf 16443547813) (lf 16443547813)) (lf 3506485)) (node (node (lf 1433647) (lf 7896044219945569435678) (lf 1433647) (lf 1433647)) (node (lf 999913480378728646) (lf 1125997774183022642) (lf 999913480378728646) (lf 999913480378728646)) (lf 16577896691) (lf 3211625))) (node (node (node (lf 42332338626571) (lf 878304192522305566) (lf 42332338626571) (lf 42332338626571)) (node (lf 3825655861) (lf 9371864823832450269238) (lf 3825655861) (lf 3825655861)) (node (lf 16711885015) (lf 9224281840953506480140) (lf 16711885015) (lf 16711885015)) (lf 69827243630683)) (node (node (lf 12215107736) (lf 7379400270195359711248) (lf 12215107736) (lf 12215107736)) (node (lf 8523341883) (lf 9372026969911710318676) (lf 8523341883) (lf 8523341883)) (node (lf 8523603999) (lf 8560090975604278968346) (lf 8523603999) (lf 8523603999)) (lf 3547567)) (node (node (lf 10773132750418941878306) (lf 8043555121041219354652) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 7047028807) (lf 1125988427059118094) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803303) (lf 9076743938051301589042) (lf 136905372803303) (lf 136905372803303)) (lf 3178821)) (node (node (lf 3288670225) (lf 9298140884738121613342) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 1157540566511796298) (lf 16174948559) (lf 16174948559)) (lf 1675407239156768820) (lf 3342709))) (node (node (node (lf 918828891648401540) (lf 927837185984806947) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416524441) (lf 8043708259921224646714) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357895706) (lf 9002704740385986658318) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1135045111048782010)) (node (node (lf 50029859659787) (lf 7379517363785671557136) (lf 50029859659787) (lf 50029859659787)) (node (lf 516157) (lf 9372081032898448162936) (lf 516157) (lf 516157)) (node (lf 1056857) (lf 9002956948562189631514) (lf 1056857) (lf 1056857)) (lf 3424537)) (node (node (lf 12215238824) (lf 9371783744745506291740) (lf 12215238824) (lf 12215238824)) (node (lf 58829174300683) (lf 1107970178647597082) (lf 58829174300683) (lf 58829174300683)) (node (lf 876619) (lf 9224416980828165046342) (lf 876619) (lf 876619)) (lf 3293515)) (node (node (lf 1378133375302656034) (lf 9150422822457658785832) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 981902380739748034) (lf 1157560360539963508) (lf 981902380739748034) (lf 981902380739748034)) (lf 9298262528114529304756) (lf 3309947))) (node (node (node (lf 95668115996815) (lf 981886979388424227) (lf 95668115996815) (lf 95668115996815)) (node (lf 105015911276699) (lf 9298276008120105762874) (lf 105015911276699) (lf 105015911276699)) (node (lf 8191345281055680184474) (lf 9224173755661961019406) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8523833439)) (node (node (lf 85837127663781805736280076) (lf 5829873772398985314328) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 945832896219463692) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 7453376408669798318116) (lf 1712289) (lf 1712289)) (lf 3457321)) (node (node (lf 12483674284) (lf 8043537107742221467678) (lf 12483674284) (lf 12483674284)) (node (lf 121509793849485) (lf 1098968479837356068) (lf 121509793849485) (lf 121509793849485)) (lf 7584178223) (lf 3391835)) (node (node (lf 12416622771) (lf 9372026945722454507560) (lf 12416622771) (lf 12416622771)) (node (lf 1761367) (lf 7305604284502109274124) (lf 1761367) (lf 1761367)) (lf 136905775308983) (lf 702640709056036880)))) (node (node (node (node (lf 145138219417616) (lf 878296495806578716) (lf 145138219417616) (lf 145138219417616)) (node (lf 1515703) (lf 9150512901047276126260) (lf 1515703) (lf 1515703)) (node (lf 5973401685) (lf 9076599801972504543244) (lf 5973401685) (lf 5973401685)) (lf 136905775554745)) (node (node (lf 12147990661) (lf 1135026961187029027) (lf 12147990661) (lf 12147990661)) (node (lf 12685107381) (lf 8043744299713359953998) (lf 12685107381) (lf 12685107381)) (node (lf 16980353237) (lf 9224480000436622770190) (lf 16980353237) (lf 16980353237)) (lf 3195139)) (node (node (lf 1318945) (lf 7526983236581629083676) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 891790800202547214) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 7748524321546269409330) (lf 16577781959) (lf 16577781959)) (lf 3473719)) (node (node (lf 11879702671) (lf 9297996769550045495326) (lf 11879702671) (lf 11879702671)) (node (lf 999913480378695822) (lf 945864784204152902) (lf 999913480378695822) (lf 999913480378695822)) (lf 16846348531) (lf 3244399))) (node (node (node (lf 42333143965709) (lf 981891931754414110) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639449) (lf 9371909859828724056118) (lf 3825639449) (lf 3825639449)) (node (lf 16711885001) (lf 9224317869750525509644) (lf 16711885001) (lf 16711885001)) (lf 13946306041455445885018)) (node (node (lf 14362787998) (lf 6198817656675055681552) (lf 14362787998) (lf 14362787998)) (node (lf 8523341871) (lf 9371927891819419615318) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 7453376403172240179226) (lf 14967070879) (lf 14967070879)) (lf 3326217)) (node (node (lf 99517413531813) (lf 8043564128240474112028) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044953874766045382) (lf 801729254693158938) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 128108474212521) (lf 9224416969833048768562) (lf 128108474212521) (lf 128108474212521)) (lf 3293509)) (node (node (lf 11879702697) (lf 7379481348182792060968) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 1126010965704917025) (lf 14027432081) (lf 14027432081)) (lf 139104664576181) (lf 3309943))) (node (node (node (lf 17043571204107) (lf 927848737702264884) (lf 17043571204107) (lf 17043571204107)) (node (lf 67624059232307) (lf 8043735281518988918842) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003542139083) (lf 7305649321597894688782) (lf 138003542139083) (lf 138003542139083)) (lf 14020102025499227619420)) (node (node (lf 102815008792731) (lf 9297996761853464100880) (lf 102815008792731) (lf 102815008792731)) (node (lf 466993) (lf 725157614727577612) (lf 466993) (lf 466993)) (node (lf 1827033) (lf 9076843004048964386842) (lf 1827033) (lf 1827033)) (lf 3244315)) (node (node (lf 15436529838) (lf 8043699236229295472668) (lf 15436529838) (lf 15436529838)) (node (lf 12175328519691929477130) (lf 1125988427864424474) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 16174915757) (lf 9002956974950468698186) (lf 16174915757) (lf 16174915757)) (lf 3490125)) (node (node (lf 133603213631667) (lf 7896107275837910876200) (lf 133603213631667) (lf 133603213631667)) (node (lf 1744981) (lf 5682236762817187397644) (lf 1744981) (lf 1744981)) (lf 69827109511223) (lf 3441021))) (node (node (node (lf 1187857) (lf 1135017070347386952) (lf 1187857) (lf 1187857)) (node (lf 12550824091) (lf 8855365006862502707272) (lf 12550824091) (lf 12550824091)) (node (lf 9224371956382669815962) (lf 9002902898769591320590) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 140204578889951)) (node (node (lf 14832345243) (lf 9371648634557661675544) (lf 14832345243) (lf 14832345243)) (node (lf 9445588753034933305504) (lf 1044912088021794828) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1892581) (lf 9076689887159191650340) (lf 1892581) (lf 1892581)) (lf 3522861)) (node (node (lf 1523886) (lf 7379481342685233922078) (lf 1523886) (lf 1523886)) (node (lf 44535523139655) (lf 1125990077601628196) (lf 44535523139655) (lf 44535523139655)) (lf 8523702351) (lf 3440993)) (node (node (lf 134702859460787) (lf 8043708252224643252268) (lf 134702859460787) (lf 134702859460787)) (node (lf 65426781003847) (lf 9002704739286475030540) (lf 65426781003847) (lf 65426781003847)) (lf 140204310323383) (lf 783705503086960656)))) (node (node (node (node (lf 1812045835) (lf 954870333855924252) (lf 1812045835) (lf 1812045835)) (node (lf 12819292339) (lf 9150666023434607001652) (lf 12819292339) (lf 12819292339)) (node (lf 5973385289) (lf 8560181039900245147660) (lf 5973385289) (lf 5973385289)) (lf 9445854496202495295672)) (node (node (lf 98966516727940) (lf 1144046259834699888) (lf 98966516727940) (lf 98966516727940)) (node (lf 12685058221) (lf 9371909873022863589454) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 7748371185964799000602) (lf 1826911) (lf 1826911)) (lf 3293443)) (node (node (lf 270353) (lf 8855148809891132719132) (lf 270353) (lf 270353)) (node (lf 963883583378350274) (lf 945844441963970574) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 66528037642313) (lf 9224263847445717893170) (lf 66528037642313) (lf 66528037642313)) (lf 3350935)) (node (node (lf 12819226767) (lf 8043699237328807100446) (lf 12819226767) (lf 12819226767)) (node (lf 5436465169) (lf 1157559257941311558) (lf 5436465169) (lf 5436465169)) (lf 16846315699) (lf 3408241))) (node (node (node (lf 9887797121271134789642) (lf 927833887449874467) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 8120639513) (lf 9372080996614564446262) (lf 8120639513) (lf 8120639513)) (node (lf 52232909905995) (lf 9076897039547911536652) (lf 52232909905995) (lf 52232909905995)) (lf 140204713140411)) (node (node (lf 1777817) (lf 7895918111459421437968) (lf 1777817) (lf 1777817)) (node (lf 12819325087) (lf 9372081014206750490710) (lf 12819325087) (lf 12819325087)) (node (lf 17114587343) (lf 9076689881661633511450) (lf 17114587343) (lf 17114587343)) (lf 3211535)) (node (node (lf 125905424130181) (lf 8043600157037493141532) (lf 125905424130181) (lf 125905424130181)) (node (lf 1044953874766045382) (lf 1157536165243994138) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136904835670185) (lf 8560199086184591867974) (lf 136904835670185) (lf 136904835670185)) (lf 3227975)) (node (node (lf 11879686289) (lf 7379517376979811090472) (lf 11879686289) (lf 11879686289)) (node (lf 50033618231379) (lf 1157559258746617938) (lf 50033618231379) (lf 50033618231379)) (lf 136905641074869) (lf 3473785))) (node (node (node (lf 43432789811215) (lf 963870381587218467) (lf 43432789811215) (lf 43432789811215)) (node (lf 11585104751533025091634) (lf 9298122885732774887482) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 138003676356819) (lf 9002749776382260445198) (lf 138003676356819) (lf 138003676356819)) (lf 14020102025498824769596)) (node (node (lf 119857371906203) (lf 8043681215233716191248) (lf 119857371906203) (lf 119857371906203)) (node (lf 1564857) (lf 1157515273583230988) (lf 1564857) (lf 1564857)) (node (lf 1810649) (lf 9224480007033692536858) (lf 1810649) (lf 1810649)) (lf 3490077)) (node (node (lf 10920940896786848227364) (lf 9150566931048665137180) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 119860459299010) (lf 801730902282879012) (lf 119860459299010) (lf 119860459299010)) (node (lf 16980222125) (lf 9076897073632771997770) (lf 16980222125) (lf 16980222125)) (lf 3227987)) (node (node (lf 133053390684339) (lf 9150512894450206359592) (lf 133053390684339) (lf 133053390684339)) (node (lf 7852466261) (lf 7453124193896525578252) (lf 7852466261) (lf 7852466261)) (lf 1684415537923153974) (lf 3359103))) (node (node (node (lf 5436219409) (lf 963883575726948387) (lf 5436219409) (lf 5436219409)) (node (lf 9224227824150620029082) (lf 8855401035659521736776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869853) (lf 8560199055398266290190) (lf 6241869853) (lf 6241869853)) (lf 1153061708849987774)) (node (node (lf 1302559) (lf 9371765728147973521432) (lf 1302559) (lf 1302559)) (node (lf 5704884297) (lf 1107962482805096460) (lf 5704884297) (lf 5704884297)) (node (lf 1892547) (lf 9002920925262728740900) (lf 1892547) (lf 1892547)) (lf 3457327)) (node (node (lf 11879686285) (lf 9371729702649489375262) (lf 11879686285) (lf 11879686285)) (node (lf 5302214671) (lf 909824992068845618) (lf 5302214671) (lf 5302214671)) (lf 1648379043382935598) (lf 3539297)) (node (node (lf 16443187381) (lf 9150485876150976970798) (lf 16443187381) (lf 16443187381)) (node (lf 14564384979) (lf 7305649320498383061004) (lf 14564384979) (lf 14564384979)) (lf 9372063017957968363702) (lf 927820693310300176))))))
set_option maxRecDepth 524288 in
private def p26260 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x174636c87d50d99152e35587a28a93152c27b85488b97174427c85ca899b0c1c18dcd810e750256345868d147e1a3c51e831b0a0a391c2858bc90b4e28d42d48a1109d2025447f850d09da0bcc1778e3e8637391c345868f147a1a4451d868d147e1a0427484e30ac6158418d8869099213342108429146a23fc1f685a5011e250414a865f0fa61a9c1e5879f11a206cc2c4486986361a34345868f147a28fc27484e310d216942d383ed146928de2258bae90d3391c345868f147a1a4451d868d147e1a0427682f505e621a44a0811b09160a54352865f05ae1f4c3ed86a70d5a1e7c36f858901e20ea4014808911a121a6348868d0ac2158c723868b0d1e28f451d868110d218443dd86a90f420f2c4688a2d83660ea42c449c5851e197a434c23f047223fc0468a108d4b0a5424586110cbe1ee4212c7d50fa50c6e345868f147a1a944e2823d077a1a4434685610ac6391c51f86811b3228d4726831b0c2216a450883cb11a2003c04a88fe879713b417a82f31c950c6e340868d0d1628fc3478a3d1c8e0ef435289c5047a366451a886909da13a420d8425146e28b41e5850306360ce2726c68b0d2228ec0d8868d0ac2158c723868109da0bd417987bb0d521e842c483a911a2392e02280889b33169c21084830c220f8c3b387b88d4b1a94517c5931b31219e37586ed8ee21cda352c68b0d1e28f4517869102b21a342b083630ac605e47238867147e21a41778e4b1422381409b85a10a0639342d3851516da04bc37686a50611393628a8bc89c971a2c3478a3d0d221a347238a3f0b522f24724c5150a8128be348868d0ac61a2c3478a3d147e21a41778e4b1c9214cc28185a11c0a28442d486910d1a158c0c68a2e9c931a2c434868d1c96391c3478a3d147e2f242d48e491421392e27684e90b26140c2998e41066d3926348868d05e60bbc30285629c8f1a2c3488a3b0d1e28f428f8a2d1c8b1474721c4ed09d20d0236ac6af0da9390628d85029c7f0d040b58a2d002a271271cc3050e5f13d43978e378f8a1e02517ca2f173e1a2c27684e906720cb45164a2f9c722bec34584e305d60bd407e894109da0bcc0448e3711a200dc5178373071606740394e3981821a2c3468a3f15a61a0471c89411c7b122c14a80ed1c771b7c35687db0cbd38e634580f31c76022c71c88fe9c771a2c43480069c732bec34584ed05ea0bcc177800d011238dc468800f138a067470d4e37964e1a2c27682f505e6021c03c88d084f7167c13d81e09c6b00941aa4e3386f62eaa718c3c70d3b000c3b0879b0d3938be08580de8d631f143584e2d88160c92715c68b097e13c2714c53b0c3d24c67148289050a24c2714c92d05262532192c2f90649389e17284db0229388e09184931c453896091829b05760bda70ece1d08dd388e25984f09c43136c26e82f69c3f1c8c16d4e1d879e0f442ce84729c3705ac28a81568c0b04dc0b546018c0213f43024e198a02001a70bc6af0efd37fe35487ba8ef737fc07546f18faa1bc2024c1230936012407e47678faa1d9a3abc6ad0ef6134a37ac6f50efa1d5a3efc7e10fbd385668484471a051c363ea870c9c2710dc30e4e1185760af46fe46d78f661b5a707c19b02ed383629f861e95bb2b7c56e82f69c170aec0bb4b7796ee2de417b4e098b2e140a703c5910a05381609b829f0409380e28285029c030a7c0de82f69bff1b7c16d86ad0e5137f628d81569bf707e404f4df98b3e140a35fc6bf0f921d226fbc74b0ebd37d63b887ce9be7061c0ba4ded852a37b2360c7b30d8137c617d83609bdf09e40bb4ded8d0a122c16d80f10e461f5436c4deb85b61e8c3d287269bd31f543cf4de78ebe37963d987ca9bc706340254185830a012a4e7c78309e927362248dda8c6b13b417a82f3008a0212314c68d0d1618a431586310c6a2b1a4e3c6910d1e273c4e3851f139936be2cc8dae8c531a343458de314d218a45394de38c5e188c53347438ee21d0a34cc6990005378610380b694eb0d9453a4ab98d221a3c55c46a58d4a1ce2350c0030d3f1a8434f4ddf8f921afa51cc6910d1e148c2928a389573148c2928ab89bbb0cbc1884ddb87ee376618a83c71baf1cf43e4875c8e971ecc3a54dd58612374e39786950d271a4c0014dd18d4a1bb26e7c363061137362cf8dcb84f2192a6e4cd810eb536e6348868d1b7135de0018d770269371e04e80069b8b0fbc52d4db39b660f126e1c7710ec5370627a83c50f0e36fe3cd87609b7b05b42b14dbb801a05126dcc1870ac5296e197831294b31a3c3468a590b52296a6dbc763078936d61e381d11b671d8c3b887089b63142c1ee8bce9b2f13d46cb81d09b5f1a3c3458dad881a17f26d5c00d000d36a63c384f49b4f1c0c6d2c7c50dc9368e6d08d9709e936860f481ce8d731f1435c4d9f89da138c2b18d9d831a0dca6cdc6910d1a15826ccc68f0d1a0f9c2e34d978f0e36563cd87069b27176c6c8c5d9155136360138d8c9b1f361c1ac4d8d89ea0dec3c483591b171dc43a74d8986ae361e34d874a9b0b0d6418a8d839ae21d223a3c7471b031f143974d7f8d1e1a2c20485fc9afb02d46bdc093000d35e60fe85c89aef1b943e286929aeb13d418a8d738f0635c63e4873c8d371a6c6b7c78509e92a865528573154135b63d987849ad714642ff41cb8256072a6b4c12b0399) (q (ReplayFast.packedGroup 6 0x136c17283bd081638b405d8abf01621b2c08a87e10ed60fec2508ac708ce0e524b1c68b0d1a289448589550a3a1a3c5678681156616ac45449558d1a1a2c3478acf0136255429089f313660bcc177816a92ab26cc4aa890505e60bbc28d822102d605524aac3cb17922db4346868b05de0bac1028b8703d228924a7c68d0d162a4c4d989050796229c17a84ed09d2138c17982ef010e23b403c801313e605ac289832308160fb4559889f15f60f745784925964e2c943058b2c92130fb41ee8ab2920f16646bf490591ee1a2c34684ed05e60bd404388ed001a1e7e475879e91ef1a3434588a7000d1b263be86c891d30bd427682f3010d23460d983a901010f2e451868d0d16229c003868d0d16227c36c88d1012e024c1e548d1913e025c347868d0b961b6434588a71c960f2e48588d1079623b2468ce4f1b31227e346868b114e1aaa43dc58f0a0e144428145338a66140a3cfc68d0d1613b427482f305de05ac19f89f300262a4a353c48b1c7621ea314c40b0161025e31480c10b4a0be4347868d0d161a0427684e905ea0bcc003809701121e7c35383410a3a227c08e88a9159e38f44b348a9823a08fc21480bb15a61842353c09b0d1e1a2c353889f1212147c482479f8d1e1a3404980910b951a9e04d868f0d1a1a2c340811d0f3e38f456788ed0d4e2a4a3cfc09b0d1e1a2c340896712aa22d4353c23f0a3e1a9c51646df8fb61aa63be86de8d4f0474347868d0d161e7c3d086a70d521b3c05d84c908522b3c72c8966913f026c346868b0d0222a447b890b075206cc24582950b1237a471f47698a260d0238cc6910d1e144c2a1462985f20bac17286290e3209fc2ca869509ee28ea38cc5910d1e1a3428585c70b920be46e346958a16140a314c4e305d60bd407e868b0fa61da43eb84f909fa16540ba81790db20d8c34a809d167204ac0c38628813b02744b1894f01a2249234ac4ed09c60bd4713871906e518a6348868f16b22cd43148b490a8615040ac832711a118a6314809b0d1e1a3434584f50f021a54372813102b2148406c8acf0c5a2b1204ec09d1332031c53447d785f2142c72047d38d1a1a2c2c8864a8ed3142c27184db145e11c238cc2f907160d82357c68d0d1619322d3cdeb0b11036604d868f0d1629c429089d2813b032c06289b08137026c38c809d01b22bea04ec68b0d2202744b286af012f1a3c34680970132172a06cc5a70d161a4427682f305ea1c6404488e90136138c175809d12ca03f444f84e900f22c9c3b4890700222a341b9833907160d8406c80708ed31a2c348809d12ca227c3e945a78d161a4427682f305ea1c6404488e9013a259444f85a713de003c3eb45a78d161a443b48a211519026e3458691013a25943468acd0d1e2b2c2d385a901352886345869109da0bcc17a8719011223a404e8965113e00443ebc9070fa7022c003476989da13a41a085371b351c8e3eb86a90ed20f8a04ec68d0d161a4456682950e461a9c3e9848b0d021a3c56585491442197c2d38aaf013a1aba4d9c50d1b711ee608d80f08e471a2c348811b0d1e2b2c3668723120e10a411f80ba8e471a2c34887231442227c72547238dc21b34345869102361c643478acb09da0bd41798e5d120e1ee4263841b157602a405589b3012a0ac40848055010a23a434586910d1e2b2c3dc841b1576131c3668e5d120e08e439186e10d1a2b3414a811b0d0202a405589b3012a0ac416d807b02111ee6345868f0d222b2c11c868d159a16a434087b90c221474345868f0d222b2c44f82f305de390c51e4e5d8472046c21480ba9cb71a3c34585190446166c2ff46ef8f4a1bba72cc2951c7d395e3de86ce8e4b1c9416d47198d161a4400486ae81372abc04d8a208d5f227c003420f8f86083c35787189c931f843884e3f8d021f4c32f4ad38f821b4e3be86d2947b1ab46d5816a93b32e741bd8bb0938b004c473487b852a03c22a4c5a91389023e347868d0d1613b427484db07ae023c2d383390a92142c2e585c71c9e228c2c785930c0a10543568b9d17962ef419683f71505152627484ed06721a4434582f305de2e7c1968a8d10f615244ec816b11d7141451e45498d221a3c0ac85210a922f2243dc68b10f636aa451c6910d1a142c2b146ad8d221a2c356851f1c911ab6348868b1c7e2a32302c2f305de1812047c08f0d591b1e36787bd0eed1ab6345868f121213b427482f505e60ce454886ad0112004447546ad8d1e1a2c45186ab8012001a047c68f0d16228c04785ad1c96288a241c6ab0d8d023e347868b011e259c14a8ad309060f5c346868109c6136c17582e50cbe1f6c35686df01da030472b850b1476171c2c8859304fe11c453880cb1589023e347868b011e023451185ad1caf2e7c27684e906721a3c345832d15212b4e347868b023604744b38909011e023456985ad144539563e487b09ca704a40958b609ca31a3c34584130bf9393e2838a3c9c9b17246e385c694771a3c3468a3a9c9702440034e498a4a27ba723c50f028538fe29089d8811f1a3c346808f011a172a6ccc68d0d1613b4274834100222a4a6bcc68f0d1a1a2c56785d9157d28f6348868f09da13a419c8e48947716546bc4a35833a054a186c30d142335cc27a494189da0bd4179808891ff1e0427a48d1860a21a643381308db31a44346850b0ac1) (ReplayFast.packedGroup 6 0x105427680a700aa0e5c27f817312ce283c1ae83610c6a036c46388bf80c2018c45f49d589fa29744ec84db0a3213b40538055072e13dc348868d09c609dc2388df1141e27546de84e909b61054346868b12ce28345058a050c4a258a4eac4db09c611c427484150d221a2c0c7896712c628dc55049b78d1e26da4e4c6910d1e27524ddc90b0d1e1a344f086271392148452849639756258c5ea49b9831a05d24bccb9d17960fdc5de48c780aa0bd427682f3140625e402f8087118d26de4dc89ef1376147c4db49d784ee07823d8c68f0f62275a507c37f07022e524ecc4fd0d1a1a2c6e5496387ee2f1a3d8c68f13b22ae44b140a789fa1a34345851b0f62192c324827904fa10f40538b1916222c240958a0f08ca2c742a78d8c941f1ec434584fd0d1a192c13c80a7162209f428c8b2d0256146c58c82f51c4e192421e825509d2136c20a8b2107ee37846da40a78d1613f434687b10c92146c27f819d02e6001c05384651479029e27f8007001a29c417787b10d1613f4346864b04f2067427f800709d2283c053827d09ee1a3c17a84e305d63934004820507da03f40514a7189fe001c0ce81730a2a29ae17982ef0272053a492c12b03a11ec63d882eb05ca24940ce817704fe13fc529c0070216283e507806e827304e40b549258f6213f427b86910d1e1a345988b110a9a04ac2b189b302f22c3453081e303d2172459347b18a32145427e84f70d221a3c3468a5316622cb42a6866d0ac626cc0bc8b0d0252298427a81e30f0617240ee87c9124a081c3d885de93af2764540852113ad298609a8a5f89ea38dc3724a5d82ee05340f04a53833a04f251bca53146e2d0a529c449088a2cfa4f5c68f0d16026c562852113d5290e348868d01362b043138a6293c327842918a7a947f0c542bf8a310e7d28f617a84ed09b60bcc1c780731477010404445c18d221a2c2e04a398d1a1a2c54e8a9f0c4a2a5a4aac68d0d1625544838a610c4a297a518c7b30f2d28ae2238a969453112c1ac4a258a4a2a9a4aac68d0d16255452e469b8c761a6c3e54a218256365a507c009128126e6348868f1371281e39f854d0cda1ecc3cb85808d3f13d4001869f0f1127f62b98aa692cf1a443458967140527ee347868b01362af428f8a8293e728c42eb8a9a93b31a444ec49e5844202da09ec4ff000e13f417982ef044204f40ee49c78442371c0ee490b8d5a1a44347890b0c4e271c53585251485242e348868f0d1a242a4ecc9e5157229fa356c68f0d16026c35689d90a462a424f8c63b1bce0f1a09ec14f027a386a4f7c5210a4627fa4dcca0f137214944fe49ed89fe13f423383d493cf042c05b49df87de35d24eec3150006270e39e87c90d2d27063158631015126fe348868f137e28e45148521145526fe348868f1382270c28f89be92d325f44b4857313ba2a9c2928a7693ab27744ef851f13a92766347868b0d5a27c24e9c9d9136b19b42c0497d8d221a3c5048a070a3e27ea4b4c68f0d161ab45544967953e15cc54c4965821601d23cac7c90f29258e28f89e692ab2ad43138ab68f171e2c27a494f87de0c52485cac913da1494545490989da13a419f49078c6618b405449058216039247bc8c9154a189c55148c98d1a1a2c5278a550c4a294a453c5711192017c4be48a58af215d404d489f89ea35cc18845c193f629f42b98a768b6b16d42e0850290d31a240d885230b111eee2a7857f06aa362c3ce47a1896a19fa3cfc4bb08290cf61dd81c5010d0cee19d84e7067917161d9848f09e1125e2e284970cd11dae346824d0b76186a367c2950cb91b1e20e80ba81e3047c01b848901e11a0608d8291006a03c21e5c59305fa0f9c1e940eb847e10a426986c7017502a6346868b0d1e2b3c17a84ed05e6227c04488ed023e02a4485823f08521e843de86cf017502a627684e901520d0428e868b0d1a0bcc17a889f011223b43478acf114e026c3408e4b144a001c11c8093156610842d586110f761ef43b540a981d61a2c34684ed05e60bd444f808911da0f2c3478acf114e026c549851f10d2242c7258a25000e0034049879f156616ac5e48513033a0c8c054806e90d31a3434584ed05e60bd444f8089002223b23d0c68b0d1a13b417982f5113e02244768d990a3a026c340876b8f4228b238cc5970c951c460ce817681d71a3434582f509da0bcc075808711d90fee28b890681d70fec47b83d7136603ac586868d0d162294004809301322b6448589690022003c01a8869060d0fee1e580eb164e26cc1fd89050d1a1a2c3478acf114e0bbc1758ab30b56289410285a108160f421fdc0eb07962c9c346868b09d2138c4848b2081d71a3434588a70d1e0bd427682f3010e23b407583fb0152029c51f86011af201e43558b008db7141438c43fb8d1a1a2c4da894f120a13b417982f5010e23b402f8aab062e26cc17780eb016e0f2c45382eb044208145128d7b05ea1a2c34684ed05e6021c47683cb0d1e2b3c4538ab30b5601e43558afa81d726cc17782f30d161a3448584ed05ea021c47683fb07960bac27184e907da258c10281c700f21a3c5678429047e047c26d82e5044202ec51f80af0d961b3c08a87e10f7a030438886db041a0b3c15480eb14e6035c4b443fb8d1a1a2c3478acf121610a411f890512aa13b417982f5010e23b408f85130616))) (q (q (ReplayFast.packedGroup 6 0x181450185a907de28345c38bb1164a04ac01289dc941b15344f1866d171a04ac6ba45a9811613b426d838f140a188417582e504fe181450182550a9a0bf40038a0b17622f2c59280250cda16a421e83590c7637d43a745a98d161a3c55480a905fa0bbc17583d50b2600341028bc90b522862505c54d05fa1a4434689e30cda2e345da8b2d025600946c383591c6a10f41b183d509f215824f1c68f0d1613b427489e2941313e46cd4a0581161884452c5a11149280e507837b1639278e04d8aa90a3e0cdc53e49c985fa13b426d896913b20e5a4e3c04104422712452c8a513a5255617a84ed05e60674039816f11d328ec00348a58b420bf427184db04ee11cc4e383d28117022c27684db13920bec4aa8979114a05dc0ba819d072e0d740038909008e278c33683f70d5a2c840a3838101292296045895512f2272417d84e909b6105431084ed05d60b9413f89d9072e001c1b088e91212036c05b8009114a278e5c68b2d160204ac1c0801d1387000c4e18ddc914b1a2c33683f70d5a2c840a38381027a22924aac08b139213a426d841509da278c4aa8177087a06741cb8a030d1613b42748a9f07022c9419b89fa93c70bec27484db082a188427682eb05ca095413f89d9072e0d8421e89e3140719b45e18b2d13e70e046ec49e38a9a1a2c54f838113e22c824ecc19d14a5272604584e909b61054310868f0d1613b427182f305de0bac172838f08da27244bc88c904fe18144ec866d07ee026c5d7837b155226cc290816b13c527662a68bc3176a2cb41bd8445004a37744eacd8306b1272627684db071e188417582e514722554507837b04fe2c74302c19d12c9022e020808b05f6181428189c913a708840f049c985f6188427684e309b609dc2388df106be0e5c0ce855d02e518160458621008227240ba822102aa18140ec49c9808213b427184db04ee075c2388df1072e27160ce8156811713a426d84150c42010417a84e308da08840ab80b7016a0674713827701c607840458e18937f0bec28149bb833a140c4dbc1d702ad269613e81768d371534336869a934313d43c187c90e7a296a4cec4cd062123de6d58b6491cf2424292471984fa1a3434587189193138c26d862108da13b41c788c3141e0dec5c08b1d120a138c26d862108da1a2c51b8b3f1486096c2b88a689187232448388c291c30cfc29248cb85fa140a461c68d0d1623da31ac12b0c6922de0208dae8f6309dc362c59b044a078231ac1e9025d148e3b886c482931a343458dcc808301040a4851509fe0bcc1778173027304e4003413d934a017447340958d1e1a2c09e8d91012904f62ea85db1465029e347868d151e189454240418f62029c02a84ff09fa1a3434584ed09b6145428d8519072e04f42918b9d179627cc5c38041031e053431a8969116e2f3413e864a916f2ec42a78b9d0cda230c4e946358256029c02a82f51c4e2d2401189dd0b830fbc05b40418a2a146c26d84ed014e01541cb813d0a4614645e589f3134213fc345817302ee170431a827d179a19b44f180070082271231ac5150a36029c4f98b87025613f4346868b05d60b945a4827f00461924465843d1762153c6c745238a36136c27680a700aa0e5c28c852317460e044d085248a47148c0a6813d0a36136c27680a700aa0e5c3d884ff0d1e0bd417582e513421ab429289bf141e175c1ae88cb12d209fc71381750c6a2384195866d1755148e4d08522827b146c26d84ed014e01541cb85190a2a268409e8bcb17460e04292413d93b2146c26d84ed014e01541cb8515116e2e744f98bcd0a9a19b409e818f029a1604461c0950f3a1d0c4ce48b78f62268428d84db09da029c02a839709fe13f417a8525141e25a47138523029a077472580ae8a470bd4053805509fe1ec428d84db09da0e5c2928a0f12d2389c1ae869102e626dc31a806100c6230c45d8523116d268628d851512112676347868b1b260c524bfc60b0bc123864ce805f11c1149634889c912fe14942908a7692ff1a443478aa70a4629e24b4c46706c1238e05580a291971ec427e868d0d16231e2328648917f119413f48a7862a17843a087b58f361ed209ac12902691f363cd87cc8127001c04980b080830bd427682f300820212452c68f0d1628342ea8a088f63146c27484db0a321054053805509fa1a3434582f50f62192c13e8e27114a053405b48a589b61a2c27e868d0f62192c13e84e30c9211bc17a80a700aa389c27f84ed072e0d7434881730c6a22fc45288a71196017c4bf48bf89b6029c02a868b09fa1a343d8864b04fa138c324846f0a3213a420a82f51c4e22fc28a8979118e052c05b48c789b613b40538055072e1454348868f121225a245fc4ff09b613b40538055072e0d7427b86910d1a36f4053805502e6231c31a88bf1342017447147b189b613b40538055072e146428a89d502ee05243d8897912c62424485c90b0d5a15c44dd47b193aa05dc0a484e909b6146420a84ed014e01541cb851513de24243d889f387022e724f7c6910d1e1a343458a4d15322a7c54d8a9d13b614843138bcc93c327cc54f49d589b6146427680a700aa0e5c28a84f70d221a344ea8979121236f427f80070a2a1a44347817314d6052c35689b7114a15cc2e08a251391275627b86910d1a36f44ea82eb05ca09fc27484db0a32) (ReplayFast.packedGroup 6 0x122395c2db09a6385c395473781e6038a390c72105b51c1e16d872d0e551be60858070827f0fdc09f439989ea35b43cb4393873213641c946e58b3a380a356c54d13690f360c7817686c30fbc4f342f58fc21be204dc311012b35c4373408f8752134c3bc87a50f4628b2045c8eb0116023c04a868b0d1a16743248465172a153c0a48b7d0c960954095804105fa140c6cb82071215025604780410d1e1a2c3b0808b012a2c6426d84ed072e2eac2a6808f05fa2e742748ba30cda26cc5b281290136283c1b0843d066e1ab427a81590f0a1e043d987c50f961b9431d813103a309540e6c17902e9026e4f18b9c812b022c020819d02a605640b98179175615344d98b650252297c098408f80821a3c345808f079a023c04587831632136c276839717321cdc5be812b173a0bd427482e51746105404a82fb06c2229421e846b022a026c27a87890f0e1dc43cd87630e0e0f1409c82550fa60f745cf4139825637840e8409b8aee15b404d409582561a343458b95141e153c012809509ea081c3c48d970ee209543a7864d087a0d62047c08b0f062c6426d84ed072e2e6439b8b7d02560104347868b1756153427a87890f0e1dc43cd874f0ec61c1c047813905f60d8421e83c707de17f4300858f040e2e7c0e681e911ed04e62a68b95141e111439e408f81162e6439b8b7d02562eac2a684f50f121dc43b187831632136c2768397174619b4054813905f60d8421e808f07891e0e0458041033a054c0ac89c5040e1cdc5be812b0e2205cc12a817903a21c1c3cd86e9136604c45b24737811613b426d81491cb62eac5d1854d0cda26cc0548b65025213d43c487710e6e271c1cb8b1902720bec1ae8363011e0c2209ccbab17321a2c27184db172a11b450784451549022e09c88b701151d862cc8dac8e7b00941ac45a9833a01d2292c27702ed04e604580410d1e1a2c09c83cd8b2e08ac2ff413b825636d209cc08b1cb60104347868b027204ec1f7822b0bfe055c27c850109b613b41cb83cd178e2e44598812b0702376418a843d0e7a1f243c184f50a9e37c45dd43cd89b613b41cb854d079a0d8421e8525025613d43c187890f921dc439e8763062a0e041e38b208a4b2e144f98b10879b1a443468dbd119104ee09d808a827f11146ec413b8d1e1a2c11586008273022c020822b1389022e346868b027e04e4045859d118d022e09c85a9027e022c27684e909b60bac1728bd5179a2e444e4812b16b209fc0bb819d072e2cc41c08023066e14941f789dc827304fc17d813906c210f409d83cd17962ef459286478702376a1e6c13f0b520bec09c8361087a04ec27484db082a0f341c08b1116422cb409583f70ec10f3609f85a905f604e41b0843d0276022c1e6846b09b60b9417a811509d2105445288c30c8e05dc05b814711cd230e5c6812b09d2136c20a80410d1a1a2c325850304aa378446148a59212149209dc13f05f604e41b085a9008222944aa813b0c8e140a3b0c3c70ec21e6c3c3890909ea15dc4fd4139827e0bec26d84ed072e067402081730272054a31acb85177e04ac0e887070f361ba44d9863516d504e617982ef0271230e5c68bc303a21c243b88db11b6d22960ce817705d60b944ec827e8b5304fc17d80411416022c0a484ed09b6271c1cb83cd96620e04452413f81160104346868b09da136c1c783cd0b520bf44748a0312c61674281864b04aa242c10388c309da13a409f814711c104fe02081530082140c17982ef027e001a485c04105e60bbc50248c3970e242c5d84525812a1a4434785251186051c4b3897d0baa27f24b1cbbb17222cc42a780250256361c1ac8e35087a0d8c50489df07ab0bf41ea48e985fa010417582e50c0a255413f859d0276140a2d4c3cd011613b426d838f0d1a1a2c27484150b52280c45288e904fa19340bb843d12c602545c68bb5165a04ac2a78a1892c713a426d841509da051c4b188e112f1258e348868f15362a644ed85211bb22ef2474c08b079a16a450188e9171a2f0c5da8b2d16aa04ac2a78025088e363a474c08b09da136c1c783cd0b52280c452868b0d1a138c237864909f2193412a84e9082a025410388e907ee2e145d7890b8256153c6cb48e98d221a346de8966914b13a426d84150d221a3c5ea8bcd12c6025454d8967153214840a389da8b5313b426d838f0d1a1a2c17a84e305e60674039860508de16a432481730a0223a22d4c4ed09b60e3c5dd8e330b510f360a488a5011605245ea84ed09b60e3c2748415079a280c4b189670b5202540a3827713dd16a626d84e308de13a420a8bbb178e258c5158b58879b13a426d841509da0e3c0ce8def1776258c71989668277010417982ef033a05cc0a9813b02d5025604a868f0d162782045c0410d160bd427684e909b60bac172862101160bf42d48a0d139209fc0bb8175033a0e5c08a836106ba0cdc2ae8503079a02dc0a3890b170e2f2c5a48b250cda096c1c08a54941b022c17e804114170bcc17785a10a060884502c00702aa04fe09f816a91871a3c345809b1552147c53e45a98a9a022c17e84ed09b60e3c50285a912aa280c461843d14160fbc5068bb1164a00946c24a0b89b616a4276838f01160bf450289551406230c21e854d14162e1c5d88b25025628660128d8e8b53281427684db071e188417582e504fe)) (q (ReplayFast.packedGroup 6 0x5e42828a7102612a9e3a1831092c7047404b854d00820d741b1808b06420c9c4d98b71025238e204bc08b15561a34348850b0ac20dc4553858f0b26188404b8aaf12c619b45544aaf89da138c26d82f31be211c4085808900e12aa6553858f0b2a2e34095868d0d22142c2b08363114605e45544aab8d1a1a44285856106e20d8c553858f0b2a228c0bc808b13660e2c729809712c619b4554c7b31659258e3368b00823b258c17d88a30d1a1a44285856106e204745538595172204ac58281790b460d8c0ce87b316612a9e28582fb0082140a08ec5910239258e4b18bd095430d8c18249638082022c3578a9f06b60c841938962953f168c348868d0d16159c2b0816d09f2192a357c5a30d221a3434586490d5e13e46de4963811601041ae8df1064a0d8c21e846507de0c145df89630e692a7672d8b8495371f3431d4a9980461a8254bcdc30dda0f741e08a03060d2a4e3c18b8487830f741e04a8d86620c1a545c3310609168e04582f90b460104281850513660bbc179804102d6054a542c18d02e52a0e1f680a295031cbc1834a7b8a1a140a212c4250e4d29e622283c68cab195439549e38f6a36a24dbc54f0a9a2eea4a0cbbd07ba2f22471ce431153102c19146358dda0c122d1c9b709f21a34348856114f60dc453c856302f20d8c04580411506250431a81871502168c1918159064e0c1439987390d7637440988adf161a17ce00e88a88b4717cc20585a28c6b2a0c0208157136e081c27184e914f216741f684f90d1a1a442b08563011629ec1b8873d02b205e41b1804105d6061c0bb825504fa03f431a832711c60c8a31ac9e3150a18d24f1c9e316e12a161ee83010e7237443858131124a2d824a0c38b128201ca541c04102a528760f4860b07ba28723d9c01d0f6526de02089b702ed2a0617982ef1c3529fe5e1866d178d29ee27c868d0d22367c2b04a798d221a3427c85630ac213b42718d9d09f21a34348856106e226cc04585910d221a3427c82f30b1e15841b180410d1e0bbc0a9815902d6150419383050e72374453c8a7b16f129f62b584f494f72dd4336809694f31a44346813102f2158a53bc37106b929ce182831b062129c60ae8bc894d7091c30e4a69891a11ca036c06d14c30b2408a4a5f8b3a11a41e945298c1614a252ec00d028129561fb831494a7109470f4a5187ae10f41e94a4d840e055251ec3ef14770f5c1e84a398982045251bc29f036a0bda519caf115da0bda516cb4316820bda515c60b0a5928961ee85b2941f14545074431815e10c420a4a1987ee0c4a508c3af0641283e0b28152941b07ec0ee4a0b887a0f12504c3ef078528161e18a03864e0fbc19149e1881638b419183ad13c127f6376830893c30c8c4ef833513c127ee34c89db0e961e824f9c64f0c960b1c3c049ef848e186a4f1c30510ce04c23d0c3270f412786229845f09e1277e2ce83d493b314544ec49db9ba60c124ecc169042e05521aacd8706a927266ca8924938f059c0a949b581ee037a4bec5910a0e140a3e5c4470f951d1e3a3830492f328444b3c37b0629258e6df83c692ab07a409a490b885e186a484c43d078d23de38d8e1e91d707a46b448e9840e239e0ac815491c3182c2d8479b8f3613d2468cdd7078509d63848d6884d709ac13a48c9876e021a13ac27505ed231e21d80a4840308040a248c38c7a140a45bc2f90d5522a603c803c914b35a41eb886983c617323f0c32d06251e863d083208fab057409847d387de0dd419247cb86b237dc3c747c9834e1c923e2c15902a51ef63a583588cc71644331864e8f6701e434c86bb00791eae6b487a99b4e04d23d2c59f13a51e8e1ee83c28f430dd41aa479b9b860f0a3cbc2f9000d1e3e22383c68f1b0df418a47898a961dca3bdc12914c1046e08d877a823b010434a40eb823a03aa353c11b0d4d1a9634286a48f0f046c71e4785823637b23bec68711511b1e08e86c68d9f1a1436745498d0e15223b8c68f1c511cb61248e008e3f1a3c70646118d0e1842307c6870c1d03be08d80ee81db046c07646758d0619d2306c6870c1919663428658826304a40984133825204ca097c129025d020608f80808b131a242c440bb823a02ea32dc6850cb5197e342865e8caf1a1432b465d8d0a197237bc72d0ded1b8e3be86e280071c7c001470b8e3e1c2a35bc71f0d6d1ad63b886b48eab1e943aa46ff8f4a1bfa38ac7bd0e291dbe3ea876e8ea71f543a9471b8faa1c6a3b6c7e10ed91dfe3cd87aa8d771ecc35d47798f921e3a359c7c90d651dde3e287a88eeb1f143c644f58f1213d2269c77f09a51dce3bc84d28e531ddc26947278eea134a351c77309a50b6e39482da8d2f1c9c16d40038d46000a08cc6970005041e08c81068f0704ac6d041cf8256073a084c11902110e961d288688f031a2c3d044978d1a125a3b1c68f1c251d8608f88d08e9f1a24516418580823942005c00b03091cf61248e048113049c0444083824e020a043c127010d0216093808481fb048c07e435d85f60d722c6c6910b190f4617e83d0879f0bf41e7432385f20c8a18fc2f9063d0c8617c832087a70bf41e9435f85f60d7a30fc68f0c3d19fe345867e8c3b1a3c30e461b8d1e186a30cc68f0c31045609081148cfb1a2c33e467b8d1619ea33cc68b0cf119a63468668867b049c19e4049854a) (ReplayFast.packedGroup 6 0x17f62fe89ae8e33031c4a646db860e219c099468b8d160c2236cc957133e031452546af921e25cc06589708d2309f40ba468f82b214b2346c7791caa14b447485e08d1704a439745fd94ce03144b045ad8012013a2d1cddf00cd13b611080ae89c7111c1e244db804e0d621ccc3990d590fee1ee83068117278c045430d9b2a35a2179c27701c90bbe33689f085d7119c1af41858c4a266206cc3e707a1029e2ea830c812f1674281408b8cda1772020c5a3011613b4020809709b606741ca4041814e0c9c0208320814f025c348868d09da138c05385050ac636742b040a7814e26cc5b68185060a360406c812911fd061604b8bb10d221a341b183650ace063457c40d9812e153c5d840a7812e168c02086910d1e1a3434584ed09c6029c04583fb05d61abc0c289b905de0dcc2b084f90bfa17fc1f7814701b22eec5e38b0507ba0d941828dc907850bbe0c289b9012e029c17586af09da138c1b985a300821a44347868d0d16158436c84f917a217fc0a380d8830b029c04585a30d221a340b6856309f20612175c08b07f6138c26d846d0e3211ba0a4cdb3039d029e05385ad0291029e0538bd505de2f443058097136e01044d982eb16f204a44e787790a5a0564110815485df025c27684e30a16228c6ce8d9a8293029c0a48bc705de22245e842ef814e05245ea860b178e0bf43bd851d012e390c355868f09da138c582837314e90bae4d98b7917aa182c2d282ef05d62e4410281e90d1e1a4450f868b1446025c2d184ed09b606741ca8571142d052628e868f05e60bbc17586db1786241c5df860b136605245b58205170a07a40b5815d1379241e2d1868d0d161644451816d0c951b6e3bd80410d1a1a2c17e859d111229ec324843d08d21b6c4848b71169a04a40138a9f06c6241a484c68b0d1a1674324846911120bf4305868b0d1a192421e804114f61a4434782ef05d62a7c0a483631ca608144848b35167207a41828a231412287a484ce53004e241e2a78d888db71dec2a786da9113142c517477b812e029c5dd8bb5008216b45d782fd0b3a29ec5b485030a162ecc3bd86ed060a0d8c54f477b8c16188e3c8815d0a5916b61de809709da138c26d8a9f0d5e0dcc23784e984fa26e206cc4e901b1029e72280a681b3036448389ea89d31a44347868d09d2241c3128a6d14de14844e844e98d1a290c274852113d2189c4e544e98d1e1a34561862714c9029e27480970b461a44347868d0d16029c5da860b10ea2a3c54886270c46291427a816d0dda2a842b340a78aa213a42d28621012e168c348868f0d1a1a2c27184db05de0bac4d986db0c1621d45478a9109ea189c05386ed148a11cc0b682770ace08141b18a150b5a0c0236dc9b30d221a345ba812909ea1bb4182836306ca159c0c68b0089d3147404b84e91766154436d81290f1623fc6e88d810d221a34182836314e2159c0bc813089d3022c17c850b0c42025c2d180410d1a1a2c27184db1146140c0b6859308da1dec48384e88ef71a343458a411512189c54346db93662dc2274ca490c4a291a1e0c1291501025e04b808a85cb234418a411d921237c2054c60b0bb9025e04b8041023a143444480a906420c941ae8df1064e0fbc1b1855d087a0c140ba87390e6a1bb412a870b1b7e0f045b5812909ea258c0a48a928153138c27480970b4a22241f6811d0a1a14142d1818f00820dd417281790aba05b454f835f087a02a472d8e530db6258c1ee8a970dd625042a68b788db7010427a88ff152e36945b58955153902a6020868f0d161b6c4e08a9716d62ef45e18a7f0c161dec05485ad156127063ce8a1c8db701044b183dd152e1bac3ce86db128304d452c89c114150b962d1837509c613a404b85a511120fb408e850d09f214140c786910d1a159c1b1835b0d5e27f472d89411552153417249418b4a0c14184833112812aa639886ed0f2a287627a81290db50b96348868f0d160bcc17782eb05ca2ddc5e38bcd17aa04a41ee860b06122ac45568a098dda29f24fec375031e06147298a0914620bbc2d282eb040a1b6c4fe868f178e2f345ea8a1d172127f6356854d178613d41ee89fc94131ccc6b7830907ba258e2a68bc691130474282888891c7102c1ea48898082238a36dcb750d5a2de208ec9b309c613a404b85a5023a0fb4348868d0ac605e42b0836305f6010428188890db60c14184832707ba0c845e3835b0d5d1b6e4b180970d1a1a442b083630ac605e408e84e309d216941f682fb0082140c44487390e6a37446df8135026207a40ac86db141605245c283dd1411282e3ea8bcc9413282c3574963812e1a34348856106c6158c0bc811d09c613a42d283ed05f6010417582f30a06222417782e516d62ddc1ee86af06120d6c39a83251b7e2822444c68b0c4215344b1859b15522dac5ba83dd0cda0c24444872e95531a3c346868b025213d447f86ed1b4a0c2409a83dd0b5616b453f8ace92c7394c27a88ff0dda369418483dd16d625545c2411d8d221a342b181790ac20d8c04b82fb008226cc281859d0b42394c2058323064e04742a68e38823b2de45c881e9060a219c09a4097823a025c2d18963011626cc5b881290a9a0dd40c780411ade28c43568bcf15520c9c555c41306452aa608e809713662dc42a6812911fe369427a86ed0d221a3455085670ac2)))) (q (q (ReplayFast.packedGroup 6 0xdd419183ad18aa000421b833519ce021c361879d0a46019c03c85ad17f91b0e095812909e615fc2d68bfd00f21fcc29088068b5b06342d64261825604a428d832506ea0c8c1938c5500760004130835f06c605340c783050e62377c033807906e22ff235fc12b02521e543568639845633aa0a6c51b02990e960b982bb0743090c3f242618a360c9419183ad072905360a9824302ee0aec023c7e702ed00fe0958129008e02b401f814d19c2039e28d8324807f039c21e80470c72130401f8536829b0e840a6886b01ce10f402382c5025604a4130822b015a33ac33f887f07ee221c672863313be33b2130c3a1029a21ac073843d025604a425e84c310fe221c3198ced0ca216742cb8ce507ee33aa073c0ff025604a431c8c55074a338c130818f01cd1ae63368cec8a6f13041c983950a360eb40568322874b0e841d2803f098222021d2c001025604a431c8c5501fe0e840a68177031e01a4291879d008e0b1425b8115045611ac67586ad19d90e86094812b007618e462a837506fe0e046718ce11be20d74190851b096e17142168324808f04a4095803b0c72315407f83a1008e10f4073818f04c2338c1d2837507020d7467083210a6e17121d2c03b025604a431c83a101ce066c530804701fe315421e818f04c2338c235867d19da119c672814d02ea065400080690d86148c6df879d078e1ab41f78ceb016a1804129818b05ed098600084f306fe0d6435f806881cf05340bb404787420534094812b0c72315401f8ce306fe011c435888110ba05dc1548129025600ec31c8c55007e338c1bf814d01fe0004279818f032a066c53080690182148c3ce85810cd618cc67682610c9a1c740ba82a70e2a0bdc116820c808f04a4095863918aa0e8401f8ce306fe053407f800107260e5428d8157075a063c0cd832300d20fbc209840b0d86148c675867f19ca36fc3ce86ad078633b4328859107ba33a201fc14d025604a431c8c5501fe000417d817502ee0d7c6f88179031e29841b1837500d21af400380e30d72011c073803f17f90536094812b007618e462a80ff00020afc0a683a1022a036c133827d19da0e94671835f1be20eac1ba83970a36055c0aa818f032a01a417b8523049e1e7405a86ad082633aa1d2c12b02520afc31c814d0742045413e8ced01b6315407f800109e60d0c1bf83a519ca11141ac88810e920e4c6ef851b02ae063c03443a5825204ac01d863918aa0dfc1a1814d07420afc08a827d0cfa33b413380db074a10342058ceb072610663368886874b02d41ea84fd02ae05540ca824f05ed0e86094812b0c72315426084bd096e130c6f88ce306fe221c440887f10ba176c67585190c0e165c2cc8ced088a33920a6c129025600ec31c8c5501fe2d7c5ad800109e61b4c0c78147029a1fa424f84c1097a12dc6f8832519c633841bf8069107e220443f86c11bbe148c39f87490f3a0c4471a857f08320e8423d878907491fa60ca82bf14c2099c3e7c21705ed1b4e0b98299057e00ec369470f825204ac62a8bfd010601e43fd46398e2204a4095870f02b2067427982550fd205a412882490486339c0ab84f709fa146c28c8ce119d60cbc3f687910f9e18e23f6c7430d6a0c4400c837500ee01ca3f4c2bf00761c3c0ce87e782e61f960de829905ed1c3e0ce803b029e13b4388817305321b4e10b818105ed18e6296860b19d21724329866119da19b431c46c782ca14542a344ed9c16053a0bec17d02e50dce090812509d900ee0908125007613b450b403d8242048c13b80dc807700ec0918125001a028201dc2ed024e048c17482f105c604a401d803d15ba03b60048de2807b049c091812b06e6002c570403b807603b40c3803c86e7003409181251bf50d9e511830881db00a4093812309de139417d87e50fce0dcc01b87e8807b00ec0bc83d7007a1fd450b84dd024e048409184e5024a04a409587fd0fe21fbc3f6836506ce2d9c1af8dc70ff20a3411b81eb0e1e1b4c35486c701da200406080c507921fec13c8470807b00041b183090e661aec01e87f58252049c0908079143a2c2a01dc02907ae1374176812705d20bc41718129000200ec1b187f5142e05d4184817304f21cc40c7819d16ee19f46ef8b0b00f2202c033866d06ea0e045b98b63102b145c4b947f589ca13bc1b982fb001a14346e381448077049c091803b10921fd401b88148077049c40e803b006a1ff240ec1270246207401c87ee944737241e24a1f824e048450ec19d00dd285e095812916b928562d083d0893312643344a0b875e06ec2c64a098e861e42190c51b064127f627b85690ac60ed42c649eb885627a625c84f093c7154451449e1811206e40b949d1848e27bc30f85e50bda380a4e0c5ef13dd26f6217861c936f10342cc83d08e3f094438f49b38de205ea4ccc4bb058e17e433d4537885a10e405a45338a6e14ca4b9c413064917462e880ba92e310ec30f496389fe13ec2a1496188ca0d7a4abc173057a05d24aac48f092a0f4a026c053009a06fc043494d82d208640aa4041808228da4a0c04113c109ae020826a8b8b01042e2490f8082388a396c0410e5924260208e2489e3010427842f780820bda483c58d037623a60c081729147063c0b6857f0b06158a444c04102e6054c0ab818104860bda433c5db078d1dee1b1837506b9) (q (ReplayFast.packedGroup 6 0xc5c0aa841919da097c2918ce71416186436182f7049e1b8443a88110022201c1d880868dc3147c43c85d710b51866431889d0bae226a291c1690d860bda20cc12b025210441b782f900921b4c0ce8c55031e33ac00086ad0f3a148c03380790d562ff21b7c3ef00921b4c094812b033a063c6758ce106de0c545038cec8823012436981290256066c0c78ceb009a13cc42e87eb08321044670849f062a21fc39f8a310b0219ac2eb8885085e097c27b84fd0a2a186433088a30c95097e217825e88230124369804d10ba04ac094819b19d6146c1908155064a104433f88870bae221429f825113791b4e0958129033a315401d837506fe0e046718ce10d7f146c22fc3250822171212fc15504a226f44be861a809304a40958ceb08be04a4095804d1bfa338424f825f062a1cfc6f2874b007e00ec00084f3029e05dc0b9804704aa09c41608273193233b433689e3107618ec671843d018e0d7c024882a893f013401f85c084bf04a4095804d1bfa338401f83750b52097a22fc04d007e053c22bc24f015d013601d804d007e067450e821708ae054c02382bb0e21115e0a58173053213b40df82f688a70cac183426987ee1f2a080c51512f90136094812b009a338462a8381045633ac10b8227020200fc01d826910fe0fdc67284190b3a114c4f9817702ea065415382f6883304a40958ceb19da19e420c44538fd6277c22f845304fa11940498e1c84d304a4095804d19c231541c0822b19d6085c0808207007e0e4c1348ce507ee20cc18a8dd90e8210f43da835f0bc619b467686d31932031c068882110da0124484819502e509a60958129009a0e4c1158217044e040401f803b08ae0a640c7826902ea0a9406e8c99093e1ae623289de893f04a40958ceb007e33b433c866d107620ac062887284d30b9c094812b009a338462a8381045633ac10b8227007e13cc12a8267121209a464c8ced0cf21afc33687c7107620ac063863a853305dc14c817288af0bdc0ca8177008e054c27e89ed117e0f5220dc18b02e90a06133810781ea0372080c129025601346708c55000213cc1f7841b062a1cfc3608a3108ae063c0ca819b028e01a40338a3f0b0206cc25782b9020204a40958c9916be2d6c01d8107042e02ac37086e305ee1c6c140826704ba0b6c41e823b1019115e094812b009a33841f7841b062a1d043da8457093e12e46df8393072e05dc1d5817305760d7c14c843d078e339423388be893f04ac0948c55007e20c4427888700ba1ffc2b9833d1105115e1f78207025204ac33585f90bc633aa20dc12902560134670825f87023152080c3ef025204ac0268ce1040e08ac675810104be0dd418a87410f6a178c1b786b884bf04a40958ce1025604a462a803f07020c5442788310e8201743da87ff0bc615cc441823d87760714042ca8501090406094812b045633ac10b822707de01346708c55040e2d7c5ad803b000213cc0c78195028e0bdc1408381062a28fc453873f0d8228c403480670d5a04040d98ced04d20dbc435883f04be08f447b436f872612e41cb84e70756258420a404d825604a462a803b009a104424f8c990e1e338c0a68195033617141c28457042e02ac17b871d06be0dbc24d8495010a106c14b80a288af04a4095870f19c600ec20885c5070a0fbc21e84570eba0f1c67283fd08a213c222bc12902561c3c671803b082217141c28375029a063c35f8ced08ae1c7620184f08b8b17146f8470f86fe04a4095849f19320fbc00084f30f961c3a24fc3ef025604a4103800109e6127c21e871d19da1e4c1e38ce508ce10246718ceb06fe0d643a48e550f7719b42f147938ebe1d2c3ae8795025604a41f7849f0e3a33b421e8411007605340c7879319c611642e28375070a1ab4278840119d517161ae8321085a17123c9c00109e61d361bf83588e3b10f40958129000213cc235846919c633941e3875f06fe1ef224fc12b025200fc24f86d319d9127e24f803f136917966fb83c6893f104409581290bca127c67145e587de081c0958129007637c41c2814d06ea13c40c784010bca33aa24fc621133204ac094849f088a1c3e2058ce48bcb19b435685e30f6a1e6224fc3ef0252000409584f311320dfc1ac874d1b7e0f1c67284090cda33aa20dc12902562ff462a803f0e1e01e43f880d110090136095812918aa013428d832509660e2425f8ce309ae0dd4191832705f200ec0a681950336051c20d8ce70a0a140c24f85830a86091c2f28e210c36062c3328562893f063c0958129000213cc2bf879d0dda362c18383590e3a0f5c44883cf077e339220dc03b025604a428d832509660e2425f814d19c6135c1ba8323075a0c9c17c851d120e1e2424f814708361c74423852111411e261238a6b0c3e179434a471d825604a40cd8195007608ac675866d19da1b0c3e746d384fa0392361c18b0c7309a40ba441b825604a40a3819b032a063c01f8b5f16b600ec00084f31072224c2bf8843111622743dd879d0f260ae423d85230eea019c29381af074608f420d85d50e5633ac140821905ed0986399874b1c69013628d832506460eb41ca8261025604a428d832506460eb401d835b029a063c0ca819b028e1b0c48784f108ae33b433e812b02523154043804d17fa01e4405866d0c710136004804c8d8704a4095851b064a) (ReplayFast.packedGroup 6 0x1644330864e90d70cc40ae87d50a5621963bc86e690c70ebc2c6485f86fe363a42ec75106b1216e13b817490ab0f74470485385f625a20cbc19f032e0bda3b4c1df0482078218fc4d709b20c943b4831e909f04d4424c1d1039d0e8615d81450742391a421c02706f6259c6c189e2907f0eac2ce89550b3a277c4f583d287ff0c141a3831080570f941ff83ce800300ac27284dd00020ef4237846d0246048413e80dc8f53048409280b082770bec003403d831e1ab2015c0010276287c3d4803d005604840918125087a037412a883f01460f5c1e287650e1620cc492483f8f52048c09080dd04aa00f4015812503c6073c3848dc310860f1a09dc13b06b620fa3d4c7a9003a008c56d47a995ae007c583413b801604ec3d48b23003a29dc57a47a986ba0d8c00081210246049421e8a77109200740118adb007a00ac19887a9060921261ae836315ae007c583803d00562a2c0908123024a1ea639c87350e1636fc1e283d7014603740f18255039d04ee3d48a770275210e1f780b08277049c0908071000210f4421801d00462b6c01e8ae10242048c09280dd04aa02bc058820707de04ea177c54d05dd210e0008121024610f456b8b2b003e2c1c2358b2f01ba095428a854d0cda27c41f783f7064a2c52415c20501451ea60908125045602ba076c25501b900ae570801d161d002e093812100e1000609381210f5201c400587a9108e20ac17682e905e20b8c0008375005628cc571846516061534196889e8057002c1ad801f00161ea442384eb09de0ce4076802a8f53002c3d4801f003a210a3d4c82b00162b5c01187a890771664701403190762e5a015c127024600c446d802b12a1211e0938121071601c2421cb1f08ce2c1a415c82b001520ee2338b3a8f530bb417482f105c628cc2338ada81db03b4233832d172d03b61968b3a801720ec0938121024603b458d801d00462ba459e800b16ce037401e825516fe00240938123024a012c0bc87a903c6027a3d4c7a9039d03b641d802500422b5c093812301d920fe09385ac907b0cb402b483b824e048403884dd09de0e3c41d8027107a18a426e84e5168213a4236483d80420bb417482f105c618a4519483b975a18a609081250c5120e609181271bc5015e0048056906302ec72b8724905b0b3c16884f29057049c382c3710b5904b60bc813480af049c0908057117620e44c2882d001e25b40a3897700de2b5c02c82ed05d20bc4171800d15ba00ec09181250e09015e416882b107604b400782e305e20bb4174800d15ba00ec091812500ae1c1635080030dd61ce4418412d905620e4006882d000a049c46788d3025a23346e388dd090a108c38281d315c11c1617182f105da0ba456e81cb0e0a1c0c3598da5003204d411d829109e717443dc412d801a048c09281e301460f5c09684f3060d04b617182f105da0ba456e812702b2057457a851502a604b40b688c4905b049409188f3024223ec41d883906e62b84416843d01620fbc09d8aed08162b8c18989c90e8120ee090812304aa031406e8ada90730484092883280af015c50f8ad69067081c0574831860e04cc1eb81e3014520b6092812111f6048c06f8903018e2b6a415c1270246049445788f3001e24a44158147024a0484057482b8246048448a8127115e01bc49a805d15ad00c60938123005e00c44574821848a055240ec24904820552408c4f9053e0a8c2b447f78662182c18387f70a59203622483c690170df44ee4807836e06ec4b1480185f20bec1d7838e8fff140427d85c70b9a0a8c12482f68ffb08fc30647fb85f61aaa219c43308560c8a3fcc3c31b920c1a24bc2a3092d1fde37687908a47148c508858c8feb06ec505852306411fce28a85448fe306d417b47ef8a3238223f6c22702ad1fae28a81548fd30554161824100811f9e1a083228f271e4c3e7c37f0702345235ec2cd09860452031c06310621af43f840638f9e1fdc03187fe8f9f017435e884e8f8f03f405147bd83360bda3c9cc6506f6319a39fc32b06091c3e1ee836686df189c319889683071c3c0c188530af2220a0c1c5730ae2213a01fc03f030e060c01f803b0a1a0dbc20c8a5c8e3b0b2c16081768e1f221c44e857510a91b861618e0a8da712f453046bd80c2017c4164425884a196a30cc445078910660ba8173057a06dc17b436f807e0034100c145049205020c1c03f030610641b782008bb701e400c452387721632279c0770031127e1968d188833143401f4411830605d21b7c00d007d013e1d58394809b12fc33e403f825204ac026803f0a32055c0aa81590da6063c4e28c5509e60dbc208807917fa013c1b183050e661d2c71a837119c501de35b8738809f04a4095804d007e14644e28c5502ae063c369815502b20dbc208807917fa01dc20c818d009d1066094812b009a00fc28c89c518aa055c0c786d302aa05641b7841100f200245fe44118002019c00c86b10d790dbe0958129007e0cb4670832704bf1464555404984a214d40b5403f8092066c208803f016712fc33f403f84be04a40958ceb009a106401f836f0bae175442f403f84be04ac0948ceb009219b4676819b032a013401f803b0d860bdc12980b28833097c24f889086df219444685db1141097e2088049025204ac0ce819b032a33ac026803b097219fc1b782f90a36))) (q (q (ReplayFast.packedGroup 6 0x51c4e541058242264443880e109ba048c27782f105c6041415c809d0b1a19f433f851105af165c7014105824a24041468749085204bc08280c3024e235408b84ef05e20b5c28e858c85b3122c32f42d78d0e1a943088a670f86155438381ab13e90a3609781050186049c46a81251202038427582ed022e237416b8ad50c3e14742d3828d14c50b5e07088dd025e0414061812711aa04944808121022e048c4368659013a1a0c3ca8a63036620c438384c908461f7452b865f0b72299a097c1050186049c46a8125120204844c880e1022e048c16c8233047e08dc1e687491426233c04e84af025e16ec2df85fd14ae122c211865f0d4e1f6c01a80370eae27d436c83a90aae298a097c125120208fc3a48233079a21c427589d0820b0494480887109d616940828233047e0f344e88748820b049c46a812f13ea06ac06181251202038408b8105099e132421486810e921aa446e82da820b0ba427285a5020a299c334812711aa0494480887109d613bc0088a4105ae121452b800f13960d041f6859d0a650b5e09388d5024a240409789f50ba21a02082c12711aa04bc4fa803503560494480848b020a1d24214823f105a1e12082c5a5024e235409789f5035604145318125120213ac176828d913e187a097c5a50186049c46a8125120213ac176828d0bfa122c09782d7035e06cc4e58a630ee2155c3a48a4b085200dc279412f851a17f4245812711aa04844c884dd09de0414531855714960e8c01b85b709061d54040836900aa017c09745b7824e235414685fd020a298c2ab8a4b01861b74078410589161a14061812711aa049448081211322038427582ed022e048c08283a90e92187c46e851d0e9e1e9c2a58707001e08cc4e583cd0e3e233c520809d084e12bc3b9428d8186049c46a85550abe298c525803709120a3436e87b8851b049c46a83a909ba13bc24187550ec20da402a837f025f0d0c1ca8a4e8187038409089910186049c46a8125120221c417682e909ca0bc4148828d052a27d45098a67001e004409789cb1482169409b873d0cd205ac2cf8532825f27d4509812711aa0494480887100760bb4178800f0022272c52086a1026e1bac0b5812f0a6616dc5b745a783660ea42d3465989ba0b8c33e4657874600dc393875306d1179e070865910da16940908123024a20642f3809d117e048409189130572129c09388ad114213ac1768719111a11f432b87d10fb21f7c2a586750ba6187428e874f129214ec479c00f124d196643685a501c213ac17681270242048c09280cb01a222ac40988ef0bce027431984a5055e235c49182890cb21f443ec87df0a9619d42e9861d0a3a1d3c48f853b11bf003c48648d7824a048c45f48cd8242048c4ae80c51355005607084eb05da187444d81270a7614e4461800f002a237a461c121024624ac062896e8f2b1e5427582ed0c3a049c46a81251202227e29d800f13951e5627782f10c2616322f3c4dd05c619ec2f388788e9303843a48a648bfb038409081230bf91d260908123113d0f3607081210246289c4c180c712790386090812301c20f344dc8ada8d1b182c346464d8ab2230a204c5190a0502ce327864d0b2e02ca1e6c3cd081205d41af855f119a1932204c1210246038459e83650242048c0708b3d004200ec2a78355024e04841ba88d6879b0f3438881210246038458387950242048c070840916a21d245ab479586ea0dfc6f88b3c8e93153401d83988c4b0dd46c744098242048c070840902ea061c3128b3d05f60d7c2ae85190242048c0708b3309d60bb417484e505e20b8c43c8503169616642cd8a2d07da2cdc10283dd03d2286a312c1210246038426e82e30cfa1024312837516ae15340bb818f13722b6c01d802106b21d246c587950b0229f42bf46258242048c07089b915b62d5c0938df1167a189446bc37f00e22c1a312c127024623945528a4f12b2189c01a8037154627dc2af8a948813048409180e108121c4458344098242048c0708b5708121374171867d13722b6c09382e909ca146443c866900f21892204c2ed05d20bc417182fb05fa1022316c37106bd189646b862d0c4a236246bc8d70c6623b2478c5070c26150a2f2c5e506ad06160c2862d0c4e26c20c2c18513211026516844516790e3e26e84ef071e10245d64831836620c2082c1b3085208fc14a88f1020a20c2478c48b075203aa46ec1211322048c15c82b1013a233c51348db89d6048411d823712de26042df871e918b13ac17681210fc61f7433a85d30c3616942dc88c491a7137417185e90cfd19ce0908123018a233c04e812711820ea414384eb022e1dac4f7889d135e19342d28bd30cb61f6c3398756919f137417185eb0cfd233626e82e3117719fc45d867c918b196c4d748bf8b7616e405148bb8b2e193a457c5bf12b5229e0938121117206cc4c948a38242048c4ca80c712951c6609081230e3122860908123024a23c406388f8913f257c06289ac913b031424589ae91370484091812511fa031447a48918242048c31986270bf9223609081230c4a1c6638c8996911710cc27848878596146433f4663891e198a1d9c34107720ecc2b347e790fe1f9a442c1bf0111220e01180028f97009c3e5487f86460eb419248798b1e1a5243ac5970ca11336266830e90e70d7c1d58df090db) (ReplayFast.packedGroup 6 0xe8c08481030b19014600a81210246244c23f8127117200dc07088a1047e10a4343811700a202742528011131203a4082810907460ea41cf898b132626342ab855314161abc38c89750522197415b8a528213038400a812102460274252891308fe00dc45080eb8d0e03aa082c2e909ca1884334888c81d3048409388b9022e147429e810480a300540908123122611fc4178127117200dc07088a108521a1c08b805101d214740818105811e264a081c4dd05c614c433f82d70cf903a6090882f09ba0bb417882e30cfe19f42cb816b019b146453d4051824220bc070801509ba0b8c2218441094612844c6898f0cfe19f41c785f10bea03a43274037802a038427581270242049401b80c7019622e447c8995019a014438f801113110146066801501c200dc06381210196265427782f100a2229c29d858c80a3169401b80e1002a032c0638121132a235c38c829508fe197c3ec854b0fa21f7c091886d0cb2027444684a5019a049c45c84eb05da040c16886750ba6187428e853b00a216244c941038b4a00dc07080150196031c090899511ae1c6414a847f0cbe1f74091886d0cb2027434180cd022e1c1c08182b30799040e090882f024a23e409388b909d60bb400889890a7e18742f68788819b00540708037018e0484065812511f2049c45c805f801e25aa028c3a9074e264c29c8988806f0054070803700a22284093812311e622b2028c01501c2049c0908123024a034445588df11dd00de0708015006e13ac2f3871f00a2049c09188a1115a00444a14051802a038409381210246049406888ab11de004448a40378242048c45180d11241005600a803701c2048c4a38127116606cc4668123024e22cc0d7892b024a23d427782f100220a344a940378242048c00a891d024a23d409388b3128e209c01b810900aa017402f893712b2061406682d5050624ec0828749085202ec0918015104e00dc08480550242247409388b300ba24dc02f8959030a251c0668283127604143a480e1050a24bc2aa88cd013a08ec0818051055a1b2c36887df0a960cfc2c485211185061626e84ef05c6221c33e839501d319341af40cd8476048c00a8121123a049c459810900ba24dc0708103006e251c06682ad024a23d4413803b09ba0bb408b82f1001e004449589530d4203a43a48687047e1c8439287df1bfe061419f809d0c7a221c2998a7b02d50cfe09186750bae051c49f423b82460054090891d01c2251c066803b0c42196404e86310d3d04260918015128e0384090891d019a049447a8127116600ec007892b0d421bac0848285050624bc098893b026e1c445854109824a048c00a88f5006e049c459800f125600444a980e90e9208fc343894701c2048448e803b019a1a84156882709d60bb408b84ef05e20b6c39286e31bfe0614084863d0a660cfc0b5851b14f504260918015128e048448e82ad01c202742578108830b0494091801511ea24ac4a980e90e9208fc21487910242038401d82e909ca19a42d286590c220274097ca7d0a5503a6092812309d622fc38f4037824600544a380e10242247406685fd006e121c092812311ea049c45980c3807600444ed40378bfa030c31084dd05c6048409180e10bfa005401b89468187048c00a894705121a140288121123a0ab409288f501c213ac17681170cba1f443ed87dd0fbe1c1c119823f046e24fc3a4893b119e027425786750eae174c21188af0c3501460918015128e048448e82ad024a23d409388b301c2045c17884d109960e8c1d4839f0db223344ac85570aa617f449880510cba1f74383823b047e24ac3a4853b10c5014607084dd0242048c1718621006f189c33e809c802b0384061889b018a03a401b801502420aac4bd82a9130e049c02888c081e319f433f85f71c110146007814712dd00de093812101c2030c06288c102461a2434288cd135e154c2aa899f00a200dc56840e9824e048407080c3018a230426e812305c606ac0d986af119a155445d81270242038406180c5118206cc466812303561abc2ab899f0aaa22742fe8287030a1b3c3ed86a901e1005609080e101860314143889b022e048c17484e5002a131c264841d084610a421389a9134e1d244cd88d311b6027438388c50c4222442dc8668802b048407080c3018a226c09180e9046608fc11b89870e922604467809d020a17f444e88910d9e1f6c3e887df025e12ac4d485ef002a19cc466412f824e048407080c3018a230408b8757075219d446685d30029041627582e909ca1dac2dd88750cd103a6093812101c2030c06288c1050e226c2758117024613bc34b8e1f0eaa00444cd810501d204bc395889d09121b642a988cd068214742d3412f81c2030c0628121025e266a146c53d0b1904be26280550242038406180c5106e049c46084dd024613bc171838313460e541cb8343062e0c644d484ab013a19f433f85970c9e19344cf803706d103a608b80c3050e387c08287070fba1a5c24181270242038406288c109ba048c17180e90102131401a80370d5e1b642af85fd0cba188433e8184820b049c09080e101860314460828702460e8c1d486d9119a155c3578035136503a634b872b090603a404040c3824a2404146874908521a1c09780c3024e23540908991022e04145318831056a0ac44fc83cd001e)) (q (ReplayFast.packedGroup 6 0x121e0f486da890b0024052447f8172006a08ec31506ea0472069c32b01a503a613c80e886370c1c18d831288fb1bb4546447788ca258441f8df088eb1234278444d9b4a1c0c3c1444386960f12220c27703bd10760c78a84879b04cc2d5852c874f07a409943a184c60bda1a4c349069a0b4a1cfc32b15010e3e22285511b810cfe1f782070c12180a18cc95704fd06260c48638862f11c400842db887a0d8c1af42d7864e276a16ac3dd07861d743ad8d711b020c243bd831485a71a741e242d18a9e217a045c54d01150b3e0958e308573009440542b38252368a157c513128101461548050819306ac06442ad8256220a134c02704d10a4628783a0851f1714073428d82521a82141c2950d4d08fe0cd84ec847722144f0414d829a37f20bec19502f908be34287868367144447841858b420f520b1c5111299058628486c6826f0b2c33f401585820052097c4bf1001045e28d8322821310dc38f410584a625c2081c42f138103c62d081e081d316840ef40e187ba034e50c83f711a103460aa815702c605843de40cf85f23902065c263032d030e2408368814f11dc26a8474813b1464115815680ff166c02fc22503b90146141822f0d2d00de63a837b18fd005632284b50cf9004626e812102460b8c0708011013a22ec090812301c2004404e801500a20344065805f006e128448d807f1026196431e85030ab605d203fc4dd05c617d433f405f8c42196201bc12102460384008809d006e005402880cb024a03444778429024e22ac34384dd022e0b8c03f82cf05522444053805f124619743ed8757073e2464059867c80bf00dc34380e1002a014406580d10242049409188ef085201fc1678011013a0aa448880a700be1bdc16981271156204c26e82e30186245c06486af0ab603c2064c03902f5030e2af8174814f0484091881308fa11ec491891709ba0b8c33e867f0bee193203fc12102460384008809d006e005402880cb024a0344477823f0852049c45588130d0e13ac26e811709de0b8c03f80a70d5e0a1402f847d08f6248c48b8553123e169c28e851f122a19f433f864d0a2e0cda02fc7dd0242045c09184d30cba017c49140a78246049c09088ab022e029c26983a30752245c2ab891e814f048409180c280ff00dc070801500a2032c090812502460344477823f024e22ac3438117014e1abc03f80c388fa11ec491855f122d01fe07081230242005402880d1022e00dc34380cb024e22ac09288ef047e029c3578011013a204c26e82e300fe248c2ad867d0cfe18f420440a7850a06ac383407f806e038400a805101960484092812301a223bc11f8429024e22ac34381170512197438387db036606ac3ab891f0d5e0e8c2ab8916802300dc070801500a2032c090812502460344477823f0852049c4558687022e18cc25282af0022248c23e82890cba1f6c3ee87570e0e0e8c1d481ab122e247c2ab86ae802301441578015094a18cc01b80e101960484092812301a223bc11f812711561a1c275811709de004423d89170aa6157c48f86af03660a142d387070a3a147c3f189150cea15c42ea833712320c5c48d401181c2005402880cb01a2017c15784a50c6600dc0908125024623bc21480d30d0e00ec08b8011122a1a8c3ef876d0cea174c2ea891b00fe0ef4226854f0d3d01fe0908123007613ac26e8415062e24642bb869e80bf048c093812111560e8c1d489170aa6247a008c051002a03840658121024a048c06888ef024e00444554051802a038409381211142017c06388b900220054090812301c20144285886d00be031c4178659013a129409388b908fe169401b88a108521a1c01d8117131201fc1d186570eae112c223834506921f045e2898d0ffa164c053850306322e9a03fc01501c2017c064807e811f1d9c366407f8076276a02fc0e1002a228401d81270242048c4568913019e004402f847b13b5017e00a80e10242048c489803b024e22b445080cf0d420044007805110da196404e82b9094e169401b823f08521a1c08b805f00fe1f043e187570e0e0e8c1d489451292155c2a9893080ff1e4411f8429007604bc308405f8246049c45680e1002a228400789270242244c028886d0cb2027415c84a7006e10a43438117036606ac0d2807f129224b449986a30eae155472487db0e3215240814051824600540708051018e030c4968127115a017c4a484a7006e2284214868709d6045c2778011128603a438c855f128a11ec047851d068103a600a80e100a2031c09188a1024e22b40078927018624b402f8949075206cc2538037047e10a434382ed022e0bc423e808f09a603a428e870702d60a3c09b8938818700540708051018e033c450810508f6048c09380c3115904160938123002a038402880c7115a017c4a483a90366129c0678037114208fc21486870076045c00786a30eae249c72480e905b60a2c08189330ade1a7a081c01501c2033c01b88a1047e00ec0a386a1079a1c240e7820c81d3038400a88a1024e048c02880c7115a003c49382b5056224cc0a383cc80bf048c00a80e100a2031c450805f124e049c09188ad09d613bc00889430a7a0d0202fc0e1002a031c0918127115a003c450405181c200544508127024222e402f8121105e049c45c80e1024613bc1788051114e06ac35785571316) (ReplayFast.packedGroup 6 0x17440281af108201440d5884d02da00fc01d872d028e076202ec33d112606b40d8884d108201440b6803f0076051c0cd872d03b101464288051034e06944498085100901464288287007200fc01d823d100a018441a805d03261bf438a805104c609b417b808d10c2090c1228841001e203a046c22d02560832028c851050e08f44028061106a01740c986fb0e360bd401f82f3023e00e401d812b10de068c412808d01fa225c34282890e4208b402882f6811b0a940b74051825621441438061106a08f4402805d03261bec38d886f0346209437f82f5007e0bcc08f82dd043a218443780fd112e1a1414480510e422164119808d101d03f624e89b901f9087610e803e80c3214411e880502ee0a1c01c803f007604ac13b826304da0bdc08a822d042613044308881041a018438b86ff03250a1e01f82b705560ad444c886f106a09dc35e40858072021211ec03904ba08f4428425d9bde00fa11ec23d010a224a11ec5730aea2264440871d0099068e062828704b900e601c8805038a224c0ca885105c200fc2b98575113222046f7804c8073065442882e7034600fc44d8841037a070c426823d11260eec41a805d056a064c38086c90ec200a401a8039104a21f424d80fc913705640ca803f0af308840a743bb832a214417086bd022a22642608579110108f613b816e80c708f4031408587760212148c29103bd22462c983d2873f04a41cf449589fa0d7c1e983d5092a223621584d4910f231c2e6435780420d941ab487587ba1fe22a0c33314221502438c3dd05b51bd61018e4681e703cc02540c981921bd41b44683804a1a0a3fec50b0ff921a61a1878490bf0bec70442838d0a0a0a04bc2fd012d017e2cc805e894f144c253473784fa1cda42ec51710f1213e07f80e4907f002461d47d78b221f5a41bc6610c9120c62858e068bb70cc40ae85da905f143c20441cd84aa07343ea442d877210b419c482d82f209540b7482b8ef60c120a1c5090285040617d81008fd314543f4462787ba189a40cc3dd03d2133c354433f87ba07a42d883c3067e35a216dc7650e720b6a3d5cd690f561c240bc86ed1b9e15a2409c38b0649202e3558c2e900319842b447fd8cc206342b447c38a9e1f0a3f4ca1f033a1c4451a817304e605a43f2444389ea110c34f47e3832a23a23efc1650fd51f761fb83c28fb7153c64247d9804e111c16747d187ee0bba0a1c51502851f2e0ac814e8813163c20447c58a3221e23e1c3f706f61f2a09fc37b027d1f062a68cec8ac319842b047bd8a9a340a395c025003a303a338c18b04ce05d226dc44709b519be166867e8b0f06341b885648b0b16142c386710cde1caa3dcc6650b951d9e2a687668f4f19842e747a187ba1fda320c6410ad1189627a8dc30f1e111c01386248f2b009c0118c7c8f1315345fd47878a9a314a3c2c54f0a9a332a3b9ccc7004a313a22cc3850712116427845f783c617dc2e646a587ba1a92312c3ef0c4a0c923b8c3dd1b810c5e17184e505d209fc18b467d831615a222cc36d08b20d7a168c02505a112ee25d867c807b0dd401e476d87b60f64395476b8c1221a23b3cda90f6a1eea3adc58f0c2617323abc6c100cd050e507816502861fa40a04755903a01023a4ca1f033a053239ec5cf0b8e09344de472f8a0a34fa392c2cb00991c7e09284e505d2048c17684eb07da20aa084c3230212180a38cc33113b51c1e2a7878a8e07142c2828c8c8def142c2828d4c8dc71bb46c587a10609110e3768dc308860c2236ec1290d3d1b66235835e8d4707a42f843998a9a0e62313c6a30c4d1b3e00f8bde8d971bb431346c79b861eda357c38b108e117a354c7650e721a92353c6ed1b861a9650283068d471bb46e182db85b60c2234ec6530b951a5e0e889248d0f009c1be888310b91a0e1be89d50f191a063aa87728ceb0f743cd46738a1614146b246698a0a331232fc5050a16356a271c3dd09c519762858505187119661ba894e8caf0074621464d803e000a229c3dd08a5189e0f486268c7b11ac6f846398e5e1cfa319c32d14e5189e3758709109d17f619587450e720c443bd873e8bef182429645f58e8a1d9408e43a5943e13dc0ce89c5146a0e9438845f19ba21c2c42745ef833a02722f6c15302ae090c0b545e7833a2a121e6c15d0799175e11581548bab0cb418845d384f205d2169c447004e0b4a2e8cdd3151917166f8835d087a0d8c1b3417f82fe05d22dfc4b314d116ee1f780e68b73153c27a45b789f209b40f082c302ed014e131829f02e9012e02588c900a516b62a789788b4f0cc40ae86da8b1304cc00d855b8d6a1baa2aac255039a04d22a9c29f052e05d22a4c1ef05ed14f616180408a670cb436d45318e8a0c4a202c19b02ad0aee15d82f6863f0e24202831e87fb13e427b83fc8a3f37440c787c5026513ce32184f287fb0ff421983d089e70a7433440ab817a02ac0aa8157036e05aa276c15d0fed13566f8887313d1115e10b845702a9134e624837b188d027e0928123013d021e0dc8086861b04cc18686e889a30b2c33e44cf9ba21c2c26344cb83d2131a16dc2db078913263758709098f04cc0ac8a4d1ad1131600484fb000d12fe11081dc895f009c34f44ab87ee1e6a253c33508060c8a252c37114ee18b42598397076216b2250c48d092a0d7a244c0270005))))) (q (q (q (ReplayFast.packedGroup 6 0x3c38342c5801e1dc215dc00f0b710ae60078686856f003c31c42b5801e35da158c00f15310aae0078882854b003c2e842a3801e0b4a150c00f09110a4600789a08517003c1a44289801e1a7a143c00f0571097600782d0848b003c6c74241801e1e6a11ec00f0731022e007808a8467003c6c4421d801e1a6a109c00f14f9084600789fa841f003c1aa4119801e0462106c00f0d25080e007869883f7003c3c541f3801e36a20f6c00f11fd07ae0078d6e83b7003c27a41d3801e273a001c00f0005015e00789dc801705e40c381d300ae00041ad818d0aba155c007836303b6002c0eb86eb0faa04c40ac81eb05ae1fca0f5c00f15ea1ecc59141db801e0bb4093812105d20bc41718add0f6601c458541d7801e1a820eac32d03ad074e27784e51b39015e008816d030e05e42ae855f1be2048409180df00220d8c26e812705d213bc171806f027607ac13f81d5137e074c0ed805683a70b8c17480110242048c06f827f05f6371c0fe81a703a5015e27581ed05da18742778341002207541ba812309ca049405185c907ae0fb40c283ef063a068c02b83030e621ccc6b886bb061e17cc58a41ed89ba13bc289839683a70b8c174827f09d6048409184e5024a0fb405181d3015d0756275812309ca04942ca81d50b422a0a0f5c01104f207ac2c8859d0e3d07ae6f884dd09de0b8c4df86490cfe076e28b8396813f0034101809e83af003c4ed41b5801e37520d1c331065a2e6a0c9c20f0c1d060e2ca8a0c829713f40a581dc82df0cbc2968a09062505460aa81b702ad02260e0808882830b1405a412b8252352c2258cb88253111c2228cc0818b0d1423d87270ede113a031c50d028101862ca81fb0521014612082ba807f09042e9853d1bdd00ee356866d034500e610a81ef03b9003e0c98039001e10f401f82790b3e194401d805100c2076c16381750fe205da030c03904ba014401c800f087a00fc13c859f0ca200ec165812a80a300e401f82790b3e1da201cc00f007e00ec0948061018a00e402981b5010a03c4136805102a200fc0da8129001e0184062803900a603c41368263010a00ec0ca854880a300fc0da8129001e0184062803900a603c421e81a7010a125c28a8051032a05b44fe405180c2031401c803f0252003c02985a1087a0f541f7816f0a36075c1c981b501e209b428c867900a2018c0c141d78252310c6318c591086315a0dac221007d014e0298ca7193e111464e40539c2a112c2248cfa80a300fc110803f018a05bc02884bd007606d40cd8195016a075c27e8155049e0bdc131805283af00fc01d84bf03c2092c1d041b5807e03140b7805109b200e40da86bd030615e40ab81c30a2a1632028c11514c201420dac3930a6e13045308dfc82df00fc11089c509fa05bc3884039807e06d427e80390e2208840b7c16f097d00e6007843d1be200fc0da851b007221cc1cb84c113c906d601c803f035a003c21e8df1018a06bc51c89e4835f0bec38883a51375064e01f8263083503f64458396807300fc0d6819309fa00e40eb8157001e10f46f884b9018a00fc0d6819309fa00e40eb89c5022a098c01d80fc835b09b47074193807e003c21e8df1097203140d781ad0482092c0c981e0835b00fc0d6803b05ee06540238578835f12fc01f41ad84c6154c0ef419382de0454057416f833a064c0a7415182a21cb40b940c5801e10f401f803b05e603140b781ad058a06bc020885a835f149401f416f807e07bc062c03f04ee003c21e80e305e600ec0ec82c50a4a05d40da82a5018901860d7816f00c106be01f803b1be6098c136817d05ed06b601f800f087a0bcc13b803b03b214940ba82c90081069e2d083d2834b128444641a38c761f343cc408d811a029a0c9c03f04da00ec12480cb008d003e007803f007209b413b803b03260454110819d029e271427e81730e5a12fa0c9c03f007209b4131803b032603f60ca82f700bb084422b80fd00b9064e01f803904da098c01d8221015e15e41278192801f00fc00784b7096227920c9c7e5083105be01f826d04c600ec0be82f7042200fc1368263007605f417b81ed00ba00fc131803b01a1057e2cd82230a32181a095c0410ba500e601f8177033600e2030c03f03da084403040fd8426092c057405380a60762046c471091e0d7201cc03b044206540f081d909fa20740b7400f807e0884007803f007201744e240858b42077201cc0fd0072003c01f803b00a6065a028c26d02ed00e60a78249007e00ec0bb826d008d003e01f800f011a00e40f980848073003c01f81f9011a018401c803b007e09b417b800f00a205b40f6850d1b75023601c8051058600ec01f800f011a031610982f6811b098c208408584c60762030c1d9007d017627e81dc801f00fc110806100ba014401c803f007604a40958861010a20d415880c504c605b417b884d045a023438b87130dde1c340078859051607aa007c22d0252092c1268249101e2254420815f001e1484402833d112503160428835007e0bcc030803910de00fc01d812903c207642cd859f0cf2226407e82f705420a8c412836f018a329a042c061007200fc01d808503b203f40b7c1f505ed03f60f7803e810b00fc0308051007200ec13b826314c21af417b89d909b2130444c858d110215c444940618336014202ec0510336) (q (ReplayFast.packedGroup 6 0x1bb4294c82b062113be27c846709de0f5218bc4f9081a0c5c4db43e587ca0dba18ec40b063914860ca82f689eb1ddc0f644f187ce297a277c4f908ce06941e9431d89f20c741ea44eb890a1f1a0d3c185034a069a273c1d906e605d2245c1df0ed2010213dc59f04f600fc22042958b5608e2077c48b052a03ba272c4e7085e045c1cb44dd89660e520c1c29d05ed0006000818289b709fc15e8a8481b3164c06c42d9852a0b6226ac5390ec508e611c8610897312dc08a443b897202da022c3b70089094e21d82530c35134634487c8899b1c8c32d40ab82ae0b2405780b703f202aa25ec297057a0bda257c445046502ce31e846b04fa02ca044c3b1011112ae00f865689430a6413f438b889621cc205838b07120f3c25080fc89472a6c0f9449f8662127a24ec4bd0829126e09e83108283050408a449787ba34c224ac3dd17e511de6638ccf088a3372062c4a307360312161c9d7088209dc29281ef02ea0b0c020445585fa08ac2068d7d136d0abe2898e2d11c6102c15784a7096611dc43f845506dd11ee115841308f5122626182cd0bde19fa23dc51701ce045c0ab815508f61f9c29f80ed0e4a180223dc4d7086e03b4268860088ef0f442df83d488eb0bf437244659c320782215c42b0829117e222824486030cac1804005800a140a030c1e103ba384414b82f680030004030445980021d520d2c0010349113e00084d48897000424a403f800200fa028c00100a103f600080fc828700040a144438002116221ac0010d7d1066000847681a3000406840cb8002032a1fec0010ffd065e0008196808f000402343ed800210621ddc0010fc90a3e000828e8743000422f414d800205321ccc001111101060008040855f0004157426b800209aa1c8c0011c550dce000872c86df000427842f780020bda1aac02500050c7600084f7064a12cc43f83d107fa11d218bc4f704560554301853504a216f421a861e8613146c3db87910c160c242b585290a4e05641938155022e081c1f7897e8613182c28d87b70f2202a42ef83ef040e0c8c0aa83270d1d0ba62a884450bc90116022888485c70c24093cd8103d904962a784470465048e2858800824337440fd40ed8b2e180a031c18700c5031e2cf827903c1027e13c80f080030dcc000403180320046358820c800300c40768b7b013e00046f8835f00170dd41b186328003000421e80310016031c5c1400b81da027c26e812702420ba427782e30022119c232827f02ea002c091835c802300c40768b7b065a027c17482e300220e646f8827f06ea1ae42ce83ef07a60f5c2664123943a0e5a076c317006218a45c18125024202c42098b8b05c6137404f80ed0cfe02bc103831d07de0bec09181190006037c72a8765087a1eec1e18b8f07ae0f745c485911c0e028c2e18648862f00c404f8847161e00040118399166d03b601886291706027c6f88001087a031e090812501620fbc06f409f8062031c57080ed16f6027c41c40ed80622dfc50f8b0f004a04840928629170602c41aa83ef038e2cda063c031024e04840638a1d161d031e063843d00622dfc0908123024a0c5c59b80dd06aa09f45c7855101d90c5e063843d00622dfc26e812109ca0494060846f0a9e03b607680b0818f00c45bf8127024204941cc8b37143a02c458783ef018e18a45c1878f0ebe1d2c178c37f04eb153c26d40c7824200c40938a1d161e0e6459b8b7f09ba13bc5bd839106fa01e40938121024622c445e80c711c9071e22380de827b35c40e940ed87de00c4314868316f5027e27584ef0616027a06fc41b078d027e19c883c8063037c04f862902420494057822b040e048409181c704ea2cec076820704ea2cec02a8ba1077a1374093812109de0b8c1cc843d006211a45c98391174e19ec2a8836f0cda04f401d4275804609d402a825504b600445d3843d08ca0e845c94275924a075c38441c7824e048450e8b1481bf027c06f8121024a02bc3d483c9040e000409180a303c6075c13a40df838e0ba41718011073209fc06f809f0347167417e81378a2a380a06fc09f05c60ba40e38011073209fc2ce89df0c52068c1e983d707de0c4c39d8d8103460c1a050c3dd0a65027e050809f0616037c09b858f0242049405780b10bf6142c4df8354826f027c18580df0a16048409281c7062e02bc05885fb10be048409281c7062e02bc05885f90b221374272846f106d037e27584dd0242049420a80b0813f02841f681c70242048c092844305f202bc058851b0776081c1f7809f07ae0f0c3b2870b124a095406e83170b2216d44f9409f8a360be404f81c709ba048409182f1024a028c0f18d690e12370c1e3843d01be0c5c70385910a0e170c2f681370c91110e27584dd024204943d480af0456105220dc0030ec90fb60908125172e20cc1dd8121024a02c41f780a117821f5c1768bc48143071c27584e507da048c09280a1001a1c7a18bc4dd062d1046001853087770484092841301610e8612e8b1486df0e041b78b928733048409180de871f0c44001874486df0dec1bf8b1486b70df4188435589ba048409184e501be037413e846c8693075c375400f801e270a1a2c00f09550cf600785ac8607003c33a42f5801e110a179c00f0c990bb6007876685cf003c31242dd801e0e3a16bc00f095d0b4e007871885a3) (ReplayFast.packedGroup 6 0x296c208873b1b022a2c1a68c0109de2fac01183a517b10da6198850b09f613dc27c8a7b180e300c1fd83dd0e721cd46c08dbf0f460f141f7836917fe08340f6843d09f613dc27c8a7b06a230041af88130aba2f64011854d17d61a446054369866226740ed800306ea0d3c2e28c00835713dc26440eb89ee2ffc60386a5063a300a040c15d0d6236943ba801900361f5429681ab074602ec07586cd0da21d4c2418369010210fc12e446587de1fe21a3c36306ea0d1c1ae850b185511461fb85f4850b08c460984f913a508c61428230855317ec0ed428588a20b1c38582851852189c6188419187a15340fd42858e160b42118c451058e07a40e782311ba20a141688c28850b1144163862708c908c6163845111d607a40e782a915ee2bcc09a813303520a1411889b31c3d11be32e845108de2fd4277809107be189c609446f89ee1abc5f180230556075c163887107be10642da8c3c88cb30c4277841917ea096c61e4461885e08d2228c4fb09f213dc2828a7b18090f7e2828c30846b141460941938b620aa411a819286530f7c1948306886f00941be83bf865a0e3a163c4fb058e1aac32e42c7858e197c1b28437077e1bda21bc2c70cbe0d94163865f074a1c0c01284f70423153c10843bf858e197c1d28703004a0df414381b5000610dc3a8867306a70efc1a94437804a13e41438a3d036910d601281d6858f0b1c39c8745086e114408c8ddf074a1c0c22884fb086a05341ba818f0d56019c03c865c88a30b1c39c874509ee131432e801d0e061abc21bc6f7065a14a2163c13b058e002432e40f3801203ca217c22105790b1e001801d074a1c0a048c4f90b6e024215ec4f909ee0b1c0ee4183857a060a213c4270175108e12484bc8487090c1248084883f142c2e7856907ae373a01cc26d00720bda1dcc4f7044601860a884f900c220740ee43b5871a0dba1d5c24f10410d5614682ba86730d54168433785060c5614686ea85a711441b742cd83d20a0a164c07f04460b1e18f81e0857f05940aa41b38c26141c28881b3053f151c1dc8338852700841b282d28507057409941058a320412092c027024909be1f4888681d3153c074408f8846023a132c43709c908be2a884ae83b3142c2e540638a1a018a0e2c5070eb506ee24884f28303130c337412f8fea03b2091c6610b91036e16582bd0c95035e25b82bf01b60452039c64f096a192a028c3ab0b5a0e4427a404188c237c201ac5d3006a164428586610b8e093414f818105ee09cc32581770596010201ac5910a1619842e381230ac60ed413782fb05fa01440ec84c3059a00d4327866306de18543c0403580a2048c13782fb05fa076416684c30a1619842b1812f0b22171c1da82f90592174c12685a50c420a5c32282f70b16070c0dd81c5050619bc0398615022a0dbc06080d708f200d41178827103e205c414881b077e107c14984cc845f08bc43b88450026202201ac84b111e200c01a882283b319842c8864b09ea123c25b80db08dd01462c8850b0cc2171c0918563076a09bc17c82fd059213fc2e983b50cc2164405b81d90c96099402841d9849a0b1c2f584d503b219fa164c42f059213d42f4879e8593123c258836e850710dc19b426f8a1619842b185910b8e09bc2978e02806b00d4141426f8246142c3308563076a241a0ecc50b0cc2164426c81d9096a192c02881810ac609962c5890683b3142c26b84f510da19dc0288a6b0b16059c2a241c18702153409e831481d30dec6c2409f813e00fc074409184ee1494245817480df0884085805d015e0994048826f05ee161c0cc81c100dd02460ec809108c9099607a826501b9097e223825c809b097c2098513045602742eb80b70a7e0b2402642298452086610c82f683ef07c40fb82f68c031ce429b403b8a9a00ea2fdc6ed1b861a922fcc59907a917ce196837b071d17961b2870e8a2f00841444045808a01ca1f1c27703b108de0108365041d03b628d8152815708840a880ab05ed013640a84130a2e03b40268600811f08dc1f1808f017516be0f481ed0eee16ba219c5a1044210cc0ee4233804208ca2e9c5910a161e9a2e5c6650b8e20442e544f58b2220da07ec4130a2e166407e89b688670c7c078435986561042160c6030bfe0b0425d431f82a2055c40e84bc855f13d447040fd88661f9c43f8e2d055e238c409831f08a203f2187c32d07fe0c3c1ac83ef087a0c1c1eb83ce88bf154422f414582ca0512035c3b100d507f60fe807e834306843f645d185f236aa24dc32b0935170e4b2865913cd1706012854f0e9916fe2cf85708b7b03fc2e045b987aa0f44192887f09661234219836e8b6b15340ed4051852e01422d6c4b307560dba2d5c4370c3516361ee887503d20c1c35487350e161dfc6b485d90b61161e0cc814e8ae70cac1ad457184f2274a2adca850b0e282c53b40878982214a035c06b010d155e1bf854f06ca38d2100c51b02a9051600686f480c7061c031817502e6051410081b70979026e197809b0fa9154e2ad801886830c8c05880bf068102260ac813280eb01bc04480748a930cb41988cba8a7b1bac09945398c160cc40ae813310ca14b229bc3ef14760c1a234ca5f08d209f404c80e284cf05d40b9827104ce148229ac37b154e0aea082c413045602d408286028a670d8c36c45318e86))) (q (q (ReplayFast.packedGroup 6 0x10b40b0400180be0004655405f87de03f465b8cc3193a022466280cd03f2331c0af81e303d2017c65541f981fa32dc66180cd0b3202246628c9d07de0ed2075c50b01d61dac0af40cd87de32740448cc5199203f465b8cc301d6182c6638593076902261ff8c9d03f2331c05481e9199203f40448cb681530fb465540898a2a147404283ef198609343f083c90b3a1d046658d950f6a072c31885e2810b02141f780fd196e330c17e8089198e0c046628a5b065e1cec3a087430eea1ed40548cc90b320332054c60b0152084c2934301840e1f7a044c08519860bf44178085040e330c20387df07de03f465b8cc514b61cec6c0850f19862a341eb8300810b3274103808519560fbc07e8cb7011233141f28cc703d2057a1ffc40d19850f966618593198a0fbc07e83b5196d0c062c9873d07a600d418043b5865603ac0af831b0c12078c1eb850b0b99022664e8207010a32ac1f780fd196e14540fc8cc703d2081c3f0873b1b4a02240aa41f98a2a0ed2042ccc3010a07e464e8cc3010a078c1f780fd196e0f941f6ccc30b42147428a824d849a330a1f2c15f19890f7e28e8599049b0bf43348502814b094c12680a4879304f43f042d38a0e0b4a1dac50719860b4e2c988ca81fb174407e4001801a000207ec51b079232ac6618c9d0816036466381e901ce0dd407e82d3076a33221e4c51b1986168420585b8828700340a143bb85fa36aa1dac59d19960ea62a6823d0a3e07ea180c49108e509061978534818b076c37681f31b7e0f7412083c50602126c1f880c4863f0c7c0ee439b8fa6037a16cc40b079d03be07786df05b10e4619581cc806f00dc1c0837f1a7d0e1e1bd823686db31441be8cc885470f5c151436b8b320f4c0d285f886d3160c2b240b7882602da1a7c6c305ed0d362b4834d0acd050621c814101610d362828a0a868f0e1c1da431d863a025a18cc5a113a5090e2d089d30486098c13683bb07d90936126890a862f144c4be430d91c6102c27e832485bb2694140852085a7146c2dc42c788ce112a07dc0fb06310a5e0f0829703b90a3e22e82d2850b0db41b5836e846b056451a41038206091c2d58322820b0fdc3c640ff804e00945eb4091832a098c17b408189f613dc27c8a7b012202042178bfc8123024407f82350a16147427c8104846b142c07f8091010210bc60b8235063a304211acc1504630f7427641b78eea3694198815d079a1fda0b7c55103f503fe16380910a0a05bc1ef83dd01fe30f423782dd185103fe28280fe82df0c7404840ff810208d413c82848123024407f415f8506025604a8a5a81230204285815f046205bc048808109f20a3c6088aef15d630d411181dd03c60a0c6d28dd1036e07b2147c32b09f213dc1ee84530e621de42178c170bae08ac0ac852d0c121194301423182de024404084f9181a308c60e850b044630840ee83dd03c6169a0b7c08102de10bc606416f81220204285832b02be03842178c1081230204285809102bf10bc60a4091862e057c6118081182e141461d832b02122bfc57e81db036e0e945f382ab01222fe20afc08101fe182c2178c0d0656188c084c4f90e861bb429b831281ff020423040eb82ba05ba00ac3c9002a057a061c26311d20bda05dc5310b69028e2a886dc811f1e8c363897e8103141411883310a16028c07f8505046203ac084808118420e945f28025185613dc1d0837500462fdc103815502b2055c0c7815109f613e453d804902d608b404787d502f205d43488c41058208f461f408f8dce1bac6e886b30ef21bb400c801b0a5614b45458a8d08520ea40fd834d01861d6436a80ba81031414118832b09ee028c0758109040e05540ac815109f613e453d816b045a0eac05a83ef14b61cec3588da51b021dd400d82830e7e2a3429684290902020404740ff8232377c001873903ae141411880a30212142c10384fb09ee13e453d815102ae05540c781db02d62a2c1d583a5068e2f9403480ff015d06de39c874506560c44189873f07fe0c1c254839b0186120420b86808213028c07585050462142c08481b718410736012837d071d06de19583a517ca0e041c7809b036e008c0bc854d17ee1a4462041098146142c075850504620e945f28109004a008c6158bf7029a066c0db854d18821b642ac80b2836f07ec5108dd103990426075850504620a3437587090d2e1f52051c0eb0a0a08c40ae8505046203ac1a7833103d204cc37586ed0dce1de418682070a1613e427b86db07f60f5c05183ef07a230741008109145630d2051c1e902661bac37683fb0db60f5c18280a3063a0e945ee81d7004a008c60d84ef17dd028e282850b03d20c3409986e71b4a1bac10384fb09ee13e453d8c1d040237f40db868d186a04242078401009217fc0f6836309ee05ac146881d07560d340518c2706be0a3c249838507210d3e0758505046207a41a7815d06190d3e075850504620cac1a7830707ae0fec0f4820706d204cc3738d710ef214b4304860b1b8a13e427b860307a230d21d1cdc507a10da627b88e6869f1b2c075c5050462142c27d84f709f229ec6038331069e1d0c3768dc3151a0fec1eb8c0307a20fbc52d80ea869f13ec27b84f914f60cc41b4831d17fe076c1d183ef07a20f541eb848d151a267439c837500060d3c600835d08ba0dac1f243a38662) (ReplayFast.packedGroup 6 0x89c0758c9a844f11d46538ca50002084e3a48c43041316d41bf8d8b047a155c0c78a8517d507e61bd849a83eb201c47441df87ba077a0f7c121059905260f483dd0291077e20d861883970bf441d41b58042131407f41a999520cfc65e4187830a02ac000418587ae0f7401a8ca282fb090464d4171883a2fca0b2c1e903f60acc6e8855482c3142c2b2414382860c8a0afc36500421b8a0a1c3ef14f1040e105820903d215440f68da5026a04cc0d481db0dda0ca43a187e100be17541fc85d907c20ddc32a85ae81fb164c06740f1839620b409a40ed8aa203ae0e98d7106f61752068c3c107ae0b62067c3650466294434540cb87ba02aa01fc279007e077a061c03519b502ae17a828b036a0d441b3408f8a0e025a030c3f7067900f601a83d7000200f42a7868a807b0d8c1b287fd17e500be0c6864113710006000803d005e018428a851b0a32331465b8cc907ee1e140be818713fa198452d8cc70e7636042294061815601841158cc90186032c66380ab0002081c662808f07ee32dc2e8802e819733240618cc5005e143c2c880cf02be32da061c143005d02ae030802f0d86034203fc2bd1bf101863c2803c805f327401780ab198e030c00080ab198e0f7464e802f00c232dc28c8cc50656175c03f8159090e32aa061c00107ba018465b851900be03b439c40ab805e08ac017851902a2055464e8061196e02ac662832b0b1e00040b582510c060fbc3fc83d701d502ae2c78061196e1464000861310f6180c6b583ef02aa055c0a8832d05961fe41eb83fc80c3146417c80cb10f2331a017c001193a33240178061198e03f46638cc90002146c08180ab198a17ec3d6885503d203c2055c51b000233240558159018603c2055c51d0a360be401e80010f0a19a42a38df9064e16346554061999200bc1038061015632da0afc03d00021e14069814787ae00d2055c00107ee00f405287411b7e1ed41e385e3087a19ac31784f51995018601e87d70f0900be64e8001015605640178cc700c203f600a8cb680c300f4000851b018632ac03080cf0b3e1e12017cc9d01fa32dc000803d005e33141fb83b50b221e1207ec51b1bfa06740a88c9d005e02ac05fc16b075602e605786d3016900be0558159000202fc65b83f7065a02943fc873b08220f5c3588da51b02006400d8133060a00bc05c81e3090a2fc205fc03d05f20c5c3c240ab8002080465b80ab002a331a055c001040232dc1fb87eb198a0ed427e8154807b00f405f80ab196e03f46628519065a0a440fd83ef0d6e175c1158145816a056423f40fd8a3205942eb40f1844232aa05fc001199202fc66383dd03e636fc07887dd196d03c600080bf198e07b46c083dd007a03c45468cc481e3146c15f810307f60c9c0b040bf8002332401e80ab196e0fdc0a280be8157174401e407f8a3201fc0f781f5015503b66e885d701da05641d38caa81db14642eb809d00fe1b140b38422817f0a44662403d993a02fc01e40cb8196056407640bf800203340ac80bf198e03b465b80a103c607a403f8caa81db146400080c3195603662cd82c8817f02fc65b850b0b1e03340ac80d9198a0cac070c1fb03da0f046e8877507ae17dc09940d9817e32dc0668159065a07ec1e08dd107ae04cc0f181c4819b14642eb40cb8002146410085fb04461bac38484cb195502fe17c885c807b00f40008cc71992005405f8cb681870f740f486a70a7902fe28d80010552331a058c6a703b502a60768201031e081c11e82ed01130dd42dd403d993a332401e80888117076c3a180a481130224665850b000216d40fd81ed0e861bb46e88775026205e40528cb701160cc4545852b06c60da2052c3f70fc1022e6628515000207ec6e8813303d628c40f987b50112332c2da86b50cda1694045820705da177c1f783f304720c9408b87bf06ea0c9c2a5857b0e9e0062045c5b50d6a16946fe818f047a0dd419080e7064e0fbc00d877d011500f60008cc9007a331c1ee83c1064e331c0ac8cc90002057400a8cc50cd232dc28a89d90a8e129c30d403d8112332c0ac815d198a145400081eb146202941f783f7196e054c01e8324814b16d43a182ed0fc2081c1008cb6811300043eb8035196e0f5c1a24085819609b40614015865a0382000ccc30776330c042859900020f441eb8089198a005464e80011986036466381e90b4d00560428001198632ac50a80150309022666180850a220f7a00ac223002a03c2042c089199232740428cc703d2029429c8cc4814b000464e80fd196e02240428cc70a2a0cb40f480a5040e089c4ec80a902b2059c0a3813305ee1ba46ca81cb04aa062c0b840a98002330c64e80fd196e02240428cc70a2a0cb40f480a5040e02a41eb83d109f20f3c11380b104a602fc14f8542816302c451a84b8815307a407e8cb7065a330c02f83c10e721cd4385877f08ea072c2d9862b199502960aa80b502b202e42c44089999202146638cc3000232ac50a83d70b4203f465b80a9198a0cac18387350efe23840f184be810b330c00080d880bf0cb41834001998610340008cc71992017c04283ef01fa32dc19687e106361d041eb87b512fe00340528cc50a120222000c05f0a1e330c2c980fd196e332404283ef0fc21cec3a08d811b2a1ed400085e10c12022466288a51519022628a81650a86)) (q (ReplayFast.packedGroup 6 0x157c08680b2830f1b0c17b819711d1019e3bd838e80270e3c0098066830b007c0118bd8823b370c3a183f7023905f6196853082e3008c1c0838e82df0bcc438409583ae1c240f480950f05058e0a382da82a3189c5f2414985f621e2095c62d06e229dc4dc8a85031a190c1a64129889a04d2053c00310e100f61c4804080030414078803d0002153c09480a706f604ac09f849b02a104ae1208cd8814f0004082809f007a05240b18cc10256087412e82550e22029a094c0010a9e027c0788ccd03f2027c094803c82a3146466b41498a32146c65f41298a3632e2082c105007a00040b1812902de09040a88ca8825300040788ca102c605f2082c1050079027e01e8519000200f404f886902de05c40b18149025232fa0a4c16302de05c401e81ed09fa13dc094833102ba06dc0a44171813e329c000855102de058c0fc8c9a82c7146c01e409f800200f4078816302de146c04f818502e205462a78150830b32a40b8c54f025105be000803d01e2146c05f8cba82c7328428d817c82a307b46d284fd09ee0b34198815d0293038465e412989fa076c1cf874307ae0e8a082c4fd0ae103fe05b85b481e3145401e40ef8a9e02c206cc3e7006902fe2a780ea816f1d0c2ea40b1827a1752053cc4718a604fc62540a382a202fa04ac1d1056901b604e822b102a02dc260806c811f07a41eb82ae811302543ea403f86f6009422f403d807a0ef405180a7011200fc185808f000206ac01c80b1004a00846228c5301fe11144dc84db04aa0a7414d839309a6052455180ef12b102c643482888073166c11181e1052e1f8c01c40a3811e00fc06385ef0002153c1bd8289004a126c6264089807e00f41de80010112329c02985510356310c012837d048902260c3803c807f00f4047803f016200040d58089025209746234089877a000417c885d01b203c4051881919ba11dc2a88088814732d40ef8cb0807f023c058803d000200fc0d580a3188e00942cb854f05760b441bf81ed1b861c2c11b820f0eee06a45f780c386c61ff2051c1ab014600f2058c03d011e000464d80b1194e0be40d5885d1886328c01281de81630be404785971c0632843f7803d030a00040d581b50549023e01e808f01620004061806119be154422281ab000231441b68025048903160cc89c681870004082854f0002030c66b8289004a1fa462840c396a62d3c310839f018a0f5c06141058a9e0fdc0ed87431b8606ac08283c306060f5c01a8c4e8163023c01e8001194a02c409f8ca6816306141fb80d3078632843ae87e91ae20414621408f811e02c4000854f044e06ac6234089848a022406f40d183d20a3426440b1807a02c4000874901a2337c0848c5081a305bc3a482f901a2058a0b7c74910d2089c6294163888a0874117845f04aa0d941bf89b917ad04ce22f808914f10426222825c820716d462940f1800200943b98819188903460128021046902c601e85bf0e92028e00080a310323114012835481471f5c3a480010ee60d52047c03d1936329400087491886023c1048ca6811f153c0c280b0807b000401e808f193e028c66680d119720cac0e685ef18950346047803d000203c465680d1193d03c617c859b0772140a051c0c70002334c2f78c4b004a028a068c2f910ba1d246678c4b03d210d426440c78d861f8c0b182f704521012047c455007901fe0f48336807f088c063403d800200f40688c9f199a00fc6668cd30aa2076c3a1807f19720cac1ad81ab189501fe2a88749011e312a01fc03f1972153c03f8cad073e08141eb81e9006a333a03fc59f04420c7c3d2403f85f220c4667803f195a07a42a78204807f0be42cf803f00fd034601e810901a2335c0788cbf0656000466f855103b61d0c1ad81ab18a103c6000874906723142068c001007a0424099843301a221a400080f103b61d0c08182fd02e2164c11c81ab02de0cac15b835b06ca08d63558bd6835706743f68299073105c60ed874302060bf428182330a160e940d5410399520cac15b835b06ca31142f38bec81e3336465d8caf168e2d140fd8dd103e636540ed8d8b05fa05c4281859319aa07a408180f1033a1aac626855717e905c628583a502e10346000803d021221a400081330e920342109c1e9075104ce653855103b61d0c21982130266067438887ed0941089e01286dc821300f4000854f021106ae65e8391189d05c666a8caf189a07a421a81aa82130bf4418859d0a060e9418e81db0e860424099cca1193615cc62141098a92074c0fd81db02120f043bc8dd119760f3465e403d800200f40b8813319a603b465c413382e200f411382350002337c2a882fd1c06164c2d08cb319b607a400081db03f637440998159146a10d4628423585fa000470185930b420934076816f995232f40f4816f075237441bf8133046a311a126c001196a21a411cccdd046707a4102c1ed03e636946ca84c682e300f4000820519a61544668874918960dfc11e823702e10816113803d0e921e14068c40b1c5a22a443f84dd064e034201ec227047200f423a8ccf1972141400085bf195a07a43f48c4b06fa153c1198393046e380c42b8bf3103a0624102408f886a076a01ec227011e00f211cc00108ea0be42828e030fd2312c119c0250a9e0dfc11b820f17e60d8c01742278002327c23a8ca70aa2) (ReplayFast.packedGroup 6 0x329c43c8023014e085208ec2fb05121aac078c18509562faa057c30b015e153463187e3094a19c41c08c0b050200740078d0c815f02c417d837507020d746f88363087a0adc1628c5d10f6317a038c04500e20c2c057854d1a26329c2528328815f04741c080af13b2011c0ca80f1050104766318c43063e3182078c18f031614140ba81830ac6160c51f857f07ee1e7463082b1194901c61858071014a02bc17f854d0656318c252838f003a302a057c1db0936047468540a581e2011e4ec85150fda011c0a9407186ea0e046f88c61087a0fdc1e3875d1ae20292022c0af00e2011467d87e904823412022c0b3193e1fa4682804506ea0cac1c7801f0256300a022c19d02e601141ae4071815e06bc67d80ed1a11010e3f182f6800f0bec003835d008601c20d7cd09032f15340f94043876e010c11d40af815e06bc0cb81f50432338a0facce30a9e0dec6758269000209f4388419799c6153c1bd833719da11141628ce905ae126c2c7800119ce1444309819703ea21e20d7c5ef035d08662a7837b05ae08ac000419f87ae0f7401a8cfe832f19c40cb8177058209c410c4197833e065c10d89e7097617fa0d7c0af035e06744d28001150a09e20e7c2d71a0106be05782c9033a1c4412a8a2103b6081c3a18d8b0b86000411c82cc815f02bc18585ef035e33ac0598c9907ee17d4179812b04e906fe1798450815f0c2c2f781ab0a2a02bc68581af065614c42f780b3194a1c441398255033a1c2449282070256061c0a78c09049e007c1ac83ef016902be388830b035e09cc05983f704aa067414c85ef0bea1c2c49281cf040e078c0a78047049e02d40578113093a10ac0dec4df09d506be0ce829902e61c440d786e1042e09fc17b810b037e28720d7c1ab0a2a067414c81730e2217bc191814f04fe06f416f816a81d3009c074414b835a06bc0ce822109fa05cc2bc837303b90216388819d035602142bc824902950cde6768ceb027e338a165c1ad04420b0c292885b07c613f422c428193b2145416541cd9a260734681422b84fa26940858905050210f40cb8dd904360d82051c5190456027405180cc864b062c1a64317803a0c5a143c37b070231620fcc2871a0231842a781f8850f0fdc19287c318b109e614383f71a020dec2a78278850f015c3ec87e9180233f400f835880af015c14382b318b1015e192805706f63162191c605071a0c8a187c30f18c10cce00f8c0086530fdc2fa8003003e302c18fc44904b61f42187c31f18b10a1e143801d180103a622380e883a71d143a88739061d0696196812783a635c41898a3d024d03e624d8c5c81ef10f407c83d280d3213c0344099834a0f52015c2fd08ce0264717802b079e03dc22743258702015a0a2c22b028a0332186c20706190c8e085843113cd0c7e09f8c62863b081c2de431780f2168c08c4041868e0102186c3f70f750c1e1c08a54837706ec4dc42ff8a9a343210ac54d1a2106ee53b8371150a18b40c681bb069907c610a81f083fb07f467f42e3868e0a141ae41f3865a14c40ed414387ba0b8a099c02507360912096c12d0d2101d6180854f00e903c60ca819b0ce2276417b4075860e0b64168851306860b9c0ed820501e21a9c0f183d7086a22dc03a81f30f9a076c6e18513026600845f38be502862fa2099c1db1b8604cc17f41438cda02a422281430c6e14fc34e430785b20b442a781d10fd2188417c81db086a1aac17f802117c901d651a819d00e9041e135810705ed0c0616c82d10e92153c1a182f903b61bb46e1843505220fbc1e38a790d560bfc010834b15162f8a17fc1db0a361b8c1b28be50fae2fa216cc2d90126153c17c828900421aac60142d986aa024c17c87490d560b6203bc36500ed01d608580748423146c10842f58e12212415a42e386ca0b8a174c021057f11141b282bf14060ba216cc02500422f82166c0c100a6340c1668d0085a3146c40c42cd84b607cc6df8a2110ce128a165c2f703361fb2049c749012507c60f881dc81f30f5c09340e381f2038a164c54f0f790afe1b2874706ad0a4628d829101cd0a7e1c283330641050602d80590479024e0a0851b08160be443f8e2d072a137404941418a360502147c14d057e0e820a0c40b10fe22a47168389053e119c0a0828e857f063c1ba823c81270b642608092857b17c40fd42bb8a9a1b7215cc4670795049e093830685530d0c15442b380422f62157c47d03b50aa62a887da854b168416140e182ba0cc40704261831e08f2031c261060900360068062854721fc1a0429f87160c32063c515018d00be27c802e853b144c2a0409183360242132c4d704c9072e28881ca852b108414a429b886a16d214bc1d70b690a4643f839509ae1f9a145c365024909e60138447048909d62df8bfc84a70d9431a41cd86f6376a04cc007013238ba094c54f070d033e2a780ce81b707a409440ab86fa00940558003039a0a1c3a882ff06a501ce330859104fa2694039864b0cfe164433080da849b0bf42348006836f009c0db423986f609d211ac37f0a9e38d2117c027044f1674111c32d0006104439c83ef1476017a104c43d0b8107e622382b883bf0c9c00c41d185f20c5a0dbc54f051101de2ed8077151506d600187510aad06a615180348333009c01186ce821b37442fe40b388d61b6413e869101ca)))) (q (q (q (ReplayFast.packedGroup 6 0x6740b9817905fa05dc12a87e90126036c05a804481b733cc2a783310d56076c1298bfe80a700ac029854f0295034e2c980e0805700ac04680d3000e068c6718d23012634542ce819d02e605e40d2809b0ada21aa069c007005602342ce80d3049a06740bb8a85016a027c0b9825502f2024c06d8c2b1a82007c11140d3800e00ac04980d28057001c20c802b01b9034e0298cee800f1d2400340c586921f52044c45b04d6038a020c54f1aad001e003812f022206746f7817302f21c4413985ef0fd2061c05a80f7011234bc6958d171a5a0cac305833b008227fc2ba886a81130674542817302f21c4412a89a501b603fc6a48ccf1866153c00f80671aad0106695809b1a2d001e003819d150a04446f7817302f21c4412a89a50bde02d40448057008204140628d391a4e305c22385e4818b036c07f854f1abd022668e8cf701b63542020c19d1bde02d40b981790e2209542f787e900ae01040868d348083036c0868d66800f04440448007033a26940828def150a05cc0bc871104aa02d402080451a2a346c2a780c4808b036c06980fe80832ffc1458cee800f06740888def008226940448a850fd201140038d190462346a022c33b033a05cc0bc871104aa037c06d80ff1a9a0cc4435856f0ad601142448a0081bf326c5ff816f19e9034e2a78d40816b06743888273030e03dc0d584fd074a02f2044c11107ee02d40ce8def01122694082871104e6061c07b81ab09fa17bc1d280bd020e111c01380de811306744d2810500ae1c44139818701ee06ac27e817302f209541d287e9011202f60ff81228113036c04480e91ab502d60ce811107ee015c0b98179008202d404487e9033a37bc1fb82d51a6502d608880410fd21c440ce83f700ae05cc0bc8255134a036c085815301a60f5c0888711033a09cc0c38a85134a0a642f780bd008a085c05a8113029e105412481bc82a7067454287e9037e30e2085c08919a9041e69380151a4903161ee81db0782370c2718001018a127a003c00719c103360ac80cc818b031428a810b13b206840834041806a0fa41f5804105c5043608687d4805b05741fb808908a200b435b801880cf0cb403381d482970674388817304aa05e407f413f85b23562088c085011b037408886ab011904de2a7854d1ab104be0038cf082572ff4671829319cd04a628d82e8822313fc0d540ff83da28846d282070f9604c207bc251048e053a06ec19d02ee06ac14c851504fe0b7c170816b047d031628a80c481af024c20c833919dd02c628d812f0386148a036c06d181102be0368c6081570b6467d408d82160112037c51b0756100c10b80b480c3063c1ba831680bb007414b405780a616fc02b800700a60dec1a182a5013e009c15081d280af015c003805300ba0b2414385a105fa126c09b8cfc80bb001c02981a704860c6406b857900ba024202bc08500a5002e429800b05d5014e003805300ae09341a181b70001015e0298007049a1064000805718b20a1c011838f0656068c67e4057849a10642ce87e9033a33f40b9832b00020634600805705e618041ac405786660002029c0bf00a6015c542818f000e0c2c25282c91a060a1c24d8cfd039608f4680405780a6015c2a68061050e02c2030c0070a9a02c41ba835d10a60d8c07881d480af0184631405380a606745428343008a042c0008055804e17ca029c00705fa1aac02a82c91a0606ac27e805280ab001c015819d0e22011414c811104fd014e2f787110a2a340412a8cfd0cda0cac07b84a2808b16a450e83b1047500fe01282b2807310f439b4007808a001c01f85bf00a600e4683405399f6153c1bd80550002009c029824480ab0dec13d8d0904c21492003c045007e001c2df8056800f0dd41c0800718b50116022803f0b7e0b2402a859b044a275c0008053058a0b5c0fe40558b7e015418780af03b6070421a815280ab16fc03780550002014c0e689cd039d01562df82770216241406e843d09260b1423684b300aa33fc687813f1a2101be2df837506f6340c68083f7060633fc2ca80550002014c40682ef0eba095472a830d03c101562ca89d708821be44b2821f037207da022c03f008a00e42df80550a9a344c323843d0c5a0186605801d03050156165805506160a2425280f0808b00fc02285bf18c615340308c610b361ec44e98c4304da098c22482c518be07c402140618b7e318c2a683f70606317c2ca89d30586095462184490fa101160a5803e800f37c42df806f000e044c046403f808a00fc62d8061086e33ea030cc5b00c202cc64f8071865a05c2030cc5b0702015e07f8d08807f011401f8071050e015c2a7819f065a267202bc06100ae0a1c24d80ab19fa02744ec818f0336065417b8189062e300202bc28700ae153c68083f7033e0b9202bc06100ae0a1c24d81290002008c0fc4129831209f40bf8281015633f202bc05707ee340460480f9804a06d2030c06118b2153c143809d032a04a40c4828101f1018662c806118c101c60958070814702740518195050104ae05980c7014501c609580b301e201c40c1c381077d01c60598c6117b206fc621403f808a01c462a8ced0f8207cc01f8ce280e301140388287059202c2094cc5902522f620a9c3f71a0104763f18280815f340c0308d1280e301c417d80450a3202bc08e854d18c6) (ReplayFast.packedGroup 6 0x358c144814d031e019418b84ad06ea0de42bb80e70e520fbc6ff82950bb9022608482d880ff19943dc853b0ac501a60278093002201a416c8d55027e024c17c854d03b61ad435585db184d01a6027801100d101f66ae8c2f00ef0cc4017c15d005d01a617c830100d2018c17c86ab05a2146c17c8ae71856005c43c8c2c80d3202c00e8003041a1d4435885570bb63572027c011009e01a428d8077051e00c43fd8093009a30d203bc09300621fec61b4069809e0044034406f894e0a041b78667050a19f202cc31d01a9005e2a6851b0cda16d405481eb0512081435a8159146207940f3801706ea016c0ef8320802f16042bd80590322134400b80191cae109a034c2d10a3605341d0838900de0a3c031804d0ff630fc283806914c22fe4011825b0892075c167870907de04e2037c0310ff601ba034c14d032a066c28d8069074101be1688c410a360e841c4814d032a0a7c253828106de199c142832480d3110c338833504ca0bdc0b4854680c7153400e86dc805f0074017404f8022013a030c54d0a36076c0f582050d4e28c40f281e707b60f642bf85810d121612027c04f00621fec28d8093186230dc147854d186a07bc0a48c328063146c018404f8ff605340c7851b07420dd418b87970c4e01840278c39051e052441f40618c4e05340c7851b07420dd418b83430662057403083c103b607ec10283db0d6a1bb46e881e700322a2c3ea807d019101860a6818f0a360e841ba83170a9a010c620404f8ff630f2021c51b07420e240a681950336010a024c55b0a1606ea021c043007a0452021c51b02920e841c48385029a06540cd82a308ae100c4de82f706de0a141f581d8807b19c4221806f05ed00c60a68061074100be03c803080230044017803d1a2e319402984191a2a167415587510e72068c68c8a8d07ae08241e9403d98ca010c68a825f0079010e6708c65016632a4011804302023464198815d006201e43fd8c0c8087008c0538d1a807b010c654402f8022025c0178c670a36153c633809318d20b9c0ed800102be13a45ed402f812e024c01e80491a42024c28d82f906fe153c012820f046e380c1b1802f1821012601e80c7007a074404b804900022694348827d033606544ec84a705020b7430d8089054e0604087836f0c9613e414e40498046013c00183ef0ea21ce408b832705e20fec692403d812e024c17c803d015634ac69080770d56304201ec7d7012e00f414883ef009e000427487e30e5604ac1a48048809f008c00187650f1e0f0c1ee8d2480930a44207840101620be43f785970d8608a41008159009204c46b5817902ea18fc2b383b3009e0c8201ec097007a00041488069042e08040ac806319ce33a43d08cea80d326940ca819b05ba05ac056820080c726940cd869102f2065417c86ab0e5619c417b82170402056418a8130807b00f467480cb19c500f60118291007a0fbc0e3403d9a463494693828d06120a22008c011007a018c67880d718ad018e01e8c5700d2315c0318cee80d310640598cf119360ab439c887119ea040467981471519018e12f80010087269413e818f00c500f617c803d0d562f6404b8c590a9e1f5c0498c5b0286317a01ec093012e02ac17c80970d56010c4d2827d031e00f4031c02504061b0412e837f087a01a201ecc01003a000c3b287390079010e00082ad0eca1ce412f803d8a361a943eb8cfe8073146c0498c81103231f2014c51505a5004601480110072010c17c86ab0a3600f4168847b00ea1f5c615404385f21aac16c8097184d00e6021803905f602cc31386ab17ba2fbc61082ad02c500e603181890d5613fc280807f09d2041401c8c711a820ab401181d70e721bac38484c70cc206340f1841e807313a4082803918ee030c092403984be097401c810480ff07a41ee84cf0eca1ebc1e28a25087a194c327827d020a028c223807e80c7306c5ee84350dd6032c61081a9020a1a440bc8073019a04c2021cc73183a0624004813b1a7a00940218d490a9e0dfc0618063046a0cc43a88d47055a0a0408281951349010e35584ff01a100863618042802300a4010808d002100f601e814d016629840cd8195011d02360468097807a05340598a61029a06540cd851b011f115c1a7408d811a31f416887d71901023600e808d02321acc2ed87d7029a06546ad86c30501023628d80d08023023c27b8515002231cc638862700a231da008c01d0022025404b808d00a31f8c01a83d707d20fac2e2805110c61582008c01d1a7e00442ed408f811e31cc638862705f620c463b408f803a023c04a82fb1062023600e81190d66176c0468d4c812f00746a481010232351c35985da811f007408c86b30bb634fc046c6c3023901fe6a181e907ba133c3b287af0f46238451285b10e5e194c2ec87aa804300841aa40458c2e02f2014c0450052024c17e84190d56306a029c24d08320412014c0450052024c1268419020a066402985151a7e036403f8d4080a710642ce809305fa1a540688d40808b01142ce80ce808b014c28c804480a7011417e85150d56024c2ce8c2317ba307c2a7825d087a03641e9808f1841011604b808100570bf43554007811a00ac00380930fd206740b98179008a014c6708d190a9e04843ea405380560d0c0468007049a08bc04f4045805602340298343000e)) (q (ReplayFast.packedGroup 6 0x119c4398df1058e13bc08e89070bda0e5c2b1808702da0392011c37506c629ca00fc0010006007c05980230d4621c4013c1971915007e001801f0d4600e200ac32d03d2028401383dd002a21d40ae87390e6a0fc4385877f0f06064c475401f8006007c0dd8031032e3102018c01d00cd007e0598000802334940138d208003004400f8003000231141858031003a12945f64031803e000c0338000803f00440018031003e0154633401f8006004400f403b832e31ba00fc30b00ce007c2528bda80731d140154033817634da017c32f005d00ae1c085d4804f0f7402f4023832e325200bc54d0279004600180110002019c011832d0a62005c62584190205005e31381db189e1e1c08080168047007417d802308321aac3c481f280470e0400e830b065a17544ce873b1b020c141b1835d06be12cc1cb84e108e212941eb8495006a2fda008c011006606640158003002200cc011802703321e54004832d0312028c64183f7002a0c6c0a38c8080670bec008801f0046000c01984190d56065c5f440338006004400f8023032e00cc1858039094a2f8201cc7fb17d20204080805080670c2c252815117c1004614b8003002200c401985f3190900ce01880110006089c2f98c7d065a046420886b307de0fdc0a28c82806301c400140298512153c02083071abd005e28580508023019c001c0170006004462b802919de0094101874b046a0d940184029802e000c008802918ad00c60048bfe80530bec67c86ab00ba2ffa001c0170126000c672801119da00a467184450aa2315428d81328053005c0018c550ff600c45fe40038022002400180170a3600a416c803f0a9e111409982bf17b100a60018017005200cc62c805d180100ce0a681950336146c01e83a08053000c049801701e200a40558c5900020ab40eb80328053146c049814d0742063c1ba802918b6310c224825b007602ba014c51b07420dd40a6818f012600c46018beb0892096c01d806c8007005c0088c631816007400187510062155c6814017802e00a463280110072345407c8009181900e6008801700520bec63280390d56303201cc0631a3d00a600b8029008e004463d803918e2154417e86ab17ba010c07e8c768073011c00b8011005231ec02484670071012600b8029002212946238bdd003e012414440399be200e41b5844b06ea31dc1098c78808f011c00b8011005231ec638804b00122f72025c5510a2d011e0088017005231cc0248c7b05f62c4c58b862718ee1f1463c866d03da07ac6d28a31008e095412b825902ee05d40c78179047a15f409a813106ea0e740d881e50392171417683f50ed9011e0238a21087a081c6f88873072e130421d40498a9a31ea023c21d18f20bec3e2862718ed010e0f480488053004400b802900860a6c00880170052010c023800980121f8c0c689b901e603ec025404780ba306a021c3391a8900e62c98099112100ce10187650e121b5c0274029802e129400b8039005200cc17d8011008621ec15d802317de308c57285150a9a19b40f681eb03f63694518804713b2133c0c7819b032a099c0f281e70b0219e417b808302f205b402d80f50262236445a815b04b2046a021c033002e308404a8023014a2fba01cc0630053005c0088033184a007404a8d530052352c0018ba9174a010c0f382db07b60f6414487e301061f8c17d887b00f2011c140818f0336199418b867906f20e0c2bb842511d900ce0198039002e013460e8c1f0a9a07bc04080d31841013602e80328093153415e4033802e0044019404383ae0bd201cc017002200cc17d805d183e0cc4313815d0a9a30840f686dd01021ac420480190282308a019cc2500ee353a00bc01705f200e4021801700720044637803318ce024c2a8812918d1010e3558bda806731bc3fd851b051e31b40268bdb0a9a31ac0f681fb1b4a360400187d500662a2a01cc04300720be435580170091010e021851b029a0e840358704808700e402180170a360e841ba814d031e0a3c0268317182d010e00b8039008622dc024c72b0575010e02c854d0092146c1d08375029a063c0498c11003a01e402140598092146c17c80311826153414782af0102305c1ee84091829010e3ab81ea8073005c17c80110072010c3558c18808734a40128365042100e628d814d0742063c1ba83170ff6306200bc011002e010c02c80650a9a018428d82f9007221e4030854d0072141c28d8075190616d405481fb040a1a9c0ac81671ba2078c1eb813102f201fc140403985a2146c17c803905d21aac5f2406580c20b4428d82f9190a325443c807480c3024c16c8c7c80b3146c0588301190a31fc2a6823303b607ec64086ed1ba21f540bc8a8b06c60582021c0430a36024c02c8c8b051e013464440598a360184147804d05a2146c1d08389029a065414f805919250186168851b07420e240a68195053e325402cc50700dd010e28d80930086322c2a6828f191205241198c868087146c1d08375029a063c021828f08f6323c594806080870b440218c94809f096c224880d00b2249200bc069009e004403280890022013c0348065009a0be415d801d0d562b9c00b8c2c80cb024c09f833905a2147428d82f91ac22edc5dc86ab185e007403c828d0006080c37587090f6e1aa436084c707ae0f6c1ec81e3038a) (ReplayFast.packedGroup 4 0xcb40ed87430d6a0c4c1f78144802b19c408e80090a9a01f2009c00303e6000405280030002003c03385a5003a0c2c1c0854d0026129461e4013803a05741978017062205e439d874104ce05d43588da50eea365411682550032006c141852b0a5a249408f807b0852079c344817b0de61bc46ff8e1f04161832002c003001e00040598005002a141c34889a502f2063c00940058166001400ac01d002a031c039401781361f540ae832f00b6154a00ac69102f20e0404d84e91851001605981d70dd616441858691134a05e40c782b50262078c0ac80130a2a001413781b300e5004e0eb86eb02620c2c00980c5006d004e08c8ddf0025003e00a800f003e00040018017004a005c2a78164804b09340768c94802f320400b80431909005e0608052802b0ce400a8095003a000c007801f00020934014854d001230ba00ac00f003e00041268d61002e000a007c003003e003c05f8c7d002a3202007c003003e000419c800f004a005409b8029827a00aa012c0250051003e00784e91ac2005e00b802a801f003c0c1801d002a309a014c1e90dd604b2012c381016d003e33887e3005e00941be800f005202740c7819b062e0bdc4ec8c38805304646b88028805f30ac017811d1ab5007e0008003003e119c20c830b06be19c424c87e30ce2))) (q (q (ReplayFast.packedGroup 3 0xd741af8463072e0eb41d7856502f2043409881590fe600ca004c30b006a00241eb899c80230cb400883810a9a267424b8d3a80230cb418580090baa1cec6c080110a660c12007c54d1a5100261ba863d0f9d00160048005001e000c00982a901d5004e2a781db0dda051c02f4009801e00242c98001000a000c15c832d09e2049c2a68c848013004c002800f0006002428c80170a9a05243ed4009800a000c00481f318fa022c641400980020014001854d0fb6009c3388009192e2fa41968067005a04746484013801e00044d28073033616442858045004100160028437000500160018001000a004c00a8028802f) (ReplayFast.packedGroup 2 0xc02b80010686000c002830b0f2603ba000c0050012319c001800500120004196801100750026001843700020024001800506160cb400587cf005626743a183d714be003c0ed40118c7a008c36c4009800a0004001802900060cb4008850b0012003c0be86eb00260d8c18287311ae200aa009c32d0616)) (q (ReplayFast.packedGroup 1 0xe003800180020b2c11081ad000613f44e981dd000a05cc1b9814e800708840ab815501720eac0d68002800b0884048824b0171000e04884e68003) (ReplayFast.packedGroup 0 0x3400180850001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26260 : (runProg 6 (evenMask 217) (s26260,get4 s26260 0) p26260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h3 h4 h9 h34 h50 h51 h55 h57 h68 h69 h74 h75 h83 h85 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u4 (R u1 Z39 1) 4) 34)
  have u67 := (R u83 (R u75 (R u65 Z128 65) 75) 83)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u19 := (R u83 Z936 83)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s26260 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4025,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u74 Z1350 74),Z5550,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2223,Z6951,Z2223,Z2223⟩,Z3048⟩,⟨⟨Z377,Z4629,Z377,Z377⟩,⟨Z1519,Z5776,Z1519,Z1519⟩,⟨(R u48 Z2359 48),Z7149,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3264⟩,⟨⟨Z738,Z5007,Z738,Z738⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z6096,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u113 Z2518 113),Z7544,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3542⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z5242,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u55 Z1996 55),Z6504,(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R u55 (R Z2813 u51 51) 55),Z3765⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4165,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u83 (R u75 Z1400 75) 83),Z5649,(R u83 (R u75 Z1400 75) 83),(R u83 (R u75 Z1400 75) 83)⟩,⟨(R u48 Z2254 48),Z7006,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3105⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4725,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1557 96),Z5828,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2402 48),Z7405,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3326⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5070,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1814 u67 67),Z6144,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2646,Z7705,Z2646,Z2646⟩,Z3614⟩,⟨⟨(R u83 Z1191 83),Z5286,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u48 Z2044 48),Z6594,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u113 Z2939 113),Z3828⟩⟩,⟨⟨⟨Z285,Z4293,Z285,Z285⟩,⟨(R u96 Z1440 96),Z5712,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2308,Z7035,Z2308,Z2308⟩,Z3138⟩,⟨⟨Z618,Z4779,Z618,Z618⟩,⟨(R u96 Z1602 96),Z5864,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2436 112),Z7460,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3385⟩,⟨⟨(R Z932 u81 81),Z5137,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1870 u68 68) u98 98),Z6322,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2675,Z7773,Z2675,Z2675⟩,Z3647⟩,⟨⟨(R u96 Z1244 96),Z5359,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6646,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z2989,Z3863⟩⟩,⟨⟨⟨Z310,Z4493,Z310,Z310⟩,⟨(R Z1492 u21 21),Z5742,(R Z1492 u21 21),(R Z1492 u21 21)⟩,⟨Z2335,Z7093,Z2335,Z2335⟩,(R u118 Z3189 118)⟩,⟨⟨(R Z668 u69 69),Z4865,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1645 96),Z6058,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2478 112),Z7513,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3462⟩,⟨⟨(R u83 Z1016 83),Z5185,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6360,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7816,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3703⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5395,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u34 Z2153 34),Z6894,(R u34 Z2153 34),(R u34 Z2153 34)⟩,(R (R Z3023 u51 51) u57 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4044,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1364,Z5563,Z1364,Z1364⟩,⟨Z2229,Z6957,Z2229,Z2229⟩,Z3052⟩,⟨⟨(R Z405 u68 68),Z4669,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1523 32),Z5782,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2363 48),Z7156,(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z749 u11 11),Z5055,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z6112,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u113 Z2552 113),Z7551,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3560⟩,⟨⟨(R u85 Z1129 85),Z5258,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2014,Z6522,Z2014,Z2014⟩,(R Z2866 u54 54),Z3773⟩⟩,⟨⟨⟨Z247,Z4184,Z247,Z247⟩,⟨(R u83 Z1404 83),Z5668,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u48 Z2261 48),Z7010,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3113⟩,⟨⟨(R u75 Z545 75),Z4750,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1573 32),Z5836,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2406 48),Z7435,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3333⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5078,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u34 Z1820 34),Z6161,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7711,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3618⟩,⟨⟨(R u32 Z1212 32),Z5298,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),Z6599,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2959,Z3842⟩⟩,⟨⟨⟨Z293,Z4333,Z293,Z293⟩,⟨(R u96 Z1450 96),Z5716,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2314,Z7074,Z2314,Z2314⟩,(R Z3152 u117 117)⟩,⟨⟨Z627,Z4822,Z627,Z627⟩,⟨(R u96 Z1606 96),Z5869,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2461 48),Z7466,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3397⟩,⟨⟨(R u83 Z969 83),Z5144,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1879,Z6328,Z1879,Z1879⟩,⟨Z2679,Z7779,Z2679,Z2679⟩,Z3663⟩,⟨⟨Z1255,Z5365,Z1255,Z1255⟩,⟨Z2110,Z6664,Z2110,Z2110⟩,Z2994,Z3868⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4512,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u85 Z1501 85),Z5746,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2340,Z7121,Z2340,Z2340⟩,Z3207⟩,⟨⟨Z680,Z4900,Z680,Z680⟩,⟨(R u96 Z1650 96),Z6070,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2482 112),Z7519,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3493⟩,⟨⟨(R u83 Z1024 83),Z5192,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R Z1948 u54 54),Z6372,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u118 (R Z2785 u117 117) 118),Z3710⟩,⟨⟨Z1316,Z5410,Z1316,Z1316⟩,⟨(R u74 Z2178 74),Z6900,(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3031,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z4109,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u83 Z1388 83),Z5597,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u75 Z2233 75),Z6985,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3078⟩,⟨⟨(R u74 Z499 74),Z4689,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1533 32),Z5787,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2377 112),Z7162,(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u75 Z767 75),Z5061,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6128,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2603 113),Z7565,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3572⟩,⟨⟨(R u55 Z1168 55),Z5263,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z2025,Z6532,Z2025,Z2025⟩,(R u113 Z2924 113),Z3799⟩⟩,⟨⟨⟨Z256,Z4221,Z256,Z256⟩,⟨(R u32 Z1418 32),Z5681,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2275 112),Z7016,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3120⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4760,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1578 32),Z5851,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2428 112),Z7441,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3351⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5100,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u34 (R u4 Z1834 4) 34),Z6168,(R u34 (R u4 Z1834 4) 34),(R u34 (R u4 Z1834 4) 34)⟩,⟨Z2661,Z7717,Z2661,Z2661⟩,Z3633⟩,⟨⟨(R u32 Z1219 32),Z5306,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),Z6608,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z2970 u50 50) u57 57),Z3852⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4401,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1457 96),Z5729,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2326,Z7080,Z2326,Z2326⟩,(R Z3157 u117 117)⟩,⟨⟨Z634,Z4848,Z634,Z634⟩,⟨(R u32 Z1628 32),Z5879,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2468 48),Z7472,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3436⟩,⟨⟨(R u83 (R Z984 u81 81) 83),Z5148,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨Z1891,Z6342,Z1891,Z1891⟩,⟨(R u49 Z2698 49),Z7794,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3670⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5371,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R Z2133 u73 73),Z6708,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z2998,Z3873⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4536,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u85 Z1506 85),Z5751,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2344,Z7137,Z2344,Z2344⟩,(R u55 Z3226 55)⟩,⟨⟨(R Z697 u10 10),Z4910,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1655 96),Z6076,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),Z7532,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3528⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5211,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u118 Z1960 118),Z6392,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u55 Z2795 55),Z3756⟩,⟨⟨Z1337,Z5416,Z1337,Z1337⟩,⟨Z2191,Z6938,Z2191,Z2191⟩,Z3037,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z4148,(R u4 (R (R Z164 u2 2) u3 3) 4),(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,⟨(R u83 Z1395 83),Z5631,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u48 Z2247 48),Z6991,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3099⟩,⟨⟨(R u74 Z503 74),Z4705,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1547 96),Z5824,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2388 112),Z7400,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3321⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5065,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1797,Z6136,Z1797,Z1797⟩,⟨(R u113 (R u83 Z2616 83) 113),Z7699,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,Z3579⟩,⟨⟨(R u83 Z1180 83),Z5267,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R Z2029 u119 119),Z6576,(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R u113 Z2933 113),Z3822⟩⟩,⟨⟨⟨Z263,Z4237,Z263,Z263⟩,⟨(R u32 Z1426 32),Z5702,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2286 112),Z7024,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R Z3127 u57 57)⟩,⟨⟨Z565,Z4773,Z565,Z565⟩,⟨(R u32 Z1582 32),Z5857,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),Z7454,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3372⟩,⟨⟨Z921,Z5116,Z921,Z921⟩,⟨(R (R Z1866 u68 68) u98 98),Z6308,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2671,Z7730,Z2671,Z2671⟩,Z3641⟩,⟨⟨(R u96 Z1235 96),Z5336,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),Z6627,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2984,Z3859⟩⟩,⟨⟨⟨Z303,Z4449,Z303,Z303⟩,⟨Z1479,Z5735,Z1479,Z1479⟩,⟨Z2330,Z7087,Z2330,Z2330⟩,(R Z3180 u54 54)⟩,⟨⟨Z648,Z4858,Z648,Z648⟩,⟨(R u32 Z1638 32),Z6032,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2474 112),Z7478,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3452⟩,⟨⟨Z989,Z5167,Z989,Z989⟩,⟨(R Z1897 u33 33),Z6348,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u118 Z2777 118),Z7802,(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3679⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5381,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u34 Z2138 34),Z6887,(R u34 Z2138 34),(R u34 Z2138 34)⟩,Z3009,Z3877⟩⟩,⟨⟨⟨(R u4 Z354 4),Z4585,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R u85 Z1510 85),Z5765,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2348,Z7143,Z2348,Z2348⟩,(R Z3259 u119 119)⟩,⟨⟨Z707,Z4926,Z707,Z707⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6080,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z7538,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3536⟩,⟨⟨Z1095,Z5229,Z1095,Z1095⟩,⟨(R u55 Z1987 55),Z6400,(R u55 Z1987 55),(R u55 Z1987 55)⟩,(R u55 Z2807 55),Z3761⟩,⟨⟨(R u74 Z1341 74),Z5537,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2206,Z6944,Z2206,Z2206⟩,Z3044,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z4028,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u74 Z1353 74),Z5560,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u75 Z2224 75),Z6952,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3049⟩,⟨⟨(R Z400 u68 68),Z4633,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u32 Z1520 32),Z5778,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2360 48),Z7150,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z739,Z5016,Z739,Z739⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z6098,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z7545,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3553⟩,⟨⟨(R u85 Z1126 85),Z5247,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u55 Z1997 55),Z6506,(R u55 Z1997 55),(R u55 Z1997 55)⟩,Z2840,Z3767⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4168,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u83 Z1401 83),Z5651,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R u48 Z2255 48),Z7007,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3107⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4728,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1558 96),Z5830,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2403 48),Z7408,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3327⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5071,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1815 u67 67),Z6146,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2647,Z7706,Z2647,Z2647⟩,Z3615⟩,⟨⟨Z1201,Z5287,Z1201,Z1201⟩,⟨(R u48 Z2045 48),Z6596,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2942,Z3829⟩⟩,⟨⟨⟨Z286,Z4297,Z286,Z286⟩,⟨(R u96 Z1444 96),Z5713,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2310,Z7068,Z2310,Z2310⟩,Z3141⟩,⟨⟨Z620,Z4780,Z620,Z620⟩,⟨(R u96 Z1603 96),Z5866,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2437 112),Z7461,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3386⟩,⟨⟨(R Z933 u81 81),Z5138,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1871,Z6324,Z1871,Z1871⟩,⟨Z2676,Z7774,Z2676,Z2676⟩,Z3649⟩,⟨⟨(R u96 Z1245 96),Z5360,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6648,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z2990,Z3864⟩⟩,⟨⟨⟨Z320,Z4497,Z320,Z320⟩,⟨(R u85 Z1497 85),Z5743,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2336,Z7094,Z2336,Z2336⟩,Z3190⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4877,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1646 96),Z6066,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2479 112),Z7514,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3465⟩,⟨⟨(R u83 Z1017 83),Z5186,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1924,Z6366,Z1924,Z1924⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7817,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3704⟩,⟨⟨Z1307,Z5396,Z1307,Z1307⟩,⟨(R Z2159 u10 10),Z6895,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R (R Z3025 u51 51) u57 57),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4045,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1373,Z5564,Z1373,Z1373⟩,⟨(R u75 Z2230 75),Z6958,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3054⟩,⟨⟨(R u74 Z496 74),Z4677,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u32 Z1530 32),Z5784,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2364 48),Z7157,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u75 Z761 75),Z5056,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1765,Z6114,Z1765,Z1765⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7555,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3561⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z5259,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z2016,Z6526,Z2016,Z2016⟩,(R u118 Z2879 118),Z3774⟩⟩,⟨⟨⟨Z249,Z4185,Z249,Z249⟩,⟨(R u83 (R u75 Z1406 75) 83),Z5669,(R u83 (R u75 Z1406 75) 83),(R u83 (R u75 Z1406 75) 83)⟩,⟨(R u112 Z2269 112),Z7013,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3114⟩,⟨⟨(R u75 Z548 75),Z4751,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1574 32),Z5837,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2407 48),Z7436,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3335⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5083,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u34 Z1821 34),Z6162,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7712,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3619⟩,⟨⟨(R u32 Z1215 32),Z5303,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),Z6600,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2962,Z3847⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4348,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1451 96),Z5720,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2315,Z7075,Z2315,Z2315⟩,(R Z3153 u117 117)⟩,⟨⟨Z628,Z4825,Z628,Z628⟩,⟨(R u96 Z1607 96),Z5870,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2462 48),Z7467,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3432⟩,⟨⟨(R u83 Z971 83),Z5145,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1880,Z6338,Z1880,Z1880⟩,⟨Z2680,Z7781,Z2680,Z2680⟩,Z3665⟩,⟨⟨(R Z1275 u9 9),Z5368,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2112,Z6668,Z2112,Z2112⟩,Z2995,Z3869⟩⟩,⟨⟨⟨Z336,Z4521,Z336,Z336⟩,⟨Z1502,Z5747,Z1502,Z1502⟩,⟨Z2341,Z7122,Z2341,Z2341⟩,Z3211⟩,⟨⟨(R Z692 u10 10),Z4902,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1651 96),Z6073,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2483 112),Z7520,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3495⟩,⟨⟨(R Z1041 u68 68),Z5197,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u118 Z1953 118),Z6376,(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R u55 Z2789 55),Z3716⟩,⟨⟨(R Z1328 u10 10),Z5411,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u74 Z2181 74),Z6932,(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3032,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),Z4124,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u75 Z1389 75),Z5603,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u75 Z2235 75),Z6986,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3080⟩,⟨⟨(R u74 Z500 74),Z4693,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1534 32),Z5788,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2378 112),Z7170,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3317⟩,⟨⟨(R u75 Z768 75),Z5062,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6133,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2604 113),Z7566,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3574⟩,⟨⟨(R (R Z1169 u19 19) u21 21),Z5264,(R (R Z1169 u19 19) u21 21),(R (R Z1169 u19 19) u21 21)⟩,⟨(R Z2026 u119 119),Z6570,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R u113 Z2927 113),Z3818⟩⟩,⟨⟨⟨Z257,Z4229,Z257,Z257⟩,⟨(R u32 Z1419 32),Z5684,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2279 112),Z7019,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3121⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4763,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1579 32),Z5852,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2429 112),Z7442,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3352⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5104,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1850,Z6294,Z1850,Z1850⟩,⟨Z2664,Z7720,Z2664,Z2664⟩,Z3635⟩,⟨⟨(R u32 Z1221 32),Z5309,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),Z6620,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z2971 u50 50) u57 57),Z3854⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4405,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1458 96),Z5730,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2327,Z7081,Z2327,Z2327⟩,Z3158⟩,⟨⟨Z638,Z4849,Z638,Z638⟩,⟨(R u32 Z1629 32),Z5942,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2471 48),Z7473,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3437⟩,⟨⟨(R u83 (R (R Z985 u67 67) u81 81) 83),Z5152,(R u83 (R (R Z985 u67 67) u81 81) 83),(R u83 (R (R Z985 u67 67) u81 81) 83)⟩,⟨(R Z1893 u33 33),Z6343,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u118 Z2774 118),Z7795,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3672⟩,⟨⟨Z1281,Z5372,Z1281,Z1281⟩,⟨(R Z2134 u73 73),Z6710,(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z2999,Z3874⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4549,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u85 Z1507 85),Z5752,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2345,Z7138,Z2345,Z2345⟩,(R u55 Z3228 55)⟩,⟨⟨(R u74 Z702 74),Z4911,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1656 96),Z6077,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2501 49),Z7533,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3530⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5217,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1972 u98 98),Z6394,(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u55 Z2796 55),Z3758⟩,⟨⟨Z1338,Z5417,Z1338,Z1338⟩,⟨Z2192,Z6939,Z2192,Z2192⟩,Z3041,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z4152,(R u4 (R (R Z165 u2 2) u3 3) 4),(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨(R u75 Z1396 75),Z5633,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u48 Z2248 48),Z7001,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3101⟩,⟨⟨(R u74 Z504 74),Z4709,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1548 96),Z5825,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2389 112),Z7402,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3322⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5067,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1799,Z6138,Z1799,Z1799⟩,⟨(R u113 (R u83 Z2617 83) 113),Z7702,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,Z3591⟩,⟨⟨(R u85 (R u83 Z1185 83) 85),Z5272,(R u85 (R u83 Z1185 83) 85),(R u85 (R u83 Z1185 83) 85)⟩,⟨(R u48 Z2032 48),Z6578,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u113 Z2934 113),Z3823⟩⟩,⟨⟨⟨Z267,Z4249,Z267,Z267⟩,⟨(R u32 Z1430 32),Z5704,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2287 112),Z7025,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3131 u57 57)⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4774,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1599 96),Z5859,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2433 112),Z7455,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3375⟩,⟨⟨Z922,Z5122,Z922,Z922⟩,⟨(R (R Z1867 u68 68) u98 98),Z6314,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2672,Z7731,Z2672,Z2672⟩,Z3642⟩,⟨⟨(R u96 Z1236 96),Z5337,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),Z6628,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2985,Z3860⟩⟩,⟨⟨⟨Z304,Z4473,Z304,Z304⟩,⟨Z1485,Z5736,Z1485,Z1485⟩,⟨Z2331,Z7088,Z2331,Z2331⟩,Z3181⟩,⟨⟨Z660,Z4859,Z660,Z660⟩,⟨(R u32 Z1642 32),Z6042,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2475 112),Z7486,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3454⟩,⟨⟨(R u4 Z1001 4),Z5173,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1899,Z6357,Z1899,Z1899⟩,⟨(R u118 Z2778 118),Z7805,(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3697⟩,⟨⟨(R Z1302 u81 81),Z5391,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u34 Z2141 34),Z6890,(R u34 Z2141 34),(R u34 Z2141 34)⟩,Z3018,Z3878⟩⟩,⟨⟨⟨(R u4 Z359 4),Z4588,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨Z1511,Z5766,Z1511,Z1511⟩,⟨(R u48 Z2350 48),Z7144,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3260⟩,⟨⟨(R u74 Z714 74),Z4927,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6092,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),Z7539,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3538⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5230,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u55 Z1989 55),Z6498,(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R u55 (R Z2808 u51 51) 55),Z3762⟩,⟨⟨Z1342,Z5543,Z1342,Z1342⟩,⟨(R Z2211 u11 11),Z6945,(R Z2211 u11 11),(R Z2211 u11 11)⟩,Z3045,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4029,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1355,Z5561,Z1355,Z1355⟩,⟨Z2226,Z6953,Z2226,Z2226⟩,Z3050⟩,⟨⟨Z403,Z4637,Z403,Z403⟩,⟨(R u32 Z1521 32),Z5780,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2361 48),Z7151,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z740,Z5020,Z740,Z740⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z6100,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7546,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3555⟩,⟨⟨(R u85 Z1127 85),Z5248,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2004,Z6508,Z2004,Z2004⟩,(R u55 Z2846 55),Z3769⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4169,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u75 Z1402 75),Z5652,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u48 Z2259 48),Z7008,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3108⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4729,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1559 96),Z5831,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2404 48),Z7409,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3328⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5072,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1817 u67 67),Z6148,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2648,Z7709,Z2648,Z2648⟩,Z3616⟩,⟨⟨(R u32 Z1209 32),Z5291,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),Z6597,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2946,Z3830⟩⟩,⟨⟨⟨Z289,Z4308,Z289,Z289⟩,⟨(R u96 Z1445 96),Z5714,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2312,Z7071,Z2312,Z2312⟩,Z3147⟩,⟨⟨Z621,Z4803,Z621,Z621⟩,⟨(R u96 Z1604 96),Z5867,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2456 48),Z7462,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3388⟩,⟨⟨(R Z934 u81 81),Z5139,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1873,Z6325,Z1873,Z1873⟩,⟨Z2677,Z7775,Z2677,Z2677⟩,Z3651⟩,⟨⟨(R u96 Z1247 96),Z5362,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6650,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z2991,Z3866⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4501,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1498,Z5744,Z1498,Z1498⟩,⟨Z2338,Z7119,Z2338,Z2338⟩,(R u118 Z3202 118)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4878,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1647 96),Z6067,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2480 112),Z7515,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3488⟩,⟨⟨(R u83 Z1019 83),Z5189,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u34 Z1931 34),Z6368,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7820,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3706⟩,⟨⟨Z1309,Z5404,Z1309,Z1309⟩,⟨(R u74 Z2166 74),Z6898,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3029,Z3894⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4077,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z1381 u11 11) u19 19),Z5565,(R (R Z1381 u11 11) u19 19),(R (R Z1381 u11 11) u19 19)⟩,⟨(R u75 Z2231 75),Z6983,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3075⟩,⟨⟨(R u74 Z497 74),Z4681,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1531 32),Z5785,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2375 112),Z7160,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u75 Z762 75),Z5057,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6116,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7556,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3564⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z5260,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z2018,Z6528,Z2018,Z2018⟩,(R Z2891 u119 119),Z3793⟩⟩,⟨⟨⟨Z250,Z4197,Z250,Z250⟩,⟨Z1413,Z5671,Z1413,Z1413⟩,⟨(R u112 Z2273 112),Z7014,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3115⟩,⟨⟨(R u75 Z557 75),Z4757,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1575 32),Z5847,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2410 48),Z7437,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3337⟩,⟨⟨Z894,Z5091,Z894,Z894⟩,⟨(R u34 (R u4 Z1822 4) 34),Z6164,(R u34 (R u4 Z1822 4) 34),(R u34 (R u4 Z1822 4) 34)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7715,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3620⟩,⟨⟨(R u32 Z1216 32),Z5304,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),Z6602,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2965,Z3848⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4349,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1452 96),Z5726,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2316,Z7076,Z2316,Z2316⟩,(R Z3155 u117 117)⟩,⟨⟨Z632,Z4828,Z632,Z632⟩,⟨(R u96 Z1608 96),Z5871,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2465 48),Z7468,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3433⟩,⟨⟨(R u83 Z980 83),Z5146,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1881,Z6340,Z1881,Z1881⟩,⟨(R u55 (R u49 Z2692 49) 55),Z7784,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3666⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5369,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2121,Z6672,Z2121,Z2121⟩,Z2996,Z3870⟩⟩,⟨⟨⟨Z346,Z4529,Z346,Z346⟩,⟨(R u85 Z1503 85),Z5748,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2342,Z7126,Z2342,Z2342⟩,(R u55 Z3222 55)⟩,⟨⟨(R Z694 u10 10),Z4903,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1653 96),Z6074,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),Z7521,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3496⟩,⟨⟨(R u85 Z1070 85),Z5198,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u118 Z1958 118),Z6380,(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u55 Z2790 55),Z3733⟩,⟨⟨Z1335,Z5413,Z1335,Z1335⟩,⟨(R Z2183 u98 98),Z6935,(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3034,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z4129,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1390,Z5614,Z1390,Z1390⟩,⟨Z2236,Z6989,Z2236,Z2236⟩,Z3081⟩,⟨⟨(R u74 Z501 74),Z4697,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1535 32),Z5791,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2385 112),Z7171,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3318⟩,⟨⟨Z774,Z5063,Z774,Z774⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6134,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 (R u83 Z2605 83) 113),Z7697,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,Z3575⟩,⟨⟨(R u85 (R u83 Z1175 83) 85),Z5265,(R u85 (R u83 Z1175 83) 85),(R u85 (R u83 Z1175 83) 85)⟩,⟨(R Z2027 u119 119),Z6572,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R u113 Z2928 113),Z3820⟩⟩,⟨⟨⟨Z261,Z4233,Z261,Z261⟩,⟨(R u32 Z1420 32),Z5692,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2280 112),Z7020,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3125⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4767,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1580 32),Z5855,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),Z7443,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3357⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5105,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1852,Z6296,Z1852,Z1852⟩,⟨Z2669,Z7721,Z2669,Z2669⟩,Z3637⟩,⟨⟨(R u96 Z1229 96),Z5312,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),Z6624,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2978,Z3855⟩⟩,⟨⟨⟨Z300,Z4417,Z300,Z300⟩,⟨Z1466,Z5731,Z1466,Z1466⟩,⟨Z2328,Z7084,Z2328,Z2328⟩,Z3165⟩,⟨⟨(R Z644 u9 9),Z4854,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1632 32),Z5943,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2472 112),Z7476,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3439⟩,⟨⟨(R u83 (R (R Z986 u67 67) u81 81) 83),Z5156,(R u83 (R (R Z986 u67 67) u81 81) 83),(R u83 (R (R Z986 u67 67) u81 81) 83)⟩,⟨(R Z1894 u33 33),Z6344,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u118 Z2775 118),Z7797,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3675⟩,⟨⟨Z1287,Z5374,Z1287,Z1287⟩,⟨(R Z2135 u73 73),Z6712,(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3005,Z3875⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4577,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1508,Z5758,Z1508,Z1508⟩,⟨Z2346,Z7139,Z2346,Z2346⟩,Z3234⟩,⟨⟨(R u74 Z703 74),Z4916,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1657 96),Z6078,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z7536,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3533⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5224,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1977,Z6396,Z1977,Z1977⟩,(R u55 Z2797 55),Z3759⟩,⟨⟨(R u74 Z1339 74),Z5459,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2201,Z6940,Z2201,Z2201⟩,Z3042,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4153,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u83 Z1397 83),Z5635,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨(R u48 Z2249 48),Z7002,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3103⟩,⟨⟨(R u74 Z505 74),Z4717,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1549 96),Z5826,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2390 112),Z7403,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3323⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5068,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1808,Z6140,Z1808,Z1808⟩,⟨Z2628,Z7703,Z2628,Z2628⟩,Z3593⟩,⟨⟨(R u85 (R u83 Z1186 83) 85),Z5274,(R u85 (R u83 Z1186 83) 85),(R u85 (R u83 Z1186 83) 85)⟩,⟨(R u48 Z2038 48),Z6580,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u113 Z2936 113),Z3824⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4269,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1431 32),Z5706,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2295,Z7026,Z2295,Z2295⟩,Z3132⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4776,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1600 96),Z5861,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2434 112),Z7458,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3382⟩,⟨⟨Z923,Z5127,Z923,Z923⟩,⟨(R (R Z1868 u68 68) u98 98),Z6318,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2673,Z7769,Z2673,Z2673⟩,Z3644⟩,⟨⟨(R u96 Z1238 96),Z5349,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,Z6632,Z2083,Z2083⟩,Z2986,Z3861⟩⟩,⟨⟨⟨Z308,Z4481,Z308,Z308⟩,⟨(R Z1487 u21 21),Z5738,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2332,Z7089,Z2332,Z2332⟩,(R Z3182 u54 54)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4861,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1643 96),Z6046,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2476 112),Z7487,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3455⟩,⟨⟨(R u4 Z1005 4),Z5183,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6358,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u118 Z2779 118),Z7807,(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3699⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5393,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u34 Z2144 34),Z6892,(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R (R Z3020 u51 51) u57 57),Z3879⟩⟩,⟨⟨⟨(R u4 Z360 4),Z4601,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨(R u85 Z1512 85),Z5767,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2351 48),Z7145,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R Z3261 u119 119)⟩,⟨⟨Z721,Z4932,Z721,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6093,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),Z7540,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3539⟩,⟨⟨(R u85 Z1122 85),Z5231,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1990,Z6500,Z1990,Z1990⟩,(R u55 (R Z2809 u51 51) 55),Z3763⟩,⟨⟨(R u74 Z1343 74),Z5547,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2217,Z6948,Z2217,Z2217⟩,Z3046,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z4037,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,⟨Z1360,Z5562,Z1360,Z1360⟩,⟨(R u75 Z2228 75),Z6956,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3051⟩,⟨⟨(R Z404 u68 68),Z4645,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1522 32),Z5781,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2362 48),Z7155,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z747 u11 11),Z5053,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z6110,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u113 Z2550 113),Z7550,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3559⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z5253,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z2007,Z6512,Z2007,Z2007⟩,(R u55 Z2847 55),Z3771⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4172,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u83 (R u75 Z1403 75) 83),Z5658,(R u83 (R u75 Z1403 75) 83),(R u83 (R u75 Z1403 75) 83)⟩,⟨(R u48 Z2260 48),Z7009,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3109⟩,⟨⟨(R u75 Z544 75),Z4732,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1560 96),Z5832,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2405 48),Z7410,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3331⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5077,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,Z6160,Z1818,Z1818⟩,⟨(R (R Z2649 u50 50) u51 51),Z7710,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3617⟩,⟨⟨(R u32 Z1210 32),Z5293,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),Z6598,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2958,Z3832⟩⟩,⟨⟨⟨Z292,Z4309,Z292,Z292⟩,⟨(R u96 Z1446 96),Z5715,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2313,Z7073,Z2313,Z2313⟩,Z3150⟩,⟨⟨Z622,Z4820,Z622,Z622⟩,⟨(R u96 Z1605 96),Z5868,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2457 48),Z7465,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3395⟩,⟨⟨(R u83 Z967 83),Z5143,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1874,Z6327,Z1874,Z1874⟩,⟨Z2678,Z7776,Z2678,Z2678⟩,Z3661⟩,⟨⟨Z1254,Z5363,Z1254,Z1254⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6652,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z2993,Z3867⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4509,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u85 Z1500 85),Z5745,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2339,Z7120,Z2339,Z2339⟩,Z3203⟩,⟨⟨Z671,Z4882,Z671,Z671⟩,⟨(R u96 Z1649 96),Z6069,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2481 112),Z7516,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3489⟩,⟨⟨(R u83 Z1022 83),Z5191,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R u34 Z1942 34),Z6370,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7840,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3708⟩,⟨⟨Z1312,Z5405,Z1312,Z1312⟩,⟨(R u74 Z2172 74),Z6899,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3030,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z4101,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1385 u11 11) u19 19),Z5581,(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨Z2232,Z6984,Z2232,Z2232⟩,Z3077⟩,⟨⟨(R u74 Z498 74),Z4688,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1532 32),Z5786,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2376 112),Z7161,(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u75 Z763 75),Z5058,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6126,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2557 113),Z7564,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3569⟩,⟨⟨Z1148,Z5262,Z1148,Z1148⟩,⟨(R Z2024 u119 119),Z6530,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u113 Z2921 113),Z3794⟩⟩,⟨⟨⟨Z251,Z4212,Z251,Z251⟩,⟨(R u32 Z1414 32),Z5679,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2274 112),Z7015,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3119⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4758,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1576 32),Z5849,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2411 48),Z7438,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3339⟩,⟨⟨(R Z905 u50 50),Z5097,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u4 Z1828 4),Z6166,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2659,Z7716,Z2659,Z2659⟩,Z3632⟩,⟨⟨(R u32 Z1218 32),Z5305,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),Z6604,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z2968 u50 50) u57 57),Z3849⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4389,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1456 96),Z5727,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2319,Z7079,Z2319,Z2319⟩,(R Z3156 u117 117)⟩,⟨⟨Z633,Z4839,Z633,Z633⟩,⟨(R u32 Z1627 32),Z5872,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2466 48),Z7471,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3434⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z5147,(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨Z1887,Z6341,Z1887,Z1887⟩,⟨(R u55 (R u49 Z2693 49) 55),Z7786,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3668⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5370,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R Z2131 u73 73),Z6704,(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z2997,Z3871⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4533,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1504,Z5750,Z1504,Z1504⟩,⟨Z2343,Z7127,Z2343,Z2343⟩,(R u55 Z3225 55)⟩,⟨⟨Z695,Z4904,Z695,Z695⟩,⟨(R u96 Z1654 96),Z6075,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),Z7531,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3512⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5203,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1959,Z6390,Z1959,Z1959⟩,(R u55 Z2791 55),Z3735⟩,⟨⟨(R u74 Z1336 74),Z5414,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2189,Z6937,Z2189,Z2189⟩,Z3035,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),Z4132,(R u4 (R (R Z162 u2 2) u3 3) 4),(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,⟨(R u83 (R u75 Z1394 75) 83),Z5629,(R u83 (R u75 Z1394 75) 83),(R u83 (R u75 Z1394 75) 83)⟩,⟨(R u48 Z2243 48),Z6990,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3082⟩,⟨⟨(R u74 Z502 74),Z4701,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1546 96),Z5823,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2386 112),Z7172,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3319⟩,⟨⟨Z777,Z5064,Z777,Z777⟩,⟨Z1796,Z6135,Z1796,Z1796⟩,⟨(R u113 Z2615 113),Z7698,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3577⟩,⟨⟨(R u85 Z1177 85),Z5266,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2028 u119 119),Z6574,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u113 Z2930 113),Z3821⟩⟩,⟨⟨⟨Z262,Z4236,Z262,Z262⟩,⟨(R u32 Z1425 32),Z5697,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2285 112),Z7021,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3126 u57 57)⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4768,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1581 32),Z5856,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),Z7453,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3359⟩,⟨⟨Z920,Z5110,Z920,Z920⟩,⟨(R Z1865 u98 98),Z6306,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2670,Z7722,Z2670,Z2670⟩,Z3639⟩,⟨⟨(R u96 Z1232 96),Z5330,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),Z6625,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2979,Z3856⟩⟩,⟨⟨⟨Z302,Z4440,Z302,Z302⟩,⟨Z1473,Z5733,Z1473,Z1473⟩,⟨Z2329,Z7086,Z2329,Z2329⟩,(R Z3179 u54 54)⟩,⟨⟨Z647,Z4857,Z647,Z647⟩,⟨(R u32 Z1636 32),Z6030,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2473 112),Z7477,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3445⟩,⟨⟨(R u83 (R (R Z988 u67 67) u81 81) 83),Z5160,(R u83 (R (R Z988 u67 67) u81 81) 83),(R u83 (R (R Z988 u67 67) u81 81) 83)⟩,⟨(R Z1896 u33 33),Z6346,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u118 Z2776 118),Z7800,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3677⟩,⟨⟨Z1293,Z5376,Z1293,Z1293⟩,⟨Z2136,Z6886,Z2136,Z2136⟩,Z3006,Z3876⟩⟩,⟨⟨⟨Z353,Z4584,Z353,Z353⟩,⟨(R u85 Z1509 85),Z5764,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2347,Z7142,Z2347,Z2347⟩,Z3249⟩,⟨⟨(R u74 Z704 74),Z4920,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1658 96),Z6079,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2506 113),Z7537,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3534⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5225,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1978,Z6398,Z1978,Z1978⟩,(R u55 Z2801 55),Z3760⟩,⟨⟨Z1340,Z5483,Z1340,Z1340⟩,⟨Z2203,Z6943,Z2203,Z2203⟩,Z3043,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z4164,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u75 Z1398 75),Z5647,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u48 Z2253 48),Z7003,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3104⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4720,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1556 96),Z5827,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2401,Z7404,Z2401,Z2401⟩,Z3325⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5069,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1813 u67 67),Z6142,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2645,Z7704,Z2645,Z2645⟩,Z3613⟩,⟨⟨(R u85 Z1188 85),Z5280,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2039 48),Z6592,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u113 Z2937 113),Z3827⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4281,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1432 32),Z5707,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2306,Z7034,Z2306,Z2306⟩,Z3135⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4778,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1601 96),Z5862,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2435 112),Z7459,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3384⟩,⟨⟨Z925,Z5133,Z925,Z925⟩,⟨(R Z1869 u68 68),Z6320,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2674,Z7770,Z2674,Z2674⟩,Z3645⟩,⟨⟨(R u96 Z1241 96),Z5353,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2084,Z6644,Z2084,Z2084⟩,Z2988,Z3862⟩⟩,⟨⟨⟨Z309,Z4489,Z309,Z309⟩,⟨(R Z1488 u21 21),Z5741,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2333,Z7092,Z2333,Z2333⟩,(R Z3184 u54 54)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4863,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1644 96),Z6048,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2477 112),Z7488,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3456⟩,⟨⟨(R Z1011 u19 19),Z5184,(R Z1011 u19 19),(R Z1011 u19 19)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6359,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u118 Z2780 118),Z7815,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3701⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5394,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u34 Z2150 34),Z6893,(R u34 Z2150 34),(R u34 Z2150 34)⟩,(R (R Z3021 u51 51) u57 57),Z3880⟩⟩,⟨⟨⟨(R u4 Z372 4),Z4625,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨Z1515,Z5775,Z1515,Z1515⟩,⟨(R u48 Z2352 48),Z7146,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R Z3262 u119 119)⟩,⟨⟨Z724,Z5001,Z724,Z724⟩,⟨(R u34 Z1723 34),Z6095,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2513 113),Z7543,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3540⟩,⟨⟨(R u85 Z1124 85),Z5234,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u55 Z1993 55),Z6502,(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R u55 (R Z2810 u51 51) 55),Z3764⟩,⟨⟨(R u74 Z1349 74),Z5548,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u75 Z2219 75),Z6950,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3047,Z4017⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26260 ok26260)
