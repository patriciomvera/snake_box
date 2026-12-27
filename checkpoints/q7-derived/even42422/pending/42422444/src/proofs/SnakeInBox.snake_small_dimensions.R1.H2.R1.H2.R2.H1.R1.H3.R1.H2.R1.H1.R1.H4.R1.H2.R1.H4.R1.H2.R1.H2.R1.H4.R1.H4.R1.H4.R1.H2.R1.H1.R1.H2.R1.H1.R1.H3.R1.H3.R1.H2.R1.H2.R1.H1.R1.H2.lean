import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s35289 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3309947) (lf 90119) (lf 90119)) (node (lf 10920724719606218129416) (lf 9371873826633658515502) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 51132458688581) (lf 141298385141798) (lf 51132458688581) (lf 51132458688581)) (node (lf 134706483601589) (lf 693636813369327638) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 112711552835717) (lf 6641539518842936737816) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 9372026955618059157562) (lf 11879686289) (lf 11879686289)) (node (lf 22683533398) (lf 7231763262812585050120) (lf 22683533398) (lf 22683533398)) (node (lf 68727732084845) (lf 1125984577425653786) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 118207768879251) (lf 8855247889082935050268) (lf 118207768879251) (lf 118207768879251)) (node (lf 1531963) (lf 725157614459142152) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 9224470989938833129480) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 9002893904764476096550) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615939724) (lf 9298077834343338311710) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105535) (lf 141297310908438) (lf 2105535) (lf 2105535)) (node (lf 15369543845) (lf 675618012786769934) (lf 15369543845) (lf 15369543845)) (node (lf 3440961) (lf 1126035154961088622) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617434119) (lf 9297843639466133225488) (lf 2617434119) (lf 2617434119)) (node (lf 1425580) (lf 954863188640710708) (lf 1425580) (lf 1425580)) (node (lf 112713566560397) (lf 135250735710258) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147479) (lf 747680008897871894) (lf 8121147479) (lf 8121147479))) (node (node (lf 81605370651179753903570950) (lf 9371765728147973521432) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 4094074917) (lf 9298140910026889052236) (lf 4094074917) (lf 4094074917)) (node (lf 14564384919) (lf 7453178234893030866952) (lf 14564384919) (lf 14564384919)) (node (lf 2089087) (lf 9076897047244492931098) (lf 2089087) (lf 2089087))) (node (node (lf 84628054252200188107210760) (lf 8043699236229295472668) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124085) (lf 1157560353292206088) (lf 4094124085) (lf 4094124085)) (node (lf 8523604055) (lf 675616917301673996) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 9224471006431507546150) (lf 3490073) (lf 3490073))) (node (node (lf 122606218076311) (lf 7379517376979811090472) (lf 122606218076311) (lf 122606218076311)) (node (lf 21743894597) (lf 1157562553255018518) (lf 21743894597) (lf 21743894597)) (node (lf 136354744303784) (lf 738668407570071566) (lf 136354744303784) (lf 136354744303784)) (lf 3293515))) (node (node (node (lf 92919001391241) (lf 9150368766067990708240) (lf 92919001391241) (lf 92919001391241)) (node (lf 12684992653) (lf 1117009267901005876) (lf 12684992653) (lf 12684992653)) (node (lf 44535523139599) (lf 141300801060938) (lf 44535523139599) (lf 44535523139599)) (node (lf 1117028513516011702) (lf 909809595483504662) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 82209907429036952849072140) (lf 9372062965723380514840) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 30239992635415) (lf 1135039061720793200) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885001) (lf 7453232278088559411208) (lf 16711885001) (lf 16711885001)) (node (lf 1056881) (lf 1107975676205875236) (lf 1056881) (lf 1056881))) (node (node (lf 50031738740763) (lf 6715371534432717832222) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 1157554856002420748) (lf 12684992669) (lf 12684992669)) (node (lf 761937) (lf 7231871351402665394188) (lf 761937) (lf 761937)) (node (lf 3522847) (lf 1126029657402867762) (lf 3522847) (lf 3522847))) (node (node (lf 1351717) (lf 7896125292435443646508) (lf 1351717) (lf 1351717)) (node (lf 1687752) (lf 1157559254988521498) (lf 1687752) (lf 1687752)) (node (lf 139104127393965) (lf 882783596854001678) (lf 139104127393965) (lf 139104127393965)) (lf 3440993))) (node (node (node (lf 15944059559947) (lf 9371873810140984098832) (lf 15944059559947) (lf 15944059559947)) (node (lf 12819226767) (lf 9298122883533751631926) (lf 12819226767) (lf 12819226767)) (node (lf 7583965257) (lf 1157560360539963508) (lf 7583965257) (lf 7583965257)) (node (lf 69827243499579) (lf 9076536759274302636058) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 18522472472) (lf 9297870667660967264284) (lf 18522472472) (lf 18522472472)) (node (lf 3825655833) (lf 9372063002007264231514) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139035) (lf 9002893888271801679880) (lf 138003542139035) (lf 138003542139035)) (node (lf 3482023) (lf 1098968476817408036) (lf 3482023) (lf 3482023))) (node (node (lf 837756402579759250) (lf 8043600158137004769310) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819292335) (lf 909815644944941070) (lf 12819292335) (lf 12819292335)) (node (lf 2105561) (lf 882782500161093644) (lf 2105561) (lf 2105561)) (node (lf 3162419) (lf 1107993268392411204) (lf 3162419) (lf 3162419))) (node (node (lf 1026919682362613892) (lf 9372080991117006307372) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13490495625) (lf 141298250924068) (lf 13490495625) (lf 13490495625)) (node (lf 13577380161132188794928) (lf 9076707889463073259534) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3539313)))) (node (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (node (lf 11342766245) (lf 9150548926545760272430) (lf 11342766245) (lf 11342766245)) (node (lf 59928551710733) (lf 1157560355305472038) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104664461525) (lf 738672805616582678) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 918828891648401540) (lf 954849992621932568) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16174686353) (lf 9372081006510169096264) (lf 16174686353) (lf 16174686353)) (node (lf 120960776315076) (lf 9002650693891923230728) (lf 120960776315076) (lf 120960776315076)) (node (lf 114852675792889672658419804) (lf 9002893898167406329882) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 118208171532435) (lf 9371765730346996776988) (lf 118208171532435) (lf 118208171532435)) (node (lf 67624193450011) (lf 738678858701897736) (lf 67624193450011) (lf 67624193450011)) (node (lf 16980353243) (lf 6124958620587021942796) (lf 16980353243) (lf 16980353243)) (node (lf 3195157) (lf 909818391576526886) (lf 3195157) (lf 3195157))) (node (node (lf 34636696870935) (lf 9371873817837565493278) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105533) (lf 1157532866440626198) (lf 2105533) (lf 2105533)) (node (lf 16175112393) (lf 675618016813301774) (lf 16175112393) (lf 16175112393)) (lf 3547567))) (node (node (node (lf 40133852209159) (lf 954848892573417488) (lf 40133852209159) (lf 40133852209159)) (node (lf 59926672416805) (lf 954865387663999028) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724033677) (lf 1062957275004371012) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826975031351) (lf 882787994900512790) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 113811198713999) (lf 8043699234030272217112) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702591025317) (lf 9372026965513663807564) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901719) (lf 9224065665972369047560) (lf 8120901719) (lf 8120901719)) (node (lf 69826975227999) (lf 7231871364596804927524) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 972878685320454294) (lf 8043708243428550230044) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094074909) (lf 725162012774154252) (lf 4094074909) (lf 4094074909)) (node (lf 14967070935) (lf 693631315811188748) (lf 14967070935) (lf 14967070935)) (node (lf 3277083) (lf 107759522054194) (lf 3277083) (lf 3277083))) (node (node (lf 8191210140627843104918) (lf 8043699242826365239336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853765) (lf 1157516374034399258) (lf 117111478853765) (lf 117111478853765)) (node (lf 68727060930605) (lf 738668411596603406) (lf 68727060930605) (lf 68727060930605)) (lf 3490125))) (node (node (node (lf 756688309946753156) (lf 7379517363785671557136) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 103915460010125) (lf 9298140896832749518900) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920488879407095822) (lf 1157560357721391178) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 113643749955258445950812216) (lf 1062931982814380054) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 97316510998665) (lf 6420178592157042720796) (lf 97316510998665) (lf 97316510998665)) (node (lf 93696104730989123407757334) (lf 1144052858045317244) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869899) (lf 9076545756577952743432) (lf 6241869899) (lf 6241869899)) (node (lf 2105585) (lf 9002893903664964468772) (lf 2105585) (lf 2105585))) (node (node (lf 10404369013426366930954) (lf 7527046288075924013086) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228341815) (lf 1107974028415385612) (lf 4228341815) (lf 4228341815)) (node (lf 1056849) (lf 9002758782482003574796) (lf 1056849) (lf 1056849)) (node (lf 3309861) (lf 1108019656671526962) (lf 3309861) (lf 3309861))) (node (node (lf 160531650773029) (lf 9371864818334892130348) (lf 160531650773029) (lf 160531650773029)) (node (lf 1477229061658451976) (lf 1157562553523453978) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1135037413527748780) (lf 1098956382189010958) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3539297))) (node (node (node (lf 42334217805837) (lf 9298140877041540218896) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703087) (lf 9372080996614564446262) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 5534653800828964536328) (lf 14027448521) (lf 14027448521)) (node (lf 140204713140411) (lf 7453232287984164061210) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 30238650343447) (lf 6862963500321660567580) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541145) (lf 9372081028500401651824) (lf 3825541145) (lf 3825541145)) (node (lf 138003407790235) (lf 909801898902110216) (lf 138003407790235) (lf 138003407790235)) (node (lf 3178761) (lf 9224471005331995918372) (lf 3178761) (lf 3178761))) (node (node (lf 981886983952621714) (lf 7600896314765679738910) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325167) (lf 141296774529038) (lf 17114325167) (lf 17114325167)) (node (lf 9445732885817342951584) (lf 8707773006888699510796) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326259) (lf 9003074068540780544074) (lf 3326259) (lf 3326259))) (node (node (lf 3691323431) (lf 7896026214343152943150) (lf 3691323431) (lf 3691323431)) (node (lf 1486237360290627659) (lf 1157560355171254308) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16846332147) (lf 9076861011850404134926) (lf 16846332147) (lf 16846332147)) (lf 3342709)))) (node (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 11342766217) (lf 9298140893534214635566) (lf 11342766217) (lf 11342766217)) (node (lf 100344237589254090412032012) (lf 111061479538738) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298276040563618382004) (lf 738672809643114518) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1171471) (lf 9371720692151699734552) (lf 1171471) (lf 1171471)) (node (lf 168229171806259) (lf 963886882180743244) (lf 168229171806259) (lf 168229171806259)) (node (lf 1098999269854716100) (lf 6124994647185017716744) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 114852675792886373586534460) (lf 9002920919765170602010) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 963857191877664914) (lf 7896044218846057807900) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16845873339) (lf 1157532865501102088) (lf 16845873339) (lf 16845873339)) (node (lf 14832803997) (lf 8707502790911056789516) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 1062940778907402278) (lf 3211543) (lf 3211543))) (node (node (lf 52231030431771) (lf 8855419026968287068190) (lf 52231030431771) (lf 52231030431771)) (node (lf 1450145) (lf 1157554856673509398) (lf 1450145) (lf 1450145)) (node (lf 15369576617) (lf 693632411296284686) (lf 15369576617) (lf 15369576617)) (lf 3260741))) (node (node (node (lf 40134926082057) (lf 6862900443329807499280) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532865974057410572) (lf 8855355988668131672116) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306960629901) (lf 1098986072023400516) (lf 130306960629901) (lf 130306960629901)) (node (lf 140204444672215) (lf 1098960780235522070) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 113261375783055) (lf 981901277200597016) (lf 113261375783055) (lf 113261375783055)) (node (lf 134153036562613) (lf 1080980472626806862) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901657) (lf 7453223270889304653832) (lf 8120901657) (lf 8120901657)) (node (lf 1153061709118619870) (lf 9002758795676143108132) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 17044376608779) (lf 9371909845535072895004) (lf 17044376608779) (lf 17044376608779)) (node (lf 8389107741) (lf 738678858970333196) (lf 8389107741) (lf 8389107741)) (node (lf 17114587351) (lf 7231862344203410636812) (lf 17114587351) (lf 17114587351)) (node (lf 3391773) (lf 1062960569982206002) (lf 3391773) (lf 3391773))) (node (node (lf 270367) (lf 9372080988917983051816) (lf 270367) (lf 270367)) (node (lf 125907840311429) (lf 1157532866709061658) (lf 125907840311429) (lf 125907840311429)) (node (lf 1639371844329504812) (lf 747675606824828942) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3227987))) (node (node (node (lf 900812294652559497) (lf 9297996761853464100880) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 61026184060967) (lf 8043618185729653817398) (lf 61026184060967) (lf 61026184060967)) (node (lf 13893197967) (lf 1108015261510713452) (lf 13893197967) (lf 13893197967)) (node (lf 136905775554777) (lf 1125982378402889750) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7674638256168252850316) (lf 7379409283991684235292) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802505322663) (lf 9372026971011221946454) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376087627) (lf 1062924286098292744) (lf 6376087627) (lf 6376087627)) (node (lf 3227907) (lf 909817292064899108) (lf 3227907) (lf 3227907))) (node (node (lf 120407194837147) (lf 9150368773764572102686) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309023) (lf 1157507577135939598) (lf 4228309023) (lf 4228309023)) (node (lf 1827025) (lf 909804095509250060) (lf 1827025) (lf 1827025)) (node (lf 3424553) (lf 909834884250943556) (lf 3424553) (lf 3424553))) (node (node (lf 95119098552453) (lf 1135023665873649708) (lf 95119098552453) (lf 95119098552453)) (node (lf 1646789) (lf 141298250432548) (lf 1646789) (lf 1646789)) (node (lf 69826572574767) (lf 8707745986390446866446) (lf 69826572574767) (lf 69826572574767)) (lf 3342701))) (node (node (node (lf 9887797121271134789642) (lf 9298275985030361579536) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3288670225) (lf 9371864826031473524794) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 7231754255613330292744) (lf 16174948557) (lf 16174948557)) (node (lf 140204578857147) (lf 9076545766473557393434) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 47832447000599) (lf 9297933718055750565916) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639145) (lf 141303082745889) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029609626) (lf 1062924286232985608) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 1062940778772709414) (lf 3244301) (lf 3244301))) (node (node (lf 6241361947) (lf 8855274911780210950174) (lf 6241361947) (lf 6241361947)) (node (lf 499769) (lf 1125988427059118094) (lf 499769) (lf 499769)) (node (lf 2007269) (lf 1062926485256241164) (lf 2007269) (lf 2007269)) (node (lf 3522871) (lf 1107996566927294538) (lf 3522871) (lf 3522871))) (node (node (lf 100617059377319) (lf 8043618181331607306286) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486237360290619402) (lf 141298384650278) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 68727597867061) (lf 9076897040647423164430) (lf 68727597867061) (lf 68727597867061)) (lf 3424633)))) (node (node (node (node (lf 1543577607) (lf 3539327) (lf 1543577607) (lf 1543577607)) (node (lf 12416524425) (lf 9372026949020989390894) (lf 12416524425) (lf 12416524425)) (node (lf 130306155323595) (lf 10805428274) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023543) (lf 747680004871340054) (lf 2023543) (lf 2023543))) (node (node (lf 43432789811215) (lf 9297969744653746339864) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325524299827) (lf 8855401037858544992332) (lf 64325524299827) (lf 64325524299827)) (node (lf 6376054807) (lf 6051225685288554807304) (lf 6376054807) (lf 6376054807)) (node (lf 9445872513900345131196) (lf 9076861018447473901594) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1253401) (lf 9297996768450533867548) (lf 1253401) (lf 1253401)) (node (lf 138001528610971) (lf 88519813742600) (lf 138001528610971) (lf 138001528610971)) (node (lf 6376087639) (lf 6051207673089068548108) (lf 6376087639) (lf 6376087639)) (node (lf 3375385) (lf 1098969576329035814) (lf 3375385) (lf 3375385))) (node (node (lf 86441664369572614550798350) (lf 9150666011339979096094) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 1157559254720086038) (lf 1613893) (lf 1613893)) (node (lf 16711753897) (lf 9002704740385986658318) (lf 16711753897) (lf 16711753897)) (lf 3490121))) (node (node (node (lf 92918464454789) (lf 9297870661063897497616) (lf 92918464454789) (lf 92918464454789)) (node (lf 15906250925) (lf 954876382780440628) (lf 15906250925) (lf 15906250925)) (node (lf 8707854109071898132620) (lf 1126007669787672644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 135805995245751) (lf 8707745990788493377558) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 26939175854093) (lf 9371909843336049639448) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499191) (lf 1080983771564343386) (lf 1499191) (lf 1499191)) (node (lf 14564384921) (lf 9076536749378697986056) (lf 14564384921) (lf 14564384921)) (node (lf 2105473) (lf 909817289648783396) (lf 2105473) (lf 2105473))) (node (node (lf 50029725442059) (lf 9371927859933582409756) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091067) (lf 88520081686540) (lf 16980091067) (lf 16980091067)) (node (lf 17114587295) (lf 9002749775282748817420) (lf 17114587295) (lf 17114587295)) (node (lf 3359007) (lf 1126010965704917042) (lf 3359007) (lf 3359007))) (node (node (lf 1319071) (lf 9371765739143089799212) (lf 1319071) (lf 1319071)) (node (lf 1026937276696404100) (lf 1157554856941944858) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 139104396091565) (lf 747675610851360782) (lf 139104396091565) (lf 139104396091565)) (lf 3359063))) (node (node (node (lf 1812062219) (lf 8043699229632225706000) (lf 1812062219) (lf 1812062219)) (node (lf 11879702695) (lf 9150503894947532996662) (lf 11879702695) (lf 11879702695)) (node (lf 5436465169) (lf 141303619682414) (lf 5436465169) (lf 5436465169)) (node (lf 2056315) (lf 7453223280784909303834) (lf 2056315) (lf 2056315))) (node (node (lf 10335994003) (lf 7895918118056491204636) (lf 10335994003) (lf 10335994003)) (node (lf 1107989974287310998) (lf 9150666044325327929434) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8255135771) (lf 1125974681821003784) (lf 8255135771) (lf 8255135771)) (node (lf 3326211) (lf 1062939679395774500) (lf 3326211) (lf 3326211))) (node (node (lf 102815008776339) (lf 8043591150937750011934) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325111) (lf 88520215904270) (lf 12819325111) (lf 12819325111)) (node (lf 1810641) (lf 1107962482066341900) (lf 1810641) (lf 1810641)) (node (lf 3391789) (lf 1062957271581818948) (lf 3391789) (lf 3391789))) (node (node (lf 125906229502117) (lf 9298140892434703007788) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270217) (lf 1157536165915082788) (lf 14564270217) (lf 14564270217)) (node (lf 62129856946257) (lf 9224254820455253835790) (lf 62129856946257) (lf 62129856946257)) (lf 3441009))) (node (node (node (lf 112710479126669) (lf 8043483061248158040088) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702697) (lf 9150566947541339553850) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 5682236760618164142088) (lf 16174948497) (lf 16174948497)) (node (lf 1144052860663316666) (lf 1062934181702942746) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10256777044238889312262) (lf 6862999529118679597084) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16711622837) (lf 141304022384673) (lf 16711622837) (lf 16711622837)) (node (lf 6241869901) (lf 1098953083654619144) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 1125991174495420454) (lf 3244303) (lf 3244303))) (node (node (lf 121506572230797) (lf 8043681222930297585694) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564861) (lf 1157515274254319638) (lf 1564861) (lf 1564861)) (node (lf 15906676933) (lf 1107962482066833420) (lf 15906676933) (lf 15906676933)) (node (lf 3211583) (lf 9224480033421971603530) (lf 3211583) (lf 3211583))) (node (node (lf 12215238823) (lf 9371864819434403758126) (lf 12215238823) (lf 12215238823)) (node (lf 14631420107) (lf 1157536166049300518) (lf 14631420107) (lf 14631420107)) (node (lf 136905641320661) (lf 6125012669280108625942) (lf 136905641320661) (lf 136905641320661)) (lf 3539321))))) (node (node (node (node (node (lf 17314168838) (lf 3375485) (lf 17314168838) (lf 17314168838)) (node (lf 97318121824421) (lf 1117009267498352686) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551710789) (lf 1098969579348983846) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104933028053) (lf 9002704744784033169430) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 112711552966797) (lf 6862900447727854010392) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686381) (lf 9372080998813587701818) (lf 16174686381) (lf 16174686381)) (node (lf 134704738771141) (lf 7453124191697502322696) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727731888189) (lf 7453367395972985421850) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 118208171548823) (lf 6863008536317934354460) (lf 118208171548823) (lf 118208171548823)) (node (lf 67624059232283) (lf 725162012505718792) (lf 67624059232283) (lf 67624059232283)) (node (lf 8389369885) (lf 9224479997138087886856) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 9076680881059448520742) (lf 3490065) (lf 3490065))) (node (node (lf 990895282853224588) (lf 9371864810638310735902) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548473) (lf 882787994900373526) (lf 1548473) (lf 1548473)) (node (lf 974959) (lf 7231799294908138962958) (lf 974959) (lf 974959)) (lf 3473729))) (node (node (node (lf 1122313) (lf 9371630615761105649680) (lf 1122313) (lf 1122313)) (node (lf 1523884) (lf 7896026217641687826484) (lf 1523884) (lf 1523884)) (node (lf 130306960629963) (lf 141303753916466) (lf 130306960629963) (lf 130306960629963)) (node (lf 8121147447) (lf 9002758787979561713686) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723237347941498886) (lf 954865385784950808) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64325524299813) (lf 9371927886321861476428) (lf 64325524299813) (lf 64325524299813)) (node (lf 16577716439) (lf 693629116787933192) (lf 16577716439) (lf 16577716439)) (node (lf 69827243729007) (lf 9224470999834437779482) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 119307280507017) (lf 8855355975473992138780) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124077) (lf 1125988426656464904) (lf 4094124077) (lf 4094124077)) (node (lf 6376054815) (lf 6051225687487578062860) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 9224480013630762303526) (lf 3522841) (lf 3522841))) (node (node (lf 105014032031887) (lf 7896026211044618059816) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111747322053) (lf 738678859909857306) (lf 117111747322053) (lf 117111747322053)) (node (lf 136355549610152) (lf 7231862345302922264590) (lf 136355549610152) (lf 136355549610152)) (lf 3342667))) (node (node (node (lf 110511187435657) (lf 9371729694952907980816) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906349229) (lf 1135023666410520628) (lf 15906349229) (lf 15906349229)) (node (lf 52232104534031) (lf 1098989370558283850) (lf 52232104534031) (lf 52232104534031)) (node (lf 1144050661371592886) (lf 9002920917566147346454) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 82209907429036952849072136) (lf 9372080980121890029592) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633258023) (lf 1144046260975550576) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564270233) (lf 8707610875103090622472) (lf 14564270233) (lf 14564270233)) (node (lf 2105599) (lf 1125990074983792676) (lf 2105599) (lf 2105599))) (node (node (lf 50031738707979) (lf 6862945487022662680606) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091053) (lf 88520082178060) (lf 16980091053) (lf 16980091053)) (node (lf 1056861) (lf 7453232280287582666764) (lf 1056861) (lf 1056861)) (node (lf 3178789) (lf 134148204118066) (lf 3178789) (lf 3178789))) (node (node (lf 29140078370853) (lf 8043699245025388494892) (lf 29140078370853) (lf 29140078370853)) (node (lf 1753288) (lf 1107974029354909722) (lf 1753288) (lf 1753288)) (node (lf 1135039063399366860) (lf 909805195020877838) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3473761))) (node (node (node (lf 24740957921293) (lf 981901276663726096) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015105872015) (lf 9298140897932261146678) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436416017) (lf 1157562559563251828) (lf 5436416017) (lf 5436416017)) (node (lf 1702428837122097210) (lf 9224110711864247484442) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 18522472476) (lf 9371657643955939688476) (lf 18522472476) (lf 18522472476)) (node (lf 8120639543) (lf 9372081016405773746266) (lf 8120639543) (lf 8120639543)) (node (lf 138003676356811) (lf 9076680864566774104072) (lf 138003676356811) (lf 138003676356811)) (node (lf 3514795) (lf 1107975676206366756) (lf 3514795) (lf 3514795))) (node (node (lf 981871590655615122) (lf 9371765731446508404766) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819292319) (lf 1062938032275816462) (lf 12819292319) (lf 12819292319)) (node (lf 1777825) (lf 9002893890470824935436) (lf 1777825) (lf 1777825)) (node (lf 3195187) (lf 1126007667170328644) (lf 3195187) (lf 3195187))) (node (node (lf 1026919682631049348) (lf 954862088726413358) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1663051) (lf 1098968479837356068) (lf 1663051) (lf 1663051)) (node (lf 16175177905) (lf 9224281842053018107918) (lf 16175177905) (lf 16175177905)) (lf 3178869)))) (node (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 11879653543) (lf 9371909855430677545006) (lf 11879653543) (lf 11879653543)) (node (lf 59928820162629) (lf 1157562554328760358) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104664330421) (lf 7231862349700968775702) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 918828892453732493) (lf 8043492068447412797464) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 32439284441139) (lf 8043708269816829296716) (lf 32439284441139) (lf 32439284441139)) (node (lf 134155184308437) (lf 9076437670186895654920) (lf 134155184308437) (lf 134155184308437)) (node (lf 114852675792889672658419772) (lf 9076680874462378754074) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 118209782145171) (lf 7379535384781250838556) (lf 118209782145171) (lf 118209782145171)) (node (lf 67623924949019) (lf 747686057956655112) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832853149) (lf 639588116256112652) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 9002920926362240368678) (lf 3277077) (lf 3277077))) (node (node (lf 52228882915351) (lf 981901277603250206) (lf 52228882915351) (lf 52228882915351)) (node (lf 1515697) (lf 909815645481811990) (lf 1515697) (lf 1515697)) (node (lf 16175112361) (lf 9002686725987477143566) (lf 16175112361) (lf 16175112361)) (lf 3178821))) (node (node (node (lf 22541666230281) (lf 8043483056850111528976) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477723173) (lf 8043618184630142189620) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323533) (lf 1157554859760517188) (lf 130306155323533) (lf 130306155323533)) (node (lf 140204444672243) (lf 909809593067388950) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 113811198828687) (lf 8855355973274968883224) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702859460773) (lf 9298276018015710412876) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973401625) (lf 6125057697579801018376) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711704186634616894) (lf 7453232293481722200100) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7969822190145161576584) (lf 981901277469032476) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 1157507577001721868) (lf 8389107765) (lf 8389107765)) (node (lf 14967070927) (lf 9224065668171392303116) (lf 14967070927) (lf 14967070927)) (node (lf 3293467) (lf 1098986069003108402) (lf 3293467) (lf 3293467))) (node (node (lf 8191210140627843104910) (lf 8855355982071061905448) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907571875973) (lf 88521021210650) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129722466349) (lf 9002749776382260445198) (lf 62129722466349) (lf 62129722466349)) (lf 3359055))) (node (node (node (lf 900803498022609028) (lf 7896026197850478526480) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130303739076749) (lf 9371927873127721943092) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 1157562556744679498) (lf 14027448523) (lf 14027448523)) (node (lf 13872528070710259286072) (lf 9076861016248450646038) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 114908697043081) (lf 6641539521041959993372) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107859607) (lf 9298140915524447191126) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869851) (lf 9224119709167897591816) (lf 6241869851) (lf 6241869851)) (node (lf 3162371) (lf 9076680879959936892964) (lf 3162371) (lf 3162371))) (node (node (lf 10404369013426501148682) (lf 8043555122140730982430) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228341807) (lf 1125988426924900364) (lf 4228341807) (lf 4228341807)) (node (lf 106390194915959185433296928) (lf 9076545758776975998988) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326245) (lf 1126034055449444402) (lf 3326245) (lf 3326245))) (node (node (lf 160532187643941) (lf 8043708252224643252268) (lf 160532187643941) (lf 160532187643941)) (node (lf 12101460473106039078920) (lf 747687708901818404) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 8523751535) (lf 1107963581577969678) (lf 8523751535) (lf 8523751535)) (lf 3244397))) (node (node (node (lf 9887652997286160605194) (lf 9371927853336512643088) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3288703017) (lf 8043681238323460374586) (lf 3288703017) (lf 3288703017)) (node (lf 16174948559) (lf 6051162634893771505672) (lf 16174948559) (lf 16174948559)) (node (lf 139105067229403) (lf 8707610884998695272474) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 47830836387863) (lf 7527046286976412385308) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639529) (lf 9372081032898448162936) (lf 8120639529) (lf 8120639529)) (node (lf 1126021967399051466) (lf 9002920909869565952008) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3211529) (lf 9224480012531250675748) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 954865386187603998) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 1098966829294845966) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 909804097925365772) (lf 1990885) (lf 1990885)) (node (lf 3391797) (lf 9076861044835752968266) (lf 3391797) (lf 3391797))) (node (node (lf 2751782919) (lf 8855256906177794457646) (lf 2751782919) (lf 2751782919)) (node (lf 12175256455500821782538) (lf 1125990077601628196) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16846348531) (lf 1098956382189502478) (lf 16846348531) (lf 16846348531)) (lf 3252619)))) (node (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 11879653541) (lf 9371927869829187059758) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947084) (lf 141300800766002) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150688575524852891828) (lf 9002749780780306956310) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 17043571204107) (lf 7600842268271616311320) (lf 17043571204107) (lf 17043571204107)) (node (lf 1482805) (lf 981901280690257996) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 675614714251886600) (lf 1761367) (lf 1761367)) (node (lf 139105067245805) (lf 9076707896060143026202) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 963870386017198226) (lf 8043618171436002656284) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 138001394393243) (lf 909815644542287880) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980353229) (lf 639588120282644492) (lf 16980353229) (lf 16980353229)) (node (lf 3277079) (lf 9003074048749571244070) (lf 3277079) (lf 3277079))) (node (node (lf 86440483642843358226989070) (lf 9150566932148176764958) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 2105521) (lf 88520753266710) (lf 2105521) (lf 2105521)) (node (lf 16712081609) (lf 7231817309306648477710) (lf 16712081609) (lf 16712081609)) (lf 3293509))) (node (node (node (lf 9740205143287027277830) (lf 8043492064049366286352) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90673421238059478307602444) (lf 9150503893848021368884) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132676) (lf 1157559257807093828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140204444672183) (lf 1107967979624480790) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 113261375897743) (lf 1080980469002928152) (lf 113261375897743) (lf 113261375897743)) (node (lf 134152768102564) (lf 9298140911126400680014) (lf 134152768102564) (lf 134152768102564)) (node (lf 14564384981) (lf 8707601867903835865096) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099733975230) (lf 9076545771971115532324) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 32437673631771) (lf 8855419025868775440412) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107381) (lf 1157515273583230988) (lf 12685107381) (lf 12685107381)) (node (lf 14967038111) (lf 7453223273088327909388) (lf 14967038111) (lf 14967038111)) (node (lf 3440925) (lf 111058056986674) (lf 3440925) (lf 3440925))) (node (node (lf 270365) (lf 7527082324569524437036) (lf 270365) (lf 270365)) (node (lf 1026937276964864197) (lf 909815645750247450) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1639378441399271468) (lf 7231871352502177021966) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3277139))) (node (node (node (lf 1006739467) (lf 9371783738148436525072) (lf 1006739467) (lf 1006739467)) (node (lf 61027123585063) (lf 9371846809433940754486) (lf 61027123585063) (lf 61027123585063)) (node (lf 14966972559) (lf 1157560360003092588) (lf 14966972559) (lf 14966972559)) (node (lf 16712130777) (lf 6125057707475405668378) (lf 16712130777) (lf 16712130777))) (node (node (lf 7674638256168252850312) (lf 7526983236581629083676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135801968320663) (lf 9298276023513268551766) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376087579) (lf 74774173073416) (lf 6376087579) (lf 6376087579)) (node (lf 3260675) (lf 9002920925262728740900) (lf 3260675) (lf 3260675))) (node (node (lf 102814874558611) (lf 9297942726354516951070) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341871) (lf 725164211931660302) (lf 8523341871) (lf 8523341871)) (node (lf 2105567) (lf 1062926485121548300) (lf 2105567) (lf 2105567)) (node (lf 3506473) (lf 9002920942854914785348) (lf 3506473) (lf 3506473))) (node (node (lf 125905692598437) (lf 1144030865128407084) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490495625) (lf 882795697723179044) (lf 13490495625) (lf 13490495625)) (node (lf 8523735119) (lf 882783599672721422) (lf 8523735119) (lf 8523735119)) (lf 3285391))) (node (node (node (lf 86321394720901) (lf 9372080975723843518480) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583703081) (lf 8043708259921224646714) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 8707493781512778776584) (lf 14027432081) (lf 14027432081)) (node (lf 138005018534075) (lf 9224119719063502241818) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 30238650327047) (lf 9371720694350722990108) (lf 30238650327047) (lf 30238650327047)) (node (lf 12416639129) (lf 17247879201) (lf 12416639129) (lf 12416639129)) (node (lf 1126020867820175514) (lf 9003074032256896827400) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3293453) (lf 91266847490086) (lf 3293453) (lf 3293453))) (node (node (lf 33537051025421) (lf 9150422816960100646942) (lf 33537051025421) (lf 33537051025421)) (node (lf 499761) (lf 1157562552718147598) (lf 499761) (lf 499761)) (node (lf 1876165) (lf 9003074034455920082956) (lf 1876165) (lf 1876165)) (node (lf 3440955) (lf 1126010965705211978) (lf 3440955) (lf 3440955))) (node (node (lf 100067236446375) (lf 8043699246124900122670) (lf 100067236446375) (lf 100067236446375)) (node (lf 120410416455883) (lf 882796797234806822) (lf 120410416455883) (lf 120410416455883)) (node (lf 204517485248629) (lf 9224470993237368012814) (lf 204517485248629) (lf 204517485248629)) (lf 3449251)))) (node (node (node (node (lf 2617319431) (lf 5829855753602429288464) (lf 2617319431) (lf 2617319431)) (node (lf 6789194545579406164104) (lf 9298276001523035996206) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912724082829) (lf 17247879218) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523817079) (lf 7231871356900223533078) (lf 8523817079) (lf 8523817079))) (node (node (lf 43433863553039) (lf 7379517368183718068248) (lf 43433863553039) (lf 43433863553039)) (node (lf 3557187621) (lf 9150548943038434689100) (lf 3557187621) (lf 3557187621)) (node (lf 7986667543) (lf 6125012661583527231496) (lf 7986667543) (lf 7986667543)) (node (lf 9445872513900345000124) (lf 1098962979259269146) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1677910025) (lf 9371783744745506291740) (lf 1677910025) (lf 1677910025)) (node (lf 16845856923) (lf 141296371875848) (lf 16845856923) (lf 16845856923)) (node (lf 6376087631) (lf 6124994649384040972300) (lf 6376087631) (lf 6376087631)) (node (lf 3408153) (lf 1107976775717994534) (lf 3408153) (lf 3408153))) (node (node (lf 86441664369572614550765582) (lf 9372026940224896368670) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 178125984563269) (lf 1107974029086474262) (lf 178125984563269) (lf 178125984563269)) (node (lf 136355549839560) (lf 9076491716680959082510) (lf 136355549839560) (lf 136355549839560)) (lf 3162443))) (node (node (node (lf 110510650499205) (lf 9371657637358869921808) (lf 110510650499205) (lf 110510650499205)) (node (lf 12684992677) (lf 9371873829932193398836) (lf 12684992677) (lf 12684992677)) (node (lf 8707854107422429315212) (lf 1157562556342026308) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140204310192311) (lf 882787997719232534) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 44531361898509) (lf 9150666008041444212760) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339772796951) (lf 1117012568583372890) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564368585) (lf 9224110701968642834440) (lf 14564368585) (lf 14564368585)) (node (lf 1056895) (lf 1062939679261081636) (lf 1056895) (lf 1056895))) (node (node (lf 50031738724379) (lf 9372026939125384740892) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 882794047046451212) (lf 12685058221) (lf 12685058221)) (node (lf 778333) (lf 9076536751577721241612) (lf 778333) (lf 778333)) (node (lf 3408159) (lf 129749754937394) (lf 3408159) (lf 3408159))) (node (node (lf 1319069) (lf 7527109346167288709164) (lf 1319069) (lf 1319069)) (node (lf 1026937276964839556) (lf 88521021702170) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 132507057627309) (lf 9002758783581515202574) (lf 132507057627309) (lf 132507057627309)) (lf 3318163))) (node (node (node (lf 5033287691) (lf 9371864802941729341456) (lf 5033287691) (lf 5033287691)) (node (lf 11879702671) (lf 9371864823832450269238) (lf 11879702671) (lf 11879702671)) (node (lf 5436448841) (lf 135250735710318) (lf 5436448841) (lf 5436448841)) (node (lf 69827377979483) (lf 8707601877799440515098) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 3557007385) (lf 8043492070646436053020) (lf 3557007385) (lf 3557007385)) (node (lf 1107986675685179542) (lf 9298239996915272777818) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 67626072629275) (lf 7453367386077380771848) (lf 67626072629275) (lf 67626072629275)) (node (lf 3350935) (lf 9003074047650059616292) (lf 3350935) (lf 3350935))) (node (node (lf 120407194820755) (lf 6863008537417445982238) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325103) (lf 141296774037518) (lf 12819325103) (lf 12819325103)) (node (lf 2105565) (lf 1125976880844259340) (lf 2105565) (lf 2105565)) (node (lf 3457325) (lf 9003074065242245660740) (lf 3457325) (lf 3457325))) (node (node (lf 810742502202318980) (lf 9298239971626505338924) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1646729) (lf 1062939682818326564) (lf 1646729) (lf 1646729)) (node (lf 62129856946225) (lf 8707773007988211138574) (lf 62129856946225) (lf 62129856946225)) (lf 3457393))) (node (node (node (lf 112711552868493) (lf 9297861658262689251352) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702673) (lf 9298140900131284402234) (lf 11879702673) (lf 11879702673)) (node (lf 22683533398) (lf 6051171642093026263048) (lf 22683533398) (lf 22683533398)) (node (lf 1135045111048782010) (lf 84669777723418) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10256777044239291965446) (lf 7527082315773431414812) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416524441) (lf 137449759055994) (lf 12416524441) (lf 12416524441)) (node (lf 8389369947) (lf 1107960283043577864) (lf 8389369947) (lf 8389369947)) (node (lf 3375377) (lf 7453367402570055188518) (lf 3375377) (lf 3375377))) (node (node (lf 121508719730843) (lf 954875281792401438) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564857) (lf 747686058896179222) (lf 1564857) (lf 1564857)) (node (lf 15906676901) (lf 1125976880844750860) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 1099008059236008044) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 8855364992568851546158) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 1062940782329954342) (lf 1679437) (lf 1679437)) (node (lf 136905641320629) (lf 693636809342795798) (lf 136905641320629) (lf 136905641320629)) (lf 3187075))))) (node (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 101716168335525) (lf 1135023666007867438) (lf 101716168335525) (lf 101716168335525)) (node (lf 42336231399437) (lf 1157559255793827878) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104933028021) (lf 9224065673668950442006) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 774704907479523460) (lf 7526983234382605828120) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879653521) (lf 9371864833728054919240) (lf 11879653521) (lf 11879653521)) (node (lf 134705007206597) (lf 8707502788712033533960) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329366109) (lf 8707745992987516633114) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 118209782161559) (lf 7896026204447548293148) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638576115739) (lf 1157507576733286408) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832853205) (lf 5682236762817187397644) (lf 14832853205) (lf 14832853205)) (node (lf 3522833) (lf 9224254833649393369126) (lf 3522833) (lf 3522833))) (node (node (lf 1302559) (lf 8043708244528061857822) (lf 1302559) (lf 1302559)) (node (lf 1548465) (lf 882794047717539862) (lf 1548465) (lf 1548465)) (node (lf 909351) (lf 7453160223793056235534) (lf 909351) (lf 909351)) (lf 3506497))) (node (node (node (lf 13745036271623) (lf 5829873768000938803216) (lf 13745036271623) (lf 13745036271623)) (node (lf 1523886) (lf 9371765743541136310324) (lf 1523886) (lf 1523886)) (node (lf 121509793849485) (lf 141304022384690) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528440148023) (lf 9076545764274534137878) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 81605370723245044522893318) (lf 8043618169236979400728) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 7852171301) (lf 9150666036628746534988) (lf 7852171301) (lf 7852171301)) (node (lf 16577650839) (lf 9002704737087451774984) (lf 16577650839) (lf 16577650839)) (node (lf 69827243663455) (lf 9224480007033692536858) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 828750302635278472) (lf 9298077833243826683932) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124061) (lf 1157562552315494408) (lf 4094124061) (lf 4094124061)) (node (lf 8523604047) (lf 6125012663782550487052) (lf 8523604047) (lf 8523604047)) (node (lf 3195163) (lf 909834881834975282) (lf 3195163) (lf 3195163))) (node (node (lf 122606218076303) (lf 9371765736944066543656) (lf 122606218076303) (lf 122606218076303)) (node (lf 125907840344261) (lf 1157515274522755098) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941613) (lf 7453223274187839537166) (lf 1941613) (lf 1941613)) (lf 3391821))) (node (node (node (lf 110512261177481) (lf 6715425569931664982032) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906218125) (lf 1144030865665278004) (lf 15906218125) (lf 15906218125)) (node (lf 61028197556239) (lf 1157559258209747018) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144050111280234678) (lf 9076707893861119770646) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 82209907429036952849055752) (lf 6198817663272125448220) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424633258007) (lf 1135043459767304312) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711884953) (lf 747672312316477448) (lf 16711884953) (lf 16711884953)) (node (lf 2105597) (lf 7453367401470543560740) (lf 2105597) (lf 2105597))) (node (node (lf 10404224882845128286218) (lf 8043537107742221467678) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16980091037) (lf 141296640311308) (lf 16980091037) (lf 16980091037)) (node (lf 1056857) (lf 8707610877302113878028) (lf 1056857) (lf 1056857)) (node (lf 3227941) (lf 135247849963570) (lf 3227941) (lf 3227941))) (node (node (lf 1315079681447624741) (lf 9150503889449974857772) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1753294) (lf 1157560354500165658) (lf 1753294) (lf 1753294)) (node (lf 1135039063399366828) (lf 1062927584633176078) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3490145))) (node (node (node (lf 42333143965709) (lf 1144030863249358864) (lf 42333143965709) (lf 42333143965709)) (node (lf 855780697969049742) (lf 9372026953419035902006) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965201) (lf 1126035157578367094) (lf 7583965201) (lf 7583965201)) (node (lf 1702429936633724986) (lf 747682203894595610) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1237015) (lf 6862945485923151052828) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 9298276037806919712880) (lf 3825639449) (lf 3825639449)) (node (lf 122610245001371) (lf 9224254817156718952456) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 1125990074984284196) (lf 3547567) (lf 3547567))) (node (node (lf 981886983952629915) (lf 7379535385880762466334) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325175) (lf 1157554856136638478) (lf 17114325175) (lf 17114325175)) (node (lf 2105553) (lf 9076680866765797359628) (lf 2105553) (lf 2105553)) (node (lf 3277107) (lf 9076897070334237114436) (lf 3277107) (lf 3277107))) (node (node (lf 1368103) (lf 9371756733043346669614) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 1157559255659610148) (lf 50033081294923) (lf 50033081294923)) (node (lf 1153054011597390000) (lf 1062927584767868942) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3277173)))) (node (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335497) (lf 8855419035764380090414) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625468997) (lf 107762944606258) (lf 59929625468997) (lf 59929625468997)) (node (lf 9298276040563618513108) (lf 7453223278585886048278) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 918828892453707908) (lf 6715371531134182948888) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 168228903354419) (lf 8855365009061525962828) (lf 168228903354419) (lf 168228903354419)) (node (lf 134154915848388) (lf 5682272789415183171592) (lf 134154915848388) (lf 134154915848388)) (node (lf 114852675792889672658288700) (lf 9224254827052323602458) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 118209782210711) (lf 7527109337371195686940) (lf 118209782210711) (lf 118209782210711)) (node (lf 11585104751533025091610) (lf 88519813251080) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832804045) (lf 7231763265011608305676) (lf 14832804045) (lf 14832804045)) (node (lf 3293461) (lf 9076707902657212792870) (lf 3293461) (lf 3293461))) (node (node (lf 34636696870927) (lf 1135023664934125598) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515681) (lf 1157536164975558678) (lf 1515681) (lf 1515681)) (node (lf 16711983305) (lf 6051225688587089690638) (lf 16711983305) (lf 16711983305)) (lf 3195205))) (node (node (node (lf 40133852274697) (lf 9371648630159615164432) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403915789) (lf 954873084245508148) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 107762944950340) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905775538391) (lf 1062931982679687190) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 95668115996815) (lf 9298077831044803428376) (lf 95668115996815) (lf 95668115996815)) (node (lf 103366442524836) (lf 9372062994310682837068) (lf 103366442524836) (lf 103366442524836)) (node (lf 8120901705) (lf 738665109035188232) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711704186097745982) (lf 8707610890496253411364) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 972878685320454280) (lf 1144030864054665244) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094009373) (lf 725164211797442572) (lf 4094009373) (lf 4094009373)) (node (lf 14967070879) (lf 6125057699778824273932) (lf 14967070879) (lf 14967070879)) (node (lf 3326235) (lf 1107993268392067122) (lf 3326235) (lf 3326235))) (node (node (lf 8191210140627843072142) (lf 9371864816135868874792) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377247941) (lf 141297579343898) (lf 125908377247941) (lf 125908377247941)) (node (lf 68726792233005) (lf 9076536752677232869390) (lf 68726792233005) (lf 68726792233005)) (lf 3162451))) (node (node (node (lf 900812294115631236) (lf 9371765723749927010320) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8707709976289488437388) (lf 9372026952319524274228) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448463) (lf 141303082762348) (lf 14027448463) (lf 14027448463)) (node (lf 13872528070710125068344) (lf 1098960780236013590) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 6493974569610265067656) (lf 6715326497336932417564) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 135802102669479) (lf 9150666042126304673878) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626206978123) (lf 882780298319118344) (lf 67626206978123) (lf 67626206978123)) (node (lf 3187075) (lf 9224254832549881741348) (lf 3187075) (lf 3187075))) (node (node (lf 87421711769747) (lf 7600842271570151194654) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341791) (lf 1157562552583929868) (lf 4228341791) (lf 4228341791)) (node (lf 1827037) (lf 9224119711366920847372) (lf 1827037) (lf 1827037)) (node (lf 3211559) (lf 1126035154961088562) (lf 3211559) (lf 3211559))) (node (node (lf 160532187676709) (lf 981901278542774316) (lf 160532187676709) (lf 160532187676709)) (node (lf 14027399365) (lf 1157516374705487908) (lf 14027399365) (lf 14027399365)) (node (lf 7584210991) (lf 1125977980355887118) (lf 7584210991) (lf 7584210991)) (lf 3260781))) (node (node (node (lf 9887797112474236461066) (lf 9150666003643397701648) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3288702993) (lf 8043699252721969889338) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 6124949611188743929864) (lf 14027448465) (lf 14027448465)) (node (lf 139105067229371) (lf 747682207921127450) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 30238247673863) (lf 8043555121041219354652) (lf 30238247673863) (lf 30238247673863)) (node (lf 8120639513) (lf 141296371245064) (lf 8120639513) (lf 8120639513)) (node (lf 999920078253801626) (lf 9076707886164538376200) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326217) (lf 882796790993535014) (lf 3326217) (lf 3326217))) (node (node (lf 1946378253) (lf 7896044219945569435678) (lf 1946378253) (lf 1946378253)) (node (lf 516153) (lf 1107974028549603342) (lf 516153) (lf 516153)) (node (lf 1982692) (lf 9076707888363561631756) (lf 1982692) (lf 1982692)) (node (lf 3359031) (lf 9224434997425697816650) (lf 3359031) (lf 3359031))) (node (node (lf 3691307015) (lf 9150404811357684154414) (lf 3691307015) (lf 3691307015)) (node (lf 1486230763086635018) (lf 1157562554194542628) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 137455464251635) (lf 1107963581578461198) (lf 137455464251635) (lf 137455464251635)) (lf 3375481)))) (node (node (node (node (lf 882795696314450053) (lf 3473791) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12416524453) (lf 9150666020136072118318) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114897932) (lf 129753177489458) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298262528114529304756) (lf 9076536757075279380502) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 17043571204103) (lf 6715425574329711493144) (lf 17043571204103) (lf 17043571204103)) (node (lf 3825639475) (lf 1117009269511618636) (lf 3825639475) (lf 3825639475)) (node (lf 7986683991) (lf 7231799291609604079624) (lf 7986683991) (lf 7986683991)) (node (lf 139104664527069) (lf 1062934181837635610) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 963870386419859607) (lf 8855274910680699322396) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325083) (lf 1062938031873163272) (lf 12819325083) (lf 12819325083)) (node (lf 14832738461) (lf 9002650696090946486284) (lf 14832738461) (lf 14832738461)) (node (lf 3293463) (lf 9076861025044543668262) (lf 3293463) (lf 3293463))) (node (node (lf 86441664234464075638292494) (lf 9298140884738121613342) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2105505) (lf 141297311399958) (lf 2105505) (lf 2105505)) (node (lf 16712081577) (lf 8707556835206096961550) (lf 16712081577) (lf 16712081577)) (lf 3342661))) (node (node (node (lf 9740205152083120300038) (lf 8855148803294062952464) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11879686309) (lf 9298077846437966217268) (lf 11879686309) (lf 11879686309)) (node (lf 8117504253868195217548) (lf 1107993271278157892) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905775308983) (lf 1125982378402398230) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1187857) (lf 1135023664531472408) (lf 1187857) (lf 1187857)) (node (lf 134153036538020) (lf 9371927887421373104206) (lf 134153036538020) (lf 134153036538020)) (node (lf 14564384969) (lf 738665113061720072) (lf 14564384969) (lf 14564384969)) (node (lf 1153061709118423230) (lf 9224119724561060380708) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 50029859676187) (lf 9150566931048665137180) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107373) (lf 747686058225090572) (lf 12685107373) (lf 12685107373)) (node (lf 17114587343) (lf 8707601870102859120652) (lf 17114587343) (lf 17114587343)) (node (lf 3473693) (lf 1098989367538040882) (lf 3473693) (lf 3473693))) (node (node (lf 270361) (lf 954862088592195628) (lf 270361) (lf 270361)) (node (lf 954875284611965060) (lf 1157536165243994138) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 139104396091621) (lf 7453232281387094294542) (lf 139104396091621) (lf 139104396091621)) (lf 3293523))) (node (node (node (lf 1812045835) (lf 8043681215233716191248) (lf 1812045835) (lf 1812045835)) (node (lf 61026049777679) (lf 954875283403014198) (lf 61026049777679) (lf 61026049777679)) (node (lf 999913480378728590) (lf 1126029660020228204) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16712114393) (lf 738675004639838234) (lf 16712114393) (lf 16712114393))) (node (node (lf 7674638256168252833928) (lf 7600770212876601507868) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 855785096552431766) (lf 9372062999808240975958) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8255135819) (lf 1098953083654127624) (lf 8255135819) (lf 8255135819)) (node (lf 3293443) (lf 9076707901557701165092) (lf 3293443) (lf 3293443))) (node (node (lf 120407060603027) (lf 6862999530218191224862) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341855) (lf 738678859104550926) (lf 8523341855) (lf 8523341855)) (node (lf 1826977) (lf 76973196328972) (lf 1826977) (lf 1826977)) (node (lf 3522857) (lf 9076707919149887209540) (lf 3522857) (lf 3522857))) (node (node (lf 99517145063557) (lf 9371909854331165917228) (lf 99517145063557) (lf 99517145063557)) (node (lf 1712329) (lf 1157532867380150308) (lf 1712329) (lf 1712329)) (node (lf 8523735087) (lf 9002893891570336563214) (lf 8523735087) (lf 8523735087)) (lf 3375473))) (node (node (node (lf 95117487743109) (lf 5829873772398985314328) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583703057) (lf 981901279482298426) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 630578722004631560) (lf 16174948553) (lf 16174948553)) (node (lf 1144052860663513306) (lf 882790193923768346) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 47832447049751) (lf 954858788983521308) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622839) (lf 134151224172660) (lf 16711622839) (lf 16711622839)) (node (lf 1126021967331803290) (lf 9076861008551869251592) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326221) (lf 1098969576328544294) (lf 3326221) (lf 3326221))) (node (node (lf 51129237069837) (lf 9297996769550045495326) (lf 51129237069837) (lf 51129237069837)) (node (lf 466993) (lf 725164212468531222) (lf 466993) (lf 466993)) (node (lf 1876133) (lf 9076861010750892507148) (lf 1876133) (lf 1876133)) (node (lf 3506491) (lf 9076897073632771997770) (lf 3506491) (lf 3506491))) (node (node (lf 11678318759) (lf 8855355985369596788782) (lf 11678318759) (lf 11678318759)) (node (lf 13826097355) (lf 1157532867514368038) (lf 13826097355) (lf 13826097355)) (node (lf 204517216788532) (lf 9224480000436622770190) (lf 204517216788532) (lf 204517216788532)) (lf 3473785)))) (node (node (node (node (lf 1543626759) (lf 954846693550129168) (lf 1543626759) (lf 1543626759)) (node (lf 12550791341) (lf 9372062977818008420398) (lf 12550791341) (lf 12550791341)) (node (lf 121509793849541) (lf 134151224066098) (lf 121509793849541) (lf 121509793849541)) (node (lf 69827109511255) (lf 7453232285785140805654) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 43433863667727) (lf 7527091320773662916632) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987412517) (lf 9298122895628379537484) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104422856315822102) (lf 693629112761401352) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 9445872513899808129212) (lf 1107970178648227866) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3825410071) (lf 8043681221830785957916) (lf 3825410071) (lf 3825410071)) (node (lf 1126004373065261210) (lf 1098966828892192776) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8523604059) (lf 7231799293808627335180) (lf 8523604059) (lf 8523604059)) (node (lf 3424537) (lf 1125991174495911974) (lf 3424537) (lf 3424537))) (node (node (lf 87421577519247) (lf 9372080983420424912926) (lf 87421577519247) (lf 87421577519247)) (node (lf 178125984563269) (lf 1157560354231730198) (lf 178125984563269) (lf 178125984563269)) (node (lf 136355549839528) (lf 9224065669270903930894) (lf 136355549839528) (lf 136355549839528)) (lf 3244363))) (node (node (node (lf 92919001325701) (lf 6715371526736136437776) (lf 92919001325701) (lf 92919001325701)) (node (lf 11611185293) (lf 981901279079645236) (lf 11611185293) (lf 11611185293)) (node (lf 8707854109071898083468) (lf 1157554860163170378) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144050661371822294) (lf 9002893895968383074326) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 26939175854089) (lf 9372026936926361485336) (lf 26939175854089) (lf 26939175854089)) (node (lf 34638307680295) (lf 1135026967092887642) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885013) (lf 747672308289945608) (lf 16711885013) (lf 16711885013)) (node (lf 1056893) (lf 90167335862308) (lf 1056893) (lf 1056893))) (node (node (lf 32437673615371) (lf 9372062967922403770396) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685058205) (lf 1157532865769537548) (lf 12685058205) (lf 12685058205)) (node (lf 778329) (lf 9224110704167666089996) (lf 778329) (lf 778329)) (node (lf 3440927) (lf 1099008059235991602) (lf 3440927) (lf 3440927))) (node (node (lf 1319065) (lf 8043618180232095678508) (lf 1319065) (lf 1319065)) (node (lf 14430101705) (lf 141297579835418) (lf 14430101705) (lf 14430101705)) (node (lf 139104127590605) (lf 9076545759876487626766) (lf 139104127590605) (lf 139104127590605)) (lf 3375457))) (node (node (node (lf 5033385995) (lf 8043708236831480463376) (lf 5033385995) (lf 5033385995)) (node (lf 12819226791) (lf 7896134305132256542774) (lf 12819226791) (lf 12819226791)) (node (lf 7583965261) (lf 141303753916526) (lf 7583965261) (lf 7583965261)) (node (lf 69827377979451) (lf 738675008666370074) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 151736094523416) (lf 8855148809891132719132) (lf 151736094523416) (lf 151736094523416)) (node (lf 9076653869361651826838) (lf 9372026973210245202010) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139083) (lf 8707745983091911983112) (lf 138003542139083) (lf 138003542139083)) (node (lf 3416479) (lf 9076861023945032040484) (lf 3416479) (lf 3416479))) (node (node (lf 120409073901723) (lf 7527091324072197799966) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 882794047180668942) (lf 12819325087) (lf 12819325087)) (node (lf 1810593) (lf 7453367388276404027404) (lf 1810593) (lf 1810593)) (node (lf 3506477) (lf 9224434994127162933316) (lf 3506477) (lf 3506477))) (node (node (lf 1026919682631073957) (lf 9372026947921477763116) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14027399365) (lf 1157554857613033508) (lf 14027399365) (lf 14027399365)) (node (lf 111225898279995991998988336) (lf 909805197436993550) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3482023))) (node (node (node (lf 95118293049477) (lf 9371648634557661675544) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686383) (lf 9371927876426256826426) (lf 16174686383) (lf 16174686383)) (node (lf 2768982) (lf 6124958618387998687240) (lf 2768982) (lf 2768982)) (node (lf 1144052310303523002) (lf 1098962979258777626) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 87421443301523) (lf 954862087518453788) (lf 87421443301523) (lf 87421443301523)) (node (lf 16711622825) (lf 725156514947497992) (lf 16711622825) (lf 16711622825)) (node (lf 6241869853) (lf 1125974681821495304) (lf 6241869853) (lf 6241869853)) (node (lf 3408145) (lf 8707745999584586399782) (lf 3408145) (lf 3408145))) (node (node (lf 846764701413228684) (lf 8043699237328807100446) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564849) (lf 1157516373765963798) (lf 1564849) (lf 1564849)) (node (lf 16443547845) (lf 6051207674188580175886) (lf 16443547845) (lf 16443547845)) (node (lf 3375425) (lf 1108015258624966764) (lf 3375425) (lf 3375425))) (node (node (lf 22542605918217) (lf 9150512897748741242926) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 1157554857747251238) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104664576213) (lf 7231817313704694988822) (lf 139104664576213) (lf 139104664576213)) (lf 3219847))))) (node (node (node (node (node (lf 1196164) (lf 3416479) (lf 1196164) (lf 1196164)) (node (lf 92919941079177) (lf 1144030865262624814) (lf 92919941079177) (lf 92919941079177)) (node (lf 59929625469003) (lf 1107976778603741222) (lf 59929625469003) (lf 59929625469003)) (node (lf 136905641074869) (lf 6125057705276382412822) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 918820095555379332) (lf 7600770210677578252312) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174686377) (lf 9372026963314640552008) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269854716100) (lf 639585921259388936) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727329366077) (lf 882790196742488090) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 100615985488019) (lf 8043600157037493141532) (lf 100615985488019) (lf 100615985488019)) (node (lf 67624193450035) (lf 725164211529007112) (lf 67624193450035) (lf 67624193450035)) (node (lf 14832853197) (lf 6051171644292049518604) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 8707773021182350671910) (lf 3178773) (lf 3178773))) (node (node (lf 17044242358287) (lf 8855364983772758523934) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548449) (lf 882787998994300950) (lf 1548449) (lf 1548449)) (node (lf 974887) (lf 8707538820807587446798) (lf 974887) (lf 974887)) (lf 3522881))) (node (node (node (lf 22541666164743) (lf 6862891436130552741904) (lf 22541666164743) (lf 22541666164743)) (node (lf 1417261) (lf 7600896326860307644468) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 909834887673495620) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523800663) (lf 9224119716864478986262) (lf 8523800663) (lf 8523800663))) (node (node (lf 113810124972175) (lf 954875281389748248) (lf 113810124972175) (lf 113810124972175)) (node (lf 93091568025198314593337380) (lf 9298239989218691383372) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568621101206) (lf 9076491713382424199176) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 69827243663423) (lf 747687701452734500) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 972865490711134344) (lf 9371864809538799108124) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8389107771) (lf 725157614727577612) (lf 8389107771) (lf 8389107771)) (node (lf 8523603999) (lf 693631311784656908) (lf 8523603999) (lf 8523603999)) (node (lf 3244315) (lf 1062957271447273522) (lf 3244315) (lf 3244315))) (node (node (lf 8191075032088930599054) (lf 8043618178033072422952) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 112713432342661) (lf 747686059164614682) (lf 112713432342661) (lf 112713432342661)) (node (lf 68727060930637) (lf 8707601871202370748430) (lf 68727060930637) (lf 68727060930637)) (lf 3457357))) (node (node (node (lf 110512261243017) (lf 954862086713147408) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390243469) (lf 9150566944242804670516) (lf 97318390243469) (lf 97318390243469)) (node (lf 61029271330831) (lf 1107996569813041226) (lf 61029271330831) (lf 61029271330831)) (node (lf 2039929) (lf 9224281846451064619030) (lf 2039929) (lf 2039929))) (node (node (lf 79724190736521) (lf 6346391615862070296604) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633159703) (lf 1144050659022061688) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 9002758780282980319240) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 882795694300626980) (lf 2105593) (lf 2105593))) (node (node (lf 10404368998033204142090) (lf 6862963501421172195358) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 9298010295745849426076) (lf 1098966829160628236) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 729121) (lf 747674511339733004) (lf 729121) (lf 729121)) (node (lf 3260709) (lf 137447141654578) (lf 3260709) (lf 3260709))) (node (node (lf 1315079681447624741) (lf 9298077842039919706156) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1646665) (lf 1125988427864424474) (lf 1646665) (lf 1646665)) (node (lf 1135039063399170220) (lf 78072707956750) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3514795))) (node (node (node (lf 42334217707533) (lf 9150566924451595370512) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719377) (lf 9372062982216054931510) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 1157562559697469558) (lf 14027448525) (lf 14027448525)) (node (lf 140204713140467) (lf 7231871359099246788634) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 17044108140551) (lf 8043537106642709839900) (lf 17044108140551) (lf 17044108140551)) (node (lf 8120639541) (lf 9372063014101892137072) (lf 8120639541) (lf 8120639541)) (node (lf 138003676356763) (lf 8707773004689676255240) (lf 138003676356763) (lf 138003676356763)) (node (lf 3383707) (lf 9076897052742051069988) (lf 3383707) (lf 3383707))) (node (node (lf 981886983818403986) (lf 7527109338470707314718) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819226783) (lf 88520216395790) (lf 12819226783) (lf 12819226783)) (node (lf 1712289) (lf 9224254819355742208012) (lf 1712289) (lf 1712289)) (node (lf 3309875) (lf 1062960570116702282) (lf 3309875) (lf 3309875))) (node (node (lf 30239321546759) (lf 7600878309163263246382) (lf 30239321546759) (lf 30239321546759)) (node (lf 50032947060747) (lf 1107975679092113444) (lf 50032947060747) (lf 50032947060747)) (node (lf 16577896691) (lf 9003074035555431710734) (lf 16577896691) (lf 16577896691)) (lf 3309941)))) (node (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 12416524455) (lf 9150566940944269787182) (lf 12416524455) (lf 12416524455)) (node (lf 59928551661581) (lf 141300398063666) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298276040563618513076) (lf 8707601875600417259542) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7527046286980976582788) (lf 7527046284777389129752) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 168229171789875) (lf 9298086866831360507980) (lf 168229171789875) (lf 168229171789875)) (node (lf 134155184283844) (lf 6051207670890045292552) (lf 134155184283844) (lf 134155184283844)) (node (lf 114852675792889672121417788) (lf 909811794506760218) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 819742003801809042) (lf 954865386053386268) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12685107355) (lf 882794046778015752) (lf 12685107355) (lf 12685107355)) (node (lf 16980353237) (lf 7453124193896525578252) (lf 16980353237) (lf 16980353237)) (node (lf 3326229) (lf 9224281855247157641254) (lf 3326229) (lf 3326229))) (node (node (lf 52228882915343) (lf 8043744273325080887326) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105529) (lf 1062938032812687382) (lf 2105529) (lf 2105529)) (node (lf 16711983273) (lf 6125012664882062114830) (lf 16711983273) (lf 16711983273)) (lf 3227973))) (node (node (node (lf 40134926016521) (lf 6346391609265000529936) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068316686594672459788) (lf 954875283268796468) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130305886822541) (lf 141300398407748) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905775538359) (lf 82470754467862) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 113260302041231) (lf 9371864807339775852568) (lf 113260302041231) (lf 113260302041231)) (node (lf 1098981675520925860) (lf 9372081008709192351820) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973286937) (lf 7231862342004387381256) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711701987074490430) (lf 747687705479266340) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1269787) (lf 8043744272225569259548) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 1157509776025010188) (lf 8389107757) (lf 8389107757)) (node (lf 14967038159) (lf 738667308058443788) (lf 14967038159) (lf 14967038159)) (node (lf 3375389) (lf 1126007667169984562) (lf 3375389) (lf 3375389))) (node (node (lf 1318945) (lf 9372026945722454507560) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 882794047985975322) (lf 117111747289221) (lf 117111747289221)) (node (lf 1639378441600868396) (lf 9224110705267177717774) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3195219))) (node (node (node (lf 900812294652502148) (lf 8043618164838932889616) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1433647) (lf 9372080995515052818484) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 1157559260491448428) (lf 14966972619) (lf 14966972619)) (node (lf 16712130805) (lf 1107967979624972310) (lf 16712130805) (lf 16712130805))) (node (node (lf 7674566190327676371080) (lf 6862900449926877265948) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 105015642742935) (lf 9298239994716249522262) (lf 105015642742935) (lf 105015642742935)) (node (lf 67626206978075) (lf 909801896485994504) (lf 67626206978075) (lf 67626206978075)) (node (lf 3195139) (lf 8707773020082839044132) (lf 3195139) (lf 3195139))) (node (node (lf 102815008792731) (lf 8855220868584682405918) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 725162012908371982) (lf 8523341883) (lf 8523341883)) (node (lf 1827033) (lf 882782497342373900) (lf 1827033) (lf 1827033)) (node (lf 3326247) (lf 8707773037675025088580) (lf 3326247) (lf 3326247))) (node (node (lf 99517413531813) (lf 1117009267364134956) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270277) (lf 90170758414372) (lf 14564270277) (lf 14564270277)) (node (lf 69826572574799) (lf 7453367389375915655182) (lf 69826572574799) (lf 69826572574799)) (lf 3309933))) (node (node (node (lf 9887797121270329483274) (lf 9372026932528314974224) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7583703085) (lf 9298077849736501100602) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 630578717978099720) (lf 14027432137) (lf 14027432137)) (node (lf 139105067032763) (lf 9002758790178584969242) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 47830433718279) (lf 8855211860285916020764) (lf 47830433718279) (lf 47830433718279)) (node (lf 12416639157) (lf 88520082333708) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967399051418) (lf 9224281838754483224584) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3178765) (lf 909818389160411174) (lf 3178765) (lf 3178765))) (node (node (lf 4093878299) (lf 8043618172535514284062) (lf 4093878299) (lf 4093878299)) (node (lf 516145) (lf 1157560353694859278) (lf 516145) (lf 516145)) (node (lf 1941733) (lf 9224281840953506480140) (lf 1941733) (lf 1941733)) (node (lf 3506487) (lf 1098989367538335818) (lf 3506487) (lf 3506487))) (node (node (lf 10846928735012546469894) (lf 9297978763947629002798) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1486237360156401674) (lf 91270270042150) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 2007157) (lf 1125977980356378638) (lf 2007157) (lf 2007157)) (lf 3408249)))) (node (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (node (lf 11342749833) (lf 9298239972726016966702) (lf 11342749833) (lf 11342749833)) (node (lf 114912724082885) (lf 141303082745906) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298276040562678857908) (lf 9224110709665224228886) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 25840603766799) (lf 954862087250018328) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094074931) (lf 1135023668021133388) (lf 4094074931) (lf 4094074931)) (node (lf 5973401623) (lf 9224047651573859532808) (lf 5973401623) (lf 5973401623)) (node (lf 139104664527037) (lf 9003074042152501477402) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 963870386419851410) (lf 9150422815860589019164) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16845889723) (lf 1157554855733985288) (lf 16845889723) (lf 16845889723)) (node (lf 16980353181) (lf 9076437672385918910476) (lf 16980353181) (lf 16980353181)) (node (lf 3326231) (lf 9224434977634488516646) (lf 3326231) (lf 3326231))) (node (node (lf 86441664369572614550798358) (lf 9371927861033094037534) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9445588753034933305504) (lf 1098966829831716886) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16174882985) (lf 693632415322816526) (lf 16174882985) (lf 16174882985)) (lf 3424585))) (node (node (node (lf 9740205152083657170950) (lf 9150296708473952649232) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879686285) (lf 9371864822732938641460) (lf 11879686285) (lf 11879686285)) (node (lf 8707800064226900869260) (lf 1157560357318737988) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140204310421719) (lf 7453367393773962166294) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9346855575561) (lf 1144030863786229784) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098981675520925860) (lf 9298239990318203011150) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16711885015) (lf 9002749773083725561864) (lf 16711885015) (lf 16711885015)) (node (lf 1153061708849987774) (lf 882795691481907236) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 32437539397643) (lf 9298140883638609985564) (lf 32437539397643) (lf 32437539397643)) (node (lf 12685107357) (lf 1157516373094875148) (lf 12685107357) (lf 12685107357)) (node (lf 14966972575) (lf 738667312084975628) (lf 14966972575) (lf 14966972575)) (node (lf 3490077) (lf 1107996566926999602) (lf 3490077) (lf 3490077))) (node (node (lf 270353) (lf 8855247897879028072492) (lf 270353) (lf 270353)) (node (lf 1026932878649892996) (lf 1062938033081122842) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 139104396091597) (lf 8707610878401625505806) (lf 139104396091597) (lf 139104396091597)) (lf 3342675))) (node (node (node (lf 5033271307) (lf 7896125277042280857616) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567662002214) (lf 7896125297933001785398) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7583965263) (lf 1157562559026380908) (lf 7583965263) (lf 7583965263)) (node (lf 9445854497302812229816) (lf 7231862351899992031258) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10403111059) (lf 954849992890368028) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974287311014) (lf 9372081014206750490710) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6107521051) (lf 1107960283043086344) (lf 6107521051) (lf 6107521051)) (node (lf 3318163) (lf 9224281854147646013476) (lf 3318163) (lf 3318163))) (node (node (lf 120409073885339) (lf 954862087652671518) (lf 120409073885339) (lf 120409073885339)) (node (lf 96114251522628260181950494) (lf 747686058359308302) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1810649) (lf 1098955282677383180) (lf 1810649) (lf 1810649)) (node (lf 3375405) (lf 9224281871739832057924) (lf 3375405) (lf 3375405))) (node (node (lf 99517413499013) (lf 8855419034664868462636) (lf 99517413499013) (lf 99517413499013)) (node (lf 1777865) (lf 909817295487451172) (lf 1777865) (lf 1777865)) (node (lf 1974385) (lf 9076680867865308987406) (lf 1974385) (lf 1974385)) (lf 3408241))) (node (node (node (lf 95118293082253) (lf 6862891440528599253016) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702701) (lf 8855419042361449857082) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 5534662808028219293704) (lf 14027399313) (lf 14027399313)) (node (lf 1144052860663513274) (lf 909811792090644506) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 10256632915856673923078) (lf 8043564128240474112028) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12416622761) (lf 141303753916449) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 9224434961141814099976) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 1107976775717503014) (lf 3211535) (lf 3211535))) (node (node (lf 85837127663781805736280076) (lf 9371783745845017919518) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788214909369626001440) (lf 738678859641421846) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16443613413) (lf 1098955282677874700) (lf 16443613413) (lf 16443613413)) (node (lf 3522875) (lf 9224471026222716846154) (lf 3522875) (lf 3522875))) (node (node (lf 12215189671) (lf 9298077843139431333934) (lf 12215189671) (lf 12215189671)) (node (lf 14631403723) (lf 909818394999078950) (lf 14631403723) (lf 14631403723)) (node (lf 204517485223988) (lf 6051225692985136201750) (lf 204517485223988) (lf 204517485223988)) (lf 3506553)))) (node (node (node (node (lf 2617368583) (lf 8855121781696298680336) (lf 2617368583) (lf 2617368583)) (node (lf 12483674284) (lf 9372080992216517935150) (lf 12483674284) (lf 12483674284)) (node (lf 130305886871749) (lf 141303619682354) (lf 130305886871749) (lf 130305886871749)) (node (lf 69827109511223) (lf 8707610882799672016918) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 81604190059559036492267526) (lf 954863186761662488) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7852171315) (lf 8855419052257054507084) (lf 7852171315) (lf 7852171315)) (node (lf 16577667287) (lf 7231817306008113594376) (lf 16577667287) (lf 16577667287)) (node (lf 9445872510601273245884) (lf 1125984577426145306) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 5972893719) (lf 954875281658183708) (lf 5972893719) (lf 5972893719)) (node (lf 1548349) (lf 1107974028146950152) (lf 1548349) (lf 1548349)) (node (lf 6376087583) (lf 8707538819708075819020) (lf 6376087583) (lf 6376087583)) (node (lf 3473689) (lf 9076897053841562697766) (lf 3473689) (lf 3473689))) (node (node (lf 105014032031895) (lf 954862088323760168) (lf 105014032031895) (lf 105014032031895)) (node (lf 21743861829) (lf 1125988427595989014) (lf 21743861829) (lf 21743861829)) (node (lf 131956697792680) (lf 6125057700878335901710) (lf 131956697792680) (lf 131956697792680)) (lf 3260747))) (node (node (node (lf 110511187370117) (lf 9371720687753653223440) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906218149) (lf 1080980470881976372) (lf 15906218149) (lf 15906218149)) (node (lf 1695823) (lf 111061479833674) (lf 1695823) (lf 1695823)) (node (lf 1144050661371822262) (lf 9224254824853300346902) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 82208726765350394861289480) (lf 9298275989428408090648) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 34638307680279) (lf 1117024663211278448) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564368537) (lf 7231871349203642138632) (lf 14564368537) (lf 14564368537)) (node (lf 1056889) (lf 1098968476816916516) (lf 1056889) (lf 1056889))) (node (node (lf 50029859659787) (lf 9372080982320913285148) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091061) (lf 909815644810723340) (lf 16980091061) (lf 16980091061)) (node (lf 761945) (lf 747674507313201164) (lf 761945) (lf 761945)) (node (lf 3490079) (lf 1108015258624950322) (lf 3490079) (lf 3490079))) (node (node (lf 1319057) (lf 7600977387255553949740) (lf 1319057) (lf 1319057)) (node (lf 14362984648) (lf 1098966830100152346) (lf 14362984648) (lf 14362984648)) (node (lf 139104127590573) (lf 9224119712466432475150) (lf 139104127590573) (lf 139104127590573)) (lf 3408225))) (node (node (node (lf 1155085) (lf 9150512881256066826256) (lf 1155085) (lf 1155085)) (node (lf 11745419407) (lf 1144030865799495734) (lf 11745419407) (lf 11745419407)) (node (lf 5436448785) (lf 141304022384750) (lf 5436448785) (lf 5436448785)) (node (lf 68727731871803) (lf 9002749782979330211866) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 18522275864) (lf 9150296715071022415900) (lf 18522275864) (lf 18522275864)) (node (lf 1107989974220062870) (lf 9298276025712291807322) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 121510733373595) (lf 882780301137838088) (lf 121510733373595) (lf 121510733373595)) (node (lf 3449251) (lf 9224434976534976888868) (lf 3449251) (lf 3449251))) (node (node (lf 120409073868947) (lf 7896026205547059920926) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325179) (lf 1157532865903755278) (lf 17114325179) (lf 17114325179)) (node (lf 1777873) (lf 8707745985290935238668) (lf 1777873) (lf 1777873)) (node (lf 3359023) (lf 1098986069003452484) (lf 3359023) (lf 3359023))) (node (node (lf 1026915284316102788) (lf 9372062976718496792620) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14564270277) (lf 90170758905892) (lf 14564270277) (lf 14564270277)) (node (lf 13577380161132323012656) (lf 9002920913168100835342) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3506545))) (node (node (node (lf 112710479093893) (lf 6420178589958019465240) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879686313) (lf 9298239979323086733370) (lf 11879686313) (lf 11879686313)) (node (lf 2768986) (lf 639585917232857096) (lf 2768986) (lf 2768986)) (node (lf 2072701) (lf 1107970178647736346) (lf 2072701) (lf 2072701))) (node (node (lf 100615582834835) (lf 8043591149838238384156) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622809) (lf 1157502079175065608) (lf 16711622809) (lf 16711622809)) (node (lf 8389369933) (lf 9076897037348888281096) (lf 8389369933) (lf 8389369933)) (node (lf 3440913) (lf 882796793812254758) (lf 3440913) (lf 3440913))) (node (node (lf 990895282853224602) (lf 8855355976573503766558) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564833) (lf 88520752775190) (lf 1564833) (lf 1564833)) (node (lf 16443547813) (lf 6124994650483552600078) (lf 16443547813) (lf 16443547813)) (node (lf 3408193) (lf 1126034055449444462) (lf 3408193) (lf 3408193))) (node (node (lf 10920724719606218145800) (lf 9298086850338686091310) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 59928820162635) (lf 91270270533670) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104664576181) (lf 7453178242589612261398) (lf 139104664576181) (lf 139104664576181)) (lf 3244411))))))
set_option maxRecDepth 524288 in
private def p35289 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41e6538865f154541de258906ca0eb15bc81e4a6787260e2400381d714cb0024126408f82d6089c2d48063011e2d0252fc6c90d8e1674023859a8c2f1b1c361863e8c23185c2b5861094b715bc2cd4a53801e001a512c009000d26e600580068eab1d541e549a583820ada3aac39909211b36372875484e709cc83f85610ab6122a139c6c90d8e09cc366484d8d921b1c366c5710b3509ce361827314bd105636386c5071e0e242be86170776004c156427392120e6436186c914ca1b3452d845d0d8a29a42d384ff0d8e299c35c838f0712213402f84150f4a1e9c36e86e10fae202c2f0837304de09cc34889b9134a17bc2f88a2512c7073c15b484d8d861b3452d9077004615941ca839301aa420442649098ac2156c24446cd8d921b1c2b0855b0d9a41fc1d1859d0ae21242450c081000d1e2e06b80068d9b22845298909189e0fec2c88963078e294c36386c50c2e0a4c60b828d0ec21b343c5839d07a230aa4b1c5610ab641d2484c6c30ac2156c2f78a5f07461242450d0770046294c36186c914ca1b1453485650ac2156c2d4907d1372419c4269083087a017c041890914be228483c8962914341dc01186c30d8e299c2b08395071e12c445049638d8a1b0c53483310a061b24532846504ea06dc3638a670d720e5432687ef0fe21b7436f87310dfe1f040bb80c10a9604bc0c780912072258a841c6c30746297a840c6c30d9229943628a690b4e294c5a0806520a2242283bc5610ab641fc83b8488a0fb1b0c3638a670ac20e541c782ed20fa228609688a0a0ff1b0c52f507d85d60bb44d28047114141ee32690798bde124283bca530d861b2453286c514d20e8c52d85a707c22c5a837c27508ca0312529c56f0d861b1c53386c90d8a15842ad85c320de12b452f8a5320eb0e8c244507384ea11942f0507186561a42837c6c90d8a170c2e286c30ab60e541c4906f20e224240418182a0e3169436186c714ce1b2453286c514d21ae42b08395071e140c198869120da20141ba82eb05da1b744d288a10fae04b42f0804708c2294a837c6c30ac2156c2f7848b14bd41b619885030c9a1a44835c7ef20d3201c40250678aca0e541c9807b01a9419683083a0a0c71b1c364859ca0c31e543a581cca0bf1d2482ec7bb0f251c8e3728722a0b7020c8285059839e167282bc6c90b3541562f8904fa09e2f927f4cfe90fdd414e2c18c58a0a3156c1ca83890305413e14d8c1ea09b0e241c08f870639412e02d83eca09312043d9c0030f661f4c3695047833a058a374c7fb0dd1411615281cca087135423f50418d921b1c0e4903f83f6167281ec6c90d8a170a81dc27f039e086a478d03b064e0c8c478503b91d20cbc48c50398702154c0d55037837605fa81ac1bb02fe40ce0a98006a06315d40ef50298a9640a43e0502f8a961aac40887bca05b0cf4815c1bb02aa05fa80dc1bb0a16406a814c6df0fe2192a813c1f104c940960dd833706b20e5a811c57503c121fe04d809910fd40862f4856ca03714ac2b448938a56224c80d501f96762cf41cb48938a0a141c1dd4887910e025c449501d8efe0dda80dc469079e15a280cc5e70c7d405e10582dca02b17ac31e50138dca1f227d8c1f105a91c467d88710a0231b7c3f8422f86ee08bc3bf87c5900e1d62371c6e30f8a152a3aec4ff0b5a08cc20a875d0f531f1c3d4500f8eb61f74405481190262042392c725201b1ff4388500b83f2086a804c4d71dad401e23f90058296400e3d887278fd61c9a800cbd517a60e5a599c57307712cc65998b31072d2fae5f58bed072d3ffe2f5856c9ffb073c19d82ae9ff715bc2b64125837a04927fcced50b063b427fbc5790ad904ae0de812a9feb0fbc7f9c79d0f613fc63958fef8f7620027f6c7eb0df13fae36485bb08e20a0c2f246af8d761aba7f4c8070e613f9e36085df1fcb0ddc3ed87dd0f053f8e35e86c10b5d3f8640387d69fbf1ec43ffc7eb0ffd3f7611e80849fb715fc2b647b990261ee23d5c8130f55287e23f87b58f6a17dc36b87e68e271f4c38949f98d921b143618a1f1432169c4fc4fd98aca156c003800d1faf002421e4fd587260e24009801104993f4e2b28395072601ec0684fd19f3e0fc2368c6d100051d3e7ce87268dab000c36b86d48db71b6c3a74fcf830e052c05287250def1ff437b4f95801a001a3cec7eb0f393e1e36286c31f2a3e1c33a4fcd8f161fec3b04faf9826135c5d6474b8db61d2a7cacf951f5d3ee636486c51f713f2e7cb87ac9f9301547c54fbd8d921b147de4f8f80063e3c0e647078ff61c1a0a4c05502da05227e3c5f11f8b0a3c7e1cfb308fd3f063dd87b49f7f1f4c3d94fbd847e17127cacf951f0f17ac7c34fbb87a2166a7dcc41f0b853e5626386c70d8a1b0c33b83011f720ae47ca4fb99f0e1b1c361863d1f6f124c7dac48105223ece3da87bb0ecd3ec63fe87629f5f161460d4fad8022001a7d5c16d01c53ea62b0855b002612427d3c2c117393e963b087438ff61d0a7d1c29d051d1bbe3fd86ee8ecb1f4c3b24fa187de3e7e001879d1f3b1fac36846298c5228727cccf9907393e6e3dd87a09f331e6c7cbc7fb0f153e5631f8f869f27072c7c8c0031f1f1d0c3fd86ca9f1b017411684091f1705b40384f89977a135c6204f878b0e161462e4f858b5616b456d474d8ffa1d327c1c49308f5) (ReplayFast.packedGroup 6 0x15c42488ac284a3036c49d422f87260e04117825104c9094e2b9859a84a3421c1288009018e0f6c025425196fa1b243638b05001e08f400382230aea166c7de83d117124134228815f07f108be5be86c30d8e1b245739087117a0bb40da805f0d8a2ba435c8a19172a0954129825116a21b7c58281c1047a2774197822e97132e345c885650ab62e24219840300e51b7e04886c30d8e1b245739087117a0bb425881b500be008c063812110de1c7413386df0dfe02fa582cb0516fa1b243618393071e086c5bc81fd135d424e38e87f30dfd424656880f104e5423e26d8adca10f41d4843907f81ca1b2436186c515d21b1c57386b901fa41fc08080ff01ae266c49d8ad104e6190c254862505c60d445e28c23026a04cc7e38a810c9241343b8c7f905921b943b85087a102001a841c8130ed942062b08395071e0024096507f8ab60e541c4907501ae05fa83ac395071e158409450718f8e1c8282fc5f120e11b5e60f8c05071e0e045cc82d50dad1c062a5871d0fe61f02370c6e10e0140c64098738a04715c43074fe78d8e1b1436185e70c7a18fc307849305720a4c7f0c47d1f673ecc1464fa78d8e1b0c5764b659722305c1c7838105b2314c1628272935b15842a984a7135a1e4a578c6c70d860e3c1c082d505ae179c576c4a50c7928de1c98389010e09324d6c6c90d8e1b0c51b408f8d921b14361808f135a2ba2556c1c520be0e7a554cc1718a60e3c1c09086954715fc0f04a85986e100c6244a719182189445c4a379392169c573862515a1272636386c50d862bac3128ad6935b16ac4f049838aee40f2047c6c90d86023a493c6c90d8e168a3c9cc231f4e3022047c5a70b5a2772039c7930ae2023c1c48073071e0ab415383d1076d22be1c7838907020b640f880d710b70c7411247938d861b14557808f0d8e2ab41c78389055e415451b476b871e0e24156475987421d5e82f81ca8e0b1b2436382110b391b5e1608272860f097c0fa40b58d8641d43648aa90d8a2abc1c48393011e09344e485a917ba0e3c05a8c1680e7023c83a86c30d8a2abc3648aa90d8e156c1ca8393071201cc183824d139216a45a08b170306249c031885b007200ec2d1430780e6023c83a86c70d862ab43628aaf0d922aa435c8561072a0e3c02f800921022c5c576812d0b5222bc4e484b105da01d4326885b0ff209d423280c503b31b943824073811e1b1c3618aad0d8a2abc3648aa90d7215841ca838f0712008c183812d115e12c417681d910b601d403989c9124e16a483680db0bde41fa0ecc6c70d862ab41ca838f00461584183812d115e0bb4258801100be076483a86c5155e1b24554827508ca00b436b89c900fa249c3ab80db146d1d5e1c4808f071e0ab236bc6b90b5208cc2f08c2b0fb20e7436f87930fe21b5c32687490be2072a183c023071e0e4c04786c303b226b410d90750d8a2abc3648aa90aca156c1ca8389049a03544e4885b0b522d0403180b7124e2d940c0825f043e053c05641d980461b0c2b28561072a0e4c1c781d901aa216c0158fe683b31b1c3618aad05d607ec011808f0d8a2abc3648aa90d7215841ca838f071204b4457859d096200ac2b8885b056e01d40398a371392249c2f885a920d902d6156829b146d023e047800f016a40c418380b50d8e1b240ec4307816a023c0079022816b023c02f81c10d861b1c3628aaf0d922aa435c80b5150a118411989c903a6166a153c6c70d8a15842ad828b89121842119c26f0b520cbc11985e11fc21d6205ac08f00be070436186c5155e1b2455480b50046011442d81b704ea119406286fd0dba1d641458a37039e27242d4832f04650a2e36180b5008e22bc022885b0d8e2ab43628aaf0be20a2a05ac6c30d8e2ab43628aaf071e0e2405a85ef0be20ac451b40b5811e003c3618561072a0e3c05a885b054e249c04681cf146e036c7f342a78aca0e4c1ca80d30122023c02f81c120ea1b0c3628aaf0d922aa435c85610ab60e3c1c48077139209bc2d4832f15e22c5c11987570eb61b9c3708739101604b40bf8691115e046c097853b172206540ce8982816b023c00780b5054e073c04442a78d8615841ca838f146e3f9c145c6c70d862ab417386c5155e0cac3648aa904ea06dc047800f03821ae42ad8395071e0e241c084b101b6249c0bf908f0dba1dac40282a7060e0ddc3c086df0fe2192430c9033000e29c406b828b05b209ca183c6c30d8a2abc35c90831306053c0a88a7115460c1c27d868ca1071b0c1a69082a11f1b1c3618aad05ce1b14557832b0d922aa413a81b70d721dfc1bb9033000e29c40a6834d130542362b283950726011406a408f8d8615d436386c90ab60e541c48183124e023c2ce4fe7825a22ba047c6c31fce28dc83a86c5155e1b245548565072a0e4c0e781d5042e272406a808f10b5422e2ba86c90d8e08242ce5087a1162ff27f3c6c70d862ab417386c5155e0cac14985750d922aa42b2839507260e3c1c090870c1e179c2ce82170412035416b885b04e606dc13a84650c46308c6048585057a3f9a843c6c30d8a2abc3638aad0be2421a845c2d721130b0c13950878aea1b24363859d041230142c28c5883b307642ce5085873a417c0e45083a06629c2840c6c70d862ab43628aaf071e0e242f785f120ff0adc51b47db8dc21f6a83ec5ef056d)) (q (ReplayFast.packedGroup 6 0x260c126428b832e20b4034883e832f019403388f280831b24361855b072a0e240cb8041030624ea128c3d3009508be2e3808f168103f61c98389039e164481e824c817b2ed42048b2e8083010407286c90d8615841ca838f071204a445e80db149a2b0c15682b10afe18042b64043a0d61922020c6c50d861b2457483310a061b1c57386b9071e0e2402086dd100a010c05e85a520be1a4483e8a4c817b03f40cb86c90d8615942ad843d045e09447ec80bd15860e8c54342518d861b240cb8b2b00860e3c1c4907f117a0ab406d8a4c845f08bc36186c9032e0e241c98043049a27742b280fd072a018c116886f16f2034406a8fd90442088c06b825f209a2f32117c6c30d92010c02086dd100a1b1457483310a061b1c57386b920be1a4452685ef143103f602181970d921b0c1c9838900e603f412689dd011e01a45a040fd8086010436e88050d8a1b0c3648ae90a061b1c57386b9071e0e242d2898320be0adc526404380862424117404380860f8407e422f8d861b2456141038b020ee207ec043042e249a021c6c90d862b0c02186c30d920e541c78561025a22f406d8a4d0aca0e4c0cb80d510de2a1c49380bd039e018c4ee40bd8d861b242b28393072a065c06a886f0ac20e3c57f802d025a22f2021d08b0d861b242b28393072a065c06a886f00821b743d287310d8a2ba419885030366156c2a9890907320e8c039806508be05dc59b8411025e3e1c1f18b4d09e2423a020c6c50d861b2457483310366065c3638ae70d7215942b0855b072a0e4c38d87ef017a293402088bd09620bb4090802301aa2b0c437802b005a26bc54380430382073c4ee806320f609b41cc83a300e6117c3ae40438d720e3c1c48250808315841ca838f0252065c36186c70d9215941ca839301fa21bc06a80410086168a07ec6c30d8e1b24573810315a208bc17580fd135d08be36186c9017a29340818ad10d861b2435c87ef0d8e2b9c2548561072a0e3c1c4812d045e002c128c2b70bde1932117c38f0d861b1c3648ae709521ae41c48007045e0ac42f7864881fb0e541c78561025a1b0c36386c915ce12a43df86c515d2140c0d986b9008e00f454384630a96148c4cd80fd000d040e36186c90efe1b14574833103661b1c57386b902060404082899b04e60b8c1a883770d861b243638561072a0e3c0968251051621bc02085a285171b243618271135e00f400342518d921b0c021804710de09c44d740bd8efe1cec36286c30d922ba419881b3032e1b1c57386b90aca0e541c982e701b622f4128853d095212b45688a8720ea040c082899b04e60d441bb819b0122034443780bd0d921b0c2b0838f06de09c405c89af0336011c4cd8103025502f636186c90d8e2b9c12884ad150e12a4568853d01b622f4173877f0e761b1457483310366065c35c8b2b020604144cd827306a20ddc0cd8271017a26bc0238afe84a31b0c36486c715ce0b9c3628ae90be21fbc35c864c845f1b0c36386c915ce040407f8ad10c4a09ca0cbc6c30d92421c45e822f149a094414586df0d861b2430b899b210e22f40da855b072a0e240bf812f20660b740038a81100605541a686e715ba1ce428f819685bb1b1436186c915d21b1c573822f149a17c419586df0d7240cc0038a8102aa2b7427d865f0d190a2e36286c30d921b1c11786171336421c45e838f0702039407580e915a209cc16c863905ba0a2c2be860e845f08bc1c7838921160ab2582c6c70d8640623c0c37702421e0438ec7f30e391b7e36186c90dbd1b5e15682a68c2f1b2436186c515d21b1c573838f07120e0430b86d705b2041c003800f00220ab452685f1054e413a36bc38f07121b5c0038fad001e0ab4145c6c70d8a15842ad828b05b91b5e36186c90702154c1ca8617045e0b4c0d4812f0c321b1c5739087117a0bb425881b500be1b1457486b90dae24ec16e8503066217bc0bb8fe90c91185e36186c70c2e18fc2f382dc8c2f185c139476d8f020dda30bc6c90d86185c00386df802215842ad84891585185e36186c70d922b9c2b085530c2e18945688109094d185e36186c9210e22f42b085530c2e035c5ce84a71609185e2a983950702185c0d446d78ab60e541c4814d02fd185e072822f03ca1b0c36386c915ce421c45e82ed09621b1457486b90ab60e541c4838105ba05fc2f7893b0c92140c19887ed0fde1b9c36e876d100a0b2434683490cb20c74540422f8d921b0c3638ae70dbe08bc00380d70c2e266c083810904e62b443218625178a30246118f87209a319c1858a808c2f1b0c3649087117a0b742f786c715ce0bb425886b90c2e1b743f7864c8c2f1b1436186c915d20e2411786df000e035c2ad839502fe24ec1988503210e22f416e85ef036a017c35c85530e6220140bb868d026a19642778adc85bb1b0c36485610ab6122c561422f8d861b2484388bd071e0e241178b510dae0ac436486c30ac2154c1c7838105ba0b5413980f115a2185c25346d78d921b1c36286c3149a1b5c2bf82dd0c1d1b5e36286c30d922ba43638ae70be21b5a5a8c6c30d921b1457486c715ce1dac52685f10dae421c11786c30d9222f43b586c70d8a408c16ec6c90d8615842a9838f0702179c16e84a721212c160788ad094330e3c1c482b68dbf1b0c36486c70ac2156c1c9838f001e0024008821b0b3a) (ReplayFast.packedGroup 6 0x1e2a49dc4c706023ed237cc0590df1201e4038c0a9273257c04c884a9263254404c8840924f262404b8860872b0e542b2839301a60024068491b872a154c1c081ab01ae06b2484c4e90ce923ce26c84d5176923062ad88bd8aa613aa45cc4d914f92246351866490fb2ef40a48b44909b169c039483f89b60fc2416d08120a1208e6008c1b05822e52403cc2505822e823c9c4890c190b1e1638b7d0f260b145f848058cca3f7c24047f181ae067408b42c78f260b0c1638b808c531b1c36186290fe2187c30e89e88fe31b0c363862904e6189450547ef833a02ca3ecc6610cbe00e23e0c6c500e629bc32d8a6c8f4b26f432e89d88eff2d342048c568e9f2a8454f85a913851ce62e789bf0b522a3a37cc187003a02940018f9d0df118262fe86090ad91c8614080d08c5327b43148a088e3311e414480d28e070d1434e446f88de141c2b445df8d82177a36ec47701a1171e13485dc88c31b1417c86050cad060e0dd818288bb0cc43474415a0621c62208c579076d0ebe2bc83ba8753000c3a7814485d712e409442e384be0892129c6c90d8e0f44129422f8af63ef20cbc2eb040105fe2108086807300e436286c30ac2156c2458ac881fb313c1528bdc807f1f1c381403d84ea119406040398ae217bc36286c30d8e2bac36486b9072a156c1c480fd0072213401e8183127e00fc46182ed096219343f887f30dfe1f640bf908d0b3905fe0d9802300821b1436186b907260e24439804904ea1194839821702fe031201fc0fd0ae2297a01ec0fd0ae21b14361803d14be230a01ec05f01fa008c2f786c50d861b1c57580410d7206d417684b10c9a1fc43f986ff007a41bc439403d8d8e03f442685710d9201142ce403981fa008c2f786c50d861b1c57580410d921ae41ca855b071200140068009054e060c49f81b3007e2a242d18461095a00f401c88c310e60bb413a864d0fe21fcc37f87d9018a41cc03185a514ce278201fc6c50d860e242ad83950012060c49f81b30016008c2f786c715d6010435c8393007e00ec461887305da12c413a84650c9a1fc43f986ff0fb20314839817f80c6169412689e081fb03f436186c50ac2156c2448ac881fb1b1436186c715d60e541c78561025a230c25882ed0bde1ae432687f70f8e1c840da822f01ca048442687f10fe61f043f788070f4a15942ad839307120e6416e82e307462abc0bf818301aa24fc43980db0056019452789b101fa065a0bfc04108ba1b1436186b9072a156c2a9838900be1e2c0bf893f0a02152c20883e309da134457142e38d8a1b0c56442dd874e0ea420a422f909a15c41e89063045e0a9c2b08553071e0e241c082ad04120b5458284a6845f1b0c3628395071e158409688c30d8e08bc2f3863c845f1b14361838f07020b6436e8a68817b179c05ac5710ad9023e12f80b2808702d405e86c30aca156c1ca83930712060c02180d7011e01cc0cb828b01aa001c00682e2811f023c16e41978d921b141178072811f1b1c362838f0712001c1d78013055a1842021c0b5011e010c139838f07020b7416c85e70d8e15f4362860d0746415a047c395071e158409483890ab6060c36486c50d8615941c980730b8e023c5c88b41032e0b8c2be873101aa2c5c08d88228e6300341e983b685c71b0c2b0855b091224b403489d285bb15942ad87310879010e15c8b05072a0e3c2b081290712156c0c180b50bde010436386c30aa6129c02186dd0e7216a4171893d05ba24c239cc6c70d86277c4ea82dd8c4a0b72171c2b9160a15842a984a70bde02d41c4855b072a060c1c7812900861b7436486c70d8a1b0c1718ad501e22b1c5c884890efe171a36ec6c50d86272416e8ad685c71ae436e404380821b1c36286c30d72224443e88c1118622e441f832f0a060b8c2d484a900861a4239bc7c70e6d1b7617690768303179c2b640b5900a02f436486c70aca15842ad8553030208fc36e8af104e62c14554875d000e035c39c84a7016a10f482c882c90df0f4c027483f8d8e1b0c538482d8d8e1b14308877f87460f0a3aec1d700260a9a39cc0d713591b7605e908b03010b760788b9c83030e2440286c70d8a15842a9838f05ba15b42f382ad0c220a9c1d183af0786001c06b84a6817b0e241c080bd063a17a43ae85e90cb217bc41f804100e611742ad8389072a060436486c50d861ae42e3808f0e7224fc47984ff0d1209bc36e475d8aca156c41f8731087a1d062be856c817b156c1c4839503021b0c3bf875d10de15ac1118225044e02f41fd87410c2e22f411f882c8c2f185c49c891b0282238a3a0c5650ab6154c1ca8381035240e40558741078a0f0421a8109074e001a45ec6c90d8e2e942ce859b03f60f1c1e89085176120b63bf875d10de15ac05e8225044615942ad839307120e0421c824d0e82422c13246178c2e25dc09a8a7c817b156c1c483950302010436486c50d8601cc1fb85c3117a1ce42d3882d017922f602086c50d8624fc49c891b0cbe169c62b486f844620fe402856c905b2b8c09d8a82900b0e4c1c4857f0aee09323bfc6c50d8617a433b475d8ab6154c277474188a20fe239dc3a308791b9637287408e732ee40b68b408e631b2436285770b891b7640286dd0fae1782373cfe50bc11b7e1e9804c8c2f04ec09989968a470c2c7da44f1839e0a9a16ec3930712))) (q (q (ReplayFast.packedGroup 6 0x1d7c12b493195e61b2436386c50d72253422084431262026417684b1129e254c13a85dd0fbe41c437181210a0602dc46480831689253636486c70d8a1b0c35c8a0113f627fc4fe846504ea17743ea87df0fc220444a682ed0962149c1aa868393921b8c34181b6a1e70e3c1c082d8a1e343c462e499b98ba0f8c875899b21e3161c600499b83ea08440fc86c90d8a15ac2e285c3071e0e0483390f121e60204056899b000d43ce1f186c90d8a15ac2e185650ab62f3421a50f18d9215ac877c6c721db0ef42cd50eb8d921b142b585c50b860f0487581f50162011483350eb87821b24362856b0b8a170c2b2855b07260e3c831825307b610d4125821a902b171c3ed8814a1d3081c0fa50e78cea317a872c42707e93ee62bc8fb8a1c715bc83149c18fbe178242bc05f1382018c42b908d0785438600983b6a1bf09f42f250dd86ce06aa86dc04705f604b286cc4bb09660efa5afcb5d16be15a286bc119009d435610490a103ee0784177836105b12cde24d8b36a1a71a34868d0692039433e15c81f6a15308240fb42838aea085c1ed90a903be0f04141903aa19b15d42b650cb803a282a0a3c6d30e52051a864c33b04ee0e5a863c403002e282a862c2c30519430e20484031a9d430620484031a8142fe25f8128a17b0a0c2f250bba022193285cc68709f61e1a85bc46b078142d600d86d8a1671e741f750b189260f12857cb8d15852a8e10a82a9154542b6263847ea13f126c84f50ab89261f92595c49b165542a62ba821707b6167a853c47d214b0f1c851c4930785428610481f4a13f0b1459b509da01607ca7eec3e11fb9426e2cf909984fa40ea84bd05d0741425600c86d094171b44835879d14153f367e6828ea1230a44847c7650da5421e0f885a2a0ff0844004804ea0fb0bd432b507b87aa0f024eac9d50bed41de162829085bf0f4c1e142db85be0dec16d5075971a0e82505ca0b07d941ce10781f4a0df3e5c1ce506d87da282c1cd506b971a0e7282fc20f059607da82bc0190da540f623885e4a07711ac2f2503987e23fcc23f503388fa005c3d95031802e360a0bcc163037605e42b4502d8bd202d2538c4d714e1408e2c881f6a0331ecc23e4ffd9ffa1f92809c6f50f293ff624983c5078610fc1e38f9907d93fbe1e683c09fd30f441e04fe583fa07227eec00d16653f6e2c18eae9fb3124c5e64fbd9f7e12027d8c73f06ed3e7639f8774979b0f441e14bbd8ae6004459983b7096614342b44bb5896e195a5d8c5730ad92e5614e828c971b3e5c00149d5860227525c4c1fb03ed2de610381da96a3005c36c4b378236006407c87130da52cae1628a18962f005c36a4aff8daa1d9c1464aeb8cfe16ca18cc2f105b10c4e189831895cf0a7c14647eb8b021faa56ec47301a50c6618c839695af199c2b64ad58a2e0d140c14ad1840607d2564c7bd0ec12b1e201839c9587100c1d04a8983f60722543c3f11507124c540c43f078929f626b83c1078610fc2498a7187e23fcc3e54a6983f607d2533c0190da9297e7e08748949f0d0c34f4a4d853621fa50cc29f1fc1282e1e3843f0781282600b80b70da21bc40374887853a21fe146886f9f4a07323a0c5e90e811ff6149822703c51fee2c083ba8fe7160400983ba8fd7004c0f147e588fa1f8e7e583a08fbb17a47ed47d3801e1e2a3e5c4d709011f263ed87848f8f1af483642338d7a08ca3ddc87f110d171e36085c68f33003443746df801a1b7a22ec6bd08b91e2635f905e8d5b0bc47d8464d8d7e1932325c6bf0c9505de0d981768d571aec35541b78d761ab205fc1b7017d192635f86488d171af434540c5836e0312060c1b70181178636085e0824306d4090468d8d7a1a32348c6bd0d211a2635e86888d1f1af434745dd8d8217723bbc7890eed1dee3e387988e7f1f1c39f46d98ef61b623b4c77b0ed11cb63bd872c8e2f1dec38b470f8ef61c3a37ac77b0de91bb63bd86ec8e571eec39547158f761c52386c7bb0e191bce3dd86f28f4f1f743d3475b8fba1d6a3cbc7f30f2d1f0e3e987e48e531f4c394470b8fa61c2a3dfc7eb0f951bc63f586f086af1ff41ab46eb8ffa1baa3dec7fb0fc5152e3e4854a8f0b1f0c2a547838f7e152a3bcc7bd0a950dde3c283768d971e0c1bb43578ef20d5a001c6cb00051b6636c80028d9f1b3c0014195836206520ccc1b10331064e0d88192818706dc061419b8362066a381c6c50e051c860df87208dbb06fc36e417f802205fa175c1bd05d5040e0098102807b06dc01e49ed8d8241ca4f4c2f7207527860078fdc93bf0bdc7fe40d5837e0352067c1bf019d03360df80cc81a706fc06940d1837e03420bec1bb02f906b60dc81ac835306e40d445e58d921792096c1bd0259049e0de8126825306f4094469f8d8a1a7a35bc6c30d6d195e3638656834f06e40d341ab837206aa35ac6c30d691ace36186b28d631b0c358469d8d8a1a7234dc6c50d351a6636286988e3306fc38c49dd8a1640b23a8c7f30ea1275633f867a8f0f0ddc2a590130f0d1df63be837693930ddc3c48786937f035c0ce816890271b1462f8be1189a316434082a514851d7e409875e936307c42ce49af884209324d6c2b90521266e08382d88f4319947f787a09313091411147ef84be1fba369c6d30005260e12f81f892bf306c1618c5c92a302dc051493d8012) (ReplayFast.packedGroup 6 0x29f67e0847c94c73ed460b4a5b8b0a2ff2524c6a31009291e01d86c70d86124c24d863d18a528763a181cc942b160c6294a1380b200747e74a1192da256c078888292ef196c4bb4a0f87120e0418e4a0d88420fd2504c0490b22012a503cf8717522fe4502c05d14f9280e11e800f03bd28061fd873113d527fe30c86aa93fb17ac25349fb8aca154c12f845493e3002c103804e93c7002c4f149ef80421eca4f5cc4b080630ea372c6e50a95095e32d865d00761b1c3628257051e313c14985e70c1d279e5fa8f871875279641b8c5e93c7081c0ef403b84a600ea4cdc2a50395170e3db847c807700ec36486c50aca156c2b785c50b86261e122843492bf1b1c36286c3148e292412b8a4a92a72f846178c1b073a1e543b48fa2929f15dc2b6494d86362622498c0050e0b156c1c4903480871b1c3628adf0cba29e201dcfb9007630bc02186c90d8a15942b0855b0aa616145fa856f20c61c142e185c503e22c441fd8427044e260c59e87bb16bd21a60c181628b9b41841ce403b8d921b1c01d83c714b500ee36486c500761732117c45121c900ee2b786c90d8e0e4c1c7803b045e418c2cd83db043500ee01d86c50d92170c21383fb044e010c2b685eb20c6422c38281fb03e224c44c18583168a2da43dd8b1a8077089c36286c90b86109c02185610aa608bc4a6845107820f1401d84a70c3221a24a6c3fb129a2f841ce87950e964102434c393071e418c1ed88690435253636486c707260e042c182650b3621a61fd86c70d86418c0fd81f11262190c24983bd07f2131c434839c926342145f449278b0a3012479c2d903ed00ee2b2855b0aa60e4c1fc84ef0f16067401d80ae90d33ef43c848679f6a303a430c0590da91b5e36386c50dad217e7e0905d073e429423d404380863fea421c2450441210620287e49073172c4fd48378b0a422c60547838af615b22e6c56f0b89011602280d2807700ec06a4441a0d21e0a04ec4d50901010e04e804305bf17542e680408087094c22081f905720b7c04e86c90d8a15ac2e28227008620dc619908b181e221c5ea48378bd2179c61d86a3186d010e22081f505be1b24362856b0b8a1b1c3618039143a20dc6198245008520de2f785f113be2792220c6c30ac2156c22088370bce094c420483785be20e422082df04a620da420c487140d20de5fa838f07020b5c8448c0e888311042f5809d0ebf16142c18c088c530c6c112444185be02741c7838108822bc441b82d5078618a43af88158b0a2fd23afc56b0d8a1b242e1855b0aa60e241c0841f074e13ac3c5831d11e627c432e8a108c531614605444185be1b142208629094a20544f7875f1077094c61d462985be1b1c36186290c8620e61298c36902b0b7c04e856b0d8a1b242e1855b0aa6129440a86a30ebe30dc20f8c4909d6135450848159816319c1618c248ebf027416f856b0d8a1b242e1855b0aa61a8c32d8c37083e13ac2e58a0c88830b7c04e856b0d8a1b242e186c70d86156c2a984410bce190c3af8839100e172c50b8a150cb620545068c0f083e13aa41ccc1f17320b0460248158cb6095a3afc6c90d8e27ac2e790ed13cd110636482c708810b7e2b586c50d92170c16f85c5044e0fec87181fb102a08fc112875f06020ae441b83c3078e0e6a41bc6390bd9205687185eb102a07e415c856b0d8a1b242e185c503f6089c1fd86c7047e0894180839b106b0f1c2cd482397ca293460f439b87361e543a5876903920a445e848158d921b142b585c5071e0e0416b823f0ebd1eee0298a088ebf1b243638393071e402c1ed859a8daf280c50285f113c51a0e2c18c6685bf0e6416f84f1871e0e2436b42df8ad61b1436485c507320b7a220c5cb13d50b7e2789062813b15ac36286c90b86171404e8c411f7230bc16f844118360fec341858718b91a0e2f586828883306c1fd844118b217a4341cc5f0b8f0e843ca87910ed23efc14887d908fd11061138c01110e422c5f0409d813a0b7e15c81f904e7300415c86c70d86257c41184a50c8502761f185a50d921b1c2ad8553013a18642f585e718be13ac60d8c5909aa110413982df06a6171c32e82571f6a2b642908465102a1aba2e3c3530c321b243628a6315b618e42328acb0b8e14843ea88110d5d0b7e36386c300722b842f88fc3051909ce04e85eb18be13542ad83e30aa613ac36486c50ad617142e186c30aca1a0c43582df04e51a0e2b586c50d92170c2e283e3013a17ac62f84d50d06306c2f38c590ab6154c27583fb0d8e197412b829110ce1d9c7e98f9b21d610fc1f446838ab6154c2f584eb0d8a15944348a6305bf419c03d863905be10d2220c6c70d8a1b0c5098a0f1422095e32e8fc6813b0f8c36486c50ad617142e185a50d8e1b0c2b2855318ba266c22a8b691fa643c40f281f9078a43cc0728105021a095c04e88410c36210a04ec5a50ad61b1436485c30b8a15941f18553133611545b48fd321e207940fc83c521e60394082810d04ae2bcc36386c30d721d7c2208443013a206c41a883b106e20e41a982ed09621a0a3afc5a50ad61b1436485c30b8a15941f18553133611545b48fd321e207940fc83c521e60394082810d04ae317436386c310be186c430468384d2171c3ea87df0fc2204434142578d921b0c3dd89310136249c1a98267012e261c23285dd0faa)) (q (ReplayFast.packedGroup 6 0x74c36486c70b361674620874f187a1b0c2c182df189218fc31e81f1077a27e42e9883890cf1b1c361838f07020b543214815894a0b5a3a7c74f17f101fe01d85650ab601fc21c47c194f604cc49b474f8b0a31023a2c03b13d6315a341c5a9136916be3628073154219743e043b18d921b143a743a587260e3c1c483810762102480f84030761074e1d2859103a50ec601d8c2b080a2d020e9c3a503f61a0c2d783b1044e074c5ec83c30926072433aca7d0e910ec634185af18820ec4341858517f116be50b85730d0615942a983c108aa16bc110825f0cea20542b889270aca1a0c2ad803b0ae610cc20180730b96291a33ac575074a1594341855b007615cc219857103f61b142b08c5917c230bc2018a470cea26ac2438a968b5f159434185530aea0e941e08455087e0f0c50b85730ae207ec2b586c50d860e4c1c7822710ce086c2d78c5917c230bc0e484030e921d147cd87bf07d216cc263868121cd219e01d8389072609342b0838f018e0024003804b020204a22d7c5650d06156c01d8573086615c40fd89fb0b5e298c61945af8aea15cc54682df071e0e241c98381200207243a287bf0aca1a0c2ad803b086627e44fa85af0d022a6c4338c3a951b1594341855b007615cc2198a63880627d2523c5650d06156c01d8573086615d42b8838f07120adc31349f580e61b2416f85cb13e9285e341856b007615942a98c4d078211542c2858317fa314c17189831f4e305c18082b9148e2e424edc743039526ae2f887588ceb1b1c3628aab0b522712313c6c90d8e1b145538aa50be228c21d8c3c113f608821d6c4d708fd0e9631383b10072172c1d883ad0ad61b2436386c50d862adc1d289db0c790e9636286c907620eb455b86750d921b141d28aa70ae61b1436386c915ca00e43418a850b4618741de8ace874b1a0c01d85650ab60e921d8c3ad0cea15d431386830ad600ec36486c70aca156c2b984330ae2168c1ed8a170082298c54d8aa513562a341de8a990c3a2fa459081fd0762302254dc6830b062a12531c6c90d8e1b0c2b0855b0c7a0ef42438ab0942f1594341855b007610cc2d385cb00e528563ce884d80ba0fc21d8c9fb03e90eb62b985650d06156c01d84330cea189c42683b1075921362e980388763173c42643ad8ba601021d2c43307620e941d68b328ceb00ec3138a1500761a0c61e856b0d921b1c361863d0c7e124c15c867518ae135424087ad1f2e15cc2d18c2b139f0f1c1cf4675807615ac36286c30cea19dc263830114c524263b2828c90cf1b0c362856b0cee0c0433a84c70d8e18f431f84930572219a313c573185e1b2436385a3078e1a0c620803b189a100c1ce87911f7e15942ad84330ad6189c392c49308f9189e03986c70d8618f462e861b0c4e2a6a341c6830aea242462f803b189a1b1c36285610ab61c9462e85730ae2121c62c86810072186c56247258d0615ac36386c30c7e0ae43928227139e2f824edc3bd0b45273e5268c1a92131c9411386830ad61b1436186771f0e08746008c1b03f20ae40fa81d3149a2f8243ec03b18991c96341803b0ab6154c62682230ae630bc43e89090e4a0fec20783f507ee2d1422884ef072a055c04549098d0615cc6178223000e24c448487258d0615cc617856b0d8e1b0c39287e5092618f43108c5c921300ec62683fb081e02345a2487d8d0615cc6178223060208842b586c50d86156c1c486751f0e24242638c0104be273c81b847f0f621eb43938f9710fa0e841fd808c939f156c1c48395206e11fc3d887ad0e4e3e5c43e83a107f6022a392c03b189a1b1c2b0855b0912273c36486c70d8a2b142d48abe8d071a0c3928ad90ad61b1c36185730ae2276c2d486810b5a010461986a318c242ac31e49db8ab615c42b08573090e1b243628ae100711c963418ad913b600e43408adf0ad61b0c36387250c7a124c2b985710fca30ca291c4d90a45276e3928b3d0d062b6436486c515e61f6432d85cb13b629fc10e82df142d2bce2b586c30d8e18f424984810f621efc57985b2967b1a0c2b586c30d8e1c9431e849315b20fec1fb84c709021ec43df8af30b5f172c2d74af38d8e1b0c2b5863f057218f424986810cba3ed42b88c1e8e4b1a0c56c872515be1a8c36486c50ac2156c2b88c610d0215cc576c48715c3172c5604adf8082169c01c47258b061c942b88c608e4b1a042d987cf20ba15cc1d08c368d0715d439283f707f61b0c362856b0cea00ec363839307121a0c31e849315be093421087e518752b7e361856b0e4a1b1c31f83f90c7a0ef422886c907260e04110908704c91a0e39286c30d8a15ac33a86828e4b1c94263856b0d8a1b0c2ad855315be13bc33b83010ae22b842c18c2295c3160c2b9857518c230dc5f48fa310be1d9a56fc72512121a0a392c4c70ad61b1c361863d0c7e124c15c8725184a12043db8769051a20dc5f68571053a318a392c6c70d8615ac31f863d0926131c362867712120c0456f8553070206a415c838f05aa2b845768fb5175a1c945ad4aed88a2023a392c187003a01640a5872501f52b867da8b8095bf15ac7d34ad980762b645c8856b0d8e1b0c2c18aed18a52b6601d8ad9142924262b586c50d86242256cc03b0ad61b1c361863f0572305c52383010ae215d41118c4f17ba089c4434a478ad6291c1488acb8ece) (q (ReplayFast.packedGroup 6 0xe3c1c084a718ce0b6424d861f14c101fe07286c50d86154c1c081a9065605640a6814f02a219e400380350d8a156c1c4807f105a11243a288ad0306046c0048b248893156c1c4801103050566129815882b7031c025415988920cac0728553070206a401a803b0d8a15942b0855b0866056c003815909121d1454b45258636088a0adc561071e039409485650ab600ec219832b03a61b2436386c50a4a22b439a80db02b628d239ac6c5071e0e2406d82ad146914962b0838f01ca04a4266874f0d8a0e2420183a5001e00245ea8b11023613c460782b105362262224c32b01ca154c1c081a9099a00d43a7803b0d8a15942b0855b071e094c21989250e8a100c1d28159000e04a4004887b02362c42195c4cd006a00ec364844906560cbc19887350a4a001c42b88bd0eba3f5447585a711dd1d7601a874f0eba1d1447588fb03ae13c23aec1d30d8e1b141c783890bd2183c156800f0eba0e944754449806a074c36386c50ac2156c2248735117a149442b88ab0bd2183412984889157094c01a85610ab61d14244891e90af03942a983810352001c45e84cd006a1b2436286c30ab60e24416814f02a2060c33c8fad001201f43a28b25023622ac2d4888e8a4b03942a9838103521b14361852510ae053c0a8867890af00d439a8007117a1d3c42b9055120122f601d85650ab622f421c4901899a1d3c364838f0712215c15b89010b4e23ea42bc00f00263ea41d2891e8f57186c6334525806a318c2f884cd01ca154c1c081a90e6a001c2ad84eb0f561d9c42b816700fe156c1c48183001e01f42924857806a0c041478c248f571c34071473581ca154c1c081a9071e0e240a68159184a1cd44fc82b10d051cd661280e50ac2154c1c7838105b2129c63382c509362412341c5610ab6122c63185f111f911260728561071e04a40728553070206a4224803b0aca156c21c874f0ac21a0c3d5873500260a9c1d28491145e1fd606d88a68e6b00ec2b2855b087200d43a7800702b21dfc39a85610ab6318c24585f1145d1eae34180e50aa60e040d48449007615942ad843903a61b2436387f520b21eaa3fac03503a61b243638b4d02b2056c00347ab83a61b24363815b0e9e133420480e50aa60e040d4803503a615841c78389000e077c0ac82b1184a27e42538c670936215a0adc1d50b39056636286c302b6056433c468381ca154c1c081a9089200ec2b2855b0872140c09784cd006a0e4c1c78389049a1494346880d0e6e05dc15686830e6b094c15346838e9e13342048be5045a413c4d945258d920e3c1c485ef0be20adc29289b70b5a28c2292c5a70b5226ca224c50302d603942a98381035204bc2e8803500be05dc39787350e6e1eac370880d0d1a17bc2f880e50aa60e040d684cd00761b242b2855b071e0e243fa84490866004404280a707820e8c15884578d0628fa224c0910d9215842ad838f071202340458011001e029c24882b7147228fc29284570b9e11223fac0e50aa60e040d684cd006a1b242b0855b071e0e243fa895f000e00440078491056e28bc2d38a3e92bf03942a98381035206b436286c30ac2156c1c78389000a056c0ac80870cf20ac424580c7112e046c59247f580be024436485610ab60e3c1c4807b0fea0ac4245803d147d22f67d684328feb15842ad838f07120ac424588468dcb05dc01e86e10e691a9624d8a708ba315942ad803b099a21f42d7c2530865133601d84cd18a6160c62644cd807600d462b83b18bd608ce0e9856c806b19642ad855309d61d3c26a803b076200d41c783890466422c5ee858318a6305c4fc85af189d08ce01d83b1006a074c36486c70b360f6c2ce8393071e086c1198c530d462aa2119c3b1007608cc4fc8c16876315942ad803b04a610cc0e986c90d8e166c1ed8393071e167432c874f0aa61fd410d83b1074a13ac26a823d07f90ec601a85650ab600ec12984330cb2154c26684eb076113363fa80350aca156c01d8253086621f435386a503a61b24363859b0e9e1b1435c83930702133426d865b154e2aac2e885d90b9e27dc547826501560ef40488981153a06c40cc84a90dc91fd601a85650ab600ec129843310fa1a8c36486590e9e154c84587f517aa100c27584d50b962a7a43ecadf00e50ff636486c507fa270c4ec85a713ad1fd643e908b006a15942ad803b04a610cc3a7838f07121fd41d88403150a303c4fc8c330b5f0abc14e895e87631b2403983b10b5e2a7c10e85d113e521f626a874e8feb156c32c88bc87fb089c36486c51f0a0ec201ac5650ab600ec129843303a61b24363859b078e16740fd86590e9e154c43e803507fa100c5f0908509aa089c27583b087fb094c61740358e9e094c0e986c90d8e166c1ed859d03f60f1c2b2855b007610cc43e908b07fa1b2436386c518b230bc58d8c010d02100c00d8ac7154e2aac3c686eb006e00d42c382ed0962119413a864b0bbe1f6c3fa43fda1162bc458290f0846707043a7803b09aa156c32c855309d6094c615856508661b243628561090e2a4c55e8ab9080a0ff41d28233047a273250bc01303bd27e60e98fe693eb0fc44f5ca8308f520e6160828c8e9f31043a7803b187a1b142b0855b071e0e24845825317b220e42c18c490bd6179c2438c13189631144d5c2af0d020a7452148398aca156c01d82530866) (ReplayFast.packedGroup 6 0x16741298c6703f630ec05e8c63090e0abc612829d147e290c2d38758806b00ec2b2855b0b5e01ec01a87ab00ee00d403d81d30d921b1c1c9838f0b3a166c1ed89e5043501de0ac807b006a094c61d80a700ee2e842ad83892116041c11383b10f1640dc046410780f600d40e986c90d8e167484581fb210a2fb2053c07b006a20ec3a7807b006a041c5a68057014e074c36486c7054e10fc1f6879b1f2e0b72153d0ab0789041e053807b006a00440078c3b17da041c0ac839d0f2a1d2c4cd81cb18c60a4c153415983a61b243638834820f074c36486c7207d029e03d80350e9e00ec3a280110efd01ee03d80a7007615942ad8439002210ca053c07b014e00442b0855b0912003c266874f0d921b143b582a7020e100c6198c0f053e28fc2d38a42820f1b1c3628a97152a415451740a780f6074c01d86c90d8e0e4c1c480a7049a07442ce40a7820e13343a781d3014e0564116856d04460c6c33983fd058e135c5d242c784460c6c826874f09ae422c5d44159899a1b1c4e2887d0e9e074c2b682230bd60c6c33983fd09ae0562053c4cd0e9e074c2b68223063619cc0538b2e820f1d3c12983a4814f135c1fe407b800e0b1c03d9051007615942ad84390e9e074c36286c30ac2154c1c7838901ae13b47c3856d0cf217a4180848b05620eec1d280a706560f0c083835317e1041e2b2855313f61d740fa8455020e423405643538d8e30141a9829f14650cae06b810b077a1d7450340a783a615b42f4838f07120ac436286c30ab6035c2a984ed0cf200d41e2849302160424053821d03f21f944f340a78ab6154c27684cd10fa1b141fe8f890e721124195407b8e9e074c36286c30aca156c2a983930712029c16380d709da3e1c81b856d0cf217ac2f4830100f60f041e2810b02120ffc1a9808f03f207dc10e8407808a02121ffcc2305bf160c60d407b871e0e2415885610ab6122c03d8bf1183e27ec36b82df183501ee2ad80d70aa613b43a784cd0aca0d4c4fd875d08aa088415c8107044e08f4056880700f6186c43e43538ac2156c24586c5180a2ea426b8fc715790b1e03b838f07023e1c30e8b7d078a189c16c875c814f01dc0e9838f070215b42f580a70c3a2e7416c83c50eba161c5be40a783a615b42f485610ab6154c06b84ed0916029c1c7838905621d3c36384d71f5e2f0414f8a40814f1b1c55d40778d8e1b140728077014e0d4c163861d15a50b1e1a980a7099a0b1c03b80e50d921b1c2d3861d15990dbe2938355205d0d4e163807701ca133401a81d30ac20e3c500812b164a046c36486c70d8a22ec2d388be814f126c24b803509261a0c1e284cd058e2b7c290874f080e10241ff80770d8e1b1435c85650aa61b8c3c288170dc21aac1b7835506a6115404880c1014e169c50d80a910e1029e36486c71332029c436468395f22bdc313c6c70d864052163c5650ab600ec2d782c68c3b074c2b085530ba327f42b642c7858e01dc266803500761b2436385650ab6094c219887d154a172c62f42c780ee03940e986c70ac2154c1c783810ada17ac16c84a714b20f143ae82c68763133401a8b4d045a2fb216ec835073901fe29383550f0d01de03b85d101ca00d401d85650ac2156c2a9838f070201fc16e84330762179c2f484a705b2319c3a2861c8763074c36386c50ac2156c3c942dd83a61b1c36285610aa60e3c1c4801305ba0ab41e1860f0bce129a03fc07f076200d401d86c50aca15842ad838f0712318c1298433090e1d1454b85f1056228ba03fc25307020e3c07282d900fe1744266803b0aca156c21986270c362a12313c55b0ac2121c0728553094e25ec54880f514a9187630e861f14ad0cae3138bc0836f074c36490ee829b124c50c407783a61a947ff86a50656017c03b807f0ba2039426680350d9215842ad838f07122304416812f029a0594612830113f2318c158848b0d060a7c3438fc70d0a05dc51f89570a3a1cbc2e58355102206da416c0350e9e2f2402e84d7105a3e0c1c48381078a219c4fd885a905b1d3c01a87b10f3a0fbc3d5c2530e891a96072838f07020b642e880350f5603942a98561094e0f143ae832b0ba2074c362838f071215b416385e90d4a0c6c1588223044e08f4403861d14c241545114807984631844438be8865701fc072874f03a600ec2b285610ab6154c1c7838108720cac2b685e90bd6129c16c83c50eba0b1c094848b07760e9444e895d01d6295a352c0e50aa6158425383c5087e1d3c7c38ba918120174352475d93f607e2195c077007615942ad843900fe00d43a7877f169a230402b832b1792283c26b8735924225f40998a6c865701dc460807f006a05340b28c2506020cac3b3828f052241dc2f882b918ce2c1463147058562078a224c6c90d8a1ce44bf813512450546463894b0276251a03bc0770d8a1b0c0a887050cf1056630d8bc482a3156c1c4902b000d01de2ad8389206e001c0a98077029f089c1114077806a039403f8c2520a205ac1c9838f07120e040a7807702a2056411e8bea8657133401a874f03a641745338b250e622b0c61d4159853629340e687490e1a1b5407680dc82a300d4612874f00b62dcc11e80ad17da097c4038a4c829f001c0a98222829b174401a86c50ac2156c1c78389184a05344fc8c630562122c14f8a42829b039436285610aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3c3db44c596ee2c0c24bc1bf037a002c103804888df06fc0dc83a48893101c1d043a584be02b21cec1bf03760e74042808b00220fec1d08c0c873b0e740df81bb002205fc0438c1107f6016c368879d07490ffe1fd83a0873b017c0dc81bd073a0014088849308fa1edc36c83b1844e06fc0dc81bb07622d6402d805300b2304459c8bab047a05fc1ff821d02c2059400284c7073a101e7e5847e87ff2f3c0df81bb00b630440298b3902fe303402c8bab07fe001406b808716fe0fec1ce87e50f2a126c3a58c21208a02f460e43ff979e06ec0298b3900b22eac0dc8163098e001c0048b0d08fe1eb43a18fe5039229a45f743b18762097c5f783fd8b0a30621d8c1bf037202b21d2d04b088a30621cec1bf0376303459c83a107f6021a1cdc1190572044a0aec35d0a5a05740d4439781aa0e5613d8220872741f43178ffa871f18d483e43898a7e15142a3865d069e434a1c0c7c504610d4e20f83f486270d0c2e0869c85cf131417f812c85bf131409442b58b2215b2159d02d0d3d0a8e25283c4853315d40ee428b84420d6c1114273811a021c14080d284a7007437b900d014a2a0c07d4239841e0b340fb4035806a4322119c035177905e601a817883a700d418941d1806a11ba0dbc0351125056601a901a81fb00d48124081806a15a203bc035072d010615a8383056500ee11c8220807300d411081f503f208e41788396806b00e40e9856d0bd600ec0208bc51f0e302401a8b6f00b21b24363859b04a60f6c1e38c371642005c5c6839e807700e40e9856d0bd200ec82940458e96072201ac1d3006a00e42b682e308a219cc1fc403b85be00e401d83010446089c0e98f870d921b1c2c1859d0b36094c60081fb078e30bc8458be1053a2ab201dc03903a615b42f48f8700761b2436386c50ac2156c1c783890b0616742cd8253189a30040fd83c7185e121c8458be1055e254c14e8aad0b5a290a020c039006a1b1436184e9063619e201cc04100760d4c02080390ebe00e402090f080730114020823300ee074c36486c70ac2156c1c9838f0bce00e462c82730d0216742cd83db04a6086c2438c2f0b8e103c1d8823d168900e611985e7008201dc0ac86c90d8a15842ad803904a62bb2022cc1b008216145f84041808208841c4804500760e4c1d24045808207e411981f5006a08940408007115e18e41e183c707020e2418e815f07ee0fec2b0838f01ae04a42ad85e709160ac430c81fb05720c041108227007608f42108813008a0e6c6154081806a08cc0208225071207e415c83010442089c0fa803b0ac2156c1c9838f010207441fb824d098e420403a83950562122c40985ed0c32011460b80fd1f8901161c78389056201dc14c8822808308cc0228007008201dc01d85610ab60e3c1c4839d0c32179c0db8011001e420424382b110260a2c14cc6c90d8e1b1435c86810072290c5608ac5116a1a9c2ed82e7036a12c432587f913920a8c14c8bd0836f094c1ce803503a600ec36486c70d8615942ad843d07ea06dc4d8864287631b2436289d10b562b021cec2330bda422c12984f0872b01f41ca42578f822652022c257000a097c01d80350ac2156c2a9838f07020e74277815f01ae055411184a705b20f141e181f707e601148458a36808b15941c98044873b095c002825f006a15942b0855307260e3c1c4838107ee0e7410e831d1262035c25382d9078607dc203803b0aca156c129843c873b08cc01a83f704ae17b412f803b07260e241118fd320b60e941cac03502fe08f42784257808208cc2f3825700ee1a0462c838f07120ac4845828ba09e15842ad848b0d921b0c52285cb147d095e11985e70ac2156c12b848b071e08cc2f3838905621b14845904f1485095e11985e7071e0e24158828b04ae0a948458bd085170a7c12bc5610ab6122c3628a42808704d448c404184be0104003891b0076313411980770d8a1b0c2b0855b071e0e2460b8043043a095c145858318a6179c158848b1486196c522425783a600ec149829b03c62f72021c03b182e3134119807704460e5423f828b0f6e1da402180d7053e0ec2021c07703a600ec362855b0aa62ee4277839d0616010c53d86a304ae314a1d8cc4f0bce0ec2145c03b182e08cc03b8fc506160a2c5dc85e701ae0ec662986a316c90e5603b80350076131c26c83f71772416c0b2428b8076305c03b85610ab60e3c1c487d9061611fc5dc87b701ae1da45c881290562122c146889700e703a44ab40418076313401a823300ee01043518c530bce305c627829f00e6088c04083f7098e287c137c65d1f8901ce01d8c17189e0a7c03b86c50ac2156c1c7838906020ac42458fc50cb6290a020c25f072a0ec410e804104a600ec5a080350d8615942ad8553087a0fdc03984ef02ae0a2a020c03900821b0c2b0855b00be004424489d310ca09bc19782310f8a1f5c4f643b18076088c7ea83b1001e305c01d8bdd0d8615842ad838f07120ab4244829b14890ec601d839307120e96845824c810300ec7ea85650ab6020421e439d80ee00ec5dc830b00762ee403b86c30ab6154c27788b886a7296c626432ba0ba1f9a16ecfc10fcd0b1e0e682a794be11fa0acc681124d041e3b4828e814f1d5c1cf407b840e07da03bcc5f03a600ec62b86c90d8e1b142b0855b071e0e2441b858317da) (ReplayFast.packedGroup 6 0x1ad40de8b4316522bf408d88b70b9622ca1cec84b135611bc4028a1b0ac6157424584890afa004c2b680070bce035c1ce8b490b062d0a50dc9ab109611bc4fc8a0f098e0a6c0e2c47f1f8a1eb43db83010e861da4111828d044e0ae45c481c493f30e341c3839106fe2cc40298b54935724140df81bb05ae0fcc043800f0116089c26389ab16aa0b1c5ac49ab90960b5c1f981bb037e022c1d882d700b20fcc0dd81bf010e003c002808b044e06e426389ab043a05845d182c785360b1a4d5c1f913560c0411249ab857224e67e1829090970b5c1f981bf03760e441bf84c7124e09944258b5700a62cd44f0822517de2f2c180829b1f89212e16b83f3124e0e441bf8265037e06ec2c28b6700a62d0c04589e1044a089c1d88bdf060227e240ac38d03720dfc0de810f102a0442402c80500a601645964805964e01545a947ef86020a3a1cec05310950b5e50d82d70aaa158c25383c485af26ac2aa81b90aba06f41ce82b905ad0e76519810e85af286c40289ab0aaa1574519839d144606ec0dc84c702c20c041c681b906fe06f416b87ef12722d621cec55d0aaa28cc0dc81bb037a0004263902d022213bc249816109020c043d68fb51f2e0e72519c0d7144740b427749399f6a124c0884805837e06e405785630aaa0e340df81b906fe131c402805300b22d245968b391446129c16c8b2909360b1449c4a23837206ec0de80d702c20c04087811105723eda402c1b90376131c5938b6d00aa2d4c2748b711096035c402816090972d645b685630aaa0e340df81bb06fe129c5a782d909360b14425480586022d9c35190b1100926ae50d89ab07ea06fc0dc80af140e28cc593805914462cb2519c05500a62d4c511c4e90bd926ae1fa83fb21ca06fc0dd817f13c228044d54a1b817a286a4d5c4c71356112461849ab8aba0e1c34f8563090e15541c68567098e11245af8c2917a601645d784e9187226ac5194a1b87ea0fec2638a1b037e06ec0bf8a3313c2288c113822306020f1424984810f6e1da43f28c311f462f4a511c3c50926288a519c449181928c63408a1e944712043d687430fca30c48228bd2943724141518a0f14462d1c5948a1b071a0e1c1c8837f05720b0459a83c11fd207dc1e38b3b03f608245188b309447158c2aa85670aba014c5b58b4f14460ae41608b5707823fa40fb83c716be07ec1048b5514630a740534a2380a62dac50dd0b11431283e59c805316b1281e2b3855d176215b42b7843c940306fc0dc80ae920b06fc0dc8451015d212e4258061120924e649c8a5c93fb1a0415285f693f72f0c2c18bba93cb279458549f9853621be437828e93ef0a6c14749f397ee161461f49f18c9e183a4f3c3310d1927962c28b1893b315c432785a093af1e541cf49a1844e073244dcb350b0a2d0a424c1bf037a268444d802b10912266236889893a70bdc17781f693a31c3482e86d501c200a6014839e939b003c12581e2938b136424049b7833a26fc06b89b382c2142c0c145fb87b60f0217cc59d05f217ec1584477809e012425a8477010126c613a84650bbd26be17684b10242424c061464985da19224ccc5390359260626c847e92ff12ec25983c292bf15342ac845484930fdc225844f04e6142c2774247848e092403b495d88fa254e7e5839e929718ec35b4947879e0f0a498c263015a0d8c0fc492788a20fd2492c2cf03f1248e38787948e3308244808719019e11dc2cf491b801e082448081df0e32091c2cf847701a52406103800b0aea42840f089e311f707dc1b082ef006923be2c081e08dbb002c36e88eb85e607da460c23d04451b7602486dd13e122fe1b5853903551b5e284869c83ab07540fa407b8dae0bbc03d483784b2087441b48bd8446089411d82351177097403b48b984120bd40fb48b5843a428241bc2090442088c854829904ba0bbc41b489d847a2272457c5750016085c0ef823f050522b62ba8ffe915715fc0c0489d8442088c14587848627144c189489984f602a40684893847a08fc21e435f86d20d7c112487d86c20d64112487b86d21b0a438c6790cfa17a434f486d802616043c9431386261a74433c33904451fee1fa80130b021fec1fb90e1097614ac28284690101219670c80d71cc9216e1fa885787f218e61e083c50a5218e241dc23f0af617223c2c00f047a280c3ae878503c520de1998076905b1a042fb482389aa40e2409c24f04411e4e111822103be078c3af83330f251e161998784900f0c6c0b347d9863619ea3d5c22304421e4e1ad878584f201da3bfc51503051dae38780e28ebf078c17b81de8ebb08f40078a0305ee078a3abc72d0f451d3e00582070e711d1628680808e73077c19d81e08e5f1294089443b8476088a21bc43b0ab210da36bc00b16f1076e4f0800f011a076c239820701a51b2629a86b48d8f0cdc04246c5883e26ba361c5350d6d1ae617d810e806f046c01b46a789aa1872352c225066a0882341c5c70a2e0592339c21103e918e625a81d08c4f11141f8461d87e2176e7f984808b8f0c6c33c867d044605942f483430d3e26240c145af848616ae188822282af09144c4808b066e055c81b4569883a0f3c0404565844a07d4110835905e2151a2b0c2250a8e08822adc5330359154e1b1853708aa06b4234810d0785151e13f833500ed13c610485a0899b)) (q (ReplayFast.packedGroup 6 0x25bc0dd835506a2185c3198a50934b06ec0cb8913037225bc1c3855d06520cc45158acf0f81264e0de88a50376244c0df884f035e0ddc40c859914d5206601f8abc8d0b17bc30187c10a061a322a2c1bf109e09c413a89a70b2a29da0cbc6af037e06e40d781bb11161a1409983251066065c29e85450a7e12ac25784b11316263c4bc89930be218c430b860b102e27241388275128a165c4c8481783720ba42cc89448c17158c1c681b91032203c35586190cae17bc301860a8c6315541bf86310d6d17c60dc81bb06920d3c4b086330c2d065e0dc8685026606fc419832511160e340d781bb070e17c44a2802b04e20ba440b861715722644360846515560d244b08633132605b406280db0dfe256480887510c9a065c2f789a495570ba4138802b06ee00fc55d481791160ba40df81b9026620cc138802b064a06bc2b383910d760d3c1bb816d007e03142328aaa8be306e43428133037e20cc44586af035e06ec1c3855d156e17c41b682e105da0b944b0899312b216544c884650c66185c35486190c6a263c29086ab102e1b8c54f8acf8c0a1a7a354c1b9037604cc3198617037e20cc23283250ac606bc230907d153e265433c85ef18ca1a34405880d0fb61b8c35489b08c6715541bf86330d6d17c60dc81bb0be20d3c563c617158e2b362aa837f15812b1e1c3855d158b24d434f4ac18d6e1ad455fc5eb0cf517c63428133037e06e44198567072217c413a8aaa8be31a140998ab7037e06e44198325111606bc1bb803f157a25e42f885991325182e34689948be31a1409981b9157e256444581bf106606bc55b832506ee00fc55e89790b2e26444e4880f070e15742f8869f0c16262a55fc68501b6222a2f8c685064a04cc35781b903762a7c4ca845d0d1a17c42d485ef12b2277c0a84abd805a118c55dc16d01892ade0dc86c10d7e26442ca8992955717944c849378c0624aa342c1bb0d0a2aac49b4aad8c361aaa555c55d070e1a7434f85e90cfa24d62aa837f017a1ada342c1b90376236c1a681bf1056222c2b38327155624d417684b10d0a2ab433f867909620bb435e8555035e0dfc4e487f90c96186435b4685837606e4357855506fe315455b86b30c2e06e40dd88db0a4e1af40df882b035e2ae4499827508ca27243c387f90d0a193255cc5670722179255bc6bd037606fc41581af0ace186432587f913922ab6136827511da42f44994aab8cfe222c555867915592ac6303892a955b1abc62a81bb037e20ac0dc8aad1266169c2d4873511da2994591802d005624742cc88e694cb06fc2b3855d037a29942cc83e11fae0122532c1bf070e0e440de80510096085c5324aad837606fc41581bd0b2a164c473805100562c8a555c55506fe1adc33f81b90376236c44586af037a18ac3198631120e0454074867b173d1abe2aa837f0cb21ad43574aa9837e06e4418827512e12a9e0dc81bb12e604d448b4043837206ec0214877837206ec0de8877026a220a01ec16d00792a9649a813313252a7e09985031329222e0dc81bb037a222c09988788f4b1afc17684b120511abe2ae83870cb21a740df81b90376159c30b8a99152e213c54f86af04da09d43d290bd14ed1abe0dd89130aba0e1c32c869d14f6140c19881b912de149c1aa81bd114a06fc42786bb035e2a944e488190d5e2a9c53b861b14f2164c5358463095e1e1a553c1af13921f840df89b1109d2a960dc896f0a4e06f445281bf109e1aec0d782e905da269c53c859514ee11942cc85df14d61f7c25786e2953f06e40dd86170aba0e1c32c869d15322a5c2b383910bca172c53b4a9da1060b2254dc0e905c23ec40cd4a99837206ec330865d04ad2a5e0dc81bb0cb6010e0218974952b06fc0dd838707220934008808695272ecc5968409176d20fe2108011141a0fdc0db83b68f43017418584db107e1a8c3d04a91842207dc02785a105e60b7a547c97f01012a3613b824c950b0154098813f1a0e29f423f87ad0e0e037c08d8a2518f529f60728a71825e0362534c3c1078a25761e3849312b9285650a87b0821b043429981a885030a0406a4a6380b21b62242c483090a0202530c41f07ed297602d8a3494b70f0c23483c494b30cec1564a578bce253a52ac5eb0cf927164e284d92009291e1fb846707f129162f486930cf528e6369870b0eca038c51bc13b051d28d600b84451fa128ce3d183f0944700148234407880e0e7a130c26104b601da50dc005141f054c04643e788fe0f9c1d049f3853626ae0e6828f044e0c0411148b789aa226e23f8fdf0cc5212e1a9852b07ed0b5e1bc831706be21c20ccc34d061a3e740cc42c78aba06e40df855505ae13b427582c710960e9444d805713e5212e0dd81b9071a06fc2b38391037a212c0088087085e0e944f085e504a2086c459c3d10ae6167a425c1bf037206ec2b3855d0a4a0c6c122816108661fce0028086858f0b5c2ae855509da13ac292839d037e06ec4f083b1044e131c3f9805b058e2d523f9c2c717ad0e761ce805300b62cfa1cecb6100ae2c9a16bc1b90376131c42589ab08de20145078a1b08fe1edc3b482d702c20c0414882b921510b5e42589ab08de201450d82d707e60e743f9849709d2158c2aa85670aba06f40af80d7044608fc459805316be2c045a78b630236103c45348b38ace0e442f2855506fe) (ReplayFast.packedGroup 6 0x65c0df85cb1746278459680570bb62f1c33d867f0b661f3c3798f9b07da01bc21f81bf0372026439dc0af16a5176e0dc81bb02ca06442ed80b50bae15541c3855d06fe196434e873b0d6a24645508661155d1cee32c855506fe29bc35a89188b97134c0dc81bb02ca06445db80b50bae0e1c2ae85cb0382176c26981b9037605940c880b50bae1cec33d8bc70f9a2ebc54a89c3138e197c4dd47cd832206e40dd816509a61cec33d8bc70bb62edc05a8bb30bae1f3448885b3123341e432d865d14d92446269873b0cf6230e2aa837f0d6921c62b8864f0b351f462b8864f0b391f363e7905d15851cee0dc81bb02ca06445db80b50bae0e1c2ae867f0d3a16cc3e7905d0e820e845d745db8aba02d42b384330bb615f4269856c8be7012458345db8376159c2ae80b5087210cc00881bf010a089c0dc816503222edc4f08ba309a6175c1c385cb8d3e2efc33d8bc70d0216cc3e8874b208913f62ed83ee89a706e40dd8165032202d45d98bbb09a62eec2b383910bca2edc2aa83870aba0dfc2f585e70d3a2f1c35a8bbf0d02135456d85cb15c502d60cb81b9037605940c88bb7070e159c2ae839106fe0fe411183f7044e0fec2f28bbb016a1a7c5df873b10e218642f58bc70d921a042d987cd0f8613f42e58a7f0cc22b6a27ec681035e06ec0de893f15d22b8c46184fd0bb2147c3d285f290e306e40dd8165032227ea39dc1b9037605940c88bb70cf62f1c34085b30fa21d2c2b68575208a2e8a05acbbb016a179c269c5831785065e2ae8387032e1a7c49a84d28baf2ecc5db81bf03760fec54984030116278454a8bae832f134c2eb855506fe065a269c4d30baf06440dc81bb02ca15541bf8bc70bae1abe35a85df8bbe197c32e89968bbf25dc4b745d7837206ec0b28191178e15741c3869d0aaa0dfc4ca89750cc21ad44ce44d3870e1574438436f8bca23720cbcabf0d6d064626981bb0322065c0a081bf037204ec4128ab911ba119413a86c1037a21d43578563071a0e1c2ae836f0d3e238427d83270bae185c1a785df095612bc25888d911a2237c32b858d0c1318b42b645df837206f40dd88750ac606bc3bc878710220b8417686ab119a237c30c907c8baf15741c3869f15990e260dd81b9037a21d425584b111b218c446f436f89a606ec0c88197028206fc0dc813b104a2ae446e846504ea1b040de88750d5e06bc2f7836f11c213ec193868d101a1b8c25584b111ae236446f86070c62232c30b82e507110dbe0c88197028204ec0dd81b90c12235a0cbc1bf0372159c1c8819710620dbc23285e512e10dbe2b383910bca064443b836f154e12c40d781b90376065c46784fd0bbe175c30b851d0dc61f7c0df883112e2172c4d845d7832221dc1b78aa7037206ec0cb88cf09fa15540d7837f09a61adc30c87a48b9f076455d44d389a606421b7c5df0372065c0c881bb0bae173c1b785190a3a25b431886168bbf06e40cb81bb070e157435d86bd0c2e2b144ba45cf8372065c0dd819110ee12ac257896b12da259431886170e76164c55481b912e2175c0df88310b32250c01580c5007e1f7c2ef85cf077a25a239dc1b9037e20c40dd88cf0ace157402f80650e76259a2ebc1b9037e20c42a2c46508c625c42c9896486df06440dc81bb032e233c27e81bf106221dc0d786e30a9620340ec836f12e216542c9894312ca09c455e436f832206e40dd8197119e13f40df883110ee1abc1c3855d0bae09d41b785ef0d3e010c22e85a70b52259c0a8896b0a8a1f0606d89548a8b06e40df8831071a0e1c2a2805f018a00ac15b81cf128515161c385670aba0e44126843d0aea073c1d1859e86df06e40dd88cf070e15744f389750d3e180c4b542b38c06243a0cbc2b30aba0e1c0cb88710d39065e0df81bb032204d44138ab9122a119413a81b90566185c35d81970a3e21dc35781af008619e427d8c550b52169c474890d06de2a9c17684b10f0e1b8c34387f70c990dbe0df81bb104e2994591802d0056242c2cc88e4856706ec0c881350ace0e4415985e512290ace0cb8191026a15541bf86b70c320dbc55382b3032221dc0df81bb026a209c232851f035e1e921b7c55506fe1adc0df81bb026a209c23282750d82147c43b81b9035e0e1c2ae81bd0c6618c44818115122203a41708b8f0956193c34f8b972172010a159c1bb070e157427d8919121e182434f4197837606e41aa8ac68323065c2b383910322179453b4191837a065c452836f14f212c417682b30376244c0df884f037225bc0d783870aba06443e0869f0a8a05bc01e4545837225bc0dd8355126a185a01ec03d08ca09d40b88786807b09d401e419184ea0bb41988545007b06440c78377007e00f22a2c3310a06119413a84b105da1e1c2a5818d03b200f21b7c2b3032e06f445281bb122606fc42781b912de1abc2b1838d035e0e1c2ae854505d20b8417289a714a228ac2ca863314ee185c23286850d3e195c2cc87c10c3229ac28184af06dd1a163038a748567065c0dc896f0d5e06ec1c3855d0d7a2bec15987c08a8b065c1a889a50a8a06f445281bb122606fc42781b912de1abc0d783870aba0e441bb901d0eda00fc40c90690ea229ac4c989a7005629d4342869f0f82164c281845d040229dc0e084650b5203144de805f0499264e0cb8351134a15144c943518372))) (q (q (ReplayFast.packedGroup 6 0x117c232873510aa16ec2db825711e204c4347880f13920ba417688e702eb16544284131832e15540dc81bb06fe1964060c65d017f1ad430b403d832e01bc2d281bf037200f44458133106605d40e3813106da0c241a585f110a212c40608257153e1174404880b101e1c7437083290b9e04840b684590df202fa194c197007a04cc0dc81bf1066222c0ba81c7026201bc2d2830901822a7c12b845d101a20644bc880b0fb600ac4a2859713da2152060c197007a222c0998175038e04c42f88851096206e40dd834f0c2e06fc419832500de16942aa81af0ace0ca442a8465066205442e0897d00ca14041a887df007e1ea437180c10826110c04883e308aa26121a8c1bf037220cc23285e08663119403182310f8a1f5c2f043298aaa0dfc2da86b51ffe1ada0e3c1bf0372065c01e8133106601bc0dd86c10d7a21544ca85b70b7225f4045806515dd05d60df81b9032e00f4099883300de15540dd837f04da09d40a888550b722b040df81b9032e00f4099883304ea215403781bb04da05442dd897d00ca16e412b86790bbe26245a541318372065c01e8133064a222c0d781bb070e1574098853d0a7e12ac25884af131e262c42889790c62205c30b89c90c16196454c86030d3504c60dc8197007a04cc445806f0b4a06ec09882e105da0b944b0885112b218cc30b817304ae2a7c33c8a9908ba2034401881102ea14844c786350d661aa442a4175837e06e40cb803d026620cc0d786e308ca1aac42a86190d6505ce2b183870aba11843028a550d3504c60df81b9032e00f40998833064a222c03785a5035e06ec365901d06ee1e9c3ed881902622aac0b981750f0e2a7c28087350b6e1b9c42a4175832e00f409981b9128a25e403785a502ea17742cb885482eb14ec04881b9032e00f409981bf106601bc2d285550376159c1bf8447130a11541f183bd131e148430b86b50d6e17ac33d85bd12fa01942094173835e00f4192901d0262272440786cb0dc206fc0dc8197026620cc03785a50aaa06ec1bf8175018214ec031806502a21cd42e082570d1e19643574131837e06e40cb803d026620cc192806f0b4a06ec22f84650e6a21542dd815100c60e0201ec19700de06fc0dc81af037606f44b788a5109e04c40e383290662214435f84b102e62914461861706aa00f41a88a7682eb1b2c3c386e102ea03021a8c6bf0b4a1f1c3268a7b0ff216e44e4826d13790cc619481c7026206fc42781bd114a065c03785a5035e0d441988af50dce29dc2ca8593134e01440158b1c8663065c1a88329038e04c40df884f037225bc03785a5035e06ec52288c30c2e1aec1988a7704ea00f44e4853f101e29d4348860314f50cc60dc81bb032e01bc52288c31232185a194c1bd114a0bb4172885114561a140de88a505da214417085cb00de158c1c941c78bde05ce0de88a502e6036c5154173871a0e1c1584131832e06e44b78131037e213c0de88a500de0dcc196817306520cc44de8a2b14f616e453b89330056071c4d385ef13bd24ce0df884f08ca01bc2d280c5007e27020e3c9bd145606fc42781bd114a00ac0168025134e29ac36a81cf0e92071c15a85ff17c51106348845f08811b9e13a84650dcd24460dd81bf1056244c0cb806f04da09d447685b910a917f60dd85fd12551f262db8a968d1311943e489ec8567065c499806f148a17bc2d281b90376230c30b82b3037206ec46783550a3e06fc4138877037a010c54b84fb0d12200c40588110fb61aac30c89ed122a16542c9891111c924ce0378a450bde065c2d281bf037206ec0de813b0282209443a88c30c2e198428e834f12662384193868b1006202c40887db0d5618644f688dd0b2a164c48888c4926706e40dd860311ad240e0dc81bb032e01bc52288c30c2e24dc54c4855837206ec499813313211ace0dc81bb032e15541bf86b30c2e222c0df81bd0b2a164c0288935120600ac0188854926b06e40dd88e70266251248cc64f037e213c0de88a50b2a164c4d3891180a200ac481cb23163e1a8c58c4851832e214453c4257832e06e40dd825690e70d3c355485d8ac60e341c3855d01b60ac42458a2890a73eac383800290a306e40dd8aa48b97065c0dc81bb14a2256c09a8902832f01bc0cb85cb0f6b17ac7fd4777853a1ed423e473b837206f400281108b7b16f456b46c38cf619e42f586c28bb71ddc4074197837206ec0b289fb00de06e40dd8165032e088c11f85db176629840dc81bb02ca2e8c0378563071a0e1c2ae8a57177e121c5d582af053a28f22edc1b9037605945dd855506fe1ad40cb873b0ace0f8c2ed84548e7706e40dd816500de26245968bc7037e0fe45d98851088a1cea428c06f037e06ec42e8ab514e624a432e806300ca2acc4e585c11515065e0dc81bb02ca065c5a981b9037605945dd85db85c616145d34197837206ec0b28bc70aaa0dfc35a8bbb044a01bc4c48b2d071a06fc1c3855d072202441328a5717561a6c5df8197016e2c1c24b8ba3055e0a742ed8bb304460fdc530822707f641945d747cda12e1d222edc0910aaa159c1f1844508aa28ec3308a268b9706e40dd816513f5134e59680b7160d0fb621383f6832f065c32f865b10a5065e428866110e5064605b8b528093085c02440b5804a1b52037c14f09a606e40dd816503222edc05a8bb30bae) (ReplayFast.packedGroup 6 0x217443b403f807a065c03785a5037e06e40de8099026a04ec418888312e600fc2cc859512ca25c455489ed10321f7a01fc03d032e026409a81b9027625cc0de8883128600fc4b586070f8100fe0cb803d013204ec0de81b9026a220c0df8831005609c44b9806f0b4a158c1c681bb0cae151401f80c500be018c032815112ce170450380430c5618bc31685eb0bbe284408a8b9e807f06e40df88310ac615140de8883005609c42ae86ff007e1e5c3ef85e112d625c42c98965095e1d5204cc03d032e01bc2d281bf037604c415980c1013205d443b8827031a063c2328463122a164c485418f837e06ec41388e5005609c40c780c2831b06fc0dd882711ca00ac13882e90372233c1c685a5035e0e1c0c3818d038e245436089ed0dce1f84366820103820a8415b88f8838f06fc0de859300a22c0c0cdc4a50785063e0df81bb104e239401582710ac6157437f803f0f2e1f7c2f089150b26242c25783cb073212444874175871a00f415980c10c32065c0df81b903760e1c0de8141104a21d40ba88c505d209c4015818f11ba164c02888d1163a062c3a9820103820a9415b88ca831706ec0df81b9104a118c0de8875095e062a0c7c1b9037a06ec0cb803d028221d40df8825005609c4174814300de16940d786c108ca27b43ea87df0fc2204401f86cd0186031410081ff003e1b4c368870b0de2063c1c486170cc221ca0c7c6e309f23eac0e180708133065c01e813100de169404c8599031e06fc0dc81af037621dc41388cf122a242c09f851f0d8209d423289ed095e00b43ef803f0ef61b8c06183cb09f2025483a418f807a065c03785a5037e06e40dd81bd0282209443a88dd11a211944f684af005a1f7c0c5c77b079105d601e8197037206ec28e85190c2e18c446c4131837206ec553814111bd030601e8563071a0acc32b4099837602642ca8916813300f40cb81b9037605042ca88de807b065c0df81bb007a244c415809904e209d4473885502ea00f404c81970376244c0df882b04ea2154098827111ce099c47b83750372236c0de887906fe12c4060812101ca03a43568906818300f404c891104ae06ec0df882b04da23b40378197122609d442a85bb124213fc1b985a50e3641a4060868e82e7061c0c78701024104c60dd81bf105609c447381bd10f200b42cb891c813306e40dd803d11b606f443c81bf1056244c0cb806f071a0e1c0e3818b0122061c04c89290612066c1b88323064223b447f817310a212c40988121005600b4473891d039e0adc2fe82b4826301bc0dd803d038e244c0cd8197064623b42dc88550262169438f87db0bc1066e0dc81bb032e01bc01e81c70316024446d81bf1056026449483090c2e1aec0cd818f030e244c1a681bd10f2158c1c681af06060ca442882e50efa20443558619126e195a194c4b105da1e02184c5550ace0dfc35a84550b7a0fda181c19b037600f40dc88db037e20ac0c5809711ee065c0c78091038e244c1a681bd10f206bc015802d11ce24742cc88510d7e0bb43be876d1022404419883030652185a181c1bb07220dfc355861f0611066e0dd803d0372236c0cb81c712260d340de8879035e0e1c2ae819a8317071c0dd803d1226065c0dc88db069a06f443c81af070e15740c5819b8cb20c0c34d85ef1186185c35d890310a212c417690bb0ed9062e0dd803d1226065c0dc88db027a06f443c81bf1056062c011802b004a239c36a874903360c8c19088ed039223fc4f481cf05c62d520cdc1bd037600f443c81c7037e20ac0c5802b11ce00b448e859910a20bb435f89130372236c1a681af06ee1db439f90110662066c194c6670569066e0dd803d122606e446d834d037a21e40cb838d035e0dfc30b8a550a4e066c54d80e506510cc60de81bb007a21e4473891d0b32214417684b1070e157434d85ef0c99062e0e38131037600f448981b911b60d340df882b00de158c1c681af018600fc0c5833110a2195c1728461148a23fc57d832106ed0cc60dd81bf007a20ac09881b911b606f443c838d06fe26bc07280e906530b64483418b837606fc01e882b0262030c37d8811007e244c0dc88db069a06f443c81970c320ca442889af01d203ac0c58907125e1aac31d86168653071c0dd803d122606e446d834d00de06bc172832906ee0c8c19088ed11fe16fc0b9862b0ad90ca60dd803d1226065c03781b90d821aec57d88550c2e199c2da856c85cb06f40dd803d10f20b84172890711fe18cc0b941c7826206ec01e8913032e06e446d813d069a06fc4158257038e14ec27f87351256030456686170cf20ca41b680c30df60cc440889fe86db06f40dd8879037e20ac0168025123a41ac1a8c3a318710cc606081bb007a244c12b83270d7a06e446d834d037a21e403785a50ac60e340d786fd007e41a41bb868b05da17bc32b8850865306e40dd8197038e00f412b892b09fe1cd446d81bf105601bc2b185550ace157404880991252115420f84888613409c48341c784ae071c060c6590aaa0dfc0dc81bb032e095c01e80c11225071e0dd803d12260c9c35e81b911b60d340de8879032e01bc2d28563071a06bc3478803101e20444e482e105da0b94483885111fe18cc30b85270d5618645588656826306ec01e89130372236c1a681bd10f206fc415819700de16940d785490a82)) (q (ReplayFast.packedGroup 6 0x1e543c8874b0f8615bc2c490450bee36dc267c22708ad121e6dd8399099e13c44bf848689e3141428683f6899f15bc6db84cf08be31f4072856b054a046c44b82e7024a0bcc32044cf892611f4265c7ad09873e5c1da83a0895b12ac3db87ca8957017436c448f89ae2132246c29d218911ee3f1847a88cb089c409446383da0a32230c3c70335117e1ed83c288bb135c02e8fa088b30084221876720ba3f041f386d4888f07a41464443853a20e2220c7b313010f2e247855709190ed615287430f7a41142d685f687471f0c3a343979b86100c6e243939b0a100c6c3438f9b6a36fc6db838989aa0dde201844886eb124c15c86470c810dce3b384c720ba0ffc1fb437183fa029a1b7c2410b550db62138989048a286a1abc42501010d56277803c86a30a741a742dd85ba17d21a7c30b09b23f121a6c3f507f20fec198c4c708910ca6263832387f60fda190c0e3208a05ac113808c86131ecc23f407f8d7601fa0edc23d03b50c0e0da87a485ff081c36e42e58e3206fc48d42df86b61e1215bc3cd0ad104c623381308567107c425427584ba07d2138c281072d09b62b281f884cf0964568415b8012056a033c34300cd0266258809884af15d427842038a061172086c363021908062bd89cc83b30dac4cc41c7892e24020d7c4b7071d065e17f82de831f130c86d418d8a2e1c0a0c5c1f703f2081410188ba8313001c02580d702530bec09441758686143c34e41738afe0aac0ee41518536072a098c5590abe11a4077c3b7076a15f424540c586fa0e2c16a40c389ea153427940c185a607e205fc4ad0c95026e284869a80df0ce4336869a80cf16e436b40439ff61a7a01fc03d0aaa06e40dd837f11b6019c02181b9037600fc03788e109f6235428d8567072204c41b781b9037a06ec43a838900de238435e81bf104a235422c81af0a961c8c05f88df05da04840ec86e3101a09d406080ef119a031406180ed00a6026c36988c90e16087446385a90f12038a077c55506fe252a060c1b9037a06ec43a838900de238435e81bf104a235422c81af0a961c8c05f88df05da0764350830111b2030415c81310242031406180ef00a6026c367835711921e1c10e832f118d04c60dd81bf037220940de8875005600b446282b511a103060dd81b911b206f443a88df119a045407886250c822e6a05fc389037206f40dd8875037e20943198631119a236417080f1024200ac01688c50b322342037c3870aba19a434e4067807a15541bf86b50ce215b40dc81bb11b600f42aa837f0d6a19a447084fb007e2ae446e855506fe1adc30c81bb037e06e44128465071206f443a806711a200b4037809911be18cc318858f119a045446c805101e22c0a04cc2ed0c9501be0dd81bf037220940de8875005a062c3fb4067837206f40dd8875035e163446f87a50a320ef446c40438ce21ad201fc55506fe1ad43388ffa807b15540dc81bb06fe065c01e8617158206e40dd8197007a185c03788c30cce15b42df8222807b00fc0cb803d008604ec0dc81bd0376050443a82ed096206fc41286bf00de16940d786610a3a0d3c03388e109f60c9c347880d101e1b8c4e4845f08ca09b446988dd0b760542033c043069e00f401f8197027606e40de81bb028221d417681bf104a1afc03785a5035e019c27c88d30b6e170446e815106461b9a033c06f032e00f4021813b0282019c1a7851d0cc200fc0dc81bd037621d425886bf035e1de44088aac80cf06ec0df81b9104a117c23288d30b6e2372021c03d032e010c09a81b900de019c2bb887701b625542b6860112d5010e0378067148a065c01e8877037e06e40dd8827119e04fc021802d004a242c04c84f9099e24348358351121d026601e8197037206ec46781bf104e21dc0378067148a230c30b83550a3e17bc01f82ed09621afc0d78099017e1fdc3fc86e31392117c232890d122a16ec2db88f0817f12c430d8648813306ec0df8827032e00f443b8043005a242c01588e504ea165c48a4043837206ec0cb806f00ce29144618617007a233c28f81bf104e17bc01f887705da12c435f85a5035e026405f891501820dcc13688e90b7616e44868441008503060dd81af10ee06fc41381b9119e147c05f891506aa04c422f80c10f92243205fc27508ca04c204cc1bb032e01bc01e84fb09f2010c48685c10445019e01e8197099606fc0dd803d032e026409a882700ce245428f803f10ee12c435f806f0b4a06bc3444067837600f40cb8099026a147c01f887709621afc0378555037206bc1bf817502e623940c6854b0dc60764406818911d2019c48685b7031e02fc021418982ea06ec2d2838d070e16e4021878912c623e2033c1bf0376209c1368067018a00b40c4418f82ea16940dd85bb0b6e23c43478042831b00f40cb8099026a06ec0b988e5037e209c23181898b2e242a0b9c06f032e00f409a8175037e06ec413851f007e21dc17684b10d7e15540dc81af06fe05cc22f890d0b6e010c0c480bf8cb2196c05f4189826a06ec0df8827035e21dc28f817502e6117c48685b7008616ec478802b04e21694060868f0312202438e812082eb06ec27d84f9008616dc4864173805609c4098c1730a96076406140c1837e06ec41385a5035e150422f890d0b7616dc47880431392203c3474099832e00f40dc81bb119e) (q (ReplayFast.packedGroup 6 0x286c46048558ae23b4a429c52713ad21468098070909f15bc2b88f3c909b1b543aa484b8a6e06a241cc055106708b47c748318ae215cc6b1482780a63632412c2a51e79206602a82a510a5205e73c80d71c59200e4018e309027103c408c05520e9203e02a86d8901b08b4822480381ae39f23fcc7070ec11fde2b88ee08fc705f419b87e18682088a039c07301c11f7e14f8faa8fb736ac3548eb08faf41d436c87d587f61edc85683f68f93014c36c47c79f4a0a3a3e2c5270a761f063ca8487890e11fa3d9c0530da91ea637b80a08f4b052c39587668f1304dc36c47878daa1c8a3c2c24f087e1be20edc4e90cf501ee4f0827b047a0014132864903b601ec0d882b08f030fec84b4755853a1d52190c3fb06411dee27483f88ca315ac328863c8edb0a6c7c747558e921d9c4d547538276038a293c74b0a4d1cfe2b8856f1eb51cd63808f288e470a6c2b24719854a3e3a381c57118611c063b3874913e51bfe18589c48dfb046407c46fb859a07e2139c2731ca91bc673d80d71c5d1b8e3a58769135509ce06b8e0882ab384406b8e5c80f300141fb83f5011211b40698273070a055403c468585a607da044c0050dc6022404383410d091b9e14f80e08dc700141fb8155010d1b863408a428dbb1b64366ca390d971edc23f46c1800a282235fc4d700ba100c3448ac28d7b297c4cd46b3818e001435946bb89ae017418446b980ba135c2558a328d67056c094c12900991abe15280e10d5b248c1d046ab87ee131c23f87ad0e0e1d0c190c005054a0c82354c46f0d151a461b381a88d17097c1364689a1661e3a342d03701061a1203cd03700f21a1628583f68a2b02140448515206d08de11b8222886310c404043b58bf608440fa81f7035e0ed2338d05d1f8219a6853839e8ccf18ec6de466386ae020422583f48cc3124c22f465d8b0e16146f640cb81961152283c3f907ea14a428384ee8c9b113c1ab4649810a2b74046463b8b0636e2027c00507b6013a319c04105d518c60dd81bf010918ae38380e08c4b082c03b433b89aa28c20d8c33b0666088a03fc1b100fd187e34086628c372774046461781960222305ca811099181e847828e8c0b0df41c5820b11e5180e1b4863e8c0309740fc45fd86b201da1abc41b06ad17c610881f68bc30f641e145df8cde0ce434d45dd8d9218fa2e7c2cb0d7207da2e5c28d01e203822dfc077059a083610681f68b7b03d407888808b73049c44b45a986ce06b21dac3bd076a16a22dbc27b01a516d6152829b1b9116a61de903b0b45165e5b6858316cd15266f585831be10cd619a808a8a7f072c48487468a7b0da435a43b584fa168a1b8c16b01190bae1758370872f1d2c3b485488727135c502847f078e254a175c53d0726377c1758dc905360e5c56184030f2a14fc3ac43978ade379a1c9c53d05d60e641e582a5076a0e4c3ca87910e961da47df87c3039617d40fd81f7057211f414686211b02132c6e54393854a15bc1d0839f072e0e4c1e3851d0996417c1e18657092629042a08de90c4628621dac2a50ade0ed43ca87910e961da47df87c30396073423e85f703f6089c24981f707860ae42c4828d08ae37121dac2a507420e7c1e383c3092611f43d68707076a0384004821121ad14f617583990a7a37ac2c18df1099608e42b785211b9232246c583cb024a046c14d88968b2b0a742a4453d85d6165415285970f2a1e447cb874b0ed23efc0e581fb03ee0ae423e828d0a7a36022cbc56f07420e7c1fd83c707ee0fd4263844b10be1d243f381cb0bea07ec32381f521be168a2cac5950f2a1e443878fbf08fe11f4263849307ee0fe452383c308be109422783d701022c0408d82a501c116562b783a107f60fdc263847f0a421eb41dac707054a03841da811b190914fe3b4853e8b272b242fb456989ae0fba2b2c7490a971d9c2a4c53f039515161fd83f7098e11fc50f87ad0b5a28722a0c29d08fa1ddc3d687431f2e07342d683a08a7f07ec867828c8a7b1d843d6847f098e0fdc1fd83a10eb21e440fd87c303ee17d415c82d30c420a346e5453b8f5a1edc3a185278ed227ca27fc56f1b4d0bae1758da51b560e641e584ff1b420a7c2b7905f0a3a132c6d38dad0cae100c52086210fc913fe6d5856f1b4e100c3f2849309fd148622f83db0bf6084422581f503ee437c0d785a285d736a42c18dad099636ac1cc83cb05d5132e0cd82d320450bae6d4856f1b4e160c6d682391afa13fc24982eb0fca132c1fd801907ea31ec1de907e8a3f084402744ff9afa0f0c22f83d718f6049c08d8897053e3682265cd7d16aa1f9423e83fb0f5a1edc1fb83f51f2e1b64227844b073e0f1c1e1849f0102137428484df1b5e36340d38681150a2632243c329074111666dd85851bd50e3e2438d9e86e30e3c26584870b0a0dc42c28ddd1bd611646e344cb899613fc1c7858506e114761eb84a107850dc66f58d89054a0dc228dc74903950dc62c38ded094a066c22f83c706e2321a265c38f09fe16146f584cb07ee0fec1d087950ed2110c6e344cb8ade379426384cb08fd13fe1c784878b0a36a21c7cd9f1b76121c1c744f98c8e17d21c7cdb50ad615bc6db838f15861e543c887691f7e1f0c23f84c71b620a744ea8fa2890f36e424384f58b0636f2243cdbb0732121c6bf819b1b620f1c1e5829d073e) (ReplayFast.packedGroup 6 0x192e48781b910b609b422790dc831f0b4c252819b089e437408ac1f7031e04522d6c57512120a7c43985ef018e16941828eab1a661aa44908853026e18cc5a88cb0860b0a7c03989130eaa1e543f4870d074217d42fb80e109620bb42d69045149a1d1c31187650c963e8c3f683051539031e2ba80c685d7007c53140c7935e007c063890f135617bc14f804110e60bac3e28d06818f26bc00d801f025e0364484829f10e619c43808da51a6632c4063845f02021b024d7c9af13620a7c09b87d6936326bc4d5c7c5135526be484829f11b204de33888530ece1c3c09b49ab8b0a1fda4d3c2c115fd269619982b0933b0b0484849998b0a3af24cbc56f1d75265614f8fcd158510c603288fc885710ac2184993854a1ab24bbc11b12ee415a356c4050d5926466e18eef18221a2a4c7c56f1cd526363a587690b2926160fd89da92fb046c07049798b0a23324bbc70b01c125d60d889d305590dc61fd837088a7114c226808092e7128c22983c492e312e4359496f89d20fb24b6c403079101ce2b780728a6714cc057496b931234ba3d2c7a505210f9e82e8fc107cd25a633887228313062402646898d120e82039c57500e502fe14f80be8c17135c3db87a30f96124c305496789ae285423f49638b0a3a5205fc0e101da0a32039c85300e602fc4b18dc50d52259679d85851de1258e2938da70d5213fe27f8ed892c305ac071407380e6256e02d801d11b31b6442940738aea01ca43bc4e907ed16fe12c85be89ff16147564073817e01cc27f887700e613fc46c43b588be15c41da4913853a1b8a27fc0bf121e13fc2b7890f017e37146f285711bce0a742c289131b6d23161528faa80e701cc05f895b118a214c3b48ecf003a3ae436c80531a66262414f87ee92b701cc46cc0bf10a6149c46c407392b615bc1cc80bf11b62f6c76c885b089e02440728ebb10a61c3c3b485851d5a09b412e81ad110617bc14f804100e60a324adc56f017e23e442987490e1e1f1442782a5133603840fd81190236013c668495980aa343a4a1ced10fb71614755454593d60fa205fc9430a8a02fc07287da92ab161474747db81b2245c2018ac30f1e1e443df8fbf08fe131c26a87db1b9a1aa44a9cef90b0a3d1a48bc9171b8516fe12e85be928715d43388853003a151405f893f12061b643f383b11aa23ae479985850b063bbc79b826d0ae208e412e82591e6a01dc4fe836f1e71240e02d90ae90a30154355480d803231ea355c40f02da21441d045458aea250c429874b0bde243c05f85451b42203448e454581ca03641cc89430ce21f9c3e788530e960d3446d80bf003a24fc36c85450b0616141d889531a7e3a9c77b89030d550ec60028b39076218c24a9c5ef0b4a1484020844b04da437c4a984cf854a411426785f692a7243c69789071d8115161a68ebd1aaa0a9449986ab0a8a3d1c1f987da9297007449f4943921e02fc4a189458ae237224a1c0bf0b4a007449f85711aae3d0c4a185851de9250e60e885b1e86243c29080790c9a239c2c18f48927f103c49bc05320e924d61a18676926723e43f389fc925f100c7fe47d58faa41d2494c2bf09c6137433149238b0a39ea490c3b508bd24763198d0a92373af448cc5851d4d245e35489159dde24462c28f32817f039405f84031586172c06c878f0f220a6c14f87bf1f7e11fc26384d508061f6c2ba85711dd11f6e2b5831b0a4a19ec1138aea8f2f052c3b9c0f505211a1e502801907b6331a206c3db1409102e2b48a050f360f1c83743c980b6432a08fc29f0b96102c206840f08fe287c3d686870e0e3e5c07180e1073e05dc08d811f0e661e5c1e445cb8fca0e843ca870f0ed2172a05fc575017d0afe1fc864d07ed0aee0c3900680f708f4460828b00f6088205fc7db14fa24441cc85ef0796010414f856b0a7619c453487670fce0a3414785f70bea0ae416282bf05760c9c34086471daa0c343208773077a404405f8a2c922723e42b24911869a0e642f783cb00820a7c2d2867108961d9c3f3828d051e17dc2fa82c5057e0aec18083270d02089418690df0ee628fc80885a70c9612a43f247db8aea1f6a03dc15300f5243e228890510b524362ae8567037606fc4f0843c9217216c3c2826c8fb71f6c484c53b10a9214e3db87950cd114ee429853b214d23c6851847c8fb71f143ed857111e21fda3edc7c5069a16940f286a90ae214843fb8be30fb600743eb858300a63b9c69c890791ce193403c485791e6161442b490391ce1932480c5851cb923fe2c18e6091f341747e0848691ef007453148579796215c6cf48f39b522f7c42b48f18b0a3ac2476c493209103f607e864891d319041b2c3650d9118e61f9863891cf0f5c472c49f0785237e11687ba91bb127c2f048db89e225fc2444857924e114442b4651893e19422b4c05d0ad123662b78f3091ab38ac06b8e7691a338a406b8e74919f15c478548cd8ae23dba465ce0b01ae395a464ce0d01ae396239fc5730e7d2316462857b0afe3da2462cecf0aee3b4a441c56f1105230e2ba85711c2522ee2ba8e0c90ab15d442a48a58aea15c472f41b3836606d406e46c78d8e1452441c575110504de0718137051d222e7e08564910715c476d45db8bb60c3243bc56f0aea3b3a43ac05d09ae3fd41d64873881e1ab63568faa90bf103c3f2485d847a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x118400f893f0c26035c5dd889d1a51184e5c9889d1a4111866c480d71b2d0a5e2c2890f004e00142308001003e0a5c268c8730ffa1aaa230c02710260a5c1a5c0590fad0a5e5b3889d1a2509a64618269033109fe327861284d3009c0108a6908a216140da8c191b8e227449f8d54836b008401380050582214c36d8769051a0a44149830103c208940fd824f03dd06660cc826904fe100c561878f0f221e747df854509aa0a5c06b85850b0e06d474f429795861e3c3ce84030f223efc2a284d5004e16142c38e511ffe393a13fc5851c82035c74742699186161413486bf1e6509a635f812f0b0a03641348f7313021eb42c38f971ee211841cf42698d7e214c3b4870f004e161c4ca829f15ce0a3c07181ed0f1106664618a7d033106d60138fff1d39066613f84030042009c56189030f1a1e3c3ca8791201a1d343ce87bf0ed23efc2a284d5099213442c2858703323d1c7ff8f44833300840138005058226bc2e5829105260a5c14a81e103c606640fd822701ee07bc2d985b11fc606d41a5868d04d243424ddc29301c126c62f58f3884ff161413f8f33135f0b044d5c8530ed22b9a13fc5851e66161c2c28a690b4a009c00282c110a61bb43b4828d052607840f181fb04fe3dbc0728f7120761dd44388ce9132f0f1c01b49958ada1f742f58f74932308f40f149718a0e0f1248bc05b1ff924261f38ffc9187230c2c281550b0a245c4618e5d1d7a009c16089711dca24242c38ee103023b8a4b8cebd004e13a42b683f70bd20fec7708945853e172a48bc8c30b0a245c0aa491d9afa035c6c649178b0a23ea484c29f0d02164c57348fb804e3b442018ac30fca1e4424d8fbf1dc611fc7ff84d51dc9230e461858514d2114446dcda90fab016400f82eb0fa9230e35f88bf8b0a3b4245dc43f07e9229607280d8905b0f6c10881f50b3e013423c90de8eeb085c1ed8775009d205e08581f682eb193c0f1861302ea183a404c3d50bc9098603b8261043f0c5410f47f7861e090410f47ed88be0f6c25747a787b62a423bac1970b411ce6104864503ee07840ef873906fe159c1c682b1217a1f4416c47718e9e43a410389e303ee078413b836113a601da3b5c5871cd91d562c38eee8e3f100c02e906c8e372f0c3228e708d83160c7604689853e20b2325c5850b0639c2323c14b01e60a42322d0a10412078447d81de806b274c01a45038b063c32265c019004233021b2c6410c7a0d941e244c38a2610f201bc019006d12be4b8815a822b132c08a418f802e298a08ac18f0545030608a80c109960a8c29b90dc86e7129406c43719d6a3ffc75940999dae3ffc76a4073803e24fa014c28f06e63f12013c027005201cc04c856f102d05be1138524813300a40398027013207041cc857100820f2c40182a509861eb4429867108fa1d2c3f38493208a17dc1e182270b12115a013c029004e016402a8099038205bc4878571123905be014802700ba016448b402794e204bc01480270b4a1afc28188d902de243c1b882e9002e15c4290838199ae160c66942e99b96160c6e3416f83ca15c44c88921002e333a013c099005201cc42782a5095e214c33888d90e1e1d2c3f380e301c23eac82285f502de0ba4013826b096204841c0871a8a0729c404c80290d7e140c48787d70c8a0a9426184af10e61eb428e847f03d6131c5f782bf1a7d19164a2801f0ae23bd2281c09900523bbc2b88f35098612bc0f5800289970a8c08a80ab01810dc62b584a5022a0b4c1b844af8132266c186c74b10a502662ba80290132265a139c4051a310266014809901ae09cc2ba8e5484e715d401482730bde1afc2d28eb9121e3af46d0805911b2161400b8ea70a4232b2139c5750ae23afa04cc02900e602642ba82728133169403988c30bde1afc45d8853121e15d40398d7d00b21b6400f8017099500a629d802900e6214c33887690fce12bc14f8ae70bea0ae43238099061a035c0ed86230c890c362b785751c1d02664298769095e2b9c14f828f069219c43f385f70e1e038c281832700521a0404c84031ffa0c3402b87750e6e05da04cc64b0ce21f9c257829f0bea191c429876915ce0ae4014809901ae076c322464b8ce21f9c257829f0bea214c3b4862315cd19162ba8e6083b715ac2528640813312bc14f86710fce17dc34088530ed22b9c1478349060217d438780e105da19fc039856b01b2076c31185850ee202620edce4103b639422d6c3690d9112be0398029114a035c4614371917e1912063c005131209141b840298a76031c25785ad00510dc6180828f0ece1c3482e80e306e20e822d6c29f00ba100c4ca8ac30d121e5409d876a895f220c35f80c6882701dc106c2cb041904de14f828f0ece1d84386905d13a21ef47d580e101c60e7c1d085f502e212bc22d8412818f031c2d680298ce21f9c42987690e1e01cc14f85f70bea04dc1a786dd01c2038c14782ed096204ec101847f10121eb438e8f97005204822d6c8530a4e220a209c2ed0242104c3d3871e831f063c06044cb9c0e2484647411585a6129408a819a860b0c0414840c7818e16b42658575053e21cc2f7812f0732010418280d911b61474360864b12ae214c387876901c604cc14746c1979634b41a789291d69132e2ba85ad018e04bc06c87c50fee160c360857109963b9a360c5711d61) (ReplayFast.packedGroup 6 0x9c00283290b06372c610882d0c0a007466b903b127e046c6ac80e100f20a9432688e91e910ca653484510b4a009c0028dc71e8a007424d893f0fca0ca46aa44c9811223e43f380270ada214c3a58a6908a2112c0e085a507323ffc2f389750796132400e86d9127e0ec413690df099e114400289071aad13266e689331b910b867a389331e850a86013856d04fe0224378858305063ffc2f384611266200a13fc8530ed21d2c4f980888457193c13f860f0a1e12220e1c29b060e260c0fd82b90a7d06ce0d9822b054224544298089080625b41bb87e512123ff426484930f9e000402b83c3078e070c164c45f197a161466942a1836608ac07280890b4a009c002839905423ccc2c18f37105a239c09380bd079607046678f350082046c15288968543009c4298089080625b41bb87e512123ff426484930f9e000402b83c3078e070c2d280050d5220b463f41c38e1e1bb408d803701c2037c01981c305421b942d8422b81120a6c4ca85cb07f6103c201885304530a6c002870f0e961da407181cd051a05ac11382c1011a350a0d9c089004e06cc46a840315861f943c883890f8611847ff856d050617a43108803054a17d20d9c853132a022414d870f0e961da407181b301c205440e6828d051e0b84115822d045207a41a489ad0b060b243b790830e6e1df42a18176935b388406b8e6c932b25a4044494b8b06372a48ec5831e99241e4168906921b26b44c148fb88a20f1208fc059003a061c08f86d291d30f5c32a859a918716147bf487385260e5a268c4d906160aee02c82ba86e323a431e43138c9e21c42d0828720750a5e623889d1ad90a0e73f80d71c6506661fd87e481130c4c141808903320a5c4878d9f00b2214c75788f70db2160c70380171d66129422f8caa862706640448283052e2f2c7578e5301ae29a4703844b089e11441c78583003a3acc473893f010234b426f82be81130a5c0138089025e0454429890f0506169400283130b0636b402c882d0db2005c65c4313852e009c42980890506169400288f300b20dc436c411f8e2603ea044c4d1052e009c534844b121e0a0c2d280050b0621cc07288c317ce36b400e882d1d8225d4302893f023e034c69d8ee7011240b4189864d12fe195430848c390e60a5c0138a69089e243c14185a5000a23ec08f8da1179e007441688e7127e230c69748fb852e009c2b685e714d2113c48782830b4a00146d58be3003a20b4473893f1a72230e1ab807890e7134414b80270b0629a4227844b121e0a0c2d28005123a20b43c488e7022a0a0c14b80d716ee323c040801709be24fc15f8d188f13398406b8e1489a30a5c013856d121e0a0c2d2800511e6055475e801d127e34dc08f8ee10bce3b8c24d87e506530fec4168078823f047c194894486e3005c4168cb485070a5c0cc802705060dc4268890f0e72016401388530db2005c45788728e732d5c44e8d088e37216c48683f4822b045406c428386e21694013800514d2214c22584510dda1c3c2b6871b0b061ce41418835003a24fc3c4829301c2046c439cb0b113a31b23c4c28303c61e2411e90bd078e352c1e1862d0b3520d6072870f004e0e645ab8dbd18fa227447380bd0032046c6848271024e0f2c36c80df00c2207239cc5a5004e00141418739106a035c5d38c9b113a005c49f8d24906b009c5bd8c91113a005c49f8d1a8e73363c06b8d7e8e37009c7368db917fe035c44e8e211296351a17cc26720761914104838705f207821b8c5a5004e001432282090722159c1c381e10bca0be42b64297852e0dc42d28027000a191485082090ace15542b1846f21be07dc2ce8455078a042c31a84a686e3066414b873908060dc40138005106a2b0c5348ffd0f1e10fc02b879d07d2135443980d71cda160c38d487396f6227468d483583320a5c35f8739906a001401385a510e6191439c80d7176521ce013800509a219141048a03167d20d61b880271c3a035c73484d11a862fdc44e44d1804e001402a84d08e3739cc7ff871a8f1b126c56590768ee308240f04545892e1dc21b8c3710f1a100c561878f0f221e747df854509aa20d40138f1d0ada17a478c89451de51ff602d80571a111e3641a878c8d1b009c346478d9e120dc607285a5004e0dc42018ac30f1a1e54375870f0fca3ff4249805707860f1c34687fc906b009c2d280e50d191ff60728027000a1dd43c482930b96038408d8cbc8f1307840f181fb047a00dc636437181ca169401383710d1b001439c437194d203942d28027000a3bbc42986ed0e1e160c78687751982046c0708293053e078478581fb0426193c01b903b10690a5e1b882970d1a1afc0aa46db9d66179c758468d852e3b421b8c8fb052f1a340cc8027052e100c56186bf0f1e1e443ce8fbf0a8a3ff426a858300b60dc4354891c852f1a340cc85a5004e00144648eab052e214c6d28a63002e20b4658468d8332009c34686db08062b0c3c787910f3a3efc2a284d51ffa160c02d8daf1ffe36b236dc0e5004e00141cc8eb91d56214c534870f12be160c76a87a711ce32c4244811b01c20a4c14f8ed30d57179c13f468d8332009c14b840315861e3c3c8879d1f7e151426a85830d520dc214bc6a91d5509a62c18ed48333230c0cc8269052d184e2288a6888c338d406b8e80852f009c4878585052e)) (q (ReplayFast.packedGroup 6 0x3b92034c13b017e04740bb89430536214c2e5870f0e960fec07181cd00d208a2192c2c103ff0a6c4ca828c82ef047405f84bd027603940138399000a25a447387a7024e32c408d84cd07960104769829f112d047609d80e501b204bc374829b10a6172c387874b0ed2101420080e101c605440e6828d051e047408d832502ee09ac16087330ea207fa374c13b01ca12f405f86e9132e009c483805b00ae270c2b680bd133a17ec1ed845f0c5a166c4d784a308d61fb422a49af9a7226bc696499d804e32ac4d7899c9387239c09d80e501b20e64002811b099a0f2c02085b9053e18ac5f18d3912e609144c4842b141d241e09d89070bf6117c21f8493104611f44f78eb4932f04ec0728027000a25a43d3890700b6265c3548c7a932f239c09d8399023613341e580410b721aa43154907920e16c465d4907938604ea3b8c6a91b511ba605f84bd00f21dc438486e910a61c3c3a584ff0536054407081fb0232013a384c8e7027601e41cc811b099a0f2c02085b905361c223b8c13b00f225a476f84d508fe24cc3d68cb30e0e046c07084cd0e130a7c76d45b981ca008c08d85b88c570a6c14f8daa817f12f409d80e5004e18ac05f87090ee21dd4660858519d11dc60728027000a1dc402b877507d208fc3188afc8ee3039401387750ee200843c98b2307d11dc658583e88e1318ac25e813b0236009c00284cd0e0b0fa411f8387071a1c12266c8e7004e0e642f3864f04560d94149849301c2133423e40bf8276009c00285450e1202fc3b88b130c891dc600280270a8a015c322820914062bf205fc13b0c5612f452b80be8e13009c002811b0ee20a4c07087090e1a1c1c37587670f5a0a3423e82b9092607dc1e181fb132d02fe00280270a8a00dc42989070e1e1da436c80bf19d5241e42985b10e1e1da436c80bf1a0118ae09d80e50d1a18ac0da8079004e1dd4661462b82761a3403c862b120e3d9a315c13b023612f434689c500f2015c0da8027000a3c5c6a284d5047a11fc0f187ad052618aa4e2c0e5004e00dc3ba8079198633dc67380210f25270e00c88d893771fe407046e9998616146784037804e001408d803720ae07ec38589bb03c100de00c905700063efc374847d214a00da4dec8dd10b6113c22589bc8297061c0a549c1880a282a4dec26d0efa0e0c2df499d996e2c741f449958ed2214a4b1c021003a36da499c027000a20b2484c0211339241e2c28f068f2f006484a86d320921c9c3b2879691d3135c36e48c99d22016c6cc480390ba0f041e283f907ea128c0e847cf880a3ff23c9c4d50dbb1b6482487a3150d1a36072868c88d30fec33f85c8827714ec09d427385360d3a124c64f06c904ee139819b078e0924013856d0bd6179c36e846911860a7c429839f0e1e1da43c880e3051e3efc09d847e8dbb035c03c802712c61b743c98bbf07d2397a3c9c29f10a60e7c3b48791051e3efc3e1847f0cbe17da36ec0d7004e398c5e383e88db7161474f440789aa101a1f4c005047e1e4a139c4bd0492009c2b685e704e603641b98a690896113c2c28b9311ce200a139c3e910a603643b4837304e63834721829f051e0c04326427389aa11fc3d68f970db6384c14f83a1018e09ca36dc027000a08fc11181e30ebe0c3c15843e98b0a39421b9c0790b0a3922124c4bd06e61f3c124819b0546186403c802707d211442b685e70dba0c2c26c8981069e1ec4149829f0e4e1b6c78981490402352236ecdbf1e42016414f83db0dba1b9600b8cca88d3136420343e9887e009c2b685e70dc909263e782a3033611a421f80d706e612f403c8027000a39ac7298e73174e239c1ed8c9b07d239a4228844f1b1e020400b84230492214c3e48d2487d32e9c26a847f0f621e741f48405113a34923e7c373097a381c71388e714e22dec03c8e1f1bf21f3c70e8a6910bb112c22788038ed602023e7cdf909aa11fc3d68f9707420fec202885d1a350dce38f8a7106e50d561bf855d070e0c741aa477d810209b4211825904ba0fdc03b85090486172238fc0d701810dce25e80d90e3e009c03c837314ae0014534844b089e239c11c876b01020e1c5bb82b10edf08fc0f1476b8846137c1fb471f804e01e41b98a5707320f2c38f800504721e9c354876b0aba0e1c2aa8b8b172e13ac15884d5053e28f23b5c0050c8a23240aa8c8f1afa1cde26a8a5c8e3f2e7c00286451c2d1bb626b8f0e8dcb259c7878f0b0d070a7c1a7464d847e088a2d8ca6909aa150e21f9038897b009c7ff4373800a383c5c78644859312f4244427f88a20a8a03cc079025e09fc2a185b114d2214c228864b0b0a160c6d88ef700b20dcc36c80170591192e77982eb1b8d16c603c812f01b203042a1827f0b4a009c0028a6910a611442d885831b9620b402c8b5119ad16c613f80790b4a009c0028dc700b21b64416801719a5150e2a185b104fe24522a1c27f00f204bc2a180c10b62188679985831e6d16c635f80788a8729c403c450385a60362267c4cf0b0a161c7b844cf8a063c22264c5871e150ca63ca87a30e3d06ce325876b1d39022618d84e90d061b0a03cc1b304fe01e404482e186523bcc2c38f448113009c2b6827f01123ffc2f382e10b0a3be44998ef486531614150c5831ded0a0e3788583050501e60d9827f0542132404480e510a61c3c53484510b4a) (ReplayFast.packedGroup 6 0xa947d58d5a864316146d84115888e00dc190811508c2039406c84bd09fd1c1638d8f3489ff009c52b82290e26214c36c874b0e1e29a4382871b09fe014c47383b110b91c6e7778eb9054a266c07081fb03fa04640278cce8e2729a4048890f0de2161477744bd80420074777890f1b61118601b84bc822b00dc223802706421c7c06c811508c2236438d80270d52295c1148fff14d2214c382870f0e961c4c27f80530762200c136849f04ba09641e186c900ee130416686428e37090c187822289ff2d6427f47138d5200146088eb91b8609b4152899b208a014c12c80e101c607ec1138d51023205ac02786488e0b295c79a8c1d09fd1186354801d0032370c5ac89bd18fd045601b81151c550c8601384470ada295c01b82291ffe0c844a984d508fe1eb43a18f9708c20e7c1e383c30c5a16840fd899b1235118677a85851e850c860138a5704523ffc38f86a908c21c1426a847f0f5a1c1c3a185b100b6015c6e48da11a160c84224470592b6373230dc05b11b111863548d8100b61182223c03700f2259401b80790e3e38b40f28027000a111c4168cd110a6046c05e870f104a0382125c3ed084e092c30d82008d6314c435846f19e6611446e342498bce092236bc2a11de5100601384010db200641c04615930a1eb22f0c4010e3e17842c18f3719ae243c00b8dca8bc3334c7998017121e371a25ec8d5022b00dc3788a690b0a0a0c432871f11ce04545bf885c88c3009c2d882831ffe1182223c005182a3bc43228eba8827016c36a40f98d2603e2200c00502021e9a05fc4270b9101a6122898907da109c33785c8806f01a401b80bf08020b040ff82c98b0e0b22200c53b017e00dc03485870f12214c53482eb087e36b448789671da90ffe14d88530e961da41b6c44702a10dae1b586b685eb016418589088593161477140bf806e01a405f853b1fb63aca10bc3ff0b9106c62c18f1c81f3185430784f1059102fe05f8069006e03944b480d90d5206c424d847d0f6e1da483b8301044a097411182c5051a0a4c3d68f970f5e4034013856d000a29a43f2839f10f60fec1e383c30a5e129c25c81ad0abe25fc25b845507ee02242f6861106861b5c4c488990096085c00e86d901f2014c08d8c6a842f160c3b841b180f23b746d6801d11b2016c0298ed506da34ea0aac5831bdd050624d82c50da64124389876501f6050483b40c78362031c0fb877d01020bd44e984f10d2a1842063c85b089e112c10b40bf806e01a44b480c702aa04bc06c80bf061613644c087b10f6e1ffc3b482910572260c20088911b52063c0808cb4880326043db89691b5a063c0808cb8817f25a405f85831dd505564b4803700d2055210bc1b10caa0f5c2d040c7806e01a4013856d0bd2085c09780d9082612f42c18a6912d2009c0638ed111e6112c2278bdf0bfe100465a40c794d210fc4b4805d09ae11fc3d8879d07d610147708d37053e031a25ec96900f2160c76c44138d5225a403c8be71dba36b413685af0bfe096412e841319711006106877d06e712842f041b184da097412c820f0efa01dc32a897f03621a5c30841018422040422f421792d205560aa85830f1106d64c688528277400c0a44037806e01a403c8027121e085c072813b05b606d44b186d906e6161c200437397f636dc44e84bc85f3161c6ba413b80d2009c09d82f8842f01a401b8217121e01e401381e505f20dcc06b82db0b0e3a641758de886e7009c48781e506e60be61f4823f06fe0e441328220842f00dc013890f00f20b6c38280d70e660be46db8e6b031e085c66142f987321c6c013856d000a0be2399c0d707d208fc114837f070e088c3ee831c8e0b01e401381b51c3e2dec1f441b580d206d22ffc0170b97298c42944018b0a3df216dc7b70f81094e0c38252806f01a403c80270e66161c01b8c4707d23daa01bc5ff0e66161c160840100d2039416d85cb01ca03640348079004e0e640028c510e0a085c08d803700b6015c6f48d75047a1d7450181e3024a084c44f826105560f2a399c5ff080201a403c80270b963c54162849b08fa1ebc10b900d19861c4600c811b01f11c2633685c88d1b10146a245ff880201a42ff80790b963dac2c38f068bff10040348079004e00142ff85cb0d1a135c43a86bb08fe101400d87b70ed21c14862829303c608f410b8c728e0b01e4013821719e91a3603484010bfe01e434645cb804e0e6400283e9047e172c114468d804e161c2c2868d18b60fa2346ce9901ae392a2ffc3930d1a17fa374ce6901ae3872346c583135917fe73880d71c49172e2b6855d0ace078c31884350bfe1722266c7a11506292210bc77508be085c080c101009d1006013800514d219142b3855508de11520dac0270277001486a407b8412077a034c40100d204ec07280d900f613340da44ff91ce200a266c8530e961da4473880313e62f7c2c28bca836b01ec200807910a6149c27f407b804e01ec52b822880f7009c09d80e500d210042b685e70eea243c06c807b07321c6c225807912c6186442981b50db220d425ec0531a8910064b480690276039406c8027073200142008a57079612f40138228897b010447387a710062c245f1829f0b7110064b480271ffe04ec03c868d12661c24659422b8bce08aa114c0050e0905de388828c823b016c4e040bf92d2))) (q (q (ReplayFast.packedGroup 6 0x15bc3de8cc909f20c92264c995088512ae03785070a42126c25584ad099112ae01084ab1e15148678f8f7500421aea283c90f0a0e126c162811f0b0e36ea283cf1f0faa37c2280c5711ffd12ae010868689330824183411588c206d409786bb003a04546f9446189ae0174185860b0e5a1da422dc647095501be1c9806e864b117c1ed84930b4218543e540798042269a037c06f0bd601e4192845b1ff63ffc2ba857112422f5c65885ff0d16369222dc3251ffe15d442a8eab05821864143444785820a1a192c325036a3ffc2b88c430d16377c1d8c8f710a50dd62fd83db06250c967ff83251226214a192c325119d0d963b4829b0519085e14e85f508fa0dd41464197860e097c131856080f301e47ff40c58b0a34da03cc56f0ae215d44878197018a248447384ff16aa31ec494801900f103162b785eb01ca03140cb8575121e13fc6cf8b55004224a403cc0791a0d065e487856f0ae2065c49088e709fe03d45b58c891252006403c8d14818b157c24f83d70ca61904062887d05aa179417885a2832f243c2b7857111ce13fc07a8dbb16d6379c0108929102634520aed05d042d03d614e86e305b503c602a890880df04bc078806f1ee60ec407a406f81e201bc2b785710aea05747bb8ed71eda1504249836482bb15c42ba815d032d0d962b583c30b1a0d921d8c4510a0e23ea0cbc49905b503c6037857501e2065c46683511da1065e2b88575121e13440cb88f281e301bc2ba858501e20ec42b78571025e045418584d909a2226c6ef86811bb50ec646783511d5503c62b88575121e0d3c268862a80df01bc0788f73121e03d607a801d1bdd03d6487834b1bdd03c603780f107620c2c4c084d10f6e03d46ee43b18616260426887b70ed20a4415c81f7041215b448788f30bce065e1a88dea81eb1da448640f1861613640788f09058224e2078c30b13021edc3b48291058213444878db88133136415d406f81e201bc24980f508be33bc2c28f0f0bfe02646f140f581ea057609782db022a13fc3a5876913e636bc5b8826d0472118207ac6190ada13fc2f3834d01ea0b04143890f1be503d62288dbe80df03c423e87b711ee01bc6f180f50133186412f81c32142026207ac06f01e21614787406f88fa1eb47cb839f078e03d403782570ada18b41e140f588fa1eb47cb839f078e1edc47b80f10b0a02fc6df40f181ca0e6426c830b13020d3c44d87b10f6e0a4c33f87ff0ed2199414886a1057210041e583b1092603c407a8643032e22c4451815d11110ec61a7829309b20c2c44d867f080226043d68f9707420fec3d8872702921edc47b8585053e09cc1d88ed3088e3c2a1d8c9810f621ffc1d8806f088f082422d43b18b0a111c1d844ff80b200743eb4499921e126425ec5851d69126637188f7053a37ca230c8371179116e8678522817f11441e0406f88fa1ec43ff812f017a15b4037811508b6118405f85210bfe32ea230c4d9061619942e985d5142636ac30f8da688b711f43db86e311ee16d2037c47d025e01bc08a845b08c2016400e818700f21bfc69e44618f6e1da43d88727025e02fc68384d906160154323807888b711f43db87690f621c9c3f286e311ee0fec14e8d1507ee37cc02a8079098e0c2c3234447924e1ce2200c5e713e10ec62c28eb509b20c2c33285d30baa284c42b432d8d261722125c00504950c8611f86930b8903e62f480f8860711bc12f82e3060e088418b820f0a8d0ba633f82270b910a0e3a78497040e278c11a828285c332e40808dac84c70b4413181f8850f0a7c50c894515ce12643b387610e1a41743de80e301c20e7c2fa850108b60c0a141c27500ed08a62d08171850e179205fc1151b5d01be05f898907da142403740bf848a02fa0a9c5e70c9e183208ac25f0d4a0b8c4c18359063904061088306818f1f5c03c80591a2d01e602a87d680d323fc72e4001822a00dc01384470ada01a407280d900f217b400082e114d2112c2278853121e009c080801d0db2014c1d880c6800301e4429815302e200043aa8f368003000436c805b1b96161c6d841718c42214c200805b05d1054e4298a6900f20014354871300021b640b882451312210c0a980a90109000600080210b623be203cc027204218a418d8525045226241138a6910f601e427483f70b8219e203cc8530e9601e4141801d11b20a8602d80531aa10a0e6e490451b4101e63a5870f0d5201e401086d90e0a05c602b8d550b06356203ccef5208a3a9a034c115006e0a0c09780d900d201e44b88079121e214c0b8864b064201643eb801f054105c603c890f07c6040402c87d7004e1782080c3e31b96160c378407980f205c402c839310a61b6400b801f199e040477741718726370a03cc6a90726133a034c12f01b2111c01b8027073240841e5822910a61c3c03c890f00d205c402c86d9002e0cb400f8ef51d4e231469f432d84520cb42308fab054a040466a4461820231ba196c101195905c66e48da1118a342a03cc0272042214c3a5870f008219642b6807907263ae479a82a5133641147d580e304d6089c19681710462088c3ad866d10161a3c5214283806e04541414447822a00dc03c8f3f00f2160c79d4115804e3ffc01b84470ada295c08a812f045203640cd8853078e1c3c1cf87911f7e11fc4c084c709ae26c47a58ec307da) (ReplayFast.packedGroup 6 0x2114015853e80c706e41c381bd00c6035c04b829b053e2f8c3e98815021e044424b82b909262c7423e87b70ed20a44180803d136e131c1638b6b026b005c824409781ae06e40dd81bd021e044415c8493051a1d9c7e08481098e058a031c387071a0ac42ae8563091615540df81bd012e2efc14f8847112e018c5d1813509da00f4180828f0ece1d847e0874308fa072c24981fb00561cec2f94135837e06ec0de80f5120a2ebc5a9825102fe134a031c1bf108e06ec47e85670aba06f44f08b2d00c601944da8a2f112608fc1288439160e24140c84097837e06ec09a829b053e2f8c04b816d13c22d1a04bc29f05362f8c2ae8563091606fc0dc81bb07220dfc41488d70ee6135c621890513c22dac5a38097016e23d458e849704c91dce0dd81b911ae06fc41485550aba24ac23f82c709da1edc48286d9012a2daa3b8c3d1020504d61c3838d056215742b1848b026706e40dd88fd12ae04d40998fc486ab15541aa475d87a2066a3adc0050aaa06e40dd855d007a0584276475182362c4a3a7cbf709ae2e9a3a6c1bf03761fca3a2c44518591c4e2aa81b9037615740b18161063613aa37fc38d07224272362c38707221b121d4c01708b904de00081368393007402c876c826f0e642b3855d1126089c1fd81b903761c4c09b81c9007a058c10e8815060206fc0dc8007001202b440283a90dfe1ce45ab8021169d1ce600f801d16f50ea6402838d070e0e441bf8bcb16aa2e8c5bb8b31003e061c0b683a88e672dac38dc7cd20891bfe0df81bd20d6000c1e38743151201420e4c7330e3504de1cc85670aba224c389871b000e07240df81b9074a00244fc83870722093437f8733179e0e341c382ad0b4a0e640dc81bb06fe00f40b18301063a2e8c07c8be300de04da0e4c7130e36001c00481bf03720e9411383fb03760d341f9803d02c60c0410e880503ea07e40fd82b903921d243a386f30eca0a4459c8f8b175512ae00d84aa8e670fcc1a6402f837e06e40de906b00061d0c7f281c916ae2dec0178031030e206a38dc3990df7159c2ae86fa8e27228438947178b0a2e4a389c3990ace157444983990e0b005400346ff8732159c2ae83e30df7261c21946f1898e0c0401e46ed9f823e6c4fa46a18a1a122a349c5730b411a2e29784a68d0f1c1c4be466591320142331c1f704f207e206ac28501a9069e2ac85570bca217422a411386c6044c0d346598af6077a28bc58103bd11e628b869e851311e4144464b803e1eca2fec51109150cbe17785fc84d71dcc8244231853e26ec5734203933641147d580e30bee09ac1978231201e080a1d1c99b074617d2323c57307ba167a0a5c0590295191651b847e8c5718ac26b84d91ead18ae74684d51d0518963128e6309aa3962312c4d92011154e2a9853721ba07e230ac01311dd17fe2ff84d909aa39a22ffc6ed1ce516ee2dd90bc8bc31f840b045d5894e12d41e045d3815a212c0584289851203422a3c505096614a4040452180ae10141f745078a5e115227fc3b9076e12cc3a244f987aa42dc2cd435984ee0d62268cfed12a1132611b826481f315dc07c446182361c3407042879bca014c6b842738002001c2c2858704e60b04010800f08c20a1c3eb80531aee22ac6bc44618b0e0b04143846088df02ac0b442738b0a161c139806f00423b8c72e8bdf11ce23cc3eb829700a634da230c5870b0a243c6f580bd1bd909ce1608272811302243bd43758ae20dd217fc38b05fd0b962ba82e4880315c420041538ae2054a1f4c57b07d10946006825086cb109c0ab83ec86b305a41b38264852f0a5c27282be864b07f418cc29b0a7d07461eb81d085c3131c0b44297857e137c331427386ca0b6a131c29b00f1071e4c1830705c605041ac8318832f17a44a74155849e08920a0c25f08de1bec0cb413d9d5a15dc758411f87b6168208ac475217903ee183846f04c6083c31240f1822a15c40e340c78aea1912037c0c709360b14291811f01e21aa4037857120420552037c0e500de03c435480c7038e126c162811f04e600640a0878d10a604f438b80fa84e7286464441c7924215bc08ac5fb08be0f6c108852f0b4212dc25340c780de03c435480c70ae2408408a81c704e601642688f791a06135c51a8f8084e737842308df4838f000400381c709a2319448541c79bea322c26c830b0f2e015468b800f04e636b208ac45f0be2124c15c8324818f01bc07886a9022a031c1d886bb1bc1031e08a80f100de13fc4878df116da06d413680c71b5a20dc460411581e201bc00e8019038e243c183820904220c0c65c811519d9071e6f88c8b036a071c17041ef8b0a33ea078c29700de03c20d8c5831e1103c62b8902101e2126c16285230b0e06c2078c571204203c479184d906160aec6de890f08c23c32078c5712042000401081ef099203c418586bb1ef103c648480f100ba35b45298ed4899309cc17ac5851f0107be16080210ae2408448783250926117c17a84c903de0a44180830b044637d4113805909573e447f241ef83fa1d8c3b0874d0e8607bc2328fe485eb340c17a8c8a864b148c08f8df4852f12ac0378b2b00020c9426482970042006475989b919910a5e35d8ed50aea0a5c4078852899313fc4878dad1b7a2db42ba8021113a031a192c29d01ea132478686bf075a1aec78a87ad0032)) (q (ReplayFast.packedGroup 6 0x64e0dc81bb032506560df81bb0116036c081821d0dfd064e000816282ff13541f7413586aa00946068135184e05fc5f98193032a0c0448441958aaa1574275803c832706e40dd82c700ae058c3a68b3a82ff30e409a8c270aaa06fc0dc8567074a115461681bf03720e945ae844500b60f1424986a6826b30b409a858517e5056e26886d0826b30b40128c0d07ee131c4828b5d003a0b1c1c681b9070e15740de8583186a02f434d815b0e760abc09a85bd2091056e2b38391107643342ba82090bca07dc317859c826b303439d8afe826724145ae412180023032081c009026617ca012c045004a2e5c5c98583017a2e6a012c5ef070e00941c682b0816b014c031c2271f1d00962f78045004a2e140818b4f00c60484594840f171e04d42bd876f008a158c2ae800b09222c0c05b80b4826b011409a8b76826f15bc2e44135808a04845948063004a17bc2b181bb0aba1244152843101690486012806307f601140818b4f170a17bc2b181bf037206ec2ae808b0922036c2f98227016a2ddc58182a5208a255c3a4809313a1018e0228025170a17bc2b1855d037a124405a8135074204dc3ca874b00c62ca431880db00122ddc58182a5133600ac44b4063808a17bc2b1855d004a124405a8103169e06e402980b70db21ce404a80630989040e01285ef0ac6159c2ae812100be12440818135120a10d209ac1bb037a28bc3fa891e820701140128b85024210140814121808a2ca406d8b77054a0482099c1370c6104860168045004a17bc2b1855d09220e1c5cf869b14861a045c7804504022ddc0df81b9074a09145bd863100121dd45814103920a2e2a06dc1bb037e278204bc02d0639009602285ef0ac615742458025016a04840488045037e06ec00b80b7165205fc0088097000602143a18227208a27845bb40b5837e06ec0de88471052036c40e4025808a2dfc022855d0bde158c24581bf037206ec0de829f11fa255c423889702662dd405a8b77020600941d1802b02433f745814103808a06e40dd82c700c200f40b18b2906020014318822710dd02d6022855d0bde158c24581bd053e225c0dd88fd026606fc42381b912ae185408185991482009403089e11651009625882ed053e02d43db87690db22b9c14780250692048420a8192816b12c4176847d08fe14642638195007a1cf4180871d051e048405a8766814717ac3204097808a2d3c02d8b8a80c70a944ab4049847e1962016c1bf037200b41d280450ac60e341c3855d06fe06f4128890507b622bc025815b205a001416a82af0922018c30c85eb1ff61d6c38983010092025c09a80a31716111c6134135808a2efc5cb806f1861028e022829f14420a3c1608769170a2dd41948b8e812f304460e8c0d179e2ce44c98baa80c7158c016845f008a1554253404997ee300c5f98bcb166a264c5d3402d837e06e41d280450092241405780630e2e0e34031839107fa1e34456821b005a07f42c28bde80d701142b185550ae617445e6406397de2fdc0228b7b003206fc0dd8063179627844568b35180e015c162849b0609018e022838d06fe0b548168c0316f62fdc0dc8387037a070414e82af012e16f41628c070bd62ec47ff8ffb17e6009c389874f17f6100c23d402d808a0e340df81b906fe06f416082d5111a250441e80eb005a268c1de8848809306fc0dc83a513c9011603181bd0372011408884a51842160c60c4045809210fc0318045161a04d44828b59002e06fc0dd80d700022eac60680590d9e000c0bf86f70dde2ce405b816d01461194035404980c601145868135120a2d6400b81bf03760fe41fa82c707f60124606817f167202dc0f880d700062eac377816d00d907c60318049181a04d41fa8007074e0f02024c063026a0fe416384c7008a2c344828b59002e06e40de800111da0442022c13500c606fc0dc81bd009230340008111008a01441de834c808b06f40dc806300923034000810f008a08840f88814809306fc0de8250808b018c0df81bd008a01245e74045826a018c2b183870aba0e440e083a90be609340228c0d001a0ebc2bc800701ae0d54810848a808b04d403181c107520fd411381bf037206f40008111077a01440fd804505b517ce0df81bb0012021a1d4c1370d8a303209ac063182217cc5ac805b0efa2ce40dc81bd075204440038713092600245d58b0d09ae04d21d4c0630be62d640df877d167230440de80d70e9a00045d583fb181a09441d48b0c8be7018c3be8b390aaa06fc0dc855d074a02b440a800501ae18c427685f28efb018c6088555037e06ec2ae81bd00ae1df406b8bab09da05b426b8001007a20ac43c8c0d06021e5c012825116191df6031877d0e262eaa3bec77d0f4315542ae812f09d91df60318c11037e06e40de877d17561e845f783a502222d6424987cb0f621e7460c87a7888a123a3d0c1e51029012600580488f2f1b4c39481488f1b16142c38c5a8f130a6c7d5407b8aea01ea3bec1b90376058a208c41f08211dd61c6839103ca07f410d899e8ee707f47c947039ffe0d52182d0490daa131c3b38305007917ce10e803c80c717cc06b806300020d542f787410e0640841aa45f380c606e40de810f0222124c15c85f3205a0d5239dc29b17a517ce0dc81bb02c224ec0b144d388aa3fa20c8c3d11665025e0df81bd112a) (q (ReplayFast.packedGroup 6 0xb7a081c02510d903fe01282b681e7009442d40ef804a09b2073c0250ff500e6012803881b7009411940a1804a074a04bc025036d0206012808080ef009403b4087804a0efc2a383f8807b107c2bc803c810b135427e40458be2147c07f82f3217d00fe0688721072900be0ce87f1005b0444179812c804b00fc01286d90f6e1c940164025805e06e40dd82c702c600140b28025008a158c2aa81bf0ace157404380af015a114410e8085012e10e45e68191094e295c2454097800a00942b1855d07a203ba043c1b9037600bc1638163010e1d341fb839c810f00942aa856709a6159c05085bb004a01142b1855508421b1404383d1179a025c50340a1858e00bc0dc81bb02c6001401280450ac615540df8567072202141ce8a6107ee17941e88bcd140e15cc04bc59b012718b425340878b020092035c57d0301017e2c08a16807f00940df81bd04a2039a01ec3d1076500be1aa806b004900b65e68025804a00040164025804a06e40dd8163005e00fc1f9834d005900960128087008a158c2aa803d094e0f0a012c03f005e2414012802d07f60f1c1ed805f20d5021e01783fb004a00fc01685670aba10f4081890500be41d201ec56f0e0500961c3837f058e00f40438093058e00f4017802d07f6009408180db160e2e8c08d86af177e0e1c1bf902d0639024e01f802f005a0fec01280590126040c06d8121012e2c0408d86af16d602f42cb4097858e00f41c3837f012d024e163803d070e0dfc043c097100900fe01f8093058e0284079802d0aba159c017843501b6158c04385ef09220fec01281b9037a046c35788b1111204fc5d140f3960e01745894093805a00fc01783fb01ce41d2043c55d0ace00bc21a80870866024c0504087805e15742b38433010e3fea076c4d50891039e01281bf0372008400c805f074a2c2a043c5670aba00bc2198435131200b41c3837f063a00942f48c1d00de2efa02fc147004900fe2b3855d005e10d4081802d81ce021c076802d1676014c099402d805a2ebc0dc81bb00be131c0b18c0d000a00f418081bf010a27841138bd30e7621ba016c0ed00be131c01781b903760e1c2ae805500b204fc09c8b3b16ba00fc4718427005a1a7461c865b11c103b602f84c7184e028402e8bae81cf00940df81b9004200745f983a516b9028601785630aaa06fc0dc81bb0ace157421a86fb02f2001404240878aba159c0178087087a017c263803d0602009436a8767014215ec6069077051e30d414f81811861028636a876700be131c01e830101ce3032043c05f098e00f418081bf03761b543b38c0d051e278439d405f8aba159c01780a100be021c21a40a1805e158c2aa81b90ace2cec04380ed0df618c400280a102f22eba050cb3b004a03b4050818716ba021c613805d005e0fec0df81b9001202bc587843f00323e7c1f540ed8ace1574017808708662cec2aa84ed0127024c38940e78e760a3a049c15f1311021e0438093014306e42b1855d0912262a049c1bf010e158c2ae8489181a218c012890516ba0074043803d0602024c36a876704d5021e01783f3010e28045ae4087805e0fcc1638025003a42c4824402f804a03b4017808710ee2ebc0508b5d07ee0fd4263843f01cd02864828087805e309c0768025010e2cec02b802d16ba0074050831b007a131c18440a1805e03b40168b5d010e2cec01281b903762ebc0c38135004a00bc076802d16ba2ebc0c3801d184e021c59d80570d9e1bdc0798065014103ce012801d0da61ca407940a18e8a0282043c02f181a03b4012838d037e06e40dd81bd0e9a022c043800f001200b43898a590e762c3c5ae8baf0236061c4404087837e06ec043402f81da00bc43b802507ee00b426382c7028a2d4c0378b58828b009400e830881cf0aec37c830102a900be0768025037e06ec01780e7028a2cb45d9808b005a09145a985d7079103ae337813681cf00bc07580e7080a2ecc0a2c0010e2503ae163805703262eca073c0ed005a0094076802f01ce007436c87b70ac606e42ae81bd091211f445380eb12f5039e0dc81bb16a60c6c0008160805f03b4073802f00aa1b44393802d028a1014408414580aa00945b0816d01e7061c0a286f101e504d60b688d281ef15dc196402f83e2009407681bf037600b401789e101ed00be076802d03e2009401780f7967e2c9c26b82ba805f03b401681f101ce06fc0dd808b048a089c01780f716c22d545b18403205a1cca07bc5f301ce009402c818705761b3c263900d007a065415c80f709ae1d42017c1bf0376022c12285f3044e00b401281b9037a080402c818700061d0c09a802f17ae2c24201811b110900be02c8025005e0724586402f808a3f94017840317ed08060228b6116aa2d8c580805d080600ba0f8c3010f4200f209acb1517b63f945fd40e781da00b4012801d16c2009400e802116ae0064580849716aa03b41c38391037a17cc593840503e2065c1268b63045a223c073813483e3125c5aa899316d5051e00c801d160104d60df81b9037625244638065105d04864828b5481e700740c3814681db06e40dd8355026a03b4180812102c103b61aa813503260b1c2638025037e06e4076847f0f6e1b64010801d17de0e945ac40ed8ac615742448025037206f423f87b70ed21b6414880ed01e62222090c0370241) (ReplayFast.packedGroup 6 0x7dc15c8252821715ac15a83c081d303642b88027038e1cfc074819b1eca160c7af40e98ae2009c2b5858d056a0f6c10182b9021621fc1e28227045a088c1108d63015203a2101c1db03ee3d942c38f00838f0b5437187e90f6e1a0c0e382030ff227ca16ac6e30fd21edc2b885750082050c0e3c7470eca1d2438681958c8a038a0a1c1cd044e23c42b883cb0b12115c2fb40e9800a1b1a05ac01d10c1013e2b88575004e02d4764829f004e02d42ba804f05823aa41628ecb11ce15bc2b88921032a32ba05ac04f05820ae42b88027016a17c4780845f053a124c23e86e30f6d02d602782c505820ae401380e9016a1cfa074c04f058a0b0415c80e9016b0a7407280270ad6050c65f8ce303ee07e433181c70472163c12e8c810c7e134c03b801d0a7a0dbc2d580b518e1050e14e85710aea009c0a18f0311ce0656020814d879616e20a1c6e30f6e0394013856b03ee07e433181c703f6163c2c8820f04ba072c1e083c300ee1d243a3849306ce299c3b28481051e131c0a1830104460d041a181650cf6177474540e9857203942b880270ad633847808f6503ee07e433181c711ce08e42c785910b1609746ea812b0c7e0f0403b86c9032a10fc1b785ab10620d0c19980b711be03a440f85a71041013e28b82d5029a15c42b780271242117c14d83191e02124c14681fb00421d8c20f804e85ab009c28b88a50ae215bc16a8531172a1d9c3b0870d0f7a0a74526897d0bee089c340852519c914c62b8802719c20a6c1f042d585aa0f8466e414d829a117a28fc58519bd094e02c82528a2f15c42ba80270a2e32bc764829f07c1145e01385710aea15bc4908ea9004e144e2c28ec684a7094c367450f859a057a1afc35f0d6914362c18eca81630f1429980b08a130e2c1c1824d0a0b0e4411144ff8802085410980768983197c2ed868e826304c47f740438a12010a115c57104550e8e26083a2805f035c017408788a2021a0d3c54d034d0e762b9839c87d315c41f441958a6a0652024c57b009113f6005854489db15c435544dd8a12177a1b5c53906d50cfe32785e70ae2183419f86aa89a71904298863e88030aac34b84008077096401d4435800a036a0b8c3b7086a21c4327855102e21a4a268c22d1fc91316204805709aa3e8213dc27b05160992114c2290b35033e067804a892f0a7c24b44b588d61152259c2c3058a3882258ce9b1ebe01bc726413f893e0202067c081097203440678285027d125e14d8ee0892314ac26e844b010112162c9828e88f7135c52e42cd85a20b3403b4447853a164c7d142df853e0b7a1f5c00507d60f0a129c05904a504ee26c813b13010ba622382e9054f0a9c82242b388a62984159803d0a0a07c2125c00f0496001a090c57b131204844214477806e001a238c38304820c52232c2230cf2144c52740db87a2036a058c0af0d2202c21b3c3670ab50a5e14b81dc85bf0b7c69c445b8026031a20bc4170101114e2258fee888f0a9450f443d80aa1e5a1f8c30b00ba136c1f8879f0f461ca43b2845a8873038c0b587ef02cd10d61dc887108e205e206dc5730786036c1e0443387861a2c1e044318a6e02ac2d4404d80220132215c817078510a62288fe8815311b4054441fa01a1bf220acc7718fe01bc63c40d381a6156481b441180b6189a199c053002e02dc3d486ce832b11b444c80a904f60da40ca4201866608021fec4c10cad0fce2d088090b390fae2978246877b15cc128c00d08be3f7439885fb09661434297825101010c4e32785710bce0dc41de831287d3193c2f386ab0a1e183a1f0c28d0ff225f2022c3e1001a3f74022800687bb05a40b183370efd02a605485b6865f1114202904a809308fc02482230442078c3af827906a902b6056832f01650d5e0b1835702cd0c561118221062a0c3c1d443c9881e08b42e643af89d2201a1d4c25900ed0e9e02a86d2832b1ad435b826506de06521d1c4b707850e761e88fe9179a1474297844b02f2020420e83b2872b14ac22a4391863a0d6c110438d8d320d0c43342fd8ae63eec45982fd176a2f321c3c4b501010ce619c8076862f0c5c03b437f8ae60eca1aec65501010d5e1ae81ac866b288c3c5409b866e0cd2021c0430cd6026a1aac33306b601da012c01303ea07dc30a851706c200921a9c3530af2298404b841086931dec274831b0d850cbe23680d4865b015441343059e320a7477941ab833a043a089c11303550bce77682ed8b0a3ca2172c29b1e690b7e14d8d5685ab0a6c41242c787b6066a15fc5e30b890aee79384051e610ade74884d51d450abe1808166852f0e141c582b084db14ac1e240a385a61294051426b861e1782051c3c5078607e40fb8599014616b4321426184c232b414f8cb684c30a6c1528cd484a3119c1ee83b681b714bc1db8467048d01362b983b70852036a01ac3db009900960128034848f009427f4233804a151a0d3c025034d0806012832e83e3009454741d1804a07420e9c025052d0726012842a818f009406341bf804a21720dec02507d106ee01282608373009444e41b7804a18e20cac0250b7d064e012845283230094494418b804a0afa0c3c02506ad05e6012848482bf00940c54155804a20fa0a3c025048d051601288bc827f009423b4139804a0b9209ac025106d04ce0128560825b00943d54121804a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d741de806b09863a047028ca909fe3a8a261c4d519463a6c200c1fd04050dc62b98ffe848f091c0fc433f8c9e179c19f42d18bf6158c22f424785a206cc012890106e21b6c0128585048e3a6c82187b70ed239ec2218e0086e3179c7fd86db0b0a0e2474a435d853a3f12123c4a508be3a6c6518e7b03fa091a19fc2a3094a0dc2192c2c106490b4616881f8842f1f0c10b42d1920206cc3da80250b0a40b474d8e951cf6100c2a0829d09261d6422f81fd194507fe0f581ed0a7d07a67c981e915fd07e62c28e8683ef09143848988804b163c0fb82090b1e07dc0128e8303f23a440fb858f21520ae44d58e7683f3163c26181f7041242a411c851b05a210020fbce5903ee130c0fc8e910b1e01146508bcd0146124c6ff82a508fa1a1c3d641f983ee163c26181798c9e179c2b98bcd03ea13e411c84a3041607e40bc833e83eb3fa45e6852f07a215f40fa88b30b424264235835d02f210b41d941f79cb23a0c26181f703fe3a420fbce8303ee134c73b41f9859a01dc30181f883ef07dc2c781fb0a3707d43e8864f0ae209f41f941f783ee07ec52b8e91048e39da0ffc58f0ce21d243b385951ced07de2c781f7057207fc73b4247853a19c428d4131800a0f0c09884a3048d13fe14e85908803100427f80770bc61f422ccc8e70455165e25b82288b27004c06d44c389863a4a2c8c1fd058214fa2c7c9551cd116362bf81b88987160c747412987ee291c261404b8252012a25dc4bf0976012a2c5d01700ed0e1e29483868a2f26cc0b441138a2e3bea088c11302211626128862a8acf2f347f48563892610fc3534561870a0992046c01101191576185828e822f001401383b6805b00b408b455b92c2059a2aac52d0b51152e14f83e185820f82245c7eb0ebe2692099c13304421a941be824c83b70c2c0ed415582aa3eb2026c3d10099119e2ac855f09160f361e683b308ce3fba09fc4a3027d151e1e885730451151622984b7010214bc7f443b9800a009c1dc41778e220a6c0bb441d951a089220bc41d082d14f61fa849107ed00f601e8453046629820c9cfe90a3a064a1d4c62904d60ea229aca5b0a6a0f0a29ccdfd003a364a211c5871bad10662118419010114d61eb808085570aac03b453387721a841db44b189623d0a28cceb91cb201bc706451789aa3c12281c05d00b6341216ec2dd05f3161c2c28d7885bb352c2c18d46854f0b7423e414f803a126c80c40a78a0615bc28c814f18e60be46a282a7053a07f429f82c1014d0be60f2853306020a9c28c829d0a2e159436a82f91ad2088c11381cd0e960b6c29e451783ca053c63980170a2d053e29983010a3214d46a285f10572053c52645358a3214d42998301054e0b040a788868a6b0a9c29a85ef124114d66a280a7814e14f2299c53d0a6a14cc3b386d50ed21d9c16d83e71ad114d629a85388a7b15cc6af4539804e145c010801b014e31cc003800d1abd14d615385ef003e005c6a2892118e514ce1538fa30a3114c601389b885f3016c28b40a785f2029c22f8c72814f14c46b9851903fa0f0c1e380a7053a354a17ccd1f094a0be2298c5ef054d14662ba856f1a69145e6a286a91a21140e2b78d5289a70c340a842a7854e214c39f42a791061d2c1538227039a0a6c42742a79106088c18082a7109d0ce61ad833889530d0c2e08a8c82ab009c0aa449d948e0fdc2118080804f15cc013447985f60492162c2c1058a3aca22bc4df01010d1602c801714c61b321a0c34500420d021a2c3451afe006c63b4345803e00741a2441f8cea266a1e7c6bb03d6080a1dac3cf11c90bee17d88ea872f135c26c8f38868b005c6484341803a006463e414380ba135c37641078c160c2c083410b80b603f600b8786809f0d1423c40278aea0d04013804f01f9009e085802701ae050a013c027009e3a1a1a0c04f004e3b1a179c72d0c150b5602986d283b70a6c3e381508287009c0278e3a81d3161475440b580061b543a1854a809f02d40748027009e16142b88f00809f0a7c0278ae70ec21ef42c287430ece3f042f780270aea15bc754804102863bf2027c027057216142c18f03009e386c0ed858d03350ad62b783b4854f0a6c083421d8b0a38ea101c6bd08fd071e204845c8217013c074c02705e602d60138575016a3b1c07480b501fb15c40138f5f038e3ca2074c0b5004e03a40278f2881d302d401380e901ae3a1a074c0b5004e38ea05ac5710ade15d401380b501d203f4468829b00820e5c1e587b70fd2042c06b8b83170e38e471e847f08fa17d42fb8519092612a427d8583078612742c487b9147e17643bc410b804e036438f85831d1503f605a80e9009e15c42b78575004e3cac02082a512420f2c2c18ccd1e5a239c2dc40e98aea009c465804f1d6d02d62ba8027016a042c07480b5025e15c40138503040615c41e585750082071c013856f1e4e15c4002892101de1aa412c821d044e08b41118e291a9e417c07e421d854a411415389b50e92087438687531451071e15281c681d302d42b581f7056a0b540fd812f0ae2009c1a08f2b053603a21a0c99b0e923f0447842d58aea009c085ce0b0e3e143205ac575004e013c75b810b049e07d40fd804f0ae2009c79586a913361d2405a8dc08217013c08580270d523702129c5831bad080e2c18f648217007437c843f0216) (ReplayFast.packedGroup 6 0x65c03c80d5033e007c3698fbf0daa1d242c281e7084635aa0f3c3bd08463d9c2688ce8832f01e406a819f032e079c1d783b683cf007c3698fbf0846079a0cbc07901aa0aec0cb848d87a228120cbc3af032d0aee03c80d5033e007c3698fbf0576108e7ec87ca8577192c3b382ba875f17ac7fb42bb8af240b47ff85851e663dc42468f6e832b007c35d407981aa065403c819f05760ebc6e78dd1081215a43cd86ef1f190ebe00f86d31f7e0ebc26b81c71e4e40b4211829d1eb5108e240849308be134c66e43af803e3d3c1168f8f205a3d4c14e8f2480f3065406a819f00f20aee6ae8d0d003e1b643d187a71ac101e60ca80790ade03767ff842280f3065406a819f003e23a43258767003e3c94001870702da0a6c06e807915fe431408c8e3705721cbc7aa41e78b0a35aa0cbc5871bc106560ca801f01aa079c6858d0f0536135c23f87ad0f6e1d0c3b4819683cf0ebc00f8dc305363eac385870d0e8e1d9c0cbc1cb03ce0a320cac0d5033e0c2406a819f0da63efc00187070daa1d9c26b81971aa20a6c0ca419789ae000c7cb87070742204c15d8819032e0b947d542bb8f120aea1d7c405081507a614d81e8833f017402c895881ab03543bd845103ca067c06a8877084a13a44b7831b0c520b5c264408390ee0ebc041852481ab0354480819f02aa03542c28e7b0f8a3a1a250c0011195067e1a480d51202243c0cf434989d221dc18d86290a4a12a41a483690cf1067e121819e87d7035c7ca424389620f620fcc02707d5067e0f2819f03f21dec43b84e9089e0c6c3148525083a16a4121877f02c907e606a81f90942067c06a82730b0a3802250c19f09420bb4000877b09d2113c18d86290b5205a2250c0d51cea035469380d51b220e9602983a4833f035425081f901ae067a250c4a1098600040cf44c381aa03d42c2902d1d351286176800101aa248c0cfc4e910ee0c6c314852502d212a40cf834881ab243c06a441d844a088c13b826506f2107206ac0d509850f6608683d881ab03542c285870ae61282261c0d50a2603542c288da89433ffc771444380aa016468343d9882e14f2173cd59017a355a06ac90f07b203540c881e5205a055428e834105ce110c6ea8d831b8213fc64042e783ca0f6406a81910a3a0d0481682e687b303540758191056e06661ec855f0b2e117a06ac90f03320434250853d082e130c06a801b003e320206ac4a1021a14f420b84c308320352261c0010942043429e841703321c12250c1e50332130c271801b003e0d0464084a1128d138e261902d09620d4c221c4b10a3a04bc02c85850daa1d9c22144b18abe155c15984e30a8d110e2588f29088638ea271c5451799130e0cc839908d7000438242e7825e0d2c20a81fd05cd0666487810d033211ac29e8419082e130c00f83528987066406ad02d0b0a35847948f5f01aa3d62235c19911ba0ef4091c5850b0e3d82088c4a1024604421dbc5871a2d0666816845f0bf6124c225803f076e066429e43b787b6117c25c805103f61f5417343a5803e1f5a173c5b505ce072a1a9c5851ba503ae1f68427131209140754097884228341fb8573012e0eda173c74b05b506ce0068352821b113c27183f881ab0a7441c404580ae3f4201cc1b3007204342b9804502f22f3406d8fe908ce004409f80d512bd043e02d8445048d043601c8573036601140868141179a0f4421a80db1fd2004429780d508aa154c2af84f908d6191c21982e703f6043c15c8319004a189464c8e5d14ba3632086c1b3007205040228025179a036c7f4852f00221ac47408e7f193a349c73d86a301aa257c22a8d9109e611b405b84d510d503561838983089a035408683a4828300e41b8814084a3094415bc027144905060d980390e821aa405ac2fd179a3fa4235850680d3006436e4039807201a40d980250282364c02d81411cae028c29c8e75016a0a7405e8e88848f13547e84039804a091c01c81b300d2130c05181410b5606d42b182b7062609244ae83c0807306cc0348247098600e401280a314ae16542a081b5056f380c15b8d99003a1b722a0c5b11d01091e26180690366091c0518025028216ac0da853f205a15022d5cdfb1cf225b46c844c38366009426186250b560ddc72d45ab9cc600e46c6851b80b616c2261c1b3004a091c72d84030a35091e3da80688073097c4c186a510fa00e2034c0690986091a2d3c01700b61b72123c2471d15158e02d8d950712367229fc2110ce624841ed85fb0ae2426a261c53f0366009435485631cfe3a946cd8e9d098613542228a5d0d4e1984653456392d2158a29fc53f03651656012805b119206d46c8458f9cfe158e2c18e7a8a83009474b8d991192431c652453fa05a14fc2c185408a7f40b429f8e9a8a833a840da8e7e8a7f06d473d451b8606245c6c642cd8b5e00ec11c8077059a1802280c29d0169130e02d81c31b35047e108811e848f160c743421780322bfa0d9c025048e085c0d98e73086a130c2b341b3848e394c7338025042e06cc73984d50a0239bc224838907f639ac4c782e88a0339cc2f38ffb071239aa195cac3065617da261c0571f5a349210bc1b3048e085c1b88e66842f091c0d985eb1ca600942808e6f1cca1ed47358ac30f2a1e443b48fbf042d091e12381b30b0a0dc42618e5c89a7006c3b944c3804a)) (q (ReplayFast.packedGroup 6 0x3c940e3812f01820ec471542a78202370a0e3c40d02963cdc01a87548297103428f81c702960b1c7ff845f094a0a9c52b8374854f01bc72383511c85052e0e3814b081a0a9c1a7845f115e15042498ed70586148a1a7c40d0296071c15388af205a00dc29a8ed2854f00dc512804308be124c2c38f791ada1364291805503da41220e3c14b0a3e10340e38fff1eae14a416086610a45071e20681c70297147c206812f029600dc0378a25054e14641a780c11ffe350c787813b861604ea1a7c51f054e103429084fd1ff10a9e0a5851f081a0f2414e834f036a3c3c1538fff1e190a9e14e845f09263f8431182a68793052c037840d025e14e42a281c1006e289470e8d431e16066c52b83c709c60f247834545818215147214539881a00d4267414b8a3e10340978efb0a7215847a9829d0ac616247ab830b0aba13243b380c10e5638dc0a586a91b9d158e28f8fff0069158677d84c90a8b295c29f45199c3a13f470642c7915e103409782c70a3115064578ed48a733bec27e8ec4806b040401a4535944a34cc429870f0fbd147e28f840d0a6a16144578ed08a6b103428f81cb0086009c2068a250a6a0a7442981ff069e203c6b74535881a25e2294c2c71c6d14864578eaa8a3f103415a8efb00de387422f84a5099d140e03b825d124900d622f83db0bf603c42f882110ce6041401a866488c7017423144ffa1821a320a8c1fd02a105ee0bd816689f7097c4c1907310fa0b62279c00f1321139e69880571d89138e14d8eaa895b0a6c256411f856a047a1c8c4051f32148217dc22104460d6c2b08390843b087470d412b85f604aa26dc44b20f5134e26980f287fb0ff42ce44d38f0a03ba268c30b13ed13267a885831ea9130e6da80431b4913062c18de0895312a4671438b81a20e2c14290bf0f3112d62c28caa895b0a7c75844ab8372009c00344a98b06337a245c5851dc9118e18584db0f4911762c28ed8889b015c68344238b02122a20ec4fb098105d62f381748223153c0884131804e04c2178c2f10b1507de2b581f684db14a413643218aee0c82141c5310505104e02b85028087070402141758aea05d20b8c57102e10fce2c18cc887cf12d47f443dd85fa151c81d838b0cad0f3e00b884c876f3aa470d8f01003a21321c9c4130e450e1e48e8f4686db160c781425384a6374a1aecf03066b160c77f426b803a2032130d0311929096e12d8c7f003a324a12dc017003236020b7c44d1fdd018e0b780388087010c21a825b008600040138fff00c6035413080390a4a089c2c28f61205a0b0c4438f5e84c3000402e836d003616142068cde84b7010c01383b68157098479440638086035401381e51ffe133a021c0630a4a010c314825b015615cc7ff874103270f447f4819305fa10cc81d8feb12fe065a0b1c9d9022a1f42055c0630a4a18a4021831b04d6001c00a807d02c6059c0b084e1015614d41e083d5070d09ae0318043063618a42fd8a25015609ac28b41939f5a0f440ce819309c20f7419a851106fd0696249853482c7139c0d28162857f34741638d6484c3160c79640dd881e3d9a03cc84d19c1018e03180d5007201e406e82bf06ba006c7ca8261075a1edc3b4846286bb3f6425642bf8e8201e206ec07901aa037213bc1fd083d03760f28371099d01e606e806301aa00e402e902d04ee103403c829d09a6147a03cc05d00f2338213bc05d057e09dc2c2807919f109de2c28276857f135c14e83ad06ba1eb418087431342088a13bca251aee0a6c35640dd80c6035429d81ca80f3006c474406381aa00e415f8393205a135c1e7848d1e55010e021800100c6009c00280db01b9018e06a8043004e0014000806300b6036c7ff81c680c7035403c8039008609dc03183e684ef0004002827700b6036c79242778002007c21a902d0a4a3cac113871880c7035403c803904ee018a1f3c01f00020db60138fff109a161c8168f6484ef15cc02d801f01aa01e401c8587077a213413b8fff204233fa031c01f0ae6018c14e85871ffe1d047ba41e983d207ae0f681eb063107a614d81e907ce1d243b3836c8087035403c803900860a6c2928227039a1d247e081e508fe0da6263835885c30614170406380c6149213bc525044e12aa10dc3bd18e9013e33d804f02cd010e21180d500f200e40f2831b0c52149420e835904ee0904132837b06d228948168043043619dc2b585eb07e60ff45da859f21320efa1acc31b0c520d6429244238ade0ede7ff83b38b0e16147a243298b0e3df215fc0d512210aee0138ffe832b3ca41948f3a80f301e406a82bf032a0aec00d86ba8577000421a82ba832b01e406a8195057f000400280db03950a2e2c28f60839716147a841c78b0e3d520cbc579076500d600485fb08be00d429780ca80f3071c0cb807901aa072c246828a85771034640428b86a60a2c00d8a050b0a0f6c643428b88ba16142018de4839740b45128dc31bbe320c14e81fd0b0e072c6f087490bd62ec43388dce838f01e40f2856f038e15b20cbc079032a065c0f3c01101b5065e02c801f0da63efc0018f970daa03543808196838f15bc122898910860a2c33682bf04c9065e3348f2480f3065c03c81e701aa0ef41e881c70036281464141c7833e1b4c7df81c70846343a0e3c6d31f7e0aec0e385851bb90aee2118dda83cf) (q (ReplayFast.packedGroup 6 0xd5c09682ad00ce1842038c00d00d20adc0cc81d280d3117c24985851d5234b442f8eac8067243c080400d801a01c41e98453000e021c1dc40098066002406886a912310026019800900ea12f426a84b514ba0e3c0198009025e01a403a84bd03122624180824509aa15bc098897311ce07242e4867f11350626019800900ea12f42c280fb9d520e247564075825e01a40c4807501f631ec0ddc44500b6208a07dc4d50b4e368c23f83890f62369c3ff8989048a0c0418a8891047236b203ac25f0fee082c12f90730fee0c1c4c180fb0c0a0bc40dd893100ea11dc286420b860e082c17041899d9a32ec0c48daf03a3005c30d418984be1fdc2c180fb1dd501a600a80688303006c36e406987c611dc0038ecd09ce32bc25084d500d1002601981e7001212f42b38057018b16146964009818a00240f48c6a801300241878566801306244c18009057207a468c811b046205e469c40c5997634f402b80c51b5e005c0fa40c59a7a015c0c480c4806700cc0c08eb90fb63b1465881d11c1a160c08d8ed510a61c3c4be86e70526166476941d1814609a20c0c365123207440e98365121e155c0ab82d30d3a153c1af831d06ea04c40c08041079616147568eb1095a1b821bacecd1d6a09cc70b431d83a20b4628e81d283a30d9448780150f160d0416981d1089e0c741ab84c708fe1edc16886d8830319440c0435787ee1dfc1ab41d186ca243c00a878b06820fd41fc84c709ca0dd424981d1077d0dd682482d18b0a0b421b2c6a901de03cc12780a9087e0ccc00a8263000e000475b433381e603bc12c825d03a611c42ab83a300ee0d9484c832d87ae083e10785a284c7005423b8da3195e34c407fc01702b500ce08b80330fb6055401e82d30262114c07983b5089e115c07f41318b060b2475940ff889e114c1fb80ff0efe07e41ab4033865a32c41998e0d0236160c76a81e71b4a005c6998053016e1b3c3758033078e0f0409882628667369406b8fad1a66098c151826884c710fc4af8333030a098c29584ea84c7098c0b443519b5e3b5c65d801702aa03bc0798d3d050b093c21f815a822f1aa448787da81a33b0c65687371b41031665d8e17003207d2038c453001a0fac1e98155000e0ee408b8027018a01c40688533050a12fc3cc403d88a62f3401e8fe8869f14fc2fd811f074606fa196c2b308a60f4421a8bcd1fd2151c227832d0746129c040841702f2137c1bf85fd06ad0cb62298bcd007b0e743ae851d007a0f7218ec03701d10c3e02d844c8607110c1968d2284f7153c29785370059055e1f68245084e210c13d815685cf0da401c42e1a0be140a16ac4650bd219f2126c7c30d11089617d8a8d049a08941be831c85a70de41c282650d49056e029815a8107020c1a442d19b3e014c69642c797620b1c2f6426186160982163c57d0abe0f7c32a8228857f398421e8d3a855f0abc4c44137884e091409b42af884e0fb412284dd026d098626c843c84a7320400e826083eb1b643db8725179907a602b85668217042c5e684930a4e170a0e1c43503ea083c10580a102ce05a456a836b0cf1042e08581e90246042e29d810b06b902b618584cc80130f8c00480ac833b13542d3410b92d2042a056c30704be260c27d82b9015a06140ce84630071042e1f180090952042c0e1825284c70c3c43440b58ae60c0c7ff902d016906c602b801706660b847e84189860e097c0ce80ac82970a4c2cc4101831200d41578914808b007c16a4035877a22bc01a8189029600e408080d700023adc468804300423cbc26a800108be0f6c2fd8493087e4124022805b1a9e12bc6e04101831200d4080805708be17ec249843f10823adc02186a71e5d04065128d4f1a5e010c6ad84d50b0e11241c483fb1aa6029c17482e6806b0ef40c4803500020abc7764035944a062401a81b100ae040469f41b1944a04040d84035831200d451281c7144a0a9c0d840358312289401a81c780b6015c6854035944a062401a81b19dda1f3c69f4189915e032e1de8009019622fc06583ff0012032c0c48f5508be0f6c24984a51c6e0b0418c8a1903f627647a941898b0e032e00480cb03123bec29d8eaa831306241538ed4831325a41538f54819706c430c8034818b12ec0c44071801a0f4c241804b08e60e2a004c3bd115e00240388037144a07a40e680c4801322bc16381c700e20b4c004861905a2032c02b8d67057e117c26a829b0582124c7d984808197117c2fd8493094a10fc35382631c7d00265128009127a237422f83db0bf6128c0c486b301950b4676684e705a10b4e0918070858f01c402188af0a2501c60388037055e2894003800b08be124c420853b1a590b0e27f8437145d071e0a581c680e30abc03882c311ba3ffc782845f07b617ec24984a5087e1a9c02d80571b6635043598a2485870abc1ae41cd880a0732042c05709aa10141c890a501090abe01a82a788be17c431a811e80e3052c01382b5144a0a9c86080710a76001c0058d2d039b015c7fe4071a182009c7338d410586015c116829b039a1d243a386f31f361d9403883ef051e05ac26382ae858726e475442a7804e289405380570f9e0a9a09ec13d0afe15ec78942a78ade3bf2023c19b0d0a0b4c023872e838f22bc01c40cf8972155c067414b877a10340a58915081a052c153840d0296) (ReplayFast.packedGroup 6 0x22203ec07d001236a404380bb019600240528ed103a232d205dc0090106043407780071cba437412e825909a6384405185cf0d6e01dc1b785af0182005203ec08700fa01d405d40c181de096412e80f306e60834248807702520c4433c40bb81de096412e800701e600541b7819101d601dc1d1903b065901f604380cb00fa0a6c81680bb021625a405185651b061c344be8c808177377c0da8dce80fb032c03e902d01fa02ec0858969014633841298500817702ec66d407d80b203bc003803904b20054292831b06de01f417081610aaa059a05dc1b519d502e628e82e10a7a124418885af05a902d60048ee28163126c38840a189c202840bd40af80123af2056c0091da102960048ec681330024772408f8352023a04ac42d032d01be79b849b1c5501a61fe859e809b15cc16380478abe194c1ef822880130024023810101aa0134487810d00ea3a9c7548037144a020c729806f1c0e044429e841900d101d608f845f205a06bc2f8404d877a011e0048047009a32b46d0801700ea3adc00080951d7211ec22289031caa3aec18d81b112d5025600080170106172c72a4075808e01346d08cad002e00241218eb908f6297402d84451caa131c367831b0c521bdc12780a5030a10d40b4404d808e002404a804d00ea40b41c784b500b60f8c23d8a5d0072131c1ac80d7006e16141db407580ea016c2228099195e259c4978c9919661f3c4a68c6a813301d4222805b205a0f8c00b85a708f61b4c26380391f7e0c6c314852508fa093c12e849304c60f144a6895f149e1b0a03ad02d18f6368c6d580370ce2214c14f87670e1e0a34070897d0b060ae408c8d7d0e5e36b2026c095008e01341c7805b03ea01d400f8caa809b013404ac047001202540568099205a1f6c06a8cab1d5212b401b83450106394a056c0ad1b4a32c4762902d1da60a7c00b8853068a1c3c36c803912fa014c18d85251c1a34cc11b824105c102b626d80ef01e6093c12e8259087e098c0c8836f01d60f5c1d1807721be083a04ac009010e025204cc4c301aa367a04ac2430fb5021e12180b4809b011c00483e307a215cc5e68fe9091a124c297804d087e00e41f38455061e18742cd8467098e193c0e140718ad608a2023c6a91232002408b807107c61aa48168041010e00e426b8a0510ea11fc1ea83fb0f621e74247843f078a011c7fd81f7002a09c400380b1021202ba023c05d008d021e81683e30d5204bc2928087129a15bc00a8fff000e128401b82c5195e139c59b8eca810f16141e583e31d523ab4256803708060b0c4508a2e80e30024038811680ff006c0108c8e80e30f8c8168bb1091a10d40b785eb02820bf4314852521be178c0c940478b0a3aa44978eac80671d5c0a440098066246401980091caa01c4080890f01de03cc6d0824f087e1be470480c10d8100ce0388009008e00cc03f808705a60bec04c84d9012a03a401b847f027628943db82eb1a5902566d18037027628946834087808e01fc01980710202002407780f3049e10fc2258087061613642c181311426025401b8a25027634640608d3a812b3b2c0608e0a80ff12f402380331b5e01640388101001203cc0778975089e112c2d6825d04b243740438ecd006e01bc5128e170fc600fc69e820d018204440b680771dd6020418f84f709e2235c47e892d10520a5405d80b9012a01fc24a9018806700cc038404780e204040048033008e03ea04cc10108a606cc0aa8509151a00fc09986de808f3634079844b010e395c01b8a2506060264263847f0f6e1b642c1801d1cc2011c6fb409981e6112c0438e5707ee0fec83a801d1bee030447f408787a607e47ca4071801201c40438ec3195a36840ad8e5481170164220408780e2002404386250072022c01c8099071e056c6558cb105d61e8c2084099807202640ad8cb1015a11141f8813c813300e46d2805d0dba02b413580d11b59022e65d8daf08f63b5a043c0710012021c04580c5013213640c48cab18f60bac365418982b60e3a04cc30b0b0604c404c813d02b7063c3db89808263368c6d6806f01a303046be40c5801201c4043808b02aa03440628075096903160688261018903460aa85830d0603441358131002e04f665c80c1191d04c66d5806b1b590346341830b09b2098415f806b1a71022e004807101a2022c07dc5851ca5022e72b80ef01e611dc12e82590152113c00a80fb036e13bc285808b0482160c03b82391cc103ee72b83f707f610940d287e481a332646c6801701a20bec729822704aa03ec1fa843f02b6055469140fb87f610843dd8d2281a3005c07780f302aa093c21f815b1a45021e65d8e631b5e063c04382db1d99021e1f18351097901d600b801b1b3d01c60048071195a39544878eb90d76006c3548ea680e301c4004890f0c4a00e403a808701a21f6c02e84b503020c2c75480fb071221d445b8683048a04f423440d18616260c15c85230522124c3b387690786417430583c7073e3b12043c30b002a001c01b8ec5010e34c2067c1491fe2224203ac00900e210a4312803906161a0c03a408785e6052203acbcd091a124c7698a4900d63b52038c6a90979019e2228822801300240198101069e0b4c038876b02ae04043b585fb07b6117c7fd856f089e112c0f881bf096e04fc2f68373019e166c2d080050432)))) (q (q (ReplayFast.packedGroup 6 0x84c14b40ef80ae1e4a04fc16f12e6027a075c58519f903a61cc84fe81a3004c21140cb864e1072062c00f0955030617f802c806b0f8c01a40b7827200b2045c6a9005901f603e802d011602be0048eae811702bc81680af003e002404c8ebd016e029400080c501163b4472e82731c22032c5128d3700e60302065c78b05a20052062c05b003e3b9476384d50da21e741f7840301833b6452b82c8816f01ac16440af815e035445f80b7015e035400f802d00b61aec36c80390f6e11fc26380a500020d6205bc0b7015e035445f40b9a16a1b2a057c0af0b0a02e402d848b0b623b1a05cc0af016f016c00f81f4815f266405b85851da2161400f8ec7015e09cc708851d0b96074c72e40b78b0a3b442c2845305660b247728ee11db20e341de84b102aa1d743408cb504e2049c69b8e11016e046c4104045849a0112057cec7012634da046c579002210bc4c48245077602342e48511066e1a6a054c52d0359028626383230f75026e201833081271f2416d4089811225bc1a44089869221dc212877b09d20dbc18d82d70d3e1b0a03cc053045a1db2028c053109900ee0298832805b00ec0578051007600b403c800901123b4203cc07901de03cc0548333007601f4079843f01de093c04d80930012056c72e409f876a020204dc03b005a0262049cc7b196a326426c830b1426160c09e407980a200ec004802d011201e2036c4c7002e000c37786cf0dee02dc07f809f07ca0614036816b02c902267728da9033a32d203cc03b00123b446d48cb5014234da03ac4c70ab501361fd88bb01fd00ee03a802d00f237340268dc309aa02246e080931a16371c2c183890892372c6e283fb047215bc1228989108600ec19c85c8812701d403c802d1b9a01346e18089010a3702044c07500f200b40268dc31b9a2f347f481e7092610fc0e386a6809b03bc0798dc7009a02242c18dcb0126289405489750135024e044800700a2005203cc0c1020201e403a80b9018a024c08080c507321cdc429870f0c42028c4738e2b12fa0a4c152822b05c9031666781bb19a502e603c80c1020201d406281e70171031603c80c1020201d405c807505422f3424990330202159c66740c18182014403a8155005a03bc079824f087e02a419980c512ea032c00b809b01a2160c1a58e7a813703cc22780ef04b2097426d88e7047202f40c5818700ee0abc1c681590482026c1a340d1869639fa065c0f3087e03bc1278cd3193a160c37c8cd70146324a062cf291cea1be4714858301463cb2060c05100ea00b402680c108d603cc21f80ef049e03fc6a740c180de1c1205ccf25033a3332049c19d1e6501e603a802d00f23ce4080805b19b2005c0fa8f2f0126356c7a390af08f60e1c7a080390472091418a40938202336400b811d1e7101e602880ef01e63364127843f0152005c07f8d5b02aa0ccc797834b1d0101d60168079012625a405c8def1bba042c6e9817900e902e64b480b900ea15c406081790c9e09246e784f9092604fc04e83e910e61eda060c10b098101d603a8dd51b9e0a7426a81c4817337646f1807500d6042a049c9690126374c026c2b308a60f445e6803d1762151c026862d086502ae5e68bb10c5a151a049c0930156160c6eb80a311ce02f46c18975079616d42dc409389b60144640857307a22f347f4803d056615b4114844f009a024a03cc96900f2032c05c802d0182337c7b1819d1ea1030605c8079019600b406080c50e6e032c2c18f550146239c71b812b0536046c074888b01a103a602083cb112d03463928248818b005c1c98f568183336c672810b00b6135430c80c10db901e603c8051854e117c15a82110be20f6c078842b020a01442cf8a25051101e605c802d00f225a47b18cdf01de03cc12780a9087e03fc6b0833302b63a1a03cc969018a160c4ba80f301de02a414d870101a20ccc03c8059193e3a2c47380bd01460f2c2dc8dfc80f32c5c03c40d198e2359405188e7017a053468e40c581e610fc077824f00a603fc2c1807999c6030405e80788143005c05040c184a6028c67140b981562f347f4852f0ae601d422a83cd09f217e42b640ab88a615cc1e88bcd1fd200f41598229089e12dc30484a6814303bc14280f2810f0cdc324407d801236a203ac573179a3fa42338506805b00b403e808700e902260008dc080eb0aec00080aa80df0004666402d80fa021c03a802d1b8e37048168dc30b06372c7ff86331a16071c3e7402d80ea040401685eb01460b3411c825b018200e431485250636097412c83a900ee076449a402da05a01d401680390c52149418d825d04b201bc82f851d05c20ea432b80a106860dac0d080810cee15ac27c406f863618a404483c514b6257c218887b072a171a016c101005a005c1c0402d80b204bc08080b90db2124c3d183c50786154c1eb802d00b201bc3d38f45029e38ba060c05901721b64249879501820f0c4e78f2481831e8c3d381948173016480c408986ce05a413685d5094e157c1ca4075800e02246e38075129502260038083011201d603a88e703220052044c07501e603bc43d80b90b1e01642698088817303bc12c80b901e5022612d87d71c5101f603e8089000a11dc05dc4350149022603e80271ffe001423b810b086a13240138fff01de097408686b701e6096405c80d9035a) (ReplayFast.packedGroup 6 0x2c405980b507a21d745e68095024e124c31b823309aa1ddc1378a4a816b0704256875d0e02118470e40b39982332c26a80f081633c2c7908cc71a92135402b86dd00321d74711409d8076022452b81c10082019408080fd0f6a027405380b5016602c46d940b5813a029c77d80b1816a02c207eca57079614ec09640b58ade0432059c05b079d02c60588f0f016a35343fe89c0816301443fe85b080a336d40288d42814f04cc6dd409d997e330463e851b199501960e0803b0112295c48780dd05660b4c2568041007e1f1404e403f94ae0acc1e5890f0b4a2374079844b089e06fc01f849d083205f442384c7145e23f403280a705d2352204ec0fb0165014600b8050811300ec0448f11013a3c2405880fd1e3902c614d83891dfe01ac05840fd8bd603f42f580bd060a3c641bb86bf0656131c08e8e6c813b022401d870120ba3f0424380ab1dfd022601d8089023e04041b8809c826f3ffc15d809f000e0eac1e08a0500720c6c31484e108dd02760e0875d00d62f340f384ad092604dc09e81270ace027402b8d44824f35340938e26813b2f3424981e70ace027402b87ad1a921ef4344413d9e0e3c3c78586810eed04de6608cc319960cec66341339e161cdc790411f811200ec055c4530155003648788dd001a09441ec8224811300ec0e08089020214ec77d8efd197e0a6c09482bb205a0f2c020811f025b0a6c65f8efb0382239c29385b90c16386c017803882533c14821833b0f5a3c04383833f12fa386a031c1c108061afc0319064823f36cc52e847b05cd047633f87d8811300ec0e0890f017a149c3db82db08fa3bf46d98f01092603fc22f8f050166022402c8e66821b26241228301088e3e8c33f815d0ecd03fe34485270fd103f65d88efe81630cec78c403b8382022c36b803b0382022c08584ce8077070404586d70382022c01d8f1b0f8a3bfc3808715007a0ef471084b30162331201dc1c1011603fc07e85831e2a0a6c48783bd02aa36f407c803b1a9503fe15981c1011603f43e28efe81fb070404585830f8a3c0a07dcd4100a636ca07ccdbd002e3322078c2e9198d0376157822f02ae1a5409b40b58dca36fa059cf011b660f3c65f409988a217ec7f48cde812f00dc05a4075806e0262022c039006f04a4022803701f1011602280fb01f2003c04b8123115e01d41be824b001e15fc2f3864f01ba03c47ff811f062605d419f81cf016619240c681530a22436424440b3800e02cc0d180d8806f00dc52940f981f603fc02281e501f208fc110822306b615fc48780fd01e60bec1698265025a06fc2f183d70b3d03e611f81030446088419080f904fa0aa41aa40ff82520474099801b021a00dc4dc80fe8267161407d811d021a243c099813d081e161c49b8dec821b04740868122827b0474194410d81f60114229810c8267047417c4129876604764558044821b2ec43b885f90a8d03ee022859301f616142bf9021021a079426780fb0202011419f8ce91c82052c1f0410d8b0a3ccc07dc04503ca03ec09088ab0b26048c084c1cd05b903f62bf82a9042a077207dc0450b1a161408080450afe164c81080fb039a35ec1c48d7081f7337c00d810c819f0c2c06740f186c2180a06ec57f02c6077a03ac00f154615fc0a380fd03c6084c1554073863626fc1ac405f847605ca019c0330ad10116062805f03ca0114026c57b047e243c068404580be0794022857501e2243c45780d10222089c06580731ef635cc6f3804d19e501ce0f2807501ba01cc22c40dd9ebe33846ea804d84aa01343dd40758b0a35da022c05f03ca15d4078890f115e034408882270196161407d80dd008a01d46788287216a0b6a022c585008a103c0398851021101162c281231ba622b40228f6281bb161409980dd1e7503ee2c281e505ba35546b0800105b609cc38787691a421b9c57384a5073501d614f80fb023a374466e8e8500a6152c03a878b1c7104260a68d9681bb01cc6e340d18442088c1ad826504f20a5a065c575027a0bf205cc29f029d017e0f2858500be02e4090800f0aea133c09e81091ea102e602f85851ede017c2c28101026202e46b58f33053e032c08e802481973ccc14f814d0196037205cc05f0b0a04a202fc0c500be161405c81cd1aed02e602f81e5039a02e445682dc8173017c2c28d55053e02e46b880cb847e056205cc6bf08060e240a68d2a80bf03142c2805f0b263d7a02fc0b90b4a056c14f858500be00d46b08cdf00ae006c065405f847e017a05cc0b90b2622b409140b982b6164c01a80d11eba357c05c8cdc81a30a7c2c2833b1ec5017e02f87eb01a20bdc21d82b082b716142c98f2880eb0a7c03a415984460c040a7c485051e19fc3b387811075053614f8001074211243ca84c70e1e1da421c40cb8d762bfc36c860706120af43f480cb0bed05062b581b8827b004c02341398036181a099c5851e52004c2ba858507663ca4023c04707a214ca05cc057017104c600d8ce8825709e413240fd801e03f2094c5931ea102e626a80b8824f015c4bb411d823a0e9a03ac6070602001400d80030e0e01d405c411f87a205c2017c4a503360f5c017411d8e163eaa08bc41b0c2d044681d903d07e904366b08f63098a3d62084c001000d04160cf8413004903fe2c381ee81fb051c0ef40fb803e006c64240f1846a)) (q (ReplayFast.packedGroup 6 0x6c14d8591001900ce00080ba8037000400d8585086a3ca200dc061000a036c054400d800a036c0068037000202cc06b80a50036243c2c280331ba63a1c02488608037000401b80a50086035c08080390c56006c792806f00ba060200dc101000200dc05280430036017466d8f5703fa076a00dc1010086000406086ed0dba1d9c00d84d119c903060218cdb1eae0a6c1858138809300040068037014a07ac794403380021cd2006c00100c202cc06b80051cce003475480491dfa00cc78282bb06b901661338058816f099c28740b58476143a059c43500020874030c061011500ce0198065004500ce0508ea91dda02cc019802e81670c2c26c861f02862002019c57f006613cc149810680670c2c26c8d41218200ca050c0511dd901960508ea900ca3bb2050c0c5115e32fc2ba83351e06350448788ab005a03ec0688017044e02460508308803b024400b801d04b6325c634813b191902761338575013e0824088809d0412167445a88b9028902c600680ae81530004776406d8a9a060a027c7cf18d9013645c859c805f0034758804d004600d4663802f005a3c64222804e80ab00bc016804d00460c6c29288c1044e08fc6a487bb08123c4a027c04f009a008c017802d00b63f4435c82471cde3c8418d86291182093c0368d48809f00bc016804d0046005c01a8cc6805f0034758802f1c4601540268023006a331c00c8ef500ae013c84f8f1e809f013401180570db21b7430584c709aa39bc790831b0f6a0aec2f5804e805f0034758804d004600bc737860b09ae1bd439680c51a920524180864d04463c4c11384091f9100be0068eb1009a008c01a87d30f1600bc6a4801300ae3c044978f13047e1e0c29285ec809b0034758804d00ab03146a4404d801a3ac402a8f01000226e4663804d0c2600b400b893e80ab01342d2800d1d62039c0818feb019501367898ef5009a019475840258aea0342011c023001a3aaa011c8af198215d42b680230282350c78480551e1600940b68eef053e038c387859310a63bea02ac0250bd2179c7778f0f0bfe033c78640238046015426580171c3a02a401640559dde04bc05886e90282015400388d900263bea058c5931df6040466080b1213e25dc786829f0bce3c2a058c05502823aac29d8eee80ab003402a40a9805e133a02aceab1a8601540128053005a164c4578cc1099e00bc70e8eef02363bec429870f0dce25f40a58f0a814f059c0548160810b361c4978d84808f195c12b40318af6027a016c047005a06e4006807c805b011c01685710aea00c2023c02d1b66011c0588db4805b02cc0168047010a36d2023c0a71b62011c009805100f9011e2b980b5056618ec0238dbc816b18ec05e8dbc814f029c6d940b39b7201ac27a40859b6217bc01a808518fa36cc2b9829f01661d746bf897d0e0e3ffc3d690431b7d02ce085859300f902c668487fd0f9d0216333802d010a36fc00087b51b6e1afc1bb83691b1d021626a8377010a36dc68480b1024201f2058c0851a1217bc1cc81c10062135422483fb05d1029e0008db10cce23e43b380bd005a0b6c38780f500fa22bc63e829f0dce2b9c4be811905721cbc6bf4061800a031a016c061005a1162030c0371b76116c22c85491baa000401680a31b16294c68a88af016e08e4644812500320f2c08d8853103a1c3c36c806101bd027e1048267047e027611190a90402077204dc5750059025e10289d303b902561ad812a812700dc70882731d8d023630980a48113097c110408381ae06aa040c2070a620a0c00581e101820bbc12f81f280eb35840298dd280e300dc06a406380023bfa02cc14506220c5a00ac05900e2001c01b804307c604040048cb50036018c1cc80150d76253401c4059806e010c1f1810100b200e402e84d70012060465a407180860aec033c587012d016601b804308ba0164031c043006e161416483711d8d016629282270636010c01b840315861e3c3df85b3059219fc2f5809b0cf500fe02b8d368077161c01d806b05e900ee01d83bd01d500ee461807503fa3f6420f40318c6636ca006c1c1011600ec0288ef3001a32f40188eed007e3bbc02c8ef114ae0ebc2bc8ef51df21cdc26a8db1013e10b4174405980a200fc77780591a7e015c0188eed0076003465e81c10812237c6d881370ace3be202cc0510062079c776403f80a200c4776803b056602aa018c051007e3bbc01d800d197a01647788a571dea19c442987490e1e0a944cd80e10f6a00c42038ef880b33bbc1c480591df23bd4152806280b30e248168ef8807f014401d800d197a243c6d88017007e024c69f403f80a200ec0068cbd121e36c400b80010382037416d834d0db2112c22780591cca020c0e9835f093e0f5c32980710c7900360e08101121e0b4c01f8eed0566003201fc10111ba03cc225844f010213c40e08001144a34fc0338ef114ae3bd402082a5007d019e116840f20ca1c6c14984ed1de9014601d808914ae014478c80671e12040466280951dfe0ebc78e808d1a8e015c3c980190eba388204aca571e32019c784856f0f6a043478e80851a8d019e15980f51dfd01460e0803b0112295c0328101008202741d7808d012a019c05380510ffa1d741a0884c80cf330463e8ccb0ffa019a04aca57075e02342bc84671fee0704256809f085a) (q (ReplayFast.packedGroup 6 0x2c1cc867110a61d9c00d8293006e16140338599092d006e387803700fa0f8c2c2828d01c20ae416081ed02321aec02280831c21006600083ff0005002e005810100320c3400d40198016161401b8ed080170e642c2803707fe01f4049827f00cd000e0008019000600140e540038002161401b80051da200140008585020204c400580030e86006e2c2815119d1002e00085870b0a00dc1de83d100162f3405f8f71092612947208ce91da20b040bb400b800200dc03e801b00a6002c01b807d077a161c2c2801d003e01ac7208ce90b220a74172401f8b0e39141928cec803b1d740f38d6c803700042c3858500361d7401e8f708037000401b807d05360ef4005803700fa36142c88c828033000400c810b008600d42c2801b1ec6337c14d84d503fa16441018e3b067e3d7a00dc10b00d6010c01d875d0b0a00dc0f3856700ae086c16f85911a4100662c28037002a005c76381e7007e159a00bc0371dc9004e1768000801f00140808001001e295c1d9400f80863ccc7a38cd31e8613542004005800200dc002800f00fa0acc046400f921e002e0058001000a0acc1768005001600040f280dd0b0a35541d28dc6801700140058a570f8a0004159835300020acc0f280dd003e16147af80751099002e000800505661f140914005800a000400580bd0765002e0008585000200dc0208071071a0014487807d1e763d0c7a382a50d02290c1d980ab079500160008037121e01f42c28005017a02ac0058f7b01ea3d62005c0010b0a01c429387b70f2a121c7af80ff1ec50016000803700fa16142c3829b03fe079432e8f7d0a4e01e43db879505ba121c0aa812280030004016802880030014014802f013e005c00080290026003c0118437000a002c01782670036082485090a9004e006418382750d0a04d415c8059016e0084066847905320a4c19e8033018618ac00e80251e4a085c71b4025804a102486182171a3900966e88f5d0e6e3d6200ec9a910b200ac454401780020014014800b002600bc0118cdb19be08240138019060e1a1402c8c8104a6043c67240018032000400280290016003c017801b00463ffc05b802106f2082485090a905320c1c342813505720a4c19e8033082a007436c8aff0f6e32741d68cce800300040178fff00310006002802909320014014802f04ce006c011801700020c2410490a12152009c00c8275026a0ae403b802105320a4c19e8aff12ee00cc1cb8dfa8033001401780290412009c13a80188003006c00b80290016008c0004019800a00a401890a880031b643db847d09260f1452d800108a9005e00280290036008c00b8019010a00940518039059e00c201cc02921520012018c029000a0824018802f04ce0b64023806900721792013c027012d011e002802904ce082402f82e08073157c23a8046805f0014354809a805b031c00240298116001200dc005011600140118267005200bc01c86a90a6200b400d8105047a003c0438504807306e4002802900461264082402f80520014011805906f608140168a0301020414044825f03e60b2c2e982810aa211b4047402d800a0e0c014826700461aa42988105047a003c32480d30a2900a6002802906360b8c460805907060dec314802f004a00cc03685a8805300141338031041215d45018029047622d4013807704ba07cc1b1802e804f15d401388b9022a095a014c00504120c1c2ba803104ce008c14c8039215201ec0ea820105de01dc0b9833d005a00cc01481a10d0a01a486f855909d500e612e821e8003000413d40338002029a017c0010a2d001e0008006805b00040b040298002059a011c0230009009e102804c804b0e0c165815e804702740454005816200040e080050026001a010c2350169006e0a2808a801b00dc03f4005800a003400d80af0042000452981cd00460fec074883b0c9a19fc18088b71a9a03dc69f80b9005d008e2058d250a4a03b46a6401b801a006c0574021921e008a00dc001000e08fc0eb800114a6243c0118437003600bc4558108803703a42f783cb039a28bc14f8d3e801b01f4006823d005a089c11f801b000226e40168021198632f46368cc5081e014c83a88510b06326c07c814d115600ba010c0170042014c04840219a7e351416e85751ffe22ac6a6802f0d1223e43f3401b8046040402d80e9009e005c3dd89031a89003603e802d001a006c010802300b6005c36c87b70f461aec0128525004e1014197817f1e39009e8218d4c804b008c692832f1cd900861108223012a0c04012857f1156077414980290dad006e2ba80011372331406888ab07e500360008a5300f9001603280010046001470d800d0036131c26b811300e6399a00dcd4100ae0d742a182a2801b0004003800f01420292002c001020232fc00c8eed0046014475486bb1cce294c6a080570da61b7408d870b02261b9c3ee80548003001406d802100c20004006802700723c1402481011df632fc00c803300363aa40de8efd098a350427982930251006e010806100a2006a024c021000201840324039857600ce010806100c600041b64021806e006c00682c1006600e4010829b15fe0c6452681fb044e161400680e501b210d40008027000a012404c812319be01d4473845f0bf60f6c0258117019204fc0d3859e809300040808cde8073) (ReplayFast.packedGroup 3 0x30002003c009400180120014003800b020201ac5e684930006000466782771e69001e00080090086001c0f4803a800f002c0048001000a040400180070022010c6378d5b03fa1354101806b1aad00260058001006e00641de8009000a001c056875d002200540068d3701de005a00cc001006e003c289400b800200dc00c800b00063b040218f4d000a3cdc003801103d2356200cc0010b0e003c1458000801f000401b858500063af400080030b0a003c0028f32801f000400185850002010c0078f4707123cea005c5870001000e00080030032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35289 : (runProg 6 (evenMask 217) (s35289,get4 s35289 0) p35289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h41 h42 h50 h51 h57 h67 h69 h74 h85 h89 h99 h105 h116 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s35289 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3871,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1015 u52 52),Z5565,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1929,(R Z6436 u119 119),Z1929,Z1929⟩,⟨Z2982,(R Z7303 u119 119),Z2982,Z2982⟩⟩,⟨⟨Z292,Z4924,Z292,Z292⟩,⟨(R u96 Z1241 96),Z5749,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z6738,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨Z3163,(R Z7443 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z542,Z5123,Z542,Z542⟩,⟨Z1466,Z5958,Z1466,Z1466⟩,⟨(R u48 Z2363 48),Z6882,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3395,Z7594,Z3395,Z3395⟩⟩,⟨⟨Z721,Z5283,Z721,Z721⟩,⟨(R u96 Z1647 96),(R Z6252 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2558 113),(R Z7057 u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3616,(R Z7851 u119 119),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4749,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z5591 u42 42),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1957,(R Z6526 u89 89),Z1957,Z1957⟩,⟨(R u51 Z3007 51),(R Z7328 u119 119),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z322,Z5001,Z322,Z322⟩,⟨(R u10 Z1324 10),Z5809,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u99 Z2224 99),Z6785,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3211,Z7486,Z3211,Z3211⟩⟩,⟨⟨Z590,Z5160,Z590,Z590⟩,⟨(R u32 Z1520 32),Z6024,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2407 48),(R Z6928 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3437,Z7631,Z3437,Z3437⟩⟩,⟨⟨Z763,Z5353,Z763,Z763⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u42 42) u50 50),Z6292,(R (R (R (R Z1737 u2 2) u33 33) u42 42) u50 50),(R (R (R (R Z1737 u2 2) u33 33) u42 42) u50 50)⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7084 u89 89),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3668⟩⟩,⟨⟨⟨Z184,Z4823,Z184,Z184⟩,⟨(R u85 Z1129 85),(R Z5635 u42 42),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1981,(R Z6616 u119 119),Z1981,Z1981⟩,⟨(R Z3049 u115 115),(R Z7373 u119 119),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z377,Z5055,Z377,Z377⟩,⟨Z1374,(R Z5848 u42 42),Z1374,Z1374⟩,⟨(R u112 Z2285 112),Z6810,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7520 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z634,Z5196,Z634,Z634⟩,⟨(R u96 Z1559 96),Z6084,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2462 48),Z6961,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3467,(R Z7726 u89 89),Z3467,Z3467⟩⟩,⟨⟨Z883,Z5475,Z883,Z883⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z6340,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨Z2780,(R Z7118 u89 89),Z2780,Z2780⟩,Z3760⟩⟩,⟨⟨⟨Z249,Z4882,Z249,Z249⟩,⟨(R u85 Z1188 85),Z5696,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2047 48),Z6704,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3121,Z7409,Z3121,Z3121⟩⟩,⟨⟨(R (R u10 (R (R Z483 u2 2) u9 9) 10) u42 42),Z5071,(R (R u10 (R (R Z483 u2 2) u9 9) 10) u42 42),(R (R u10 (R (R Z483 u2 2) u9 9) 10) u42 42)⟩,⟨(R u32 Z1419 32),Z5867,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2331,Z6845,Z2331,Z2331⟩,⟨Z3335,(R Z7561 u119 119),Z3335,Z3335⟩⟩,⟨⟨(R Z665 u69 69),Z5253,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1603 96),Z6138,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2482 112),(R Z6997 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3553,(R Z7764 u119 119),Z3553,Z3553⟩⟩,⟨⟨(R Z933 u81 81),Z5508,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u116 Z1860 116),(R Z6388 u119 119),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2866 u52 52),Z7150,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1019 116),Z5574,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1934,Z6444,Z1934,Z1934⟩,⟨Z2989,(R Z7309 u89 89),Z2989,Z2989⟩⟩,⟨⟨(R Z296 u69 69),(R Z4930 u42 42),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1247 96),Z5788,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2184 u74 74) u105 105),Z6745,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3179,Z7450,Z3179,Z3179⟩⟩,⟨⟨Z551,Z5137,Z551,Z551⟩,⟨Z1482,Z5974,Z1482,Z1482⟩,⟨(R u112 Z2377 112),Z6888,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3413,(R Z7608 u119 119),Z3413,Z3413⟩⟩,⟨⟨Z736,Z5291,Z736,Z736⟩,⟨(R u96 Z1651 96),Z6256,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 Z2666 116),(R Z7064 u119 119),(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3620⟩⟩,⟨⟨⟨Z150,(R Z4761 u42 42),Z150,Z150⟩,⟨Z1108,(R Z5601 u42 42),Z1108,Z1108⟩,⟨Z1963,Z6550,Z1963,Z1963⟩,⟨Z3018,(R Z7343 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z336,Z5024,Z336,Z336⟩,⟨Z1348,Z5813,Z1348,Z1348⟩,⟨(R u48 Z2248 48),Z6792,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3228,Z7491,Z3228,Z3228⟩⟩,⟨⟨(R Z614 u74 74),Z5167,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1531 32),Z6038,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2428 112),(R Z6942 u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3446,(R (R Z7693 u89 89) u119 119),Z3446,Z3446⟩⟩,⟨⟨Z773,Z5385,Z773,Z773⟩,⟨Z1753,Z6300,Z1753,Z1753⟩,⟨Z2749,(R Z7091 u119 119),Z2749,Z2749⟩,Z3677⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4839,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1138,Z5645,Z1138,Z1138⟩,⟨(R Z2002 u35 35),Z6624,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z3075,(R Z7388 u119 119),Z3075,Z3075⟩⟩,⟨⟨Z391,Z5059,Z391,Z391⟩,⟨Z1385,(R Z5852 u42 42),Z1385,Z1385⟩,⟨(R u41 Z2300 41),Z6816,(R u41 Z2300 41),(R u41 Z2300 41)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7528,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z643 u9 9),Z5213,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1573 32),Z6094,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2468 48),Z6968,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3495,(R Z7730 u89 89),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5480,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1843 u35 35) u52 52),Z6348,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R Z2785 u117 117),(R Z7125 u89 89),(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z3764⟩⟩,⟨⟨⟨Z267,Z4896,Z267,Z267⟩,⟨(R u32 Z1210 32),Z5707,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),Z6715,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3135,Z7415,Z3135,Z3135⟩⟩,⟨⟨Z518,Z5091,Z518,Z518⟩,⟨(R u32 Z1430 32),Z5871,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2341,(R Z6859 u119 119),Z2341,Z2341⟩,⟨Z3351,Z7565,Z3351,Z3351⟩⟩,⟨⟨(R Z670 u69 69),Z5260,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1607 96),(R Z6156 u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2487 112),Z7011,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3561,Z7809,Z3561,Z3561⟩⟩,⟨⟨(R u51 Z945 51),Z5526,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6396,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2924 113),Z7165,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1025 116),Z5579,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1946,(R Z6502 u89 89),Z1946,Z1946⟩,⟨Z2995,(R Z7316 u119 119),Z2995,Z2995⟩⟩,⟨⟨Z300,Z4965,Z300,Z300⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z5796 u42 42),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2188 u74 74),Z6766,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3184,Z7465,Z3184,Z3184⟩⟩,⟨⟨(R Z560 u67 67),Z5142,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u85 Z1501 85),Z5992,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2387 112),Z6896,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3424,(R Z7623 u119 119),Z3424,Z3424⟩⟩,⟨⟨Z740,Z5303,Z740,Z740⟩,⟨(R u96 Z1655 96),Z6276,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 Z2670 116),(R Z7071 u89 89),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3637⟩⟩,⟨⟨⟨Z161,Z4773,Z161,Z161⟩,⟨(R Z1119 u21 21),Z5621,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1970,Z6558,Z1970,Z1970⟩,⟨Z3031,(R Z7350 u89 89),Z3031,Z3031⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z5037 u42 42),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z5819 u42 42),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2261 48),Z6798,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3258 u119 119),Z7498,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z620,Z5182,Z620,Z620⟩,⟨(R u32 Z1535 32),Z6046,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2433 112),Z6949,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3452,(R Z7707 u89 89),Z3452,Z3452⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5417,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1757,Z6312,Z1757,Z1757⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7096 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3701⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4857,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1155,Z5658,Z1155,Z1155⟩,⟨(R u99 Z2016 99),Z6682,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z3081,(R Z7394 u119 119),Z3081,Z3081⟩⟩,⟨⟨Z403,Z5063,Z403,Z403⟩,⟨Z1404,Z5859,Z1404,Z1404⟩,⟨(R u41 Z2306 41),(R Z6834 u89 89),(R u41 Z2306 41),(R u41 Z2306 41)⟩,⟨Z3321,(R Z7542 u119 119),Z3321,Z3321⟩⟩,⟨⟨Z648,Z5232,Z648,Z648⟩,⟨(R u32 Z1578 32),Z6108,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2474 112),(R Z6984 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3510,(R Z7744 u119 119),Z3510,Z3510⟩⟩,⟨⟨Z921,(R Z5492 u42 42),Z921,Z921⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z6360 u89 89),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨Z2796,Z7132,Z2796,Z2796⟩,Z3817⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4901,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1218 32),Z5724,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),Z6721,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3144,Z7421,Z3144,Z3144⟩⟩,⟨⟨Z522,Z5100,Z522,Z522⟩,⟨(R u96 Z1444 96),Z5934,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2345,(R Z6874 u119 119),Z2345,Z2345⟩,⟨Z3375,(R Z7583 u89 89),Z3375,Z3375⟩⟩,⟨⟨(R u10 Z678 10),Z5264,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u32 Z1632 32),Z6166,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7027 u119 119),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3579,(R Z7813 u119 119),Z3579,Z3579⟩⟩,⟨⟨Z967,Z5537,Z967,Z967⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6408 u89 89),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2959,Z7170,Z2959,Z2959⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3886,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u116 Z1035 116),Z5583,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1953,(R (R Z6518 u89 89) u119 119),Z1953,Z1953⟩,⟨Z2999,(R Z7321 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z309,Z4989,Z309,Z309⟩,⟨Z1314,Z5803,Z1314,Z1314⟩,⟨(R u41 Z2202 41),Z6779,(R u41 Z2202 41),(R u41 Z2202 41)⟩,⟨Z3206,Z7481,Z3206,Z3206⟩⟩,⟨⟨Z565,Z5146,Z565,Z565⟩,⟨Z1508,(R Z6014 u119 119),Z1508,Z1508⟩,⟨(R u48 Z2402 48),Z6918,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3432,(R Z7627 u119 119),Z3432,Z3432⟩⟩,⟨⟨Z748,Z5307,Z748,Z748⟩,⟨Z1712,Z6284,Z1712,Z1712⟩,⟨(R u116 Z2674 116),Z7079,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3658⟩⟩,⟨⟨⟨Z179,Z4782,Z179,Z179⟩,⟨(R u85 Z1125 85),(R Z5625 u42 42),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1974,Z6566,Z1974,Z1974⟩,⟨Z3041,Z7357,Z3041,Z3041⟩⟩,⟨⟨Z356,Z5046,Z356,Z356⟩,⟨Z1360,(R Z5843 u42 42),Z1360,Z1360⟩,⟨(R u112 Z2275 112),Z6804,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3264,(R Z7514 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z627,Z5186,Z627,Z627⟩,⟨(R u96 Z1549 96),(R Z6058 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2437 112),Z6956,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3460,(R Z7711 u89 89),Z3460,Z3460⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5453,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1762 u97 97),Z6332,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2775,(R Z7103 u119 119),Z2775,Z2775⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4871,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1175 85),Z5677,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2039 48),(R Z6692 u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3105,Z7403,Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z5067,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R Z1409 u89 89),Z5863,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u41 Z2314 41),(R Z6838 u89 89),(R u41 Z2314 41),(R u41 Z2314 41)⟩,⟨Z3327,(R Z7557 u119 119),Z3327,Z3327⟩⟩,⟨⟨Z656,Z5242,Z656,Z656⟩,⟨(R u96 Z1599 96),(R Z6126 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2478 112),(R Z6990 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3528,(R Z7759 u119 119),Z3528,Z3528⟩⟩,⟨⟨Z927,Z5501,Z927,Z927⟩,⟨(R u99 Z1853 99),Z6372,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2843,Z7136,Z2843,Z2843⟩,Z3828⟩⟩,⟨⟨⟨Z288,Z4916,Z288,Z288⟩,⟨(R u96 Z1232 96),Z5744,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),Z6733,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3155 u117 117),(R Z7439 u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z536 u9 9),Z5116,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1452 96),Z5950,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2350 48),(R Z6878 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3385,(R Z7587 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z706,Z5272,Z706,Z706⟩,⟨(R u96 Z1643 96),Z6240,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2554 113),(R Z7032 u119 119),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3608,Z7817,Z3608,Z3608⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5558,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6420,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2975,Z7294,Z2975,Z2975⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3873,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z1016,(R Z5569 u42 42),Z1016,Z1016⟩,⟨Z1930,Z6438,Z1930,Z1930⟩,⟨Z2984,Z7304,Z2984,Z2984⟩⟩,⟨⟨Z293,Z4926,Z293,Z293⟩,⟨(R u96 Z1242 96),Z5752,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2176,Z6740,Z2176,Z2176⟩,⟨Z3168,Z7445,Z3168,Z3168⟩⟩,⟨⟨Z545,Z5127,Z545,Z545⟩,⟨Z1476,Z5966,Z1476,Z1476⟩,⟨(R u48 Z2364 48),Z6883,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3397,Z7595,Z3397,Z3397⟩⟩,⟨⟨(R Z723 u74 74),Z5284,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1648 96),Z6253,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u51 (R u49 Z2586 49) 51),Z7058,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3617⟩⟩,⟨⟨⟨Z141,Z4750,Z141,Z141⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5592,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1958,(R Z6528 u89 89),Z1958,Z1958⟩,⟨(R u51 Z3008 51),Z7329,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z323,(R Z5005 u42 42),Z323,Z323⟩,⟨Z1325,Z5810,Z1325,Z1325⟩,⟨(R u99 Z2232 99),(R Z6789 u119 119),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3222,Z7487,Z3222,Z3222⟩⟩,⟨⟨Z600,Z5161,Z600,Z600⟩,⟨(R u32 Z1521 32),Z6026,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2408 48),Z6932,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3439,Z7632,Z3439,Z3439⟩⟩,⟨⟨Z764,Z5357,Z764,Z764⟩,⟨Z1749,Z6294,Z1749,Z1749⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7085,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3670⟩⟩,⟨⟨⟨Z185,Z4825,Z185,Z185⟩,⟨(R u85 Z1130 85),(R Z5636 u42 42),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1992,Z6618,Z1992,Z1992⟩,⟨(R Z3050 u115 115),Z7374,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z378,Z5056,Z378,Z378⟩,⟨Z1375,(R Z5849 u42 42),Z1375,Z1375⟩,⟨(R u112 Z2286 112),Z6813,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7521 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z638,Z5197,Z638,Z638⟩,⟨(R u96 Z1560 96),(R Z6086 u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2463 48),Z6963,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3488,(R (R Z7727 u89 89) u119 119),Z3488,Z3488⟩⟩,⟨⟨Z894,Z5476,Z894,Z894⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z6342,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R Z2781 u117 117),(R Z7120 u89 89),(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3761⟩⟩,⟨⟨⟨Z261,(R Z4884 u42 42),Z261,Z261⟩,⟨Z1191,Z5700,Z1191,Z1191⟩,⟨(R u48 Z2048 48),Z6708,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7410,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R u10 (R (R Z484 u2 2) u9 9) 10) u42 42),Z5072,(R (R u10 (R (R Z484 u2 2) u9 9) 10) u42 42),(R (R u10 (R (R Z484 u2 2) u9 9) 10) u42 42)⟩,⟨(R u32 Z1420 32),Z5868,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2335,Z6846,Z2335,Z2335⟩,⟨Z3337,(R Z7562 u119 119),Z3337,Z3337⟩⟩,⟨⟨(R Z666 u69 69),Z5257,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1604 96),Z6150,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2483 112),Z6998,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3555,(R Z7765 u119 119),Z3555,Z3555⟩⟩,⟨⟨(R Z934 u81 81),(R Z5514 u42 42),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1871,Z6390,Z1871,Z1871⟩,⟨(R u116 Z2879 116),Z7151,(R u116 Z2879 116),(R u116 Z2879 116)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1022 116),Z5576,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1936,Z6448,Z1936,Z1936⟩,⟨Z2991,Z7310,Z2991,Z2991⟩⟩,⟨⟨(R Z297 u69 69),Z4932,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1255,Z5791,Z1255,Z1255⟩,⟨(R (R Z2185 u74 74) u105 105),Z6746,(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3180,Z7451,Z3180,Z3180⟩⟩,⟨⟨Z554,Z5138,Z554,Z554⟩,⟨Z1485,Z5978,Z1485,Z1485⟩,⟨(R u112 Z2378 112),(R Z6890 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3417,Z7609,Z3417,Z3417⟩⟩,⟨⟨Z737,(R Z5293 u42 42),Z737,Z737⟩,⟨(R u96 Z1652 96),Z6262,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 Z2667 116),Z7065,(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3632⟩⟩,⟨⟨⟨Z158,Z4763,Z158,Z158⟩,⟨Z1113,Z5603,Z1113,Z1113⟩,⟨Z1966,Z6552,Z1966,Z1966⟩,⟨Z3026,(R Z7345 u89 89),Z3026,Z3026⟩⟩,⟨⟨Z346,Z5025,Z346,Z346⟩,⟨Z1351,Z5814,Z1351,Z1351⟩,⟨(R u48 Z2249 48),Z6793,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3234,Z7493,Z3234,Z3234⟩⟩,⟨⟨Z616,(R Z5173 u42 42),Z616,Z616⟩,⟨(R u32 Z1532 32),Z6040,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2429 112),Z6945,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3447,(R Z7694 u89 89),Z3447,Z3447⟩⟩,⟨⟨Z774,Z5386,Z774,Z774⟩,⟨Z1754,(R Z6306 u89 89),Z1754,Z1754⟩,⟨Z2750,Z7092,Z2750,Z2750⟩,Z3680⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4843,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1140,Z5646,Z1140,Z1140⟩,⟨(R u99 Z2004 99),Z6628,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R Z3077 u52 52),Z7390,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z392,Z5060,Z392,Z392⟩,⟨Z1394,Z5855,Z1394,Z1394⟩,⟨(R u41 Z2302 41),Z6817,(R u41 Z2302 41),(R u41 Z2302 41)⟩,⟨Z3317,Z7529,Z3317,Z3317⟩⟩,⟨⟨(R Z644 u9 9),Z5217,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1574 32),Z6098,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2471 48),Z6969,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3496,(R Z7731 u89 89),Z3496,Z3496⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5483,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1844 u52 52),Z6350,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u51 Z2792 51),(R Z7126 u89 89),(R u51 Z2792 51),(R u51 Z2792 51)⟩,Z3813⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4897,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1212 32),Z5712,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2064 112),Z6717,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3137,Z7418,Z3137,Z3137⟩⟩,⟨⟨Z519,Z5093,Z519,Z519⟩,⟨(R u32 Z1431 32),Z5872,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2342 u105 105),Z6860,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3352,Z7566,Z3352,Z3352⟩⟩,⟨⟨Z671,(R Z5261 u42 42),Z671,Z671⟩,⟨(R u96 Z1608 96),Z6158,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2508 113),(R Z7012 u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3564,Z7810,Z3564,Z3564⟩⟩,⟨⟨(R u51 Z946 51),Z5528,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R Z1893 u33 33),Z6398,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2930 113),(R Z7167 u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1028 116),Z5580,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1948,(R Z6504 u89 89),Z1948,Z1948⟩,⟨Z2996,Z7317,Z2996,Z2996⟩⟩,⟨⟨Z302,Z4971,Z302,Z302⟩,⟨Z1307,(R Z5797 u42 42),Z1307,Z1307⟩,⟨Z2189,(R Z6768 u89 89),Z2189,Z2189⟩,⟨Z3189,Z7466,Z3189,Z3189⟩⟩,⟨⟨(R Z562 u67 67),Z5143,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1502,Z5998,Z1502,Z1502⟩,⟨(R u112 Z2388 112),(R Z6897 u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3427,Z7624,Z3427,Z3427⟩⟩,⟨⟨Z745,Z5304,Z745,Z745⟩,⟨(R u96 Z1656 96),(R Z6278 u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 Z2671 116),Z7072,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3639⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4779,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1121,Z5622,Z1121,Z1121⟩,⟨Z1971,Z6560,Z1971,Z1971⟩,⟨Z3032,(R Z7351 u89 89),Z3032,Z3032⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z5038 u42 42),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5830,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2269 112),Z6801,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3260,Z7499,Z3260,Z3260⟩⟩,⟨⟨Z621,Z5183,Z621,Z621⟩,⟨(R u96 Z1546 96),Z6048,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2434 112),Z6951,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3454,(R (R Z7708 u89 89) u119 119),Z3454,Z3454⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5434,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1759 u97 97),Z6318,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7097,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4858,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1166,Z5671,Z1166,Z1166⟩,⟨(R u99 Z2021 99),Z6684,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R u116 Z3086 116),Z7398,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z404,Z5064,Z404,Z404⟩,⟨Z1406,Z5860,Z1406,Z1406⟩,⟨(R u41 Z2308 41),(R (R Z6835 u89 89) u119 119),(R u41 Z2308 41),(R u41 Z2308 41)⟩,⟨Z3323,Z7543,Z3323,Z3323⟩⟩,⟨⟨Z650,Z5233,Z650,Z650⟩,⟨(R u32 Z1581 32),Z6110,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2475 112),(R Z6987 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3514,Z7745,Z3514,Z3514⟩⟩,⟨⟨Z922,(R Z5493 u42 42),Z922,Z922⟩,⟨(R u99 Z1848 99),Z6362,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u51 Z2804 51),(R Z7133 u119 119),(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z3823⟩⟩,⟨⟨⟨Z284,Z4903,Z284,Z284⟩,⟨(R u32 Z1219 32),Z5727,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),Z6726,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3150,Z7422,Z3150,Z3150⟩⟩,⟨⟨Z529,Z5101,Z529,Z529⟩,⟨(R u96 Z1445 96),(R Z5938 u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2346 u105 105),Z6875,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3378,(R (R Z7584 u89 89) u119 119),Z3378,Z3378⟩⟩,⟨⟨Z679,Z5265,Z679,Z679⟩,⟨(R u32 Z1633 32),Z6168,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7028,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3593,(R Z7814 u119 119),Z3593,Z3593⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5554,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1899,Z6410,Z1899,Z1899⟩,⟨(R (R (R Z2967 u42 42) u50 50) u57 57),Z7171,(R (R (R Z2967 u42 42) u50 50) u57 57),(R (R (R Z2967 u42 42) u50 50) u57 57)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4734,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1036,Z5584,Z1036,Z1036⟩,⟨Z1954,(R (R Z6520 u89 89) u119 119),Z1954,Z1954⟩,⟨(R u51 Z3004 51),Z7322,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z310,Z4992,Z310,Z310⟩,⟨(R u10 Z1315 10),Z5804,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u41 Z2205 41),Z6780,(R u41 Z2205 41),(R u41 Z2205 41)⟩,⟨Z3207,(R Z7483 u119 119),Z3207,Z3207⟩⟩,⟨⟨(R u10 Z567 10),Z5147,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u85 Z1512 85),(R Z6016 u119 119),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2403 48),Z6919,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3433,(R Z7628 u119 119),Z3433,Z3433⟩⟩,⟨⟨Z749,Z5309,Z749,Z749⟩,⟨(R (R (R Z1733 u33 33) u42 42) u50 50),Z6286,(R (R (R Z1733 u33 33) u42 42) u50 50),(R (R (R Z1733 u33 33) u42 42) u50 50)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7080,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3661⟩⟩,⟨⟨⟨Z180,Z4783,Z180,Z180⟩,⟨(R u85 Z1126 85),Z5631,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1975,Z6568,Z1975,Z1975⟩,⟨Z3044,(R Z7358 u119 119),Z3044,Z3044⟩⟩,⟨⟨Z357,Z5051,Z357,Z357⟩,⟨Z1363,(R Z5844 u42 42),Z1363,Z1363⟩,⟨(R u112 Z2279 112),Z6805,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7517 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z628,Z5189,Z628,Z628⟩,⟨(R u96 Z1556 96),Z6062,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2456 48),Z6957,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3462,(R (R Z7723 u89 89) u119 119),Z3462,Z3462⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5455,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1763 u97 97),(R Z6334 u119 119),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2776,Z7104,Z2776,Z2776⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4875,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u85 Z1177 85),Z5679,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2041 48),(R Z6694 u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3108,Z7406,Z3108,Z3108⟩⟩,⟨⟨(R u10 Z471 10),Z5068,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1410 u89 89),Z5864,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2315,Z6840,Z2315,Z2315⟩,⟨Z3328,Z7558,Z3328,Z3328⟩⟩,⟨⟨Z657,Z5247,Z657,Z657⟩,⟨(R u96 Z1600 96),(R Z6128 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2479 112),(R Z6991 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3531,Z7760,Z3531,Z3531⟩⟩,⟨⟨(R Z930 u81 81),Z5504,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6382,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨Z2844,Z7147,Z2844,Z2844⟩,Z3829⟩⟩,⟨⟨⟨Z289,Z4919,Z289,Z289⟩,⟨(R u96 Z1235 96),Z5745,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u42 42),Z6734,(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u42 42),(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u42 42)⟩,⟨(R Z3156 u117 117),(R (R Z7440 u89 89) u119 119),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z538 u9 9),Z5118,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1456 96),Z5951,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2351 48),(R Z6879 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3392,Z7589,Z3392,Z3392⟩⟩,⟨⟨Z707,(R Z5278 u42 42),Z707,Z707⟩,⟨(R u96 Z1644 96),Z6242,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2555 113),(R Z7033 u119 119),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3613,(R Z7843 u119 119),Z3613,Z3613⟩⟩,⟨⟨Z989,Z5562,Z989,Z989⟩,⟨Z1924,Z6430,Z1924,Z1924⟩,⟨Z2976,(R Z7296 u89 89),Z2976,Z2976⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1017,(R Z5570 u42 42),Z1017,Z1017⟩,⟨Z1931,Z6440,Z1931,Z1931⟩,⟨Z2985,Z7306,Z2985,Z2985⟩⟩,⟨⟨(R Z294 u69 69),Z4928,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1244 96),Z5760,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2179,Z6743,Z2179,Z2179⟩,⟨Z3175,Z7448,Z3175,Z3175⟩⟩,⟨⟨Z548,Z5132,Z548,Z548⟩,⟨Z1478,Z5968,Z1478,Z1478⟩,⟨(R u112 Z2375 112),Z6886,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3399,Z7596,Z3399,Z3399⟩⟩,⟨⟨Z724,Z5287,Z724,Z724⟩,⟨(R u96 Z1649 96),Z6254,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7060,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3618⟩⟩,⟨⟨⟨Z146,Z4751,Z146,Z146⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5597,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1959,(R Z6532 u89 89),Z1959,Z1959⟩,⟨Z3009,Z7330,Z3009,Z3009⟩⟩,⟨⟨Z326,Z5007,Z326,Z326⟩,⟨(R u10 Z1327 10),Z5811,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u99 Z2235 99),Z6790,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3225,Z7488,Z3225,Z3225⟩⟩,⟨⟨(R Z612 u74 74),Z5163,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1522 32),Z6028,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2409 48),Z6933,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3443,(R Z7689 u89 89),Z3443,Z3443⟩⟩,⟨⟨Z765,Z5362,Z765,Z765⟩,⟨Z1750,Z6296,Z1750,Z1750⟩,⟨Z2734,Z7087,Z2734,Z2734⟩,Z3672⟩⟩,⟨⟨⟨Z186,Z4826,Z186,Z186⟩,⟨(R u85 Z1131 85),(R Z5637 u42 42),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1993,Z6620,Z1993,Z1993⟩,⟨(R Z3051 u115 115),Z7375,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z379,Z5057,Z379,Z379⟩,⟨Z1376,(R Z5850 u42 42),Z1376,Z1376⟩,⟨(R u112 Z2287 112),(R Z6814 u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7523,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z639 u9 9),Z5203,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1561 96),(R Z6088 u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2466 48),Z6966,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3491,(R (R Z7728 u89 89) u119 119),Z3491,Z3491⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5478,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z6344,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R Z2782 u117 117),(R Z7123 u89 89),(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3762⟩⟩,⟨⟨⟨Z262,(R Z4888 u42 42),Z262,Z262⟩,⟨(R Z1199 u119 119),Z5704,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2050 48),Z6710,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7412 u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z512,Z5077,Z512,Z512⟩,⟨(R u32 Z1425 32),Z5869,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2336,Z6847,Z2336,Z2336⟩,⟨Z3339,(R Z7563 u119 119),Z3339,Z3339⟩⟩,⟨⟨(R Z668 u69 69),Z5258,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1605 96),Z6152,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2484 112),Z6999,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3559,Z7766,Z3559,Z3559⟩⟩,⟨⟨Z936,Z5520,Z936,Z936⟩,⟨Z1873,Z6392,Z1873,Z1873⟩,⟨(R Z2890 u119 119),(R Z7163 u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z5577,Z1023,Z1023⟩,⟨Z1941,(R Z6494 u89 89),Z1941,Z1941⟩,⟨Z2993,Z7312,Z2993,Z2993⟩⟩,⟨⟨(R Z298 u69 69),Z4940,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5792,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2186 u74 74) u105 105),Z6764,(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3181,Z7452,Z3181,Z3181⟩⟩,⟨⟨Z557,Z5139,Z557,Z557⟩,⟨(R Z1490 u21 21),(R Z5986 u89 89),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2385 112),Z6891,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3418,Z7610,Z3418,Z3418⟩⟩,⟨⟨Z738,(R Z5296 u42 42),Z738,Z738⟩,⟨(R u96 Z1653 96),Z6264,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 Z2668 116),Z7068,(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3633⟩⟩,⟨⟨⟨Z159,Z4767,Z159,Z159⟩,⟨Z1114,(R Z5610 u42 42),Z1114,Z1114⟩,⟨Z1967,(R Z6554 u119 119),Z1967,Z1967⟩,⟨Z3028,(R Z7348 u89 89),Z3028,Z3028⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5027,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5815,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2259 48),(R Z6795 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3235,Z7496,Z3235,Z3235⟩⟩,⟨⟨(R Z617 u74 74),(R Z5177 u42 42),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1533 32),Z6042,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2431 112),Z6946,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3449,(R Z7695 u89 89),Z3449,Z3449⟩⟩,⟨⟨Z775,Z5389,Z775,Z775⟩,⟨Z1755,(R Z6308 u89 89),Z1755,Z1755⟩,⟨Z2754,Z7093,Z2754,Z2754⟩,Z3697⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4848,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1147,Z5649,Z1147,Z1147⟩,⟨(R u99 Z2010 99),(R Z6676 u119 119),(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R Z3078 u52 52),(R Z7392 u119 119),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z400,Z5061,Z400,Z400⟩,⟨Z1395,Z5857,Z1395,Z1395⟩,⟨Z2303,(R Z6829 u89 89),Z2303,Z2303⟩,⟨Z3318,Z7530,Z3318,Z3318⟩⟩,⟨⟨Z645,Z5227,Z645,Z645⟩,⟨(R u32 Z1575 32),Z6100,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2472 112),Z6970,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3500,(R Z7732 u89 89),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z5489 u42 42),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z1845 99),Z6352,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u51 Z2794 51),(R Z7127 u89 89),(R u51 Z2794 51),(R u51 Z2794 51)⟩,Z3814⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4898,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1215 32),Z5720,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),Z6718,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3138,(R Z7419 u119 119),Z3138,Z3138⟩⟩,⟨⟨Z520,Z5097,Z520,Z520⟩,⟨(R u32 Z1432 32),Z5874,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2343 u105 105),Z6861,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3359,(R Z7578 u89 89),Z3359,Z3359⟩⟩,⟨⟨(R u10 Z676 10),Z5262,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u32 Z1628 32),Z6162,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z7014,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3572,Z7811,Z3572,Z3572⟩⟩,⟨⟨(R u51 Z956 51),Z5529,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6400,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R (R Z2942 u89 89) u105 105),(R Z7168 u119 119),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3884,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u116 Z1030 116),Z5581,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1950,(R Z6514 u89 89),Z1950,Z1950⟩,⟨Z2997,Z7318,Z2997,Z2997⟩⟩,⟨⟨Z305,Z4979,Z305,Z305⟩,⟨(R u10 Z1310 10),(R Z5799 u42 42),(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨(R u41 Z2192 41),Z6769,(R u41 Z2192 41),(R u41 Z2192 41)⟩,⟨Z3201,(R Z7479 u119 119),Z3201,Z3201⟩⟩,⟨⟨(R Z563 u67 67),Z5144,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u85 Z1506 85),Z6010,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2389 112),Z6898,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3428,Z7625,Z3428,Z3428⟩⟩,⟨⟨Z746,Z5305,Z746,Z746⟩,⟨(R u96 Z1657 96),(R Z6280 u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 Z2672 116),Z7077,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3641⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4780,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R u85 Z1122 85),Z5623,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1972,Z6562,Z1972,Z1972⟩,⟨Z3035,(R Z7352 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z353,(R Z5040 u42 42),Z353,Z353⟩,⟨(R (R Z1358 u74 74) u89 89),Z5831,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2273 112),(R Z6802 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3261 u119 119),Z7500,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z622,Z5184,Z622,Z622⟩,⟨(R u96 Z1547 96),Z6050,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2435 112),Z6954,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3455,(R Z7709 u89 89),Z3455,Z3455⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5436 u42 42),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1760 u97 97),Z6320,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2771,Z7099,Z2771,Z2771⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4863,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1167,(R Z5673 u42 42),Z1167,Z1167⟩,⟨(R Z2027 u119 119),Z6686,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u116 Z3092 116),(R Z7400 u89 89),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z405,Z5065,Z405,Z405⟩,⟨(R Z1407 u89 89),Z5861,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u41 Z2312 41),(R Z6836 u89 89),(R u41 Z2312 41),(R u41 Z2312 41)⟩,⟨Z3325,Z7544,Z3325,Z3325⟩⟩,⟨⟨Z651,Z5236,Z651,Z651⟩,⟨(R u32 Z1582 32),Z6114,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2476 112),(R (R Z6988 u89 89) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3515,Z7746,Z3515,Z3515⟩⟩,⟨⟨Z923,Z5498,Z923,Z923⟩,⟨(R u116 (R u99 Z1850 99) 116),Z6364,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u51 Z2805 51),Z7134,(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z3826⟩⟩,⟨⟨⟨Z285,Z4904,Z285,Z285⟩,⟨(R u32 Z1221 32),(R Z5733 u42 42),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),(R Z6727 u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3152 u117 117),(R Z7434 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z531,(R Z5108 u42 42),Z531,Z531⟩,⟨(R u96 Z1446 96),Z5943,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2347 u105 105),Z6876,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3380,(R Z7585 u89 89),Z3380,Z3380⟩⟩,⟨⟨Z680,Z5266,Z680,Z680⟩,⟨(R u32 Z1636 32),Z6234,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7029,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3595,Z7815,Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5555,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6412,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R (R (R Z2970 u42 42) u50 50) u57 57),Z7172,(R (R (R Z2970 u42 42) u50 50) u57 57),(R (R (R Z2970 u42 42) u50 50) u57 57)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4744 u42 42),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1070 85),Z5585,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1955,(R Z6522 u89 89),Z1955,Z1955⟩,⟨Z3005,Z7324,Z3005,Z3005⟩⟩,⟨⟨Z320,Z4993,Z320,Z320⟩,⟨Z1316,Z5805,Z1316,Z1316⟩,⟨(R Z2214 u35 35),(R Z6782 u89 89),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3208,(R Z7484 u119 119),Z3208,Z3208⟩⟩,⟨⟨(R u10 Z568 10),Z5152,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R Z1515 u89 89),Z6018,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2404 48),Z6922,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3434,(R Z7629 u119 119),Z3434,Z3434⟩⟩,⟨⟨Z761,Z5312,Z761,Z761⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6288,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7081,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3665⟩⟩,⟨⟨⟨Z181,Z4787,Z181,Z181⟩,⟨(R u85 Z1127 85),(R Z5633 u42 42),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1976,Z6612,Z1976,Z1976⟩,⟨(R Z3046 u115 115),Z7359,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z359,Z5053,Z359,Z359⟩,⟨Z1371,(R Z5845 u42 42),Z1371,Z1371⟩,⟨(R u112 Z2280 112),(R Z6807 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7518 u89 89) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z632,Z5191,Z632,Z632⟩,⟨(R u96 Z1557 96),Z6064,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2457 48),Z6958,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3463,(R Z7724 u89 89),Z3463,Z3463⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5459,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u99 Z1796 99),(R Z6336 u119 119),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2777,Z7105,Z2777,Z2777⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4878,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u85 Z1185 85),Z5681,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2044 48),(R Z6696 u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3109,(R Z7407 u119 119),Z3109,Z3109⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z5069,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨Z1411,Z5865,Z1411,Z1411⟩,⟨Z2329,Z6843,Z2329,Z2329⟩,⟨Z3331,Z7559,Z3331,Z3331⟩⟩,⟨⟨Z660,Z5249,Z660,Z660⟩,⟨(R u96 Z1601 96),Z6130,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2480 112),Z6993,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3533,Z7762,Z3533,Z3533⟩⟩,⟨⟨(R Z931 u81 81),Z5505,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u116 Z1856 116),Z6384,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2864,(R Z7148 u119 119),Z2864,Z2864⟩,Z3830⟩⟩,⟨⟨⟨Z290,Z4920,Z290,Z290⟩,⟨(R u96 Z1236 96),Z5746,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R u41 (R (R Z2107 u9 9) u33 33) 41) u42 42) u57 57),Z6735,(R (R (R u41 (R (R Z2107 u9 9) u33 33) 41) u42 42) u57 57),(R (R (R u41 (R (R Z2107 u9 9) u33 33) 41) u42 42) u57 57)⟩,⟨(R Z3157 u117 117),(R Z7441 u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z539,(R Z5120 u42 42),Z539,Z539⟩,⟨(R u96 Z1457 96),Z5954,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2352 48),(R Z6880 u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3393,Z7592,Z3393,Z3393⟩⟩,⟨⟨(R Z718 u74 74),Z5280,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1645 96),Z6244,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2556 113),Z7054,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3614,(R Z7844 u119 119),Z3614,Z3614⟩⟩,⟨⟨Z992,Z5563,Z992,Z992⟩,⟨Z1925,Z6432,Z1925,Z1925⟩,⟨Z2978,Z7297,Z2978,Z2978⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3875,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1018,(R Z5571 u42 42),Z1018,Z1018⟩,⟨Z1932,Z6442,Z1932,Z1932⟩,⟨Z2988,Z7307,Z2988,Z2988⟩⟩,⟨⟨(R Z295 u69 69),Z4929,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1245 96),Z5785,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2183 u105 105),(R Z6744 u119 119),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3176,(R Z7449 u119 119),Z3176,Z3176⟩⟩,⟨⟨Z550,Z5133,Z550,Z550⟩,⟨Z1479,Z5970,Z1479,Z1479⟩,⟨(R u112 Z2376 112),Z6887,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3412,Z7607,Z3412,Z3412⟩⟩,⟨⟨Z735,Z5288,Z735,Z735⟩,⟨(R u96 Z1650 96),Z6255,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7063,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3619⟩⟩,⟨⟨⟨Z149,Z4757,Z149,Z149⟩,⟨Z1095,Z5600,Z1095,Z1095⟩,⟨Z1960,Z6538,Z1960,Z1960⟩,⟨(R u51 Z3016 51),Z7331,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z335,(R Z5022 u42 42),Z335,Z335⟩,⟨Z1329,Z5812,Z1329,Z1329⟩,⟨(R Z2238 u105 105),Z6791,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3226,(R Z7490 u89 89),Z3226,Z3226⟩⟩,⟨⟨(R Z613 u74 74),Z5164,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1523 32),Z6030,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2411 48),(R Z6935 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3445,(R Z7692 u89 89),Z3445,Z3445⟩⟩,⟨⟨Z772,Z5368,Z772,Z772⟩,⟨Z1751,Z6298,Z1751,Z1751⟩,⟨Z2748,Z7090,Z2748,Z2748⟩,Z3675⟩⟩,⟨⟨⟨Z187,(R Z4831 u42 42),Z187,Z187⟩,⟨Z1133,Z5644,Z1133,Z1133⟩,⟨Z1997,Z6622,Z1997,Z1997⟩,⟨Z3052,Z7376,Z3052,Z3052⟩⟩,⟨⟨Z380,Z5058,Z380,Z380⟩,⟨Z1380,(R Z5851 u42 42),Z1380,Z1380⟩,⟨Z2295,Z6815,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7527 u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z640 u9 9),Z5211,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1570,Z6090,Z1570,Z1570⟩,⟨(R u48 Z2467 48),(R Z6967 u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3493,(R (R Z7729 u89 89) u119 119),Z3493,Z3493⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5479,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1818,Z6346,Z1818,Z1818⟩,⟨(R Z2784 u117 117),(R (R Z7124 u89 89) u119 119),(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3763⟩⟩,⟨⟨⟨Z263,Z4895,Z263,Z263⟩,⟨(R u32 Z1209 32),Z5706,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),Z6712,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3132,Z7413,Z3132,Z3132⟩⟩,⟨⟨Z517,Z5083,Z517,Z517⟩,⟨(R u32 Z1426 32),Z5870,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2337,Z6858,Z2337,Z2337⟩,⟨Z3341,Z7564,Z3341,Z3341⟩⟩,⟨⟨(R Z669 u69 69),Z5259,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1606 96),(R Z6154 u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2485 112),Z7000,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3560,(R Z7808 u119 119),Z3560,Z3560⟩⟩,⟨⟨Z944,Z5524,Z944,Z944⟩,⟨Z1880,Z6394,Z1880,Z1880⟩,⟨(R u113 Z2921 113),Z7164,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1024 116),Z5578,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1943,(R Z6496 u89 89),Z1943,Z1943⟩,⟨Z2994,Z7315,Z2994,Z2994⟩⟩,⟨⟨Z299,Z4957,Z299,Z299⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5794,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2187 u74 74) u105 105),Z6765,(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3182,(R Z7464 u119 119),Z3182,Z3182⟩⟩,⟨⟨(R Z559 u67 67),(R Z5141 u42 42),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u85 Z1500 85),Z5990,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2386 112),Z6893,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3420,Z7611,Z3420,Z3420⟩⟩,⟨⟨Z739,Z5298,Z739,Z739⟩,⟨(R u96 Z1654 96),Z6274,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 Z2669 116),Z7069,(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3635⟩⟩,⟨⟨⟨Z160,Z4769,Z160,Z160⟩,⟨(R Z1116 u21 21),(R Z5618 u42 42),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1969,(R Z6556 u119 119),Z1969,Z1969⟩,⟨Z3029,(R (R Z7349 u89 89) u119 119),Z3029,Z3029⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5028,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1355 u89 89),Z5816,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2260 48),Z6796,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3236,(R Z7497 u119 119),Z3236,Z3236⟩⟩,⟨⟨Z618,Z5178,Z618,Z618⟩,⟨(R u32 Z1534 32),Z6044,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2432 112),(R Z6948 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3451,(R Z7696 u89 89),Z3451,Z3451⟩⟩,⟨⟨Z777,Z5414,Z777,Z777⟩,⟨Z1756,Z6310,Z1756,Z1756⟩,⟨(R (R Z2756 u50 50) u53 53),Z7094,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3699⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4854,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1148,Z5652,Z1148,Z1148⟩,⟨(R u99 Z2014 99),Z6680,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R u116 Z3080 116),(R Z7393 u119 119),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z401,Z5062,Z401,Z401⟩,⟨Z1403,Z5858,Z1403,Z1403⟩,⟨Z2305,(R Z6831 u89 89),Z2305,Z2305⟩,⟨Z3319,Z7541,Z3319,Z3319⟩⟩,⟨⟨Z647,Z5231,Z647,Z647⟩,⟨(R u32 Z1576 32),Z6106,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2473 112),(R Z6982 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3506,Z7743,Z3506,Z3506⟩⟩,⟨⟨Z920,(R Z5491 u42 42),Z920,Z920⟩,⟨(R u99 Z1846 99),(R Z6358 u89 89),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2795,Z7129,Z2795,Z2795⟩,Z3816⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4900,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1216 32),Z5723,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2067 112),(R Z6720 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3141,Z7420,Z3141,Z3141⟩⟩,⟨⟨Z521,Z5098,Z521,Z521⟩,⟨(R u96 Z1440 96),Z5879,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2344 u105 105),Z6862,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3372,(R Z7580 u89 89),Z3372,Z3372⟩⟩,⟨⟨(R u10 Z677 10),Z5263,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u32 Z1629 32),Z6164,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7015,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3578,(R Z7812 u119 119),Z3578,Z3578⟩⟩,⟨⟨(R Z957 u17 17),Z5530,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6406 u89 89),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2946,(R Z7169 u119 119),Z2946,Z2946⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1031 116),Z5582,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1951,(R Z6516 u89 89),Z1951,Z1951⟩,⟨Z2998,Z7319,Z2998,Z2998⟩⟩,⟨⟨Z308,(R Z4984 u42 42),Z308,Z308⟩,⟨(R u10 Z1313 10),(R Z5800 u42 42),(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R u41 Z2193 41),Z6778,(R u41 Z2193 41),(R u41 Z2193 41)⟩,⟨Z3202,Z7480,Z3202,Z3202⟩⟩,⟨⟨(R Z564 u67 67),Z5145,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u85 Z1507 85),Z6012,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2390 112),Z6899,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3430,Z7626,Z3430,Z3430⟩⟩,⟨⟨Z747,Z5306,Z747,Z747⟩,⟨(R u96 Z1658 96),Z6282,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 Z2673 116),(R Z7078 u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3654⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4781,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u85 Z1124 85),Z5624,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1973,Z6564,Z1973,Z1973⟩,⟨Z3037,Z7354,Z3037,Z3037⟩⟩,⟨⟨Z354,(R Z5041 u42 42),Z354,Z354⟩,⟨(R Z1359 u74 74),Z5833,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2274 112),Z6803,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3262 u119 119),(R Z7512 u89 89),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z626,Z5185,Z626,Z626⟩,⟨(R u96 Z1548 96),Z6052,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2436 112),(R Z6955 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3456,(R Z7710 u89 89),Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5439,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1761 u97 97),Z6330,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2774,Z7102,Z2774,Z2774⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4870,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1170 u21 21),Z5674,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u48 Z2038 48),Z6688,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3101,Z7401,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z443 65),(R Z5066 u42 42),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1408 u89 89),Z5862,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u41 Z2313 41),(R Z6837 u89 89),(R u41 Z2313 41),(R u41 Z2313 41)⟩,⟨Z3326,Z7545,Z3326,Z3326⟩⟩,⟨⟨Z654,(R Z5240 u42 42),Z654,Z654⟩,⟨Z1598,Z6118,Z1598,Z1598⟩,⟨(R u112 Z2477 112),(R Z6989 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3527,Z7747,Z3527,Z3527⟩⟩,⟨⟨Z926,Z5499,Z926,Z926⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6370,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨Z2840,Z7135,Z2840,Z2840⟩,Z3827⟩⟩,⟨⟨⟨Z287,Z4910,Z287,Z287⟩,⟨(R u96 Z1229 96),Z5743,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),Z6732,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3153 u117 117),(R Z7436 u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z533 u9 9),Z5110,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1450 96),Z5946,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2348,Z6877,Z2348,Z2348⟩,⟨Z3384,(R Z7586 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z695,Z5267,Z695,Z695⟩,⟨(R u32 Z1642 32),Z6238,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2553 113),(R Z7031 u119 119),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3596,Z7816,Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5557,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6418,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R (R (R Z2971 u42 42) u50 50) u57 57),Z7293,(R (R (R Z2971 u42 42) u50 50) u57 57),(R (R (R Z2971 u42 42) u50 50) u57 57)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4747,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5586,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1956,(R Z6524 u89 89),Z1956,Z1956⟩,⟨Z3006,Z7327,Z3006,Z3006⟩⟩,⟨⟨Z321,(R Z4995 u42 42),Z321,Z321⟩,⟨(R u10 Z1317 10),Z5807,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R u99 Z2223 99),Z6783,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3210,(R Z7485 u119 119),Z3210,Z3210⟩⟩,⟨⟨(R u10 Z569 10),(R Z5158 u42 42),(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1519,Z6022,Z1519,Z1519⟩,⟨(R u48 Z2405 48),Z6927,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3436,Z7630,Z3436,Z3436⟩⟩,⟨⟨Z762,(R Z5345 u42 42),Z762,Z762⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u42 42) u50 50),Z6290,(R (R (R (R Z1736 u2 2) u33 33) u42 42) u50 50),(R (R (R (R Z1736 u2 2) u33 33) u42 42) u50 50)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7082,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3666⟩⟩,⟨⟨⟨Z182,Z4812,Z182,Z182⟩,⟨(R u85 Z1128 85),(R Z5634 u42 42),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1977,(R Z6614 u119 119),Z1977,Z1977⟩,⟨(R Z3047 u115 115),Z7361,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z374,Z5054,Z374,Z374⟩,⟨Z1372,(R Z5847 u42 42),Z1372,Z1372⟩,⟨(R u112 Z2281 112),Z6808,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7519 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z633,Z5192,Z633,Z633⟩,⟨(R u96 Z1558 96),Z6070,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2461 48),(R Z6960 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3465,(R Z7725 u89 89),Z3465,Z3465⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5473,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z6338,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨Z2778,Z7106,Z2778,Z2778⟩,Z3759⟩⟩,⟨⟨⟨Z247,Z4880,Z247,Z247⟩,⟨(R u85 Z1186 85),(R Z5692 u42 42),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2045 48),(R Z6700 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3115,Z7408,Z3115,Z3115⟩⟩,⟨⟨(R (R u10 (R (R Z481 u2 2) u9 9) 10) u42 42),Z5070,(R (R u10 (R (R Z481 u2 2) u9 9) 10) u42 42),(R (R u10 (R (R Z481 u2 2) u9 9) 10) u42 42)⟩,⟨(R Z1412 u89 89),Z5866,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2330,(R Z6844 u119 119),Z2330,Z2330⟩,⟨Z3333,Z7560,Z3333,Z3333⟩⟩,⟨⟨Z663,Z5252,Z663,Z663⟩,⟨(R u96 Z1602 96),Z6132,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2481 112),Z6996,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3536,(R Z7763 u119 119),Z3536,Z3536⟩⟩,⟨⟨(R Z932 u81 81),Z5507,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u116 Z1858 116),(R Z6386 u119 119),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2865 u52 52),Z7149,(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3831⟩⟩,⟨⟨⟨Z291,Z4923,Z291,Z291⟩,⟨(R u96 Z1238 96),Z5748,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R u41 (R (R Z2108 u9 9) u33 33) 41) u42 42) u57 57),(R Z6737 u89 89),(R (R (R u41 (R (R Z2108 u9 9) u33 33) 41) u42 42) u57 57),(R (R (R u41 (R (R Z2108 u9 9) u33 33) 41) u42 42) u57 57)⟩,⟨Z3158,(R Z7442 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z541,Z5122,Z541,Z541⟩,⟨(R u96 Z1458 96),Z5956,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2362 48),Z6881,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3394,(R Z7593 u119 119),Z3394,Z3394⟩⟩,⟨⟨(R Z720 u74 74),Z5281,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1646 96),(R Z6250 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2557 113),Z7055,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3615,(R Z7850 u119 119),Z3615,Z3615⟩⟩,⟨⟨(R Z1014 u52 52),Z5564,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1927,(R Z6434 u119 119),Z1927,Z1927⟩,⟨Z2979,Z7299,Z2979,Z2979⟩,Z3869⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35289 ok35289)
