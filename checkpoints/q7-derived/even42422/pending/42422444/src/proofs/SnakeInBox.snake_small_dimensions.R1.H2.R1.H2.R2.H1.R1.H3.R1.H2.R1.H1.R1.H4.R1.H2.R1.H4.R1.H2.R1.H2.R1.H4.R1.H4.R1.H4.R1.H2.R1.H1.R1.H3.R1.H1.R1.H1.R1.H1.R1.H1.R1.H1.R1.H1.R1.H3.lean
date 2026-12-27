import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s28680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116985077504344104) (lf 57349) (lf 57349)) (node (lf 26941189349391) (lf 74772294025224) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465169) (lf 82465922514966) (lf 5436465169) (lf 5436465169)) (node (lf 3195139) (lf 1126035154961088562) (lf 3195139) (lf 3195139))) (node (node (lf 81604190059559036492267526) (lf 981896879892283468) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34638307581975) (lf 1125976880844144652) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777817) (lf 1044919782925025306) (lf 1777817) (lf 1777817)) (lf 3522857)) (node (node (lf 100615985488019) (lf 9298077833243826683932) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058221) (lf 78067876003854) (lf 12685058221) (lf 12685058221)) (node (lf 62129722466349) (lf 1108016358136594468) (lf 62129722466349) (lf 62129722466349)) (lf 3539297)) (node (node (lf 87421577519247) (lf 17247928402) (lf 87421577519247) (lf 87421577519247)) (node (lf 15637995657) (lf 675621310516346900) (lf 15637995657) (lf 15637995657)) (node (lf 7986667575) (lf 108859436351530) (lf 7986667575) (lf 7986667575)) (lf 878288798956634136))) (node (node (node (lf 1006706695) (lf 1144008874291871788) (lf 1006706695) (lf 1006706695)) (node (lf 3288719401) (lf 8781559980984648679432) (lf 3288719401) (lf 3288719401)) (node (lf 6107603027) (lf 82468875354134) (lf 6107603027) (lf 6107603027)) (node (lf 3293449) (lf 1071965570347974726) (lf 3293449) (lf 3293449))) (node (node (lf 82209907429036952849055752) (lf 1135023665269669972) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825639449) (lf 1062926485121548300) (lf 3825639449) (lf 3825639449)) (node (lf 6241869901) (lf 127550328455204) (lf 6241869901) (lf 6241869901)) (lf 3359035)) (node (node (lf 7969714099905612644488) (lf 74769206878216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8523341855) (lf 1107963581577871374) (lf 8523341855) (lf 8523341855)) (node (lf 69826438094895) (lf 137447141163046) (lf 69826438094895) (lf 69826438094895)) (lf 3506545)) (node (node (lf 1319057) (lf 8559928836122088685576) (lf 1319057) (lf 1319057)) (node (lf 1486237360156401674) (lf 81369363677204) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1153058410315055288) (lf 1071986461069115434) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 1116982327987077144))) (node (node (node (lf 11342585993) (lf 918833290969448500) (lf 11342585993) (lf 11342585993)) (node (lf 11879653521) (lf 639588115719241740) (lf 11879653521) (lf 11879653521)) (node (lf 1761367) (lf 891795195094941718) (lf 1761367) (lf 1761367)) (node (lf 3375385) (lf 8781695125257353756746) (lf 3375385) (lf 3375385))) (node (node (lf 10403094675) (lf 1144052854756982908) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 8707908114877520871436) (lf 1531963) (lf 1531963)) (node (lf 8523604047) (lf 5503336484) (lf 8523604047) (lf 8523604047)) (lf 3342661)) (node (node (lf 102814874558611) (lf 81371645354004) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564861) (lf 1044913185855258638) (lf 1564861) (lf 1564861)) (node (lf 132507192107241) (lf 1071984262045827110) (lf 132507192107241) (lf 132507192107241)) (lf 3506557)) (node (node (lf 31338833174565) (lf 675614716399370248) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724082829) (lf 81371645427732) (lf 114912724082829) (lf 114912724082829)) (node (lf 114852675792889672658419772) (lf 1044943972181000242) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1116982328255512604))) (node (node (node (lf 42334217707533) (lf 1080963977066709046) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638464533) (lf 8781325796003048243212) (lf 31339638464533) (lf 31339638464533)) (node (lf 135254360244374) (lf 9224480004834669281302) (lf 135254360244374) (lf 135254360244374)) (node (lf 3473695) (lf 9076861061328427384936) (lf 3473695) (lf 3473695))) (node (node (lf 810733705035423890) (lf 6420169582758764707864) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 137451705688218) (lf 675618011981463566) (lf 137451705688218) (lf 137451705688218)) (node (lf 197919610052648) (lf 1062960569982205988) (lf 197919610052648) (lf 197919610052648)) (lf 3195219)) (node (node (lf 86322065875085) (lf 5503336481) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561924366530) (lf 8781559984283183562766) (lf 116561924366530) (lf 116561924366530)) (node (lf 974931) (lf 5503336490) (lf 974931) (lf 974931)) (lf 783715955024183312)) (node (node (lf 1417261) (lf 891787497707978760) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 909808496374530068) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140204578889967) (lf 7785300018) (lf 140204578889967) (lf 140204578889967)) (lf 1080953531370700830)))) (node (node (node (node (lf 1597587) (lf 810742501865848876) (lf 1597587) (lf 1597587)) (node (lf 61026049810471) (lf 74774575726600) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027448525) (lf 82468875304982) (lf 14027448525) (lf 14027448525)) (node (lf 3260675) (lf 909834884653596740) (lf 3260675) (lf 3260675))) (node (node (lf 113810124972175) (lf 1144026466477916236) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802505322647) (lf 76969169731596) (lf 135802505322647) (lf 135802505322647)) (node (lf 51133398278171) (lf 1107970178647736346) (lf 51133398278171) (lf 51133398278171)) (lf 3260715)) (node (node (lf 963870386017198226) (lf 6862963506918730334248) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980091053) (lf 1044913185855143950) (lf 16980091053) (lf 16980091053)) (node (lf 139104396091597) (lf 111055640805414) (lf 139104396091597) (lf 139104396091597)) (lf 3342697)) (node (node (lf 720663361889681550) (lf 630578717172793352) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14564237449) (lf 675621313469136916) (lf 14564237449) (lf 14564237449)) (node (lf 136905775308983) (lf 1062960569982205994) (lf 136905775308983) (lf 136905775308983)) (lf 783715955561054232))) (node (node (node (lf 1543626759) (lf 918829992434565166) (lf 1543626759) (lf 1543626759)) (node (lf 3288702993) (lf 1071931485487513608) (lf 3288702993) (lf 3288702993)) (node (lf 64327135158341) (lf 891795194289471510) (lf 64327135158341) (lf 64327135158341)) (node (lf 3326221) (lf 8781713137456840015942) (lf 3326221) (lf 3326221))) (node (node (lf 97316511015049) (lf 1117010366271782998) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639513) (lf 1125976880844259340) (lf 8120639513) (lf 8120639513)) (node (lf 8389369941) (lf 137447141064740) (lf 8389369941) (lf 8389369941)) (lf 3375425)) (node (node (lf 1269787) (lf 1044909887320236040) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 891790796242894862) (lf 17114325179) (lf 17114325179)) (node (lf 140203907735727) (lf 107759924707366) (lf 140203907735727) (lf 140203907735727)) (lf 3424633)) (node (node (lf 1315075283132653572) (lf 5534689829625983565832) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1053962173263995074) (lf 81371645378580) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 69827377979451) (lf 1108016358136594474) (lf 69827377979451) (lf 69827377979451)) (lf 756694358065217564))) (node (node (node (lf 2885787659) (lf 981883685752750132) (lf 2885787659) (lf 2885787659)) (node (lf 32439284441139) (lf 8781289767206029213708) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003799) (lf 9076707893861119770646) (lf 65426781003799) (lf 65426781003799)) (node (lf 3490073) (lf 9076870052035007725642) (lf 3490073) (lf 3490073))) (node (node (lf 29139004497941) (lf 6420151563962208682000) (lf 29139004497941) (lf 29139004497941)) (node (lf 32439015923739) (lf 8781713105571002810380) (lf 32439015923739) (lf 32439015923739)) (node (lf 761945) (lf 7785037860) (lf 761945) (lf 761945)) (lf 3293511)) (node (node (lf 120407194820755) (lf 84664811528218) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548465) (lf 1107963581577969678) (lf 1548465) (lf 1548465)) (node (lf 132507191877809) (lf 1071986461069115430) (lf 132507191877809) (lf 132507191877809)) (lf 3408255)) (node (node (lf 57727112241161) (lf 74769341120520) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323589) (lf 81369363791892) (lf 130306155323589) (lf 130306155323589)) (node (lf 139105067180221) (lf 1107994367903711282) (lf 139105067180221) (lf 139105067180221)) (lf 774708756708950046))) (node (node (node (lf 95118293082253) (lf 918836589504331834) (lf 95118293082253) (lf 95118293082253)) (node (lf 103366442524820) (lf 693631311784656908) (lf 103366442524820) (lf 103366442524820)) (node (lf 5973401625) (lf 84670180261914) (lf 5973401625) (lf 5973401625)) (node (lf 3195173) (lf 1108013059601760360) (lf 3195173) (lf 3195173))) (node (node (lf 1237015) (lf 9150287705672744402968) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 7453160223793056235534) (lf 4094124061) (lf 4094124061)) (node (lf 16175145129) (lf 7785300004) (lf 16175145129) (lf 16175145129)) (lf 3408215)) (node (node (lf 720662262378037388) (lf 10805477426) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 179226167271430) (lf 78073110872078) (lf 179226167271430) (lf 179226167271430)) (node (lf 679987) (lf 7785037866) (lf 679987) (lf 679987)) (lf 918823943845543952)) (node (node (lf 59926403964965) (lf 1071931485487153160) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717255) (lf 81371645755412) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153061709118619838) (lf 1071984262045827122) (lf 1153061709118619838) (lf 1153061709118619838)) (lf 774711505823563816)))) (node (node (node (node (lf 2483101701) (lf 918841537910636588) (lf 2483101701) (lf 2483101701)) (node (lf 91277957943850287122169870) (lf 8781532959386884407304) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712333) (lf 1107967979624366102) (lf 1712333) (lf 1712333)) (node (lf 3326211) (lf 1107993268392181828) (lf 3326211) (lf 3326211))) (node (node (lf 113261375783055) (lf 1080977171206242382) (lf 113261375783055) (lf 113261375783055)) (node (lf 135252279746710) (lf 76971317215244) (lf 135252279746710) (lf 135252279746710)) (node (lf 67626072629275) (lf 9224263834251578359834) (lf 67626072629275) (lf 67626072629275)) (lf 3457327)) (node (node (lf 84626873552489231146975240) (lf 9297969755648862617644) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4228341807) (lf 1107963581577854990) (lf 4228341807) (lf 4228341807)) (node (lf 1135039063399416012) (lf 108856349179942) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3285391)) (node (node (lf 1318945) (lf 5534662808028219293704) (lf 1318945) (lf 1318945)) (node (lf 1044953874766020804) (lf 693635709831168020) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 136356019486902) (lf 129749620506666) (lf 136356019486902) (lf 136356019486902)) (lf 837759151089598488))) (node (node (node (lf 4764917767) (lf 963865988708352046) (lf 4764917767) (lf 4764917767)) (node (lf 7583703057) (lf 1044909888126124040) (lf 7583703057) (lf 7583703057)) (node (lf 64327135043605) (lf 1062931982679687190) (lf 64327135043605) (lf 64327135043605)) (node (lf 3375377) (lf 9076870049835984470086) (lf 3375377) (lf 3375377))) (node (node (lf 114910844559501) (lf 1117012565295038554) (lf 114910844559501) (lf 114910844559501)) (node (lf 16711622839) (lf 8707754992490189996044) (lf 16711622839) (lf 16711622839)) (node (lf 8389369885) (lf 5503270948) (lf 8389369885) (lf 8389369885)) (lf 3506497)) (node (node (lf 50031738740763) (lf 78068681285646) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 1062927584633110542) (lf 12819226783) (lf 12819226783)) (node (lf 1080995317913600174) (lf 1107994367903711270) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3539321)) (node (node (lf 25841275035655) (lf 7231790284410349322248) (lf 25841275035655) (lf 25841275035655)) (node (lf 42336231399437) (lf 1044916484390043668) (lf 42336231399437) (lf 42336231399437)) (node (lf 140204713140443) (lf 107757643006002) (lf 140204713140443) (lf 140204713140443)) (lf 819744752848519196))) (node (node (node (lf 5033287691) (lf 1144013272338382900) (lf 5033287691) (lf 5033287691)) (node (lf 1378133375436881971) (lf 666609714020384780) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 135804250415303) (lf 82471157383190) (lf 135804250415303) (lf 135804250415303)) (node (lf 3375389) (lf 1108013059601662034) (lf 3375389) (lf 3375389))) (node (node (lf 46732801187861) (lf 6198817656675055681552) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665770) (lf 1107962482066882572) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106390194915959185433296928) (lf 1062957271447273508) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3244363)) (node (node (lf 981886983818403986) (lf 3355754529) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1630403) (lf 8560172033800502018062) (lf 1630403) (lf 1630403)) (node (lf 9445818464107209818288) (lf 1108016358136594470) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3539327)) (node (node (lf 127555698294953) (lf 74772293910536) (lf 127555698294953) (lf 127555698294953)) (node (lf 936861435992506508) (lf 81371645493268) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153060609606910140) (lf 1062960569982206002) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 819744752982736926))) (node (node (node (lf 112160656195725) (lf 981886984287633466) (lf 112160656195725) (lf 112160656195725)) (node (lf 1499191) (lf 76969169682444) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 1107970178647638042) (lf 14564384981) (lf 14564384981)) (node (lf 3326245) (lf 9224480053213180903534) (lf 3326245) (lf 3326245))) (node (node (lf 47832447049751) (lf 6346391613663047041048) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 693632410356760590) (lf 8389107765) (lf 8389107765)) (node (lf 16846266603) (lf 127551134302244) (lf 16846266603) (lf 16846266603)) (lf 3391835)) (node (node (lf 1302559) (lf 107757643005985) (lf 1302559) (lf 1302559)) (node (lf 14027382981) (lf 9076842997451894620174) (lf 14027382981) (lf 14027382981)) (node (lf 66528305913909) (lf 1044942872669356074) (lf 66528305913909) (lf 66528305913909)) (lf 981874338628845584)) (node (node (lf 130304007577741) (lf 74770146476040) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074416656582) (lf 1071938082960162836) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1056893) (lf 1071986461069115442) (lf 1056893) (lf 1056893)) (lf 819747502097350696)))) (node (node (node (node (lf 4630618117) (lf 981879287706239020) (lf 4630618117) (lf 4630618117)) (node (lf 130853696299150) (lf 8781541966586139164680) (lf 130853696299150) (lf 130853696299150)) (node (lf 1712273) (lf 1044917583901671446) (lf 1712273) (lf 1712273)) (node (lf 3514795) (lf 909835981883523142) (lf 3514795) (lf 3514795))) (node (node (lf 82208726765350394861289480) (lf 963886879429279828) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825655849) (lf 882782497342373900) (lf 3825655849) (lf 3825655849)) (node (lf 14698496154) (lf 1125984577425915930) (lf 14698496154) (lf 14698496154)) (lf 3391797)) (node (node (lf 84122774184073) (lf 9297996781644673400884) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309023) (lf 909805195020779534) (lf 4228309023) (lf 4228309023)) (node (lf 1957999) (lf 129749620244518) (lf 1957999) (lf 1957999)) (lf 3408241)) (node (node (lf 270353) (lf 639585916695986184) (lf 270353) (lf 270353)) (node (lf 1663051) (lf 81366679322644) (lf 1663051) (lf 1663051)) (node (lf 113643749955257345633878072) (lf 1062977062656868394) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 954852741401444376))) (node (node (node (lf 9740061023700435124228) (lf 1135002774548742190) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16174686383) (lf 1071931485890396168) (lf 16174686383) (lf 16174686383)) (node (lf 118761551593620) (lf 1125982378402398230) (lf 118761551593620) (lf 118761551593620)) (node (lf 3490065) (lf 111058459705418) (lf 3490065) (lf 3490065))) (node (node (lf 7674638256168252850316) (lf 1135039058432458864) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416524441) (lf 1062926485121810444) (lf 12416524441) (lf 12416524441)) (node (lf 6376087583) (lf 135247849406500) (lf 6376087583) (lf 6376087583)) (lf 3195205)) (node (node (lf 10404369013426501148682) (lf 78073983565838) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 516129) (lf 882783596854001678) (lf 516129) (lf 516129)) (node (lf 111225898279995991999184944) (lf 1107996566926999590) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3391869)) (node (node (lf 1324087979945549830) (lf 666607519426314248) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 59928551661581) (lf 81367216242708) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144052860663447770) (lf 107759924707378) (lf 1144052860663447770) (lf 1144052860663447770)) (lf 954852741669879836))) (node (node (node (lf 1155085) (lf 954863187500105782) (lf 1155085) (lf 1155085)) (node (lf 64325524299827) (lf 8781316788803793485836) (lf 64325524299827) (lf 64325524299827)) (node (lf 135254427492550) (lf 9076843001849941131286) (lf 135254427492550) (lf 135254427492550)) (node (lf 3522845) (lf 135247850012754) (lf 3522845) (lf 3522845))) (node (node (lf 99516339658901) (lf 6862900443329807499280) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001528610971) (lf 8781316789903305113614) (lf 138001528610971) (lf 138001528610971)) (node (lf 1925283) (lf 1044943972181000228) (lf 1925283) (lf 1925283)) (lf 3375437)) (node (node (lf 85837127537679366701088780) (lf 10804936746) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 178125984538628) (lf 891790797048430606) (lf 178125984538628) (lf 178125984538628)) (node (lf 1007733) (lf 1126035154961088550) (lf 1007733) (lf 1007733)) (lf 734173610343907344)) (node (node (lf 25841543503883) (lf 74774575611912) (lf 25841543503883) (lf 25841543503883)) (node (lf 61028197556295) (lf 882786898610257940) (lf 61028197556295) (lf 61028197556295)) (node (lf 115457138711704186634747966) (lf 1126010965704917042) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 927831144039825438))) (node (node (node (lf 25840603766799) (lf 1144016570873266234) (lf 25840603766799) (lf 25840603766799)) (node (lf 65425170161715) (lf 1044912086343516172) (lf 65425170161715) (lf 65425170161715)) (node (lf 1777877) (lf 1062934181702877210) (lf 1777877) (lf 1777877)) (lf 3260711)) (node (node (lf 100615582834835) (lf 8855193843688383250456) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685107381) (lf 7305604285601620901902) (lf 12685107381) (lf 12685107381)) (node (lf 16846250187) (lf 129750157590564) (lf 16846250187) (lf 16846250187)) (lf 3440993)) (node (node (lf 86441664234464075638292494) (lf 111059332120650) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 15638077639) (lf 1071934784425279502) (lf 15638077639) (lf 15638077639)) (node (lf 69827109511255) (lf 909835981346619434) (lf 69827109511255) (lf 69827109511255)) (lf 1144003925214478352)) (node (node (lf 129754184654988) (lf 1071931485487185928) (lf 129754184654988) (lf 129754184654988)) (node (lf 1071970524325265550) (lf 693636808537489430) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2105597) (lf 1108016358136594482) (lf 2105597) (lf 2105597)) (lf 954855490918711336))))) (node (node (node (node (node (lf 90117) (lf 1134999476013858856) (lf 90117) (lf 90117)) (node (lf 26941189316623) (lf 1044909887320375304) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965261) (lf 82466190950422) (lf 7583965261) (lf 7583965261)) (node (lf 3219847) (lf 891820483862380612) (lf 3219847) (lf 3219847))) (node (node (lf 81605370723237347941498886) (lf 1080976071694614604) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 65424633159703) (lf 909804095509151756) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711884953) (lf 1062934181702942746) (lf 16711884953) (lf 16711884953)) (lf 3162411)) (node (node (lf 118209782210711) (lf 8043735265026314502172) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 78068144439310) (lf 12685058205) (lf 12685058205)) (node (lf 68726792233005) (lf 135247850012708) (lf 68726792233005) (lf 68726792233005)) (lf 3178857)) (node (node (lf 105014032031895) (lf 1108013059601661985) (lf 105014032031895) (lf 105014032031895)) (node (lf 15638077637) (lf 675621311321653268) (lf 15638077637) (lf 15638077637)) (node (lf 69826975031351) (lf 1126008766681628714) (lf 69826975031351) (lf 69826975031351)) (lf 756694357796782104))) (node (node (node (lf 1543577607) (lf 810743601377476654) (lf 1543577607) (lf 1543577607)) (node (lf 3288719377) (lf 909801899304763400) (lf 3288719377) (lf 3288719377)) (node (lf 6107619411) (lf 1071939182068580374) (lf 6107619411) (lf 6107619411)) (node (lf 3326217) (lf 108859436449862) (lf 3326217) (lf 3326217))) (node (node (lf 79724190736521) (lf 1144030864524427348) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639541) (lf 1071933684510507020) (lf 8120639541) (lf 8120639541)) (node (lf 8389369947) (lf 130849265991716) (lf 8389369947) (lf 8389369947)) (lf 3391803)) (node (node (lf 7969822190145161576596) (lf 74769341095944) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819325111) (lf 1125977980355788814) (lf 12819325111) (lf 12819325111)) (node (lf 1648379043718479918) (lf 909834881834975270) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3539313)) (node (node (lf 29140078370853) (lf 8781289765007005958152) (lf 29140078370853) (lf 29140078370853)) (node (lf 1486237360290619402) (lf 1044916484390027284) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 9445854497302006923448) (lf 129750157590570) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 1134996726496591896))) (node (node (node (lf 11342651529) (lf 927840490224205876) (lf 11342651529) (lf 11342651529)) (node (lf 16174686377) (lf 639588116256112652) (lf 16174686377) (lf 16174686377)) (node (lf 48934106587207) (lf 8560181045397803286550) (lf 48934106587207) (lf 48934106587207)) (node (lf 3408153) (lf 9076843030437243453514) (lf 3408153) (lf 3408153))) (node (node (lf 10403111059) (lf 5756068777307456864272) (lf 10403111059) (lf 10403111059)) (node (lf 33539064487979) (lf 8781695091172493295628) (lf 33539064487979) (lf 33539064487979)) (node (lf 6375989279) (lf 127550328553508) (lf 6375989279) (lf 6375989279)) (lf 3162439)) (node (node (lf 120407060603027) (lf 82465788272662) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564857) (lf 1062927584633176078) (lf 1564857) (lf 1564857)) (node (lf 132507192107217) (lf 127551134302246) (lf 132507192107217) (lf 132507192107217)) (lf 3539325)) (node (node (lf 22542605918217) (lf 8559964864919107715080) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 882786895388885012) (lf 130305886871749) (lf 130305886871749)) (node (lf 114852675792889672658288700) (lf 1062958370958917682) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1134996726765027356))) (node (node (node (lf 42334217805837) (lf 1116992774085738550) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325524299813) (lf 9076473701182937939980) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777753) (lf 84665214205978) (lf 1777753) (lf 1777753)) (node (lf 3490079) (lf 1071984262448529512) (lf 3490079) (lf 3490079))) (node (node (lf 954848893111279762) (lf 6641530511643681980440) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1548349) (lf 675618012249899022) (lf 1548349) (lf 1548349)) (node (lf 197920146923560) (lf 1071967769371164708) (lf 197920146923560) (lf 197920146923560)) (lf 3277139)) (node (node (lf 103914386186389) (lf 10805198898) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630279) (lf 909805197839646734) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 127550328553514) (lf 974899) (lf 974899)) (lf 810737552788455440)) (node (node (lf 26941055131685) (lf 909801896485896200) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967755) (lf 1044916484390404116) (lf 131405666967755) (lf 131405666967755)) (node (lf 140204578889919) (lf 135247849734194) (lf 140204578889919) (lf 140204578889919)) (lf 1116982328389730334)))) (node (node (node (node (lf 13020446866) (lf 819749701120606252) (lf 13020446866) (lf 13020446866)) (node (lf 61027123585067) (lf 1107960283043086344) (lf 61027123585067) (lf 61027123585067)) (node (lf 1712335) (lf 1044917583901655062) (lf 1712335) (lf 1712335)) (node (lf 3285391) (lf 1062957271447388228) (lf 3285391) (lf 3285391))) (node (node (lf 113811198828687) (lf 954876381639639118) (lf 113811198828687) (lf 113811198828687)) (node (lf 104465954168982) (lf 882782497342308364) (lf 104465954168982) (lf 104465954168982)) (node (lf 51133398212635) (lf 1125984577425653786) (lf 51133398212635) (lf 51133398212635)) (lf 3309867)) (node (node (lf 963870386419851410) (lf 6862999537914772619308) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091037) (lf 1062927584633061390) (lf 16980091037) (lf 16980091037)) (node (lf 139104396091565) (lf 5503270950) (lf 139104396091565) (lf 139104396091565)) (lf 3244397)) (node (node (lf 855771900802187414) (lf 7231754255613330292744) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 15637979273) (lf 8781325800401094754324) (lf 15637979273) (lf 15637979273)) (node (lf 140204310192311) (lf 1071967769371164714) (lf 140204310192311) (lf 140204310192311)) (lf 878297595049787416))) (node (node (node (lf 2617368583) (lf 927837191689322542) (lf 2617368583) (lf 2617368583)) (node (lf 7583703085) (lf 74774575988744) (lf 7583703085) (lf 7583703085)) (node (lf 46734814781461) (lf 909809593067388950) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211535) (lf 1062958371496099910) (lf 3211535) (lf 3211535))) (node (node (lf 114908697059465) (lf 1135024764781297750) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639157) (lf 882782498282045452) (lf 12416639157) (lf 12416639157)) (node (lf 6241820701) (lf 3355787300) (lf 6241820701) (lf 6241820701)) (lf 3408193)) (node (node (lf 32437673631771) (lf 693632416597884942) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292335) (lf 909805195020812302) (lf 12819292335) (lf 12819292335)) (node (lf 140203773255855) (lf 108857154650150) (lf 140203773255855) (lf 140203773255855)) (lf 3449251)) (node (node (lf 1315079681179164676) (lf 666607514057605128) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1053962173398212802) (lf 81367216209940) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727731871803) (lf 135247850012714) (lf 68727731871803) (lf 68727731871803)) (lf 774708756574732316))) (node (node (node (lf 5033271307) (lf 1080962877555081268) (lf 5033271307) (lf 5033271307)) (node (lf 3691421747) (lf 639588120685297676) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 1044917583902031894) (lf 65426780905495) (lf 65426780905495)) (node (lf 3522841) (lf 1107996566927343690) (lf 3522841) (lf 3522841))) (node (node (lf 46731190542357) (lf 6862873421732043227152) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924949035) (lf 1062926485658894348) (lf 67623924949035) (lf 67623924949035)) (node (lf 761889) (lf 135247849472036) (lf 761889) (lf 761889)) (lf 3342663)) (node (node (lf 120409073901723) (lf 2550431777) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515697) (lf 1125977980355887118) (lf 1515697) (lf 1515697)) (node (lf 132507057660081) (lf 1108015258624950310) (lf 132507057660081) (lf 132507057660081)) (lf 3441023)) (node (node (lf 57727112224777) (lf 74769609555976) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323533) (lf 1044916484390141972) (lf 130306155323533) (lf 130306155323533)) (node (lf 140754468946156) (lf 1126008766681628722) (lf 140754468946156) (lf 140754468946156)) (lf 878296495940796446))) (node (node (node (lf 112710479126669) (lf 927843788759089210) (lf 112710479126669) (lf 112710479126669)) (node (lf 12617973941) (lf 8707556834106585333772) (lf 12617973941) (lf 12617973941)) (node (lf 8120901717) (lf 1125984577425539098) (lf 8120901717) (lf 8120901717)) (node (lf 3227941) (lf 1126027458379677800) (lf 3227941) (lf 3227941))) (node (node (lf 30238650343447) (lf 9297861658262689251352) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107771) (lf 675618014934253582) (lf 8389107771) (lf 8389107771)) (node (lf 16712016041) (lf 135247849734180) (lf 16712016041) (lf 16712016041)) (lf 3424599)) (node (node (lf 846764701413228692) (lf 17247928370) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1468220762757849094) (lf 8707908115977032499214) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 7852433461) (lf 135247849472042) (lf 7852433461) (lf 7852433461)) (lf 927831143100301328)) (node (node (lf 59926403964941) (lf 74774575628296) (lf 59926403964941) (lf 59926403964941)) (node (lf 113813078204559) (lf 8781695095570539806740) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153061709118554302) (lf 127551134302258) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 783718705078321192)))) (node (node (node (node (lf 4630585349) (lf 927836092177694764) (lf 4630585349) (lf 4630585349)) (node (lf 131403519221903) (lf 882780301540491272) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948557) (lf 82466727837718) (lf 16174948557) (lf 16174948557)) (node (lf 3350935) (lf 8781695121958818873412) (lf 3350935) (lf 3350935))) (node (node (lf 113261375897743) (lf 1117005968225271886) (lf 113261375897743) (lf 113261375897743)) (node (lf 135252682399894) (lf 1062926485121482764) (lf 135252682399894) (lf 135252682399894)) (node (lf 104576584825608357357895706) (lf 909811792627712026) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195187)) (node (node (lf 84628054252200188107210772) (lf 9150539918246993887276) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228341791) (lf 78068681326606) (lf 4228341791) (lf 4228341791)) (node (lf 1135039063399415980) (lf 111055640870950) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3309935)) (node (node (lf 270367) (lf 5682236760618164142088) (lf 270367) (lf 270367)) (node (lf 972891882010476680) (lf 693635711978651668) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 139654554370230) (lf 130849266352170) (lf 139654554370230) (lf 139654554370230)) (lf 878304192119652376))) (node (node (node (lf 4765048839) (lf 981880387217866798) (lf 4765048839) (lf 4765048839)) (node (lf 11879702701) (lf 9076842994153359736840) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400632852) (lf 1071939182068645910) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3408145) (lf 1107994367904088134) (lf 3408145) (lf 3408145))) (node (node (lf 114910844559497) (lf 1135026963804553306) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416622761) (lf 8781541968785162420236) (lf 12416622761) (lf 12416622761)) (node (lf 6376087639) (lf 127550328487972) (lf 6376087639) (lf 6376087639)) (lf 3522881)) (node (node (lf 10404224882845128286218) (lf 78073983025166) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 17114325167) (lf 1071934784022069262) (lf 17114325167) (lf 17114325167)) (node (lf 1144045712696787118) (lf 111056177938470) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3187075)) (node (node (lf 30239724199943) (lf 666607517144612872) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132458688525) (lf 1071938082556919828) (lf 51132458688525) (lf 51132458688525)) (node (lf 140204713140411) (lf 1044942872669356082) (lf 140204713140411) (lf 140204713140411)) (lf 837759151358033948))) (node (node (node (lf 2885902347) (lf 837769597188259894) (lf 2885902347) (lf 2885902347)) (node (lf 1482805) (lf 7231790286609372577804) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 1107967979624742934) (lf 119311441649815) (lf 119311441649815)) (node (lf 3391773) (lf 129750157590610) (lf 3391773) (lf 3391773))) (node (node (lf 86321931657363) (lf 6346391609265000529936) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558541550665754) (lf 666610812995141646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777873) (lf 1071964470836232228) (lf 1777873) (lf 1777873)) (lf 3260747)) (node (node (lf 981886983952621714) (lf 127550328455201) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1663171) (lf 8707745986390446866446) (lf 1663171) (lf 1663171)) (node (lf 9445818464106941382832) (lf 1126030756914511910) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 734170311808974864)) (node (node (lf 127555161366664) (lf 1044909887320260616) (lf 127555161366664) (lf 127555161366664)) (node (lf 1062963875027697804) (lf 1107966880112853012) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140754468831420) (lf 1071967769371164722) (lf 140754468831420) (lf 140754468831420)) (lf 837759151492251678))) (node (node (node (lf 112161729937549) (lf 1080966176089964602) (lf 112161729937549) (lf 112161729937549)) (node (lf 31339772796967) (lf 882782497342259212) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777879) (lf 84665751126042) (lf 1777879) (lf 1777879)) (node (lf 3162407) (lf 1126035154961088628) (lf 3162407) (lf 3162407))) (node (node (lf 10256632915856673923078) (lf 6420178589958019465240) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4094009373) (lf 693632410490978318) (lf 4094009373) (lf 4094009373)) (node (lf 15906726091) (lf 1108013059601661988) (lf 15906726091) (lf 15906726091)) (lf 3318163)) (node (node (lf 17044242358287) (lf 107759924707361) (lf 17044242358287) (lf 17044242358287)) (node (lf 14564253893) (lf 8781713106670514438158) (lf 14564253893) (lf 14564253893)) (node (lf 68727329169461) (lf 1062957271447273514) (lf 68727329169461) (lf 68727329169461)) (lf 1080953530431176720)) (node (node (lf 130304812884109) (lf 882780298319052808) (lf 130304812884109) (lf 130304812884109)) (node (lf 936862535504150670) (lf 9076870022348193775636) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1056889) (lf 129750157590578) (lf 1056889) (lf 1056889)) (lf 837761900606865448)))) (node (node (node (node (lf 2483200005) (lf 1080958479508570156) (lf 2483200005) (lf 2483200005)) (node (lf 130854635823246) (lf 909801897023062024) (lf 130854635823246) (lf 130854635823246)) (node (lf 16174948497) (lf 1107967979624382486) (lf 16174948497) (lf 16174948497)) (node (lf 3547567) (lf 8707773038774536716358) (lf 3547567) (lf 3547567))) (node (node (lf 82209907356971112272592904) (lf 981901277938794580) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825655833) (lf 891789696731332620) (lf 3825655833) (lf 3825655833)) (node (lf 16779010202) (lf 9224434971037418749978) (lf 16779010202) (lf 16779010202)) (lf 3359031)) (node (node (lf 101715094462613) (lf 9298113875234985246772) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523341879) (lf 1044913185855160334) (lf 8523341879) (lf 8523341879)) (node (lf 69826572574799) (lf 130849266090022) (lf 69826572574799) (lf 69826572574799)) (lf 3441009)) (node (node (lf 1319071) (lf 639585917232857096) (lf 1319071) (lf 1319071)) (node (lf 50033081294923) (lf 81367216193556) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905775456473) (lf 1071984262045827114) (lf 136905775456473) (lf 136905775456473)) (lf 963859940656201752))) (node (node (node (lf 9740061028098481635332) (lf 1144009973803499566) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879686313) (lf 9224443968341068857352) (lf 11879686313) (lf 11879686313)) (node (lf 14497259668) (lf 882787995840184342) (lf 14497259668) (lf 14497259668)) (node (lf 3211543) (lf 1107996566927065162) (lf 3211543) (lf 3211543))) (node (node (lf 7674638256168252850312) (lf 1144046257687216240) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622825) (lf 1071933684510769164) (lf 16711622825) (lf 16711622825)) (node (lf 6376054863) (lf 137447141097508) (lf 6376054863) (lf 6376054863)) (lf 3227973)) (node (node (lf 87421711769747) (lf 81366276644884) (lf 87421711769747) (lf 87421711769747)) (node (lf 499745) (lf 891790796242960398) (lf 499745) (lf 499745)) (node (lf 111225898279995991998988336) (lf 7785300006) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3416479)) (node (node (lf 1324087980348203014) (lf 675614713312362504) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 100344827939109294114947084) (lf 882786895388819476) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144052860663447738) (lf 1107993268392067122) (lf 1144052860663447738) (lf 1144052860663447738)) (lf 963859940924637212))) (node (node (node (lf 42334217674763) (lf 963870386754863158) (lf 42334217674763) (lf 42334217674763)) (node (lf 29140480991253) (lf 666609718449569804) (lf 29140480991253) (lf 29140480991253)) (node (lf 118761685827734) (lf 9076870023447705403414) (lf 118761685827734) (lf 118761685827734)) (node (lf 3359007) (lf 137447141703762) (lf 3359007) (lf 3359007))) (node (node (lf 117108525703317) (lf 7527046280379342618640) (lf 117108525703317) (lf 117108525703317)) (node (lf 104466222637210) (lf 666610817961197582) (lf 104466222637210) (lf 104466222637210)) (node (lf 15705063586) (lf 1062958370958917668) (lf 15705063586) (lf 15705063586)) (lf 3457357)) (node (node (lf 85837127663781805736280084) (lf 8657453098) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 178126521409540) (lf 891790799330131982) (lf 178126521409540) (lf 178126521409540)) (node (lf 958547) (lf 107756703334442) (lf 958547) (lf 958547)) (lf 878288798419763216)) (node (node (lf 1342097980676988938) (lf 1107960283042971656) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 43435743043599) (lf 891794095583313940) (lf 43435743043599) (lf 43435743043599)) (node (lf 115457138711704186634616894) (lf 127550328815666) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 954852741804097566))) (node (node (node (lf 43432789811215) (lf 927853684363739212) (lf 43432789811215) (lf 43432789811215)) (node (lf 30239992635415) (lf 1062926485121433612) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885013) (lf 891797393312727066) (lf 16711885013) (lf 16711885013)) (lf 3309863)) (node (node (lf 100615985504407) (lf 9298122867041077215256) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107373) (lf 7453178238191565750286) (lf 12685107373) (lf 12685107373)) (node (lf 1941613) (lf 1108015258624950308) (lf 1941613) (lf 1941613)) (lf 3473761)) (node (node (lf 86441664369572614550798358) (lf 127550328815649) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14027382921) (lf 9076870019049658892302) (lf 14027382921) (lf 14027382921)) (node (lf 69827109511223) (lf 108857154650154) (lf 69827109511223) (lf 69827109511223)) (lf 734172511369134104)) (node (node (lf 129754989961356) (lf 882780298319118344) (lf 129754989961356) (lf 129754989961356)) (node (lf 1712209) (lf 693636809342795798) (lf 1712209) (lf 1712209)) (node (lf 2105593) (lf 1126030756914511922) (lf 2105593) (lf 2105593)) (lf 963862690173468712))))) (node (node (node (node (node (lf 141837671120900) (lf 1144006675268616232) (lf 141837671120900) (lf 141837671120900)) (node (lf 61026184060967) (lf 1062924286098292744) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436448785) (lf 82466727821334) (lf 5436448785) (lf 5436448785)) (node (lf 3227907) (lf 891820486144081988) (lf 3227907) (lf 3227907))) (node (node (lf 81605370723245044522893318) (lf 1117004868713644108) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 93696104730989123407855638) (lf 1062926485121449996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 1071941381091901466) (lf 1794139) (lf 1794139)) (lf 3195179)) (node (node (lf 819742003801809042) (lf 9298113862040845713436) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16980091061) (lf 78068681310222) (lf 16980091061) (lf 16980091061)) (node (lf 1639371844329504812) (lf 3355787302) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3211625)) (node (node (lf 105014032031887) (lf 5239505895649074839560) (lf 105014032031887) (lf 105014032031887)) (node (lf 14027366537) (lf 7231799298206673846292) (lf 14027366537) (lf 14027366537)) (node (lf 140204444672215) (lf 111056177938474) (lf 140204444672215) (lf 140204444672215)) (lf 774708756306296856))) (node (node (node (lf 2617319431) (lf 819750800632234030) (lf 2617319431) (lf 2617319431)) (node (lf 7583703087) (lf 1044909887320637448) (lf 7583703087) (lf 7583703087)) (node (lf 1522266157846528083) (lf 1107967979624415254) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 3178765) (lf 8707908146763358076998) (lf 3178765) (lf 3178765))) (node (node (lf 97316511015053) (lf 981902377450422358) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825541145) (lf 76973598982156) (lf 3825541145) (lf 3825541145)) (node (lf 6241869853) (lf 7784939556) (lf 6241869853) (lf 6241869853)) (lf 3506491)) (node (node (lf 7969822190145161576584) (lf 74770146402312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325103) (lf 78068681359374) (lf 12819325103) (lf 12819325103)) (node (lf 1648386740299874350) (lf 107757643005990) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3252619)) (node (node (lf 24741763391493) (lf 639585921662042120) (lf 24741763391493) (lf 24741763391493)) (node (lf 120410416455883) (lf 1062930883167944724) (lf 120410416455883) (lf 120410416455883)) (node (lf 1153058409375531192) (lf 1108015258624950314) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 1144003925751349272))) (node (node (node (lf 92369178460297) (lf 954862087988478004) (lf 92369178460297) (lf 92369178460297)) (node (lf 16174686353) (lf 8559928838321111941132) (lf 16174686353) (lf 16174686353)) (node (lf 65426781003847) (lf 9076689879462610255894) (lf 65426781003847) (lf 65426781003847)) (node (lf 3424537) (lf 1062960570519355466) (lf 3424537) (lf 3424537))) (node (node (lf 84672462880915) (lf 5829855753602429288464) (lf 84672462880915) (lf 84672462880915)) (node (lf 67624059232307) (lf 1044912087149379596) (lf 67624059232307) (lf 67624059232307)) (node (lf 8523603999) (lf 129749620244516) (lf 8523603999) (lf 8523603999)) (lf 3211591)) (node (node (lf 120409073885339) (lf 1044917583901630486) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564849) (lf 1071934784022134798) (lf 1564849) (lf 1564849)) (node (lf 132507192107185) (lf 1108013059601661990) (lf 132507192107185) (lf 132507192107185)) (lf 3359103)) (node (node (lf 57727112241189) (lf 8781325793804024987656) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 891794094777843732) (lf 112713566560397) (lf 112713566560397)) (node (lf 114852675792889672121417788) (lf 1071965570347876402) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1144003926019784732))) (node (node (node (lf 81000834017446539126980612) (lf 1135007172595253302) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987297813) (lf 693631310845132812) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401685) (lf 84665751076890) (lf 5973401685) (lf 5973401685)) (node (lf 3522847) (lf 9076870068527682142312) (lf 3522847) (lf 3522847))) (node (node (lf 954862087250813074) (lf 6862891440528599253016) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4094124085) (lf 675618012786769934) (lf 4094124085) (lf 4094124085)) (node (lf 16712081641) (lf 111058459639844) (lf 16712081641) (lf 16712081641)) (lf 3424597)) (node (node (lf 103914386186381) (lf 8657715250) (lf 103914386186381) (lf 103914386186381)) (node (lf 47834057990151) (lf 1044913185855520782) (lf 47834057990151) (lf 47834057990151)) (node (lf 1007699) (lf 129749620244522) (lf 1007699) (lf 1007699)) (lf 819744752043212816)) (node (node (lf 33538124898341) (lf 1044909887320277000) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912858300559) (lf 1062930883168321556) (lf 114912858300559) (lf 114912858300559)) (node (lf 140204578824383) (lf 137447141425202) (lf 140204578824383) (lf 140204578824383)) (lf 1134996726899245086)))) (node (node (node (node (lf 872488965) (lf 837764099630121004) (lf 872488965) (lf 872488965)) (node (lf 61026049810447) (lf 882780299258789896) (lf 61026049810447) (lf 61026049810447)) (node (lf 16174948559) (lf 1071939182068531222) (lf 16174948559) (lf 16174948559)) (node (lf 3293443) (lf 1071964470836346948) (lf 3293443) (lf 3293443))) (node (node (lf 95668115996815) (lf 963883580894396494) (lf 95668115996815) (lf 95668115996815)) (node (lf 135252682408119) (lf 891789696731267084) (lf 135252682408119) (lf 135252682408119)) (node (lf 50033349713947) (lf 882790194863439898) (lf 50033349713947) (lf 50033349713947)) (lf 3326251)) (node (node (lf 1253401) (lf 7822230229749414133804) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 1071934784022020110) (lf 1564735) (lf 1564735)) (node (lf 132507057627309) (lf 7784972326) (lf 132507057627309) (lf 132507057627309)) (lf 3342701)) (node (node (lf 855771900802187406) (lf 8707493781512778776584) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 15638077577) (lf 675621315750838292) (lf 15638077577) (lf 15638077577)) (node (lf 139654621749462) (lf 111058459639850) (lf 139654621749462) (lf 139654621749462)) (lf 810737553325326360))) (node (node (node (lf 4764852231) (lf 927848737299611694) (lf 4764852231) (lf 4764852231)) (node (lf 3288670225) (lf 8707908112678497615880) (lf 3288670225) (lf 3288670225)) (node (lf 64327135158293) (lf 82468875419670) (lf 64327135158293) (lf 64327135158293)) (node (lf 3244303) (lf 9076861042636729712710) (lf 3244303) (lf 3244303))) (node (node (lf 114910844559503) (lf 1144031964036055126) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416639145) (lf 8781532961585907662860) (lf 12416639145) (lf 12416639145)) (node (lf 8389369933) (lf 107756703268900) (lf 8389369933) (lf 8389369933)) (lf 3440961)) (node (node (lf 50029859676187) (lf 78067741761550) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292319) (lf 78070828843022) (lf 12819292319) (lf 12819292319)) (node (lf 1144046262788374734) (lf 1062958370958917670) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3473785)) (node (node (lf 1315079681447600132) (lf 666607514191822856) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1679437) (lf 882786895388786708) (lf 1679437) (lf 1679437)) (node (lf 8523833435) (lf 891820483057057842) (lf 8523833435) (lf 8523833435)) (lf 783715955829489692))) (node (node (node (lf 1812062219) (lf 1116991674574110772) (lf 1812062219) (lf 1812062219)) (node (lf 3959857203) (lf 666609713080860684) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 1062931982679949334) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244315) (lf 1071984262045827154) (lf 3244315) (lf 3244315))) (node (node (lf 29138736029701) (lf 5829873768000938803216) (lf 29138736029701) (lf 29138736029701)) (node (lf 67623924949019) (lf 9076861010750892507148) (lf 67623924949019) (lf 67623924949019)) (node (lf 729121) (lf 137447141163044) (lf 729121) (lf 729121)) (lf 3162443)) (node (node (lf 837756402579759250) (lf 3355738145) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9445588753034933305504) (lf 7453367389375915655182) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 132506789224625) (lf 1126029657402867750) (lf 132506789224625) (lf 132506789224625)) (lf 3473791)) (node (node (lf 89464347826477860678582280) (lf 74770146426888) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 130305886822541) (lf 1062930883168059412) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153060609606910140) (lf 111056177938482) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 783715955963707422))) (node (node (node (lf 112711552966797) (lf 954865386523361338) (lf 112711552966797) (lf 112711552966797)) (node (lf 12349513876) (lf 9224065668171392303116) (lf 12349513876) (lf 12349513876)) (node (lf 5973385241) (lf 84665751093274) (lf 5973385241) (lf 5973385241)) (node (lf 3260709) (lf 1071986461471785068) (lf 3260709) (lf 3260709))) (node (node (lf 47830836387863) (lf 9371648634557661675544) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094074925) (lf 8781325797102559870990) (lf 4094074925) (lf 4094074925)) (node (lf 136355549880488) (lf 1062977062656868388) (lf 136355549880488) (lf 136355549880488)) (lf 3490135)) (node (node (lf 846764701413228684) (lf 135247849472033) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14430101703) (lf 8781695092272004923406) (lf 14430101703) (lf 14430101703)) (node (lf 68727597867093) (lf 137447141163050) (lf 68727597867093) (lf 68727597867093)) (lf 954852740864573456)) (node (node (lf 59926403915789) (lf 1107960283042988040) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532717199) (lf 1044916485195890708) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153061708850118846) (lf 1108013059601662002) (lf 1153061708850118846) (lf 1153061708850118846)) (lf 878297596123529256)))) (node (node (node (node (lf 1409392645) (lf 954857689941966892) (lf 1409392645) (lf 1409392645)) (node (lf 104465417232526) (lf 8560181037701221892104) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027432081) (lf 891795194289373206) (lf 14027432081) (lf 14027432081)) (node (lf 3449251) (lf 1062957271984472132) (lf 3449251) (lf 3449251))) (node (node (lf 1187857) (lf 1135020366734786638) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 1071933684510441484) (lf 1515577) (lf 1515577)) (node (lf 138003407790235) (lf 8781559990880253329434) (lf 138003407790235) (lf 138003407790235)) (lf 3277107)) (node (node (lf 84628054252200188107210760) (lf 9298113870836938735660) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341883) (lf 882783596853903374) (lf 8523341883) (lf 8523341883)) (node (lf 1080994218401956012) (lf 5503336486) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3342703)) (node (node (lf 270365) (lf 639585916293333000) (lf 270365) (lf 270365)) (node (lf 1044949476048404616) (lf 693635714260353044) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 113643749955258445950812216) (lf 7785300010) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 918823944382414872))) (node (node (node (lf 1122313) (lf 1080959579020197934) (lf 1122313) (lf 1122313)) (node (lf 11879702697) (lf 8781713103371979554824) (lf 11879702697) (lf 11879702697)) (node (lf 119311307415701) (lf 82471157121046) (lf 119311307415701) (lf 119311307415701)) (node (lf 3440913) (lf 1062960569982271562) (lf 3440913) (lf 3440913))) (node (node (lf 6493974569610265067656) (lf 1144034163059310682) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416622745) (lf 909804096046317580) (lf 12416622745) (lf 12416622745)) (node (lf 6376087631) (lf 130849266024484) (lf 6376087631) (lf 6376087631)) (lf 3547567)) (node (node (lf 10404368998033204142090) (lf 1071934784021995534) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 17114325151) (lf 78073110544398) (lf 17114325151) (lf 17114325151)) (node (lf 1974385) (lf 1062960569982205990) (lf 1974385) (lf 1974385)) (lf 3219847)) (node (node (lf 1324087980348211239) (lf 8559955857719852957704) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 59928551710733) (lf 81371645394964) (lf 59928551710733) (lf 59928551710733)) (node (lf 139105067032763) (lf 1062957271447273522) (lf 139105067032763) (lf 139105067032763)) (lf 918823944650850332))) (node (node (node (lf 5033385995) (lf 918834390481076278) (lf 5033385995) (lf 5033385995)) (node (lf 31339638579237) (lf 7453151215494289850380) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415255) (lf 1125982378402660374) (lf 135804250415255) (lf 135804250415255)) (node (lf 3473693) (lf 130849669234770) (lf 3473693) (lf 3473693))) (node (node (lf 99516339626131) (lf 6420178585559972954128) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558541550600218) (lf 666610813532012558) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140751985574048) (lf 107759924707364) (lf 140751985574048) (lf 140751985574048)) (lf 3293515)) (node (node (lf 1286173) (lf 130849265991713) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 8781532962685419290638) (lf 1613893) (lf 1613893)) (node (lf 9445818463007429755056) (lf 135247850012710) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 878285499884830736)) (node (node (lf 127555698237576) (lf 1062924286098178056) (lf 127555698237576) (lf 127555698237576)) (node (lf 1062962225558880396) (lf 882786896328556564) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2089087) (lf 111058459639858) (lf 2089087) (lf 2089087)) (lf 878304192522305566))) (node (node (node (lf 112161730035853) (lf 1116994973108994106) (lf 112161730035853) (lf 112161730035853)) (node (lf 31339772698647) (lf 891789696731217932) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885015) (lf 891797393312661530) (lf 16711885015) (lf 16711885015)) (lf 3211559)) (node (node (lf 10256777031044749778950) (lf 6641539518842936737816) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8389107757) (lf 693632410759413774) (lf 8389107757) (lf 8389107757)) (node (lf 16846282987) (lf 1126027458379579428) (lf 16846282987) (lf 16846282987)) (lf 3375457)) (node (node (lf 34636696870927) (lf 1044943972181000225) (lf 34636696870927) (lf 34636696870927)) (node (lf 15637995717) (lf 1062927585170522126) (lf 15637995717) (lf 15637995717)) (node (lf 2023543) (lf 1071964470836232234) (lf 2023543) (lf 2023543)) (lf 1116982327450206224)) (node (node (lf 103365905588364) (lf 74772293959688) (lf 103365905588364) (lf 103365905588364)) (node (lf 1071971074416656526) (lf 1107966880113393684) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1056881) (lf 1126029657402867762) (lf 1056881) (lf 1056881)) (lf 918826693899681832)))) (node (node (node (node (lf 4630683653) (lf 1116987276527599660) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 8560199052099731406856) (lf 1450033) (lf 1450033)) (node (lf 50033618231379) (lf 82466727870486) (lf 50033618231379) (lf 50033618231379)) (node (lf 3178761) (lf 909835984165224518) (lf 3178761) (lf 3178761))) (node (node (lf 82209907429036952849072140) (lf 1080980469741125716) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639543) (lf 909804095509250060) (lf 8120639543) (lf 8120639543)) (node (lf 137453651968154) (lf 1107970178648277018) (lf 137453651968154) (lf 137453651968154)) (lf 3473719)) (node (node (lf 119307280507029) (lf 8043735291414593568844) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228243487) (lf 1071934784022036494) (lf 4228243487) (lf 4228243487)) (node (lf 69826572574767) (lf 7785037862) (lf 69826572574767) (lf 69826572574767)) (lf 3457393)) (node (node (lf 1319069) (lf 7305550239107557474312) (lf 1319069) (lf 1319069)) (node (lf 43435877294091) (lf 882786895388770324) (lf 43435877294091) (lf 43435877294091)) (node (lf 136905775456441) (lf 127551134302250) (lf 136905775456441) (lf 136905775456441)) (lf 981874339165716504))) (node (node (node (lf 92919001391241) (lf 819754099167117364) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686289) (lf 639588115316588556) (lf 11879686289) (lf 11879686289)) (node (lf 14295793812) (lf 882787998121885718) (lf 14295793812) (lf 14295793812)) (node (lf 3227927) (lf 1126010965704982602) (lf 3227927) (lf 3227927))) (node (node (lf 7674638256168252833928) (lf 1135043456478969976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622809) (lf 76973599244300) (lf 16711622809) (lf 16711622809)) (node (lf 8523604055) (lf 108856349179940) (lf 8523604055) (lf 8523604055)) (lf 3260741)) (node (node (lf 102815008792731) (lf 882786895388745748) (lf 102815008792731) (lf 102815008792731)) (node (lf 401441) (lf 909805195020877838) (lf 401441) (lf 401441)) (node (lf 111225898279995991730552880) (lf 135247849734182) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3441021)) (node (node (lf 1384489) (lf 675614713446580232) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114897932) (lf 81369363726356) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135045110511911098) (lf 909835981346619442) (lf 1135045110511911098) (lf 1135045110511911098)) (lf 981874339434151964))) (node (node (node (lf 24740957921293) (lf 963877534855512118) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412517) (lf 675616915422625804) (lf 64324987412517) (lf 64324987412517)) (node (lf 135254427492502) (lf 9224443976037650251798) (lf 135254427492502) (lf 135254427492502)) (node (lf 3408159) (lf 1126035154961088594) (lf 3408159) (lf 3408159))) (node (node (lf 117110136316053) (lf 5829873772398985314328) (lf 117110136316053) (lf 117110136316053)) (node (lf 137451705696443) (lf 5682272792713718054926) (lf 137451705696443) (lf 137451705696443)) (node (lf 1908841) (lf 108859436351524) (lf 1908841) (lf 1908841)) (lf 3359055)) (node (node (lf 85837127663781805736280076) (lf 17247387690) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459212463857246212) (lf 909805195557945358) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 958515) (lf 108856349179946) (lf 958515) (lf 958515)) (lf 756694357259911184)) (node (node (lf 1342104577746755594) (lf 1125974681820889096) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 61028197556239) (lf 891794097865015316) (lf 61028197556239) (lf 61028197556239)) (node (lf 115457138711704186097745982) (lf 129749620506674) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 963859941058854942))) (node (node (node (lf 43433863553039) (lf 954875282128011340) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633258023) (lf 1071933684510392332) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368537) (lf 909811792090644506) (lf 14564368537) (lf 14564368537)) (lf 3326247)) (node (node (lf 118208171548823) (lf 7822338307344378200092) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107357) (lf 693632413443768334) (lf 12685107357) (lf 12685107357)) (node (lf 68727060930637) (lf 1126029657402867748) (lf 68727060930637) (lf 68727060930637)) (lf 3490145)) (node (node (lf 86441664369572614550798350) (lf 7785300001) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 15638143175) (lf 9224443971639603740686) (lf 15638143175) (lf 15638143175)) (node (lf 66528440148023) (lf 1062958370958917674) (lf 66528440148023) (lf 66528440148023)) (lf 878287699444989976)) (node (node (lf 1433647) (lf 891787497708077064) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 693636811490279446) (lf 5436465229) (lf 5436465229)) (node (lf 2105585) (lf 135247850012722) (lf 2105585) (lf 2105585)) (lf 981877088682983464))))) (node (node (node (node (node (lf 1335443) (lf 783720904101576748) (lf 1335443) (lf 1335443)) (node (lf 25841409253391) (lf 1071931485487251464) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965201) (lf 891795194289356822) (lf 7583965201) (lf 7583965201)) (node (lf 3252619) (lf 909834882371895364) (lf 3252619) (lf 3252619))) (node (node (lf 96217938927759) (lf 1135019267223158860) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802102669463) (lf 1071933684510408716) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398278219) (lf 84670180376602) (lf 51133398278219) (lf 51133398278219)) (lf 3244331)) (node (node (lf 963857191877664914) (lf 6420223629252828135454) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12684992669) (lf 909805195020763150) (lf 12684992669) (lf 12684992669)) (node (lf 1639378441399271468) (lf 107756703268902) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3309929)) (node (node (lf 7010483411371519295630) (lf 5460866824533992112136) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 15638143173) (lf 7305586274501646270484) (lf 15638143173) (lf 15638143173)) (node (lf 140204444672183) (lf 1044946171204288554) (lf 140204444672183) (lf 140204444672183)) (lf 878296495538143256))) (node (node (node (lf 4764803079) (lf 837765199141748782) (lf 4764803079) (lf 4764803079)) (node (lf 3288703017) (lf 1062924286098554888) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 882787994900512790) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 8781695123058330501190) (lf 3293453) (lf 3293453))) (node (node (lf 114908697059469) (lf 1080981569252753494) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639529) (lf 1107962482066341900) (lf 8120639529) (lf 8120639529)) (node (lf 6241820749) (lf 135247849373732) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 7969822190145161560200) (lf 74775448141832) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325087) (lf 882783596853936142) (lf 12819325087) (lf 12819325087)) (node (lf 140203907735759) (lf 1071964470836232230) (lf 140203907735759) (lf 140203907735759)) (lf 3408249)) (node (node (lf 29140078338053) (lf 9224011622776840503304) (lf 29140078338053) (lf 29140078338053)) (node (lf 1053955576194228418) (lf 1071938082556903444) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 2056315) (lf 1126029657402867754) (lf 2056315) (lf 2056315)) (lf 734173611149213724))) (node (node (node (lf 1006739467) (lf 963869287243235380) (lf 1006739467) (lf 1006739467)) (node (lf 8855234388183685070992) (lf 8707502790911056789516) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 47834326425623) (lf 909809593604456470) (lf 47834326425623) (lf 47834326425623)) (node (lf 3473689) (lf 9224434997425697816650) (lf 3473689) (lf 3473689))) (node (node (lf 1220629) (lf 6346364587667236257808) (lf 1220629) (lf 1220629)) (node (lf 34638576115755) (lf 9076842996352382992396) (lf 34638576115755) (lf 34638576115755)) (node (lf 778273) (lf 130849266090020) (lf 778273) (lf 778273)) (lf 3227975)) (node (node (lf 102815008776339) (lf 1107967979624341526) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548473) (lf 78073110609934) (lf 1548473) (lf 1548473)) (node (lf 132507192074449) (lf 1126027458379579430) (lf 132507192074449) (lf 132507192074449)) (lf 3383707)) (node (node (lf 57727649128487) (lf 9076473698983914684424) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886871693) (lf 909808493555761172) (lf 130305886871693) (lf 130305886871693)) (node (lf 114852675792886373586534460) (lf 108859436351538) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 756694358199435294))) (node (node (node (lf 81000834017453136196747268) (lf 1144014371850010678) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 93091568025198314593337364) (lf 693631311247785996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120901719) (lf 1062934181702828058) (lf 8120901719) (lf 8120901719)) (node (lf 3178789) (lf 9224444021117626990696) (lf 3178789) (lf 3178789))) (node (node (lf 954862087519248530) (lf 8043483061248158040088) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094124077) (lf 7305586271203111387150) (lf 4094124077) (lf 4094124077)) (node (lf 136905372803241) (lf 127550328815652) (lf 136905372803241) (lf 136905372803241)) (lf 3359063)) (node (node (lf 6936696433977169445004) (lf 17247649842) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 179225630400518) (lf 1071934784022396942) (lf 179225630400518) (lf 179225630400518)) (node (lf 1007667) (lf 130849266090026) (lf 1007667) (lf 1007667)) (lf 837759150552727568)) (node (node (lf 24741897609229) (lf 1062924286098194440) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967695) (lf 1071938082557280276) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153061709118619886) (lf 1062977062656868402) (lf 1153061709118619886) (lf 1153061709118619886)) (lf 1144003926154002462)))) (node (node (node (node (lf 1409359877) (lf 918828892922937388) (lf 1409359877) (lf 1409359877)) (node (lf 61026049777679) (lf 8707745983091911983112) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448465) (lf 82471157006358) (lf 14027448465) (lf 14027448465)) (node (lf 3318163) (lf 107759924822084) (lf 3318163) (lf 3318163))) (node (node (lf 113260302041231) (lf 981897979403911246) (lf 113260302041231) (lf 113260302041231)) (node (lf 1107989974287310998) (lf 909804095509184524) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 67626072694811) (lf 891797394118197274) (lf 67626072694811) (lf 67626072694811)) (lf 3457325)) (node (node (lf 13745439023113) (lf 9150395803058917769260) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341815) (lf 78073110495246) (lf 4228341815) (lf 4228341815)) (node (lf 139104127393965) (lf 107756703334438) (lf 139104127393965) (lf 139104127393965)) (lf 3211631)) (node (node (lf 855771900802154638) (lf 8781280757807751200776) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 15638143113) (lf 9076473705580984451092) (lf 15638143113) (lf 15638143113)) (node (lf 139654621749430) (lf 127550328815658) (lf 139654621749430) (lf 139654621749430)) (lf 819744752580083736))) (node (node (node (lf 2617434119) (lf 954858789453594670) (lf 2617434119) (lf 2617434119)) (node (lf 7583703081) (lf 8781695088973470040072) (lf 7583703081) (lf 7583703081)) (node (lf 48933972254741) (lf 1044917583901769750) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293455) (lf 9224434995226674561094) (lf 3293455) (lf 3293455))) (node (node (lf 97316510998665) (lf 1080983768276009050) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639129) (lf 882782500563746828) (lf 12416639129) (lf 12416639129)) (node (lf 6241755165) (lf 108856349114404) (lf 6241755165) (lf 6241755165)) (lf 3473729)) (node (node (lf 50031738724379) (lf 78073982910478) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325175) (lf 1044913185855193102) (lf 17114325175) (lf 17114325175)) (node (lf 1144046262788374702) (lf 1071965570347876390) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3506553)) (node (node (lf 30239724216359) (lf 666607514997129224) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710789) (lf 81369363693588) (lf 59928551710789) (lf 59928551710789)) (node (lf 69827243499579) (lf 909834881834975282) (lf 69827243499579) (lf 69827243499579)) (lf 810737553593761820))) (node (node (node (lf 2885804043) (lf 1135006073083625524) (lf 2885804043) (lf 2885804043)) (node (lf 3959873587) (lf 666609713483513868) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215052822) (lf 1071939182068908054) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3277083) (lf 127551134302290) (lf 3277083) (lf 3277083))) (node (node (lf 46732801155093) (lf 7822122127965194256400) (lf 46732801155093) (lf 46732801155093)) (node (lf 67623924883483) (lf 9224434963340837355532) (lf 67623924883483) (lf 67623924883483)) (node (lf 663585) (lf 107757643005988) (lf 663585) (lf 663585)) (lf 3195211)) (node (node (lf 981871590655615122) (lf 7784923169) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1614019) (lf 882783597793673230) (lf 1614019) (lf 1614019)) (node (lf 9445818464107210014928) (lf 130849669234726) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3506559)) (node (node (lf 101166882300040) (lf 909801896485879816) (lf 101166882300040) (lf 101166882300040)) (node (lf 1062963875027697860) (lf 1071938082557018132) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140754468946108) (lf 1044946171204288562) (lf 140754468946108) (lf 140754468946108)) (lf 810737553727979550))) (node (node (node (lf 94568470151309) (lf 963872585778118714) (lf 94568470151309) (lf 94568470151309)) (node (lf 12617949332) (lf 76968364376076) (lf 12617949332) (lf 12617949332)) (node (lf 8120901657) (lf 84667898576922) (lf 8120901657) (lf 8120901657)) (node (lf 3309861) (lf 1126030756914561134) (lf 3309861) (lf 3309861))) (node (node (lf 47832447000599) (lf 6198817661073102192664) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074909) (lf 9076473702282449567758) (lf 4094074909) (lf 4094074909)) (node (lf 16040960235) (lf 1071984262045827108) (lf 16040960235) (lf 16040960235)) (lf 3359067)) (node (node (lf 846764701413179532) (lf 137449758998578) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 117661570228418) (lf 1044913186661007374) (lf 117661570228418) (lf 117661570228418)) (node (lf 68727597867061) (lf 107757643005994) (lf 68727597867061) (lf 68727597867061)) (lf 963859940119330832)) (node (node (lf 90673421238059478307651596) (lf 1125974681820905480) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405532684431) (lf 1062930883705405460) (lf 131405532684431) (lf 131405532684431)) (node (lf 1056895) (lf 1126027458379579442) (lf 1056895) (lf 1056895)) (lf 810740302842593320)))) (node (node (node (node (lf 2483134469) (lf 963864889196724268) (lf 2483134469) (lf 2483134469)) (node (lf 130854635831471) (lf 8707754990291166740488) (lf 130854635831471) (lf 130854635831471)) (node (lf 1974481) (lf 82468875321366) (lf 1974481) (lf 1974481)) (node (lf 3482023) (lf 1071964471239229508) (lf 3482023) (lf 3482023))) (node (node (lf 9346855575561) (lf 1144027565989544014) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655861) (lf 1125976880844193804) (lf 3825655861) (lf 3825655861)) (node (lf 16779010250) (lf 84670180638746) (lf 16779010250) (lf 16779010250)) (lf 3309875)) (node (node (lf 84628054252200188107194376) (lf 9298276000423524368428) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228309039) (lf 891790796242862094) (lf 4228309039) (lf 4228309039)) (node (lf 1135037413930401964) (lf 127550328553510) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3375473)) (node (node (lf 270361) (lf 639585916427550728) (lf 270361) (lf 270361)) (node (lf 1044953874094915720) (lf 81366410887188) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 113643749955258445145505848) (lf 135247849734186) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 927831143637172248))) (node (node (node (lf 22541666230281) (lf 1116988376039227438) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702673) (lf 9224434961141814099976) (lf 11879702673) (lf 11879702673)) (node (lf 14497259716) (lf 1107967979624480790) (lf 14497259716) (lf 14497259716)) (node (lf 3457297) (lf 1071967769371230282) (lf 3457297) (lf 3457297))) (node (node (lf 7674566190327676371080) (lf 1117024659922944112) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622837) (lf 8707773006888699510796) (lf 16711622837) (lf 16711622837)) (node (lf 8523604059) (lf 7784972324) (lf 8523604059) (lf 8523604059)) (lf 3178821)) (node (node (lf 10404369013426366930954) (lf 1071934785297694734) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 516157) (lf 1125977980355821582) (lf 516157) (lf 516157)) (node (lf 62129856946281) (lf 1071967769371164710) (lf 62129856946281) (lf 62129856946281)) (lf 3375485)) (node (node (lf 1324083581899038726) (lf 8781316786604770230280) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 59928820162629) (lf 1125981278890672148) (lf 59928820162629) (lf 59928820162629)) (node (lf 140204578660539) (lf 1071964470836232242) (lf 140204578660539) (lf 140204578660539)) (lf 927831143905607708))) (node (node (node (lf 5033517067) (lf 927841589735833654) (lf 5033517067) (lf 5033517067)) (node (lf 33538661834789) (lf 8707529812508821061644) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116066455) (lf 8781695096670051434518) (lf 135804116066455) (lf 135804116066455)) (node (lf 3490077) (lf 1108016358136594514) (lf 3490077) (lf 3490077))) (node (node (lf 117108525670547) (lf 6641539514444890226704) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001394393243) (lf 666610815679496206) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925315) (lf 108857154650148) (lf 1925315) (lf 1925315)) (lf 3342667)) (node (node (lf 85835946946058649289785356) (lf 3355787297) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 46734412128261) (lf 882783600075374606) (lf 46734412128261) (lf 46734412128261)) (node (lf 974965) (lf 137447141703718) (lf 974965) (lf 974965)) (lf 734172510832263184)) (node (node (lf 32438747504683) (lf 1071931485487136776) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 8781532965983954173972) (lf 1695823) (lf 1695823)) (node (lf 115457138711704186634747998) (lf 1107996566926999602) (lf 115457138711704186634747998) (lf 115457138711704186634747998)) (lf 918823944785068062))) (node (node (node (lf 1171471) (lf 1135009371618508858) (lf 1171471) (lf 1171471)) (node (lf 34638307680295) (lf 909804095509135372) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384921) (lf 84667898609690) (lf 14564384921) (lf 14564384921)) (lf 3227943)) (node (node (lf 10256777044239291965446) (lf 6862900447727854010392) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107741) (lf 693632411296284686) (lf 8389107741) (lf 8389107741)) (node (lf 16040943819) (lf 1071986461069115428) (lf 16040943819) (lf 16040943819)) (lf 3408225)) (node (node (lf 86440483642843358226989070) (lf 111056177938465) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 13356277897) (lf 9224434964440348983310) (lf 13356277897) (lf 13356277897)) (node (lf 8121147447) (lf 107759924707370) (lf 8121147447) (lf 8121147447)) (lf 1134996725959720976)) (node (node (lf 129754989985965) (lf 1044909887320309768) (lf 129754989985965) (lf 129754989985965)) (node (lf 1071971074416623758) (lf 1125981278891311124) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2105599) (lf 130849669234738) (lf 2105599) (lf 2105599)) (lf 927833893154439208)))) (node (node (node (node (lf 4630814725) (lf 1135001675037114412) (lf 4630814725) (lf 4630814725)) (node (lf 3288719405) (lf 8707773004689676255240) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 891795194289405974) (lf 5839167571) (lf 5839167571)) (node (lf 3211529) (lf 1044943972181098566) (lf 3211529) (lf 3211529))) (node (node (lf 82209907429036952849072136) (lf 1117009266760155220) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825639465) (lf 76971317280780) (lf 3825639465) (lf 3825639465)) (node (lf 6241869909) (lf 3355754532) (lf 6241869909) (lf 6241869909)) (lf 3506487)) (node (node (lf 119307280507017) (lf 9298113888429124780108) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341871) (lf 78073110511630) (lf 8523341871) (lf 8523341871)) (node (lf 62129856700463) (lf 135247849472038) (lf 62129856700463) (lf 62129856700463)) (lf 3482023)) (node (node (lf 1319065) (lf 639585919380340744) (lf 1319065) (lf 1319065)) (node (lf 1486230763086635018) (lf 891794094777729044) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1153058410315186392) (lf 1108013059601661994) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 1080953530968047640))) (node (node (node (lf 10268844169) (lf 837768497676632116) (lf 10268844169) (lf 10268844169)) (node (lf 16174686381) (lf 639588115450806284) (lf 16174686381) (lf 16174686381)) (node (lf 118761551593620) (lf 9076680872263355498518) (lf 118761551593620) (lf 118761551593620)) (node (lf 3277079) (lf 8707908148962381332554) (lf 3277079) (lf 3277079))) (node (node (lf 10134659219) (lf 1144050655733727352) (lf 10134659219) (lf 10134659219)) (node (lf 9150418326558640242840) (lf 1107962482066604044) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6376054815) (lf 111055640870948) (lf 6376054815) (lf 6376054815)) (lf 3293509)) (node (node (lf 120407194837147) (lf 81369363652628) (lf 120407194837147) (lf 120407194837147)) (node (lf 96718788214909369626001440) (lf 78070828908558) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 111225898279994892218925104) (lf 1062977062656868390) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3473789)) (node (node (lf 26940786663461) (lf 675614714251886600) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082885) (lf 1071938082556952596) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144052309766652090) (lf 108857154650162) (lf 1144052309766652090) (lf 1144052309766652090)) (lf 1080953531236483100))) (node (node (node (lf 42333143965709) (lf 981884785264377910) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412501) (lf 8707538819708075819020) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108004270018969750) (lf 1107967979625021462) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3440927) (lf 8781713156148537688168) (lf 3440927) (lf 3440927))) (node (node (lf 117110136348821) (lf 6346382606463792283672) (lf 117110136348821) (lf 117110136348821)) (node (lf 137451571470490) (lf 675618011847245838) (lf 137451571470490) (lf 137451571470490)) (node (lf 66528037642281) (lf 1107994367903711268) (lf 66528037642281) (lf 66528037642281)) (lf 3457359)) (node (node (lf 85837127663781805736230924) (lf 7784972321) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14295867589) (lf 8707773007988211138574) (lf 14295867589) (lf 14295867589)) (node (lf 1007735) (lf 111055640870954) (lf 1007735) (lf 1007735)) (lf 774708755769425936)) (node (node (lf 1342104577880973322) (lf 74770146443272) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 61028197523471) (lf 909808494092828692) (lf 61028197523471) (lf 61028197523471)) (node (lf 115457138711701987074490430) (lf 130849266352178) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 981874339568369694))) (node (node (node (lf 43433863667727) (lf 963882481382768716) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633258007) (lf 76973598867468) (lf 65424633258007) (lf 65424633258007)) (node (lf 2040025) (lf 84667898675226) (lf 2040025) (lf 2040025)) (lf 3424553)) (node (node (lf 118209782161559) (lf 8043699236229295472668) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091067) (lf 8781343811501069385742) (lf 16980091067) (lf 16980091067)) (node (lf 68727060930605) (lf 130849669234724) (lf 68727060930605) (lf 68727060930605)) (lf 3514795)) (node (node (lf 86441664369572614550765582) (lf 10805477458) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14564253833) (lf 675621310382129172) (lf 14564253833) (lf 14564253833)) (node (lf 8523800631) (lf 1071965570347876394) (lf 8523800631) (lf 8523800631)) (lf 734173610880778264)) (node (node (lf 26941189349415) (lf 909801896485994504) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583965263) (lf 9076491721079005593622) (lf 7583965263) (lf 7583965263)) (node (lf 3162371) (lf 137447141703730) (lf 3162371) (lf 3162371)) (lf 1080956280485314600))))))
set_option maxRecDepth 524288 in
private def p28680 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f205bc1a1016d02d60d080b48177068405d416b833a05aa05cc1a1017105a60ce816882cf06740b3416d833a05b21d3c353074d063e0cd818e8317066c0c545518bfa154a2a7c5fd0aa10eae2fe854e86c30d3c1b0419f86a60eaa093c19f024d04860cf81208247067c09143a986a60ea22d2c5fb0b4917b62fb85ec8b4717ec2d145a18bf616822cfc5fb0b3d06260cd8188831b066c0c645eb8bee17aa2f4c5f70bd1179e2fb85e68b9f17e42e745cd8bf217322e5c5f90b950e5e0d083968dfb067c7b346ad860e1bf233fc1cd067e1ab4395867e8d670cfc26887290d651aa619f82d30d421aa27cdc6a9067d3e6619f86b50d653e5e0c0808e87df0fbc1b74f95814601ca7c9c0c30302054a72ec0010351086e10d8f931c0215a472e4f938aca159c6f1421b8ac2158c2af8de4843308641a2821a9f233a0c334467d806619f274dc02d1d35182630480049e6f3cdc1b34f8f803e0d6a773cee7037518be379862e9f1b007c7a04f8b839206e276ac01f06b939de0198ed51ced3e264b586b89f0f06ec306c0050c1a19ea7c2c01703513e0e22380311efd3e06061818102153dfe1b586c5800a1b1439a86009efb0604049470f8e6a1c3a7bdc3d707453abe220836a8c5b02140028eaf0c590e5e20d824501750e561ca84d3072d174618585d09ef3104426a453d8bea14f27bbc41901713dd6112853a82df06740b74f7385ee17127b8c65b0c813d9e07f82af1ecd3dbe239840b09a93db60c983fd00fe1bd626886f502fd3dae23480ed0225057e0ca82f300ba057a2e3c5f1095215cc2e34f6984ba09945e2463789a218dc0894f6788ee048a7b2c03d011919f633e81b89e773cec1ad4f638e4218e637f86389ec308c4203809c9ebf065c154846f02263d342cc4f5d89620bdc2e3815b0ccb1d0432bc6ff0cad186e30d86649eb7137c1538f599db214fa7aac1951ea93d5e23581950552032c7aac1170ca6056a796c2f70962170c79685949e8f065c7a34f53867e045435686458e5619127a8c6ad067d3c7e78f833e8c6b191439586348d371d1c34d4ceb99d605727a7c2a90b2a045c7a6c72f0c931bfc3244f4b8182002a798c56f1e611bd632d86f48c6f191439586f88c2f185c31b4f498e2e196e3a3865a9e8f045c329815e9e8b046405f81089e873b3c1ac4f4186ba3b3e76781aa9e7f09dc76d4f3d86b23cee76781a88ca7194c39d86428e3b185c38e46818c361a0279cc0c300153cde1ad8f358d6e1b0a799c231080e14fa798c2f10b8d3cbe17b84b10b32171c796c7270e731cec39c4f2b9da206e2767c66f0d7f1bcc35f4671803e19c4767835c8c97186c3254f2980a20e7a46dc3b103ce025c46d4f2780723b16339861d8e66187233ec67d1d8a0da2742c2651d093c962fb84d49e4708ec0e74f21867e165c78fc6150d590d7e208835e828305040054f1d89a2177c3a286f49e37067426a4f0f854617cc7874f018bf63c02787c2e50b5e3c3a78cc32b05153c5e1a58393868608521afc35f07253c5623c843a9e1b0d3c2058f0d09aa0e9423c83608aab17f42aa4f1381820382355c6ab067d3c362058f0d09a93c461d283d29e1f176c782cf05067d3c361b983f29e17296c2ae8a508e53186c38046158c2a1ca2675c4d10ca61cec37b46fd833a01b40b646198c321bf42684cdf99be111c6754f0986be10fa783c33f0bbe3c1635487458e8e1d12781c3a5093118ee39a863a86df0d441b746998e761a62326c7250c993c0627585a49dff08ec18081f49dfb0d7c21b4efb860209aa77cc30104760d320c3c19b030d3bde27884da92bb0f6c1b3495992ba25641a64ef59a0a34362ae8d0c9de70c8c16d4ef186a2002a344c0e11de2039a2e9c5f90ba5182e09c864f0c161a240ef4ef188fa3bba092c19f09020492777c19f02493bb61ed8e028c5718ac39a86ce8d8f3b8c3634eeb869e002a774c96b0d9d3b9e0428ee58cee3b8e392862c9dc317842c946a18e8e1a8276fc4f509b5177e2f785de9dbb1cec3294edb8bea14f476cc33f0e3a1c7c35746e78e8e1b9a36ec7470db93b5e75686848c7f1c4431f4ed58da20d9a364c6f30d913ac675883a28c0b18140024ea380ae0e8c75181de9da7013c10381de9da3199c339468d82e204e2309c6130d193b3e30986c09d9b1a2c307c0050c1b183c3064ecb9d320d9a764c6130cf93b1e33e836b1d8b184c3654ec38e6a18aa368c6c90de619ea343c7250da1181e34381a90c0e19aa760c6130ce13afe1a983c506c13af60d686670d053a260028e8903591b8e38886e29d7700cc0dc4eb98412076a75bc0bf00153ad6015820f03751a4e4b586928ccf1ccc33340d581aa002a312c7330c491a5638886949d670e84758c0050da23abe39286049d5b25ac0db4eab80ae0e82754c01f03513a9e36a83a29d4b3a4c1ac4ea38d161b5637986d49d430ebc1d04e9f80aa0e8a74ec3d91d370e8c1b58e999d061b3a74bc3a11d2b0d74749c6cd0d6f1ccc35b4e91803a0d72747c0a301213a360d58e8b800a3a2633387330bfd3a1e1d7835c9d0b006c0d64675837626040ef46038c0619d40dd4e838e6a1b12740c7250d0d39fe1048e7b1cfb06ec4c0c68512d71cd433a496792ce15a42ad896a92cf26042ae89669cf7014c10481de9cf30f641d14e77806606ea73ac4410849) (q (ReplayFast.packedGroup 6 0x178429641a18ab625a20cdc1a103360fac04750919da206a279ec1c31e79423e0ad817b0cb61942846c1130c8a3d42845c4c5064205f2844c2f70b8507ee35b866706b6033c0d541f983f20d240fd5087805a0f6c7bf4629876218a2842c04508e6106417050838462101c29e5081866214a42f64635855211bc08a8635013d41fe2398458a0fb01e418e817ea0f70d441a9840b07e527861548594804300ac01089e0a0f30cbc83bc58b0bd941d61f583a6a0e713dc1f683a6a0db41b483983dd07be36f2839cdd307b63712838c335031941be2b78c34a0db2d1459d83d9167941ae2db85e89fe30ccc7f85069865e17a2833c52d0a6608e42aa5065a0be0dba831c4170aa14186087803aa0bf11cc78d505d87ba0e8a82dc32d0206063a315c3a30c56021282cc23b05f60b7a1b6c36d07e5415e0278600a0ab13841b386c90e0d104e28984130aa1414e20b83aaa0a311c4170504f8bc21632826c3af1ffd412e193814b03153cee00f8f3a9ffb09ec7fe4fbf860e05aa2c4c5891f7d410e27f90429e030aec7805049819211a40895047861e0a5c355415d8962018c281815d0cca1712822c2a30ade1652821c22b0a754106197858b0bd140fe184850f0b9940f624182bd024d1c2601281c909c61c240dc503b88e612040844f3388ae0dba032c1eb00ca3ccc7fb50398906169281bc541206640d6199852ca06715042984f7980ea01c411e80ba9edf150428a4f61985a10a4613496792ce3d8278dc9671ef13c364b38f6e8d6b259c78644d592ce3c6a1a6c9670d690b864b384d485bf259c1a6426f85be0d04170426d84de0d1c136469f8cc61a7a818cffb0a793b3e00f8ecf06b540be40187ff09fe1fa2816c3210bb940ae3a285dca05313642dc814b0b7519560ae85fb0c2e1952813c53d1ec6027a812c44104e219f2811c44b050619f2810c1e9075e3cf2808c01b2021407e00f8358a03b058403a501b809e020a80cc25302c20304073462f8c5e0212765c3db005a3b2c7944ceb832a0bcc0318ceaa02f05ec30d84d0a02b185c3305013838a06da808c26503553cf600f8f3c873f015c1cf47099d921c227d6c4ef09b50e7e7d6839ea01f05cc042500d838a3f32805c20f005606da804c04d0c1d401e3338ea8a00b1ffc402851d0fd5400e41d851b1069400639c86108bef17dc7b185fa9d4f3a9c3454fff80ae0e7a7afc3a5092d011e0238f5e9ffb18340dc46238c461b2a7fdc71d0e993fe627983c7074d3fde02481da9feb3cd41b34ff389de14b27f8c52b0bd93fbe0b4816d060603927f6c2fd02d93fae02182b9024d3fa636283669fcf0cac7f2c2af0519141628281da9fc70f647bf4fe18e721aaa7efcecd03b93f7603e809e9fb70c9c16d4fd985062b927ebc3490ba53f5676681da9fa710a45da4fd1800a1adc7434fcf847e153a29ac53509c12576016895c9f9b00bc0dc4f6b804a3daa782cf050bb93f2e34383a09f9314c412280909f3b00747ce8e9080cb07ac0324fad9f5a1b5a7e3ce8b03513f162dd832f0bd93f0e2df85b905fe174a7e0c3050ba53efe15885a09f7b3ef4038429390b60a46149834305213ef618381f686bb3e741ae4fbb84fa26fa7dccd25040e2d3a052c0a500dd3ede7ce83589f6b10342a74fb3801e27627d8c30b0b7918be317868a8c530d6403286290d813a961b783d71d4a0e7a7d7c237042d3eb630981da8d670aa43594f4f83863d3a282c39f0a3e14127d5c663067d3ea6103802b03753e9e01983689f4b1b7c3584fa388ea16827d0c6a30d553e7e1a784da9f3b1adc0024f7b9d02076a7bbc1e903593dd610381da9ee718fc3044f6d8042183a7b5c00f0c013d8616b8f609ecf105405d4f6185b20d32393c7270e72170a7afc09700c93d760f48f569eb700c41b44e91875e10ac7484f5783963d3e00881a89e67189c3454f318612174a797c1fd03b53cb618e8f6c9e3317e4787ce8306d13be6060816102a11d1e1da839e8e7714cc2428f7a8e6b00fc05d4733845e3d6a395c3151e1d1ca62f88f2c8e4b17c4797471f8be63d3a388c2ad1e311c2e2558f568e0b06547ae47038bea3dd2380c5f31ebd1bfe0cb8f6a8de717c47b946ed8be63cc235ac2b31df116662f985988b2f17cc2cb415d832a05720adc19502b5055e0ca815682b306540ac45db8bde176a2eec5ef0bb9175e2f785d68bb317bc2ec40998332026204dc199013516562f985948b8317c42e040a18332028204ec199013914e62fa85388a7f17d429f4117832e045a089c197022504460cb8110822b065c08a45c38be2170a2e2c5f10b8914ee2fa853a8cb31ad432c46a78dfe1bb2331c6ff0cc5180635386008c531a9c31446238d4e188a313c6f30c4d188637986208dbf1c7c36f46db8e3e1b6a348c71f0d211a3e38f868e8dd71cac37546e58e561b92378c73b0de11a8e39d86a28ddf1d1c377464f8e22193a37dc7250e151be639a87048c3f1cd430f46f78e661c0a268c70109a11ac637d84d08d5f1be426846118dee134219fc6b1067d17fe357833e800b17fc00246018c2200122fcc601000905e60c9817882f7064c0bd417d832605f20bbc19302ed027e0cc809e82ff064c0bf45d18bf217422fec1a11eed171e17885c68bf706647b045f78bea3cca1afc47906bd154e1598f22833b0acc77d40bd8342) (ReplayFast.packedGroup 6 0x10941b283a2972347345c851d7893216fa8eaccc10ab6332284bc05507b6429c84b51d38ab637528e8cc2b017e2f1a8e7cc2b018631f28e6c0c1017e2fea8e5c327031547268e48dd49f8f07147e34c2f985e030c64051c98ab6373274dc3db1d35471e63e80c1178d44ae2b4912aa38b0eb47ca51c3818630ea8d8d1b11841470661d80bf17a931be5d780c118dd46fe2e985baa37b15a47034be3989602fc5f1517b8aba45ea649cc930186311a8ddc4bb216545660299158a373157462851b797be02fc6234c4d97be03046494be597ca02fc62651b58aba3632372c55d1c7110ce37284328d8b00c43629118a36715a48c051b1817e2ef2313c6270cdd46be2b48e38a35b15a45f4517ba2f6325a8d5cc2d017e2f228d4c0170092079c7445109a2123a24345824d03b9469e61680c318fd2ff605f8c5097272e4c06080bf17f92e4e5c480c317253abe1eb8eaea34b40340e291a38ce6199c8b54f4b9e962f228d0c5e10b7d467e2b4919d8ab636e28cdc1c512a542460e29091202546661328df2a32f15a48cac55b1ad1463e2ad918f1869464e60e80c318e546462ad8aa4958b156c562518f8186321a8c6c5fd0089460e2159182a3171574557464b8c961d0a8c4c25b14b5461e12e825b178146163778492a30710a45e04f4b8012001c7a58c7ea30315746ca517f83d237728bec495075145ee0608be8a17b42f4040517980362f0a5eccbd90036335285ec09502aa42f28bbc01f003a2ea28bac55d1c1d44be8978e0ea2e7157463f51719cb637842ac8de49cb715742b38e5aa2df15745f4516d892a067a67ac56719e945ae00d825b03553af60f4805305923af28b4c0271f6d459e3458928a2cb07a4494511f87ae447a804c02d20113dde00d825b1eed403613d900ca2c7028c02250a7805a429a89bc55b226d4586051806ea2bf15a42ad8deaa2bb2e6c05f8c04a2b7156c5e84b919706030c5c85159859207728abc55b0ad2321a8a3d14718c9455664280c31865454e0e28ebaa2a330bc05f8bcaa29f304c05f8baaa29b02fc5e7514b979a02fc61851498ab615a45045147818630128a2c56713dd330e66181c9193d450e2b389dca28327ec2ae8a12a27f1574515513d8aba2ea289dc5611b7544e60138366a26f2f4405f8c34a26b15a459d51339c4615746df51318ad2371a897c55d1b613d0600f842b04b63d027e6ced11f9944b6660912b8aba33a2894cb3f224f15745b451258ab615a45a351238ab63872672c55b19c92f862ad8be0a1df015424690ef212d288e2ad8a22a1d3111c8744ff59fea407a7aece8b1eb9448611b82de9fab00bc7ea511f83fa3a3a1b5c44700620daa7eac2091fa93f2e2468e9100aa0ebc7e586baa23b10ac00e911b86b63cd488cc4471eb52d5e5ab855b169d445e2408122a22b05ac037511382c2038a888c3af1f6d3d9e0378f6700e9443e18081f6a21b09ac18180e2a217188433751098062183a883c2f904d543a601890e8a1cb0c8c16f50e1a1c24392882c2fd02d5440e84d82e095ff0cbc2994afb8bc216e257cc3310a652b9657d8aff07b22be256ecae515c60b2456e510180e20c1c03950ff8662063a87ecb4504ba2de287bd0f715b6096c5a350fb866617aa87cc5d31de616ea0f9c1f303e20b7a87bc25d04ca2b5287ac5e10b1d43ce24683a0a1e3082480950ef80aa1802876c47701c90f8e1f183c1074d43ae086803a9d67123402a8eb2a1d3015478c4f899f120d6a873c1c31d9d439656b843116d1438e11c8214a1c310a42158adaa1ab0eb47db46b3832e1aca7a9c1971ea53d660cc8f589e43065c7904629809618a2843c051210d18be027862e9ffb00bc7fe406580920192675c4af19d51cce2f987328e5712dc39550d1861e4342862c199218907ee00f81faa08f0b94823471f832e1c7a867c23121a9431e11290ce92a7005c4a94047801a011a824c2a12091057617a815c8e0b17c438250c188de431a844c40721810756258908883a707541a581d2804300b4010496989ea25a24f0c46f13c140ce2779032a06f13bc81b50df806606da379c4b10de542a618390a8a1bb0cd42f450db866a063a780c47f1e0140e615e90388b1311d42c4506b865241aa7f5c4811fd543662a084eca1af0d141a5828aa1ab101c04e8f632181434e1198214a1a30b9414b85fea19f147c29e50cd846a432e1958214a1930d2c1a48268a18f0aa42cb50c585ce08a47cc4f5388de0aa47a94f598462101c7ac50c389de1504297509387da424a860c2310a751ace23786b2a17f13cc1e383a8a17b078403750bb9d9a3fda85cc4a30b56124a790c2a908de3c82816c4c5205916663938598a16f13e426d50b59f361a6e34d8284a1671abc375844ca163185c2ff4f75a14a00cc36583669a0715746814b9d973a2ea42158cd4973b10a42168b9c92a7079c0d44929809e3dd2466c1950332064c01f88cc9247254c49481c51245254e0e181cb12a542be1068522a15b11ac2b68594a15704fc0b650a980da05ba853c04d0c01429601986008c570f74107862aa147102c1b74ebd9d7a0772850c30104d1427e000817301e54276184823303e918be31781dea1370ea4204819e9fa3015c7e8509983963d5c27086f90cd1425e36b83a2a12b07e44074fc389f23f0a849c4f7033d3e160f68f8492d3))) (q (q (ReplayFast.packedGroup 6 0x31542b280070012136c2ad8e5b09e237fa72dc0c518aa37ca279ce5b09e213cc6ec4e5b9bea13e46e84e53891a3a7a71ec241017537ee64180c1179932065e580c1190137be00e90609adb0ab41464d33866a17b2690c60d1d6934363068fa89a1709f475a4d058056415a64fc0251f15324e0eb81ac98ab31545b48c8b8ad2396a62ac569018a15747294c39859a369a5b4c009000e3bda5a5c02b0596013c908496f8366077a369cc1b0ac6304a366cd1f0ac23452343c5630c0514161328de0818b1414003800909b613e4062821a87d708f488740c58a0a001c00484db09f21a1c62a86d30d0e1414062801f03d2459c366805312de1564167856503ba1a2c341860f0cce00bc01281a9038a376c5a583eb16d12d2e7998381138125be3668053018a1b4c00f81e90a0a001c00484db09f213dc4b7802f1faa3f1c3078e670cde0e047a78a3a92df0314369801f03d2459c3438505000e002426d84f918722d2c1f58f328d9b1a1c36685590aca3782366c6d30a0a1a1c36680c5003e07a4003800909b613e427b802f22ce37ec4b78b4b04120fac848836f1bde11cc9224c778aca358262acd6d1ac11b4e34386d30aca3452369c5050d0e001c00484db09f23482366c0070012136c27c8fd118a91a1e2b492290a09180e2ae8d548a0b1a1c3018dcd0d0e180c28280c5003e444402a92331d82184c3668d6103d206c60d481b103b51b363018d150d0f14143438c6f018a07a42828053003e1b3463b8fd50c061a1c00480070da63f7a63bc0c50d9a141430186870aca47442158c772492331c6ec4c77818a007c34586bf06b531be2ad8d8c8d9b14143018d130d0f031475086cd075e4782301c5690a0a031400f86031b0a3af48e6805304b61a2c8db86bf0c1e00bc91a46038ad2158c28280c5003e3a949198613239a180c91e8c2108ae365a301c505018a007c9198613239a3432282c5050c061a1c6e683af018a007c8d3802f1f6e015c6b046878c06474c28286030d0e00bc2ad80c5003e0ebc8f88fb68d0f15940628009000e322c5c891cf1dbe3a448aa91930d7607a402b82091ef5180e282868704f600bc2b48567018a00240038c6f189a38f476f8d851c6e3ddc10486030cd131be01780c5003e0ebc7db805704f615a491291a51b1e0e044fa81c31f9a45aa343c569192615a45c980c523fe31da282cc6f1a2634548968e910d761bec3438e810aca0ebc0628c9f1a0a07a402b850498df03142b48d3318de342c8ffcf7723fe19ba924c20903d2014c0ed52338d8248ca917c27f245d491e00480071dbd48ee02b91928d4f1a9c2274fdf80a6344c6ec802f059e3f7a8f5cc1d017e2ee256acad501822bda07bc04d005205cc07b8608a2cf013c8b35075a0ea16328a6d14d1865478e5e780c1190903de31f80f693bb0b2c4ee512d975603046364c9f8012001c64f856909b613d46904c9f8ad2346a062c0c5225a15a464f51478bbe44ae0bf90b78c361d427e8c565191730e40618c8a95a72b4c05f8ae29adb15946b64ce58012001c2b4855b0aca136c27c8dfe998f002400386d39dbe374a09ac55b23d6321a062d12d216e0314896912b198e0024003856509b613d466640c599ca44b4062856922b90316672912d018a15a463280c1173503168968569197e44b475086d70c261b4c32786cf12d63b0c01791110032015491d848d025200bc07480c519562734538820903b604d40db81e1160a06f405191e3008933969238ce5225a15a48a3802f0856007465f8fd1195533966729247a25a42de2b485650012001c85b8ccc99cb44b4215801d243a339291dc013247532665f380bf189d31568d38009000e159c26d84f91932030c62a524586f20b82921c6e51b9949062b185671ce12df62b38b7ca47f322c2ac8c86a47b00bc888523b8046444263bcc772473030c610523780ae014459650618046418291acd3324670ebc1ac52318012001c26d522f97fe09ec638522d85920b3465d522ba446489a73fc02f1cfd48a6004800709b613e472d52279bc6155c6f05225977a030463b4e7f859209ec73f455f9bf2157c6fd4f87805e09ec7c352238ac6157472c4c41988202fc5ed4c8f9882030c64752218ac2372290fd1dd1b7d337612f8cdca43b123402a83af1d2d486e2b08b48a433156c68e51f9838a00ac8fc51678056459a752c055075e3a9290bc3330a5617aa90ac5631b2d484e02982c9005648467668ed2a35f15748d7520f85062f4a906c55d163d482e722855d1ba1387670e855d1b7948262ae8d80a40f36542ae8d609c471574711520587960b828e2c1e903b541360f091c49d2741347498e86a40710c45de520180aa014c6c451ff875e47da8fec3ad203d47ee02691f98c1a402a888c055222147de35f901ea3eb125485f51f398e603045dc51f180ae35a28f7c34503ed47b61039012a3d703045e851e9893216f28f3c56923a544c62ad9130a3cb183480951678c1e459a85ec3090b7504d601781731252081c85e8134a3c7034c03751e18d6e407a8efc0a300e13f1e0178fc6a3bb156c6e34e7b859239ea832c2150a61066e0cd9064a3b709ec75a51d9859a360a8e6c1e922b141d62c8832f0bd5419683a83eb20c93a8602a848d1d4143ce2ad8df28d7b015487943658d761b0435e86870dc610ac02a848d0c02) (ReplayFast.packedGroup 6 0x2043c581ee8f971a040a181ef032e1f2c1a482fd219605023e5c0810f261a040a180af065a07bc0cb81910f960b7c06a8133046e08d402247938d02050c057808103de0d2c156918d0f961e4a0b3cfd302cd1f2e09e8fec8f2701143c5c0870f0f065c0a0c0d5026704cc0a0800a8f03232446381d711951a060a180af01020cb40c883070d1e07361a581f4828702041968142830f07343408730815f020419680af02870abc069c0fb051502be040832d032e066405780a30eaa1d4c00581010276062a057c081065a064406980af02860b7c0b2818c828707bc04080d3015e257c034832d032e050c09d80d5030e002c10a8132830f3c5c0a04143815e0cb40f78197030e040486580d5026625040a0c78503ae1e22099c78703ae1e2a06ac7910f26002a069c081065a07bc0cb8191033225c402288c7219a23240eb895f119502060cb80d30326066446280d500d223c405180810f021dfc0a0897511ed03560c9819701a61e043bf808103de035407c88f10266058c17e830311ee23d40eb88f30f96050c47747cb9e721c42099c08101a6064c0cb87810efe050404080d30326065c3c0877f0266054c060816e81ab06640c9819701a623140f7823d046e23c447981d711ee02040c9819701a61e043bf814081a700fc06a80d30f951f5619591208eb708f40fa4143834624ec4a6825f129d04ce0a1800a81ab02041578199032600fc3ac875b1e72445a040c1990326020406a87d5026623540518fbf11a5235606a87d502d204ce0c980d302661f2c183823d00d207d23eac0d50102065c0cc8193118a23c403480a901f30c1c0fa40d58102065c0cc819301f20c0c31e877f0f02231405180d502cd18f61818fd481f302040cb8199032618f405188c50f960abc07c80d3222d18f631e82af02d205b408c834105151f2e0cc81930eb23dca31ec193032e07bc4ab88f703ae23cc47a87810efe05a475b871112fa23ba040c973007e0202099c7c90f96002a079c7d30faa002a040d0e502d243940cc819320aa234c4b981ef04e2046406c8081219a23540eb8fed11b102060c9819911ae234c0cb819511a2068c4a4892d1286014c01480f3213e18f4771864d0102075c09950e58332064c3ad875912e643940cc819320aa234c0f79115220a0d041a488d903ae085446a505592e60c1c82a819903261d6c3ac816b21cb034c0054973832e06640c988c512e64156183806902d925ce0cc8193032e23140f788f112ae23dc0eb897311e53f4611b821492fb068c4a482c9129925ee17e82da92eb07bc0cb819312ea075c47949758332064c0cb88c512e708dc8654941814625024b8c045055a1a3a4a0c32d1d92061a079c02901e524fe20d8fd0927b24f44b8893f086225f249ec941127a10b44b94941885210ac4a0494592ea2514223897a9ee71d6c0054ec98202002a347c30705be08ec347495f827a255e17e8ef28d1f08f402240f39ee603ca2bbc01f0bf1138e2ad895e83df255c2ae895e80b700cc0e2801f1fea415487283671e6e100c36186cb0cce1bdc76481ab09c606e40db82ed053a11ac2b88f7500b607bc39685770b2907be115868f0e3a07bc1048702a1cb3fd42809054a18f0c740be4ec585564392686c02b1a1937be10481b68c43188435f803b06b6043421380e4993f327c0e48ec51bdd3f4e0b680e09f9f00440e181ab1a533b4486f4d2381ba048a541cd351a460ee45414d258a1a3f3a5d6cfd31a4a34a42168bac9fa7431c7e98baea18f10c42158d3aa0c311cc22e4fdf85ca3f7a82bc41b0aa13f8e2be8c109fbf0a7c7cd4fd581b205aa7e8c245017107ee00e861d038607ec01d4fcd865608e416f4afb89ea2bea7e5c887212a13fc4414fc782c201c27cec32d05193e2e84d8f249eb309bc16e8327029d35d6182826a9a0f35d41078d069e5b10a49014f0f840e083c6b34e9b82e2021274cc4c31e593a460288e9a9cf317d47ac4629803218a2315c0510c55157e920855e97b345dc5ec4e5ba386323227bc3ff218d0f8e27b83e29b1b05840a64ce5856a09aa663c2fb05b532fe030803887d30fa41b744f39d163d3a1b2c25d1b1904d62b48135231e15942b4836519ca396c7488e79003a10ac90e8cc7197e014c2798d129cf315a409a8f0f19ca15a409a8e9100a6396c73c85649d23396c67283650ad204d48f58d5f003a3a4272dcce506ca15a409a8e5b1d323f2c6de44f380663b3492443658ad204d42b28f8b1f3a13cc00e836489e7169c004800709e6136a1b2c36508560d6a7cec009000e3bdc8a54e798012001c8e8914f091a429476f86d71cf24532787c01f003a457274ccc29017e2f121abc0331d060d9a09ac5691d3200741ab81349d330d5c2b48ce51f16111c0188565246213d474c91c723e6478c02b8fe29d333e2c2b2923109e213d4018844719ca156c2b48dd523e23dfc7ce83d91be11b8627c917c8d8b13e48b643578aca48c427c86c500023e2c22385690ab63754370835722323a6435e46c59f1643a42ad8f8b24623c3c02986c49e1f159427c8d8c8dc312342128f0f0dc13ede2ad8d9c9f17156c2b48e5b1b8d3dee35082d49d7b071433e4dff88e21642079c193032e03ca2b2c5650ad237fa748c3651d213ab633d900a9d4b156c62f4e9f805643ba733cead0bf137fe2ad8dfe9cb7)) (q (ReplayFast.packedGroup 6 0x6bc3c44ccf8346333a85bc17b216e176a8aac5f5045e3e6a8a7c4bf098a22b289ec57105461652896c0d904d1395e2b48e56873f07a41cf5121820e446e1918fe4a22f111c72b494f800e09bc192894ea22709ec41250e3a1c614b22efd0b70bbd440e8d181b8a1df0abc197828ca1cb35ac2ae8daaa17708d410a50ad8b62144284fc3cd06c12bfe00384d9020e042c7f382af01260a3457f8b7a9fcf001c0838fe702154266136825b0fdd42160e18011118d417e0f380172175416661b856918a5415601a80370fde18ce27581d2880b1014256809d0b8a1ce4319505180e2058424c4ffb806a070c0e987ee9fc70344067877a9fab22f44508571109d333e89e8b9a999b001c084889f11321e6442c80ef1fc5099e133818c998b0bfc16e4c6384be3312532cc6314c931ae5d281eb14990a3e1478c6a973b2e746678ce908622e82635cccd245a31aa7b5c1f905f63daa332c66502b53f4e29385ea9f9b09945284fbf89f607b41da90949f17124416788709ee7007c7434f6b80e208f40fb4f2d84ca35a25ddcf2d1ade10b45dd4f5980c62a4a7a8d1831aed1c9623682a90ada1c9279cc23b1e4b0bec0fa4f1b806a074a5e5cbcb04b609946f54bcb97da09745e54117819e045a285c3090a1608fc0fb4bef97de096c8cc4bef979a09745f74f0d800e3d62783c4d90a2e01d45504ed387fa0e6c1f04ecf8466085a766c00701ce2ed2764c25d107d3b1602181d299fb15a44f84c67900613fc3ff45458a8a14c2631c05918ce369c0f58c62955336d41d88dd0951729a455482c914d929a616782cb14d129ce53981e915160ebc5474a7394e60ebc53b4cbb95420b245494a8190d222242d4897d150207b40f58cba92fb39f44be8cfc9d6f2a84753c567159d3a160e285988caf0cfc32b815a95032a040f48a969cfb2b3c55082cb1525319e6d38c669ceb21dc43a856d10d9369e6d381ed03ce31e26d3ca6b03d2299a6bac81500c621f26b9c05d00be203a691c4d91a4607e2219c4b3083a119421986ae9a47144411f81f499a3022429383f498cb12d458bc3fd015d0fae03883eb00e92abe557855b1555274e15b826a92ff25fc0f38d89076235ca4bfccd1076233824bec1e71b4d25c65c68bb504f62f4205bc47308f2001c40b847f06fe120440e81d30f0a1fa44b980b72076164440589710afa03bc26f89c72132304205bc4810f0a11fc40e82a906fe0dbc23c881508c6134c00382ab12ea03a4083832d051a15d405b875f006e0454324872f215a35d440f40b7800e02240c680bb016e0d24889826892eb0a44145832f0b1925ce0e987e90f0a207440a8007101203942b880cf12822ea40e58bec92e312043c2847f103a205c003903b0b22202c2be80ef18b1252e4f28a3304fa280a040c4dd0102248c4a581c91241259e15384df0b2d258e118809e92bf428c17049578302041a4a7c14f05fa0b724a6c0bf0232041a4a4ce4504ba33824a1c30b02d525064a089cd13b2097c4d549419282282413289ae9283097412d89b8927728c44e9825d14051c0627a91a08c0f181c0ee4133826603543808874826724b409981d70e022072496c7890e0220da47bc4f9033523d6009911a91e73b1c86f47d58816105c4b441a183421f5221ac1a1086923c60d08fcc91df06847c548ed8342440a475c1a120a123a60d08ec48d1f068434748e7834248120f9c1a103e523960d0908491c7068482f48e18342416246fc1a112cd23760d08f1a91b3068478646b583421ad246bc1a11e490d360d0834c85c3068417042df83420b7a313c5ef06363d42023c627008d23562238f7e91a73b340ef48cd87623aaa465c207100d23261ed8f748e8f012c3a348c78066183486f48c587ba394a461c2071cfa3b4a34fc69f05091df63be8ed28f97007c0d54781884e39d20d0c7810342258a3c9c01103863a323c5c4291d9d1e1e26f87008f0315742b4897e8efb26047d4475586a23b7a39ecf6b0dad1a0675381da8ce3081c84846119d0a10c433844f3804a13ca267c14f05b5133610390de899708241ec839e886b10d417044c788fa348a19ccb19163a0f6458b428f859e0b2c6324267865a04240c441cd898217bc118851b1e0d0646084818a829316442f44147856a036409141438b664372069c2970492099a057c39b094218443788492810302bc15780d301022334057413b899e0cf419c84c70a3614f47fd85dc820303ec0c740d3865a034a057c081032e06540c988dd065a02bc0c78081032a065c0c988dd0ef61df476440af832a065c040877b032623743be8ec9032a065c04081991186064c46e808711c207bc05788df03ae2394196877b0efa002c0a3818a815f06540cb81990102230c05180af068e0732057c195032e02040c988dd065a066446180a903220b7c18088e305f6239418488eb01461dec3be84cd09960cec19c84c7051e15d40fc800b09f6062c0a488e70b56171439b873d0e8a18542ed904511da161c474408181020cb40578143020204ec0b68167868e0a2a0a1c081065a059c181819105560b7c34087d5047a07bc4af81430f0d1a060f7808112be0cb4181819105560b7c0a1819703321a3c02282350f01059e0a180af01020cb43c987cb0d02059c0c0828a8d031f2c0a1819703320bf434087550ea6002a340c6810286) (ReplayFast.packedGroup 6 0x28aa776ceed169d495685188d6a4a70cd40c5491d897a24728d1c4bd23451bfe37f8313097e03b4320865b02f5494612182ad05bd493e2f084f50a5d18de0cb84ab019618da926c08921b5061e26f818712cd451e262807f0a42451a925c2b9039d056606584ab02b131a618c84c302fd29b619985e894d3096c12f8c6894cf299c5348a6ca48b144484e85149e93422c7a49082a48311cc170523d8646238291ad0831ec6258a919c1950962400437944e9848613a48314da78a12172a2cdc59b05c12996189817c923b15e42ed49039b4e299247fc0790446027a252c4a5120623f424f88fe920712842538902894b12ac25784a5123944f6235913ca167107425990b2a4630af42418eeea45b0c9c0c7522981f6062a90ec52b043148467ca830700e1470e24182bd0b41468e2c185daa2bb100c29d5055832e11bc30c4d7d874e125a546c5851f45258e203896294eb29d482a8d7d03da2a3253accdb14ea07ac657505583d2079c55841178542045a1d2cf11074a144c27884969e231024788502781da045259bc20f04122cda7f9c5411fe53eee1ec82091d45071e8ff81c69387270c4e64d4f9a260714731825d1bd1344e6a7825d1a351b363668fbb138d332611782271035147641588910a3a225a43bc4d9033e223c8d1906c8283001c0a046cd93860a0c505459f90ae06bc41543b3a2ba1e3a15bc2e505e221da158c529042d071e8e782b7057a071c366878d20aa10643b141c7857a0adc15d893b038e1e34158883d09a60fec1d9800709b20d2c1a18419082e1d8c425822d1992085c541852d09ba167c2c28109108e03bc4dd4cc98ec6210c4118091035e01f44cb4a8386960d0c78b821700ee1464813493b88320112366c3b309b20ac415e83470686189c49d92111e2e10642088417011e14b490e859d07061b340e1824b1996155c66446cd950609243664a8389b20e9c5418037234a1d9c3b491c305b6052c689839b0ee12a0e26c83a7000e1e5c06a879505b6052c0a1813d15061e728e1c5d509b20e9c8d287670ed2470c16d8143027a2a0e1cd851100e22a0a90ec419057a0ac41d9862709a6001c1a383430b3e2e8c3ea824905ba1d9c01b80d4a42324ec902c4d9216b105c298493b857a0ac415d83b30c4e0d2c1a1821704b224ec77a8d411746106404890b524071e2401b8760a16b08349064d419a82072c651493b857a0aec1d9834b0686085c158862704b213642ce85ed083210441bc8091074e24ec8d287790ec241b4290855d1a9d24ee01b87970f12248603e83388c4f1e3c01b84190ec909668ae81af006e10643b041c78766001c15882bd06960d0c31382590212480c10b90b5127616742f68921035e071a49dc627127627344dd81c504f6272c1048824a407001c15e82b104b2042431382b71282039426983b3068e0d0c901859f127627344dd85930bc2071413d82dd13ba214a901c4d313b30e0c21b425993b248140e3c3b305620af41a58343038e096441d9203042d481626985850b3e0de422c49d98c4e134c1d9834303fa06bc49085850b3e19fc2f649218562071c433467f89b2151c2984627a40a277a12cc867000e0d1c1a189cd240a09240d7827b10f220ec4dd82db1e2e060408241c79282031c1d984d905620af414a834b068619fc49d89cd240a07140e3892113b2272c12c8627216a105c29646278a32085c1048789104a09ec3138645022148164f5825d139119fe2f783b305620af414a834b068613749018217216a481441588570f2e0c5c11081af032e277c4f582590cfd4816290851b09ca20d2901c4d90a8e14b285ac9d7216a281a8ffc47f08160b8287ec41905c142d612e8a3887670aec15e8783032e0adc3f782b10fe20a541a3834b0686473c20587f7076615d420c8411082e1d743fa87ff046217d436e85850ff645f423490fd0fe6092418782e5216943f616d82dd0b6e04a42d38c650ff91b763ff875d0fee1364402852d0a36085c3f5809100fa43f458643b385760af48e7840b0fee11fc15b87ef05621fc41a583430b3e0ecc10b85ed0fd6201429087eb0fee136420c841106f21d7404883a700fa41b458e827d16f50ece1d984dd0f06065c3f8800709b20d1c1a1851906f2151c298845f0ffe3c5c08285f5083206043ae82db0462420c3f9871d21a10ece26e87f707f61e0c0cb87f1000e13641a181090ff645f425d8469239a160c40285ed0a32151c29887ff1e2e17d420c841100ee1d743fa823121061c5c39086dd0c7218641f083b3013947c613e91e19852111461651cf88fe0b828e6cc371822097462f51c78fea1ffc3ae84d900e61fa428a80610a0226324e1c27f04f627b24ddc9bb138526f68e3894b137726ec0e289bca38f2e8c8e38c011833072c60c51c78386330a8e1c7650ef21dc4124906b0ecd469620c876a9987072413e8cf29747330c0e181cb1a2d2e5e5cb81c917452a064078a81110d468e42f8849049221c24e7c1c5139d42e61cd90b8935b07144d649cda3462732069c2e501a5055e177815693df3bd416589eea347277c0e28a0293bb272c4ee89cca34304ac5fd51998fd6068c403518d84f609f45c75183802242428bec7f101de1fea8bbd17710b603ac3ee517781da03bc3e849a9838626a28b6c0cf01921ee260bcc151836111460b515d8f06)))) (q (q (q (ReplayFast.packedGroup 6 0x15d42d3828b01d203740408193229e04ec1af85ef06424a143a787450cc605fc03b89b1043241a48a3830b05be087421f8fdd10d63f7c3fb443f904e3f7c3f5435f8aea21e444b88510f8a201418982e506160a7c0ad850b11e2208441d809320ce01fc0eb8b0282b7225c0c989691176455432d817f00ee01fc10c883a82770204801858d038e164c2d3815b10f2225c3e2830b05be494411d823512d21474410883b012601fc09d415ba29e164c0e3828b01d215d46318321250a04a43a6874f0e3a198c0bf8077219a41a4185894305be49444a6821d048214740e984dd0ba613ec29c877300f62242040c58d2006274c0e385930aea001c2d380f30fba1f9c3d387d90f9e0c5425e830b0bb60b7c3a280810f8e494411d8235048225a43e480930a3a1f343ac807d0277075c5994081843a17bc18a8fdf0332020409d8759048a1f8206ec0070b2616340e3828b020e03a480185b513a615d42d38155032a10fc2f7928d097a056c1af80f3062a176c3a687450c2e132406e80e686bf15d42d38321250a04ac3a7886b0cc63f740bf882700ee26c410c40dd8906071c2d280dd1e0213943e787c70fc208bc7ef415b8b4e15d4074928d097a001c083836f0b1a164c63180f305d20c542ed87490e9a3b7430b84c9018e25340ad84af09561f5c1af87da89931f6481e8feb006a00fc3e38759011e100411689b10432027c03e87cc887f400c2da85930b1a071c14580e9000e041c24188ad0fce21e425f831305d204ac94884c908ca423c45180c70b4a40f41c5843ea52316d443c812b0626169c17485930b1a071c14580e9115a12fc0bd865d0d460b4c32f86eb0aea15a4226528d8fba21bc0958c62a16f05144bd500389b216340038593038e16ec191828b020e120c46e928c98c7453c19090b697df140428188b8974b2fbc5d28c6319f1147628e90030a42147c45d528f8eb21de47ee91a4a51b13642c681c70b76164c19180070516041c241928d06c2169421d838308694a362c684d90b76164c19181c7051616e40038107090610dc94682d71eb61262946c483038e1694003826b05b6051417080e7071a40f2945c3a709312a9640288a310422a94428528987ce0b82943c4ad095e1f0a90dc5f50be622da5c0c333064a16ea5bfc3270296063229fc22f0a7d26a65c089a916fd44ae28f807d15b12e5e1ff853e91a3064c0cc88d0970f0c8c14649ab93562e1c5cb50c182e211048bb80f10f1d41a63e287ad1fba1eda2ecc4c5225617627fbc47f07213eee2b4921a9edb3c3c4164f5788920a0c42d4c49988a31241ed8aee9e9b112c2b18dbe975f2ebc5de8be717b63eec5ef4b0ba18211bc7a6811283d728f40f58b0a87870f0c23c8360949b2a3c12f825d14993b5e2c39068993f0d842058434898f0ad426346f780661bda61ec27b193d24a6103892900563b5a607c2350656085a5d8c5910bc60a2a5c7c16100dd1bde6f789811fed18762b48b2c807300440e48027088e446433e86c3050209d430e86670dee00e47ab81ab09c208a42fd82ed21612e260088f6c970f070c0e58bb0970b33a412f8cc08b8f2e1c2e38b8e923f247c5c68c3d0856314248fc90b171210c461d491b83962f2a48ccc0f180a097c5bf490b885a10a45c249058112063a480c90112220b9c48c490185ea0bc4175890a8c97192c48a82ed1235192e17a82f11219171e2228b88822f045c32585c691f71c1417780d111f60a847aa48cf8332065446747058ae6034438248fd920a23f425484ab120123f648288fd0962247a482c4a7095a12bc482518984b6099461a49d3860a274a8a3c85110861f3c7ee8822a0cf46640d187c91042204c7eec31d228d032e06480cb1089090e12181d0970746345c143ab89b2419c1d5411788da045a4d6c221006e3f724d5c9b5135a26aa782c5ef1e090af624182bd0b4532960e181c513ed27ae65289eb0396350a7a8c209041e2b8a731ccad1a8227a2656c1c3038a28ba5f5ccb1196e10a46564a399cc62fac2168e4c936f28444db843114712eee5dd8f511b292e865e48bd108522f0a53ccba117d209745e44a6f8346250453c81c914dd2a960d18b9c951f29fc8c48aa494ef2a3c55b81e914ed40ae2f7831520563f7a942c3210bb53d6e8ff83a69e6b134c22d435986b23cd47ad5283838a3caa940c3290bd549fe0b080e0a4fb4324474527b86860d1c16e5279881610640475097891a425a93bc119020949d6851903b05c118ee2fc863b01e926c627a89690a6608e4865498b8006000413d82c90ce9261e1cb80bb003b105428a40199efa3abc7c04015802a007400c8013130d005600a89b1001a294a00ac015001e262a939cb630ab62d726bbcd770ab635ba938c4d307e549be364895ca0bb014482e526d85ca092482386a305a549ae5d681c3173949a611382ed067d405604e901514c9499e14d80ef02254996096815aa0930c9447048e985f223a2329c0c905de4124329815aa4c71024170526186a2136a6ffc47b1bfd497e1a0834904290e4e11a8393039d3fde1048ff6a4bb0aac146834104d5442e88580388c47071c14385908077188c01d4c9d8ac6157464e4f2b9e5606aa92dc04508320e42886d10d01c94966181826aa4af053c91681509e870d241a5826a9d97070c7a14a2b875e3b2a4e8c9d104ba) (ReplayFast.packedGroup 6 0x42c08382af170e0a341a291c324ba0c546608de103fe25345e4826510a215e442641ff9a2a33040e78a0103fe070c40241ff8af221d441b8801109a08240ff902a862b0954140811f088a3582144c445089630b208fc28104aa00f4040811f05220c54226843f05124304264c561185911362bc857d10cd10fe45f858310c50c561488c29087e430443385792386218a08fc28104aa020400384d91fce042c08382af170e16fc2428315023e20ec2bc91c3106d047e6888d5d09b208241038dc5167614cc1f383d707da0b846de811d023e015c1d18bc50e7a27f221fcc2905063442149c007087d0a0645682550102001c1498281087f1204083435f80a2013c6af43219fb22c4a149c35f089a22b412a803d229e02042d38831087e0c845928b13041240b43a7866302fe03a41418292887f00f4418807f00f2223421f876e889b0d7c049808d087f103c170435f915a09540408fe705030a442bf885a84ab00f4040800706be09540858c3722ee1134078879b09020a040b9843f169111f620d852c887f49e4170428181020d7c01e844d000e09540858c3701e245dc3cd914f0b4e22b4942848112be37243a786630e921bc4644908b1bc60a0444c843f1bae1084748428184aa0d7c0408007021630dc8bb803d089a03c43cd914f0b4e22b4942874f0cc6422c03b8d1f1ad6081c4188f1704ea120409182190a3232241408193098e036c423814d0f760bbc46f821d1e0911361af8081000e09540858c37007a216c8608de3088e0c546e4430d9b92111c6f1425581020d7c6b58d1f007a001c26c85a7052203a47f38107055e2e1c14685bb061a1134094805304aa04ac0038107062a37247f380e9199635ac68f914f08fa4a143a7866302fe081c84287ad141625344a1447d800e041c7f38d6b1a3e20ec3e28209040e250c6fc8aff169204741f384d4889b001c1488107055e0a341a0830d170e03a48a78c8918c605ec0a688790cba44b4351885105ca0b4a21fc5a707321254452849f09250d7e040856924450c56240895e84ab21e44138209040e1762126c0df04d900f604085a70fba1f9c12687db04aa0a443e8831b0b06468c3a58645007a0d7c18a877f22ee11a414d9267022a306c60880c70386096c3e387cf05660be4134431581021f9c12687db04aa00f41af87dd0b4e0a443e8831b23461d442c185ef098e1f3c18a82910fa20a5c4a38c1b1822095c7cc8c2503fe078c0df87cd0f921f1c15c9048862b09ec653825d06290d7e3ee82910fa2160c61b91770efe11f44af8dc9088e0d7a01ec7dd0b4e1f9c040825505221f4418d91a30ea2160c12687db0bde001c26c85bb01e610fc8bb877f098e1f3c1728297049225b468f8d6b19963e6410e81e3037e1f243e3850b249600f43f082310eb110fe00380f305221f4461b8c2504920b243e78bff04da037c0a64255849a1f6c3f387dd097a020400384d90b4e03a47f3810b020e1f34157847d063e2e1c2dd80f30b421f8c2bc8467123a1d2c375844d0ad2347c6b5820903ae37e43e4850b0a5d09363f387dd0102001c26c8255049a16fc3ef841d06be4484148435f8fba001c08587d10b06378c69e827b18a509563f387dd0102001c26c85bb0fca09540e38b8702161f442c183150ae6441c3e742558fca1f7400387e30ada15e412a83152236042a18acdfd1aaa0a4462f827b0fa1095600381070efe0a448bb8c5e849b001c3ee84650fce02042d385b501e60c5412687e30af224743a586150c8a44f43e78255020e1dfc148917713c20aa4629842d022509561828ce4849b1f9c00387dd010209542c1824d0fa109564e987cf000e16d407987dd0102095408587d1049230dc6f19177088e1dfc6e48289857a0e049184255800e0204126c2912386041a0d0c465093e17d4859415b8956129c3da4081810247fc2c6413b81b610ea06ec50f00da07e2040c58d2006274c0e385930aea001c26c85a706de02042df819f05fe0c8c16d828b025203a4083848305c204ec299809301ba451c0c9914f18c6225c41d906d063a01fc0bd865b0cc60684402829f02b6142c4109067125e49a20adc29f112e20ec03f831d09b214cc28e815b04ae2c320d0c4d90a660c8c16f821d247a4944410851d05da24dc21f8b0c81bb024c26c853306460b7c0cf836f0fbe1f743f387d90f9e12cc3e680dd20da0c7c29087c7247a494412087c90fc21d64176819900fa073412a8b0c82770684478808f12d2086206ec7d90fce0fec10e84d90a66024c3e6831f0a42176c3a6861708321d6403e809f161a02660e18b1c8103163480189d30b2615d400384d90b4e16d4040830d06820d14144832b0a66024c04c80f30fba1f9c3ec87cf0f9a12f42ed85210e9a1c7406e87c7044240ac0f78935040e255206ec1c703a2137427384f70fc102660e3809909d6074204cd14f0326136429989d301ba22b443c889710a2201441d82e5053e088403f813b1fbe0cfc32d863914ca05fc094812b01da1f143d2816d2462016401a8099007e1de209dc24d126503760c985ef250a1d3c3a2866301ba0d7c03f852102762c3458e8b45107e1fcc12b81bf087f09547cd435f90461fac21f822f044e20d42858806827701fc2908a6516660b245a240dd90d6210c3fb882b04423f7a040d0030b6a16344e981c70b26)) (q (ReplayFast.packedGroup 6 0x248c90d854d044215fc77a820b0b0603b43f187cf0fc2137c68b82571e41160e90d878d0f421e7c26f89671a2e1cc412b8f988aff0824652454d8f9a03b43c444e58586139c07687e30f9a13943f044e78f421e7c3c484e589be32cc677820919410b0e4dd8c010392302a149c7c70f061fac0768293180630341048c0085271fbc400800708f203943fc91890ae22e32113c03d065e001c1458107040b12041704177840a05dc14982e082ef00f4003820502160cbc08382af051a161c2f08177099e089c26482e90586073a264cef503a61fec13acca5139607246594227865e0a342c384cf106209d40e787fb05d2418c1139279098d0ba620b84ec84eb20c413a82c30ff60ba4263854d09d9131e1688207041a3502168c2d10392072c58042e9815a0232168cb0903862c6a161c34910621f7426c9251048208ec453876f011a205c208807910fe1454039850100c2291a13ac831214609c43ee8275037a09043b7808d00f2265c33e899c84eb20c4113854d0a96414a113c7fb1152229c27684df145e08244f24177807a001c102810b065e041c157828d0bc2133c41881770a7208061008203840613945894203840e083468d420185a23bd20bbc03d000e0814085832f020e0abc14685e1099e20c44a68587115203a43ee85a7040209d44378177025204ac3dd89431156496411341779dea05dc136884682ef0c742f9819305460b9416a86a50d42198c7cd820302ed09d645485b324fa22ac113c8470ade461c65b42018fba00f4003820502160cbc08382af051a17842678831063a25342c388a90b4e089c43785b30b6e49f445588a5108e128c178856f0972139c1518200844f00d41fd88a90be61f740c982c106260b2416181d7102e428442382a3044e0b7c10e80b30bfe1dbc30b88fe844f211c454800706120c1c455814d0ade29a45ca42058fba00f42d3822710de0ba426385e30bc20a2c42d8591099203ac3cd848324620b8412782051dea346c13a82171062083458985398156023213acd1b1dea02cc267808d1062083458942058fba03ac3cd8313032609d429c82050166133c046883105a33c3c59242059ace256c4ac821705c620c416882051f4114e629c8217106206bc10382090ff63d945a245398166133c418808d040e13961048b44899f49e410c44c985d200f426385e30516216c2f087dd044e21bc18984c9183a30146098c33041220c410b8ecf046a08dc11c88170ff61dbc45381e903ca0a640e28e788993089c43784c705d200f42f1828b049e216a263c22710de0a4442d824f098e22a426784c9186d133e148885b0fba03ac8e1879a898f0a4442d82e9044e21bc3ee803d000e14e426385b1114a054c2678131245d131e148885b10de22ac2638847049215bc27244c791561f74148885b01d61e6c4378007098e496444c814d0f7615b4095922f190d14e6174822710de1f7401e80070afe16c429c858324b205348d087ba8b0722ac83788468a730a4442d886f0fba001c124884724b205343dd812b0a7115fe148885b10de1f7400388a502a6133c098853997f209f45ff42e98fba089c4378313032600f41a1834b068e0a540e388a90a721e6c2bf884705560acc42d91770b221fec158858305d20b9c17587bb102e22ac0fa80690a16011427689bc8563088411788310562229a2c1c46f0be60cfc3248113018e09b22bfc5390f36071c45485f306960d0c3ee822710de0c4c01e82e50afe0a4415685750bc21fec10b883104423c8426e84df20c6229a2bfc5390f36071c454822710de00f442d91770b22092426785b120de22aa29cc1c71152089c437803d055e0ad442d8591108e092426785b1115615bc61a84e59a3a0a0c6fe44cf90de1f7400388a502a604c46448bfb050631b2113c03d0b6622ac27282270afe45dc3cd84cf038e0ad429c44cf89ca00f42d988ab044e15fc8bb879b220e211c2b9856f113222a423d843720720e2c91842278b0613943ee803d065216dc45284e7097216cc45584a30b4e089c45481c70516216c8bb83190f36095442382f1052e080212ac00705f244b426742278b0613943ee803d065216dc45284e7097216cc45584a30b4e16d442d917706320a743cd822704020b8c17882f7108e44b43dd42018be2064c2e187370e86196c7cc817d043a01dc1008254844f17c40c982b50572211c3fd82f10b861cdc3a1865b1f3205f4110822700ee20c486988168b6b16cc45585f10652064c14890d705160ab42ba85e111d2085c14a82af0ff6211c418879b05e20c741108f1f13c1160e272803d065216dc45285b31156128c2d38ef50b0616d445485c710b6435c14582ad11d20a5415787fb108e1e6c1788cb708de3a122e3cef504e209ec14185911ad516d677a81c70516216c13d8d688b073bd4272803d0b6622ac2bf885b22ee09ec141879b1ad61644241923120720e34170457f8522435c2c388e90a7322a42b7884689cf04a409682db05fa1eea272c4e5186a156c61644e58ad246e212ac2df24be20c201ec2550ac600f226accaf088a32c218acf7b1f350a262228449183d0a061488859107a001c860878f01ca033c2e341ff90ea075c41b411f823e096c12e8bdc823f33745cf408194f22e1412d8a78807b095401e914f0326020400385a70502047c22282891fce) (ReplayFast.packedGroup 6 0x20dc1df859105160ab415782e9100224ec12b43bf984a306c1038aee84ab05e4151817f09b200f42db909b0276160c8518219243a413c624889282f305e40bf803d065204ec2c18177066e09542f6821721ae164219bc08d081e024a151c1790276160c0bb82a3043209568278254854705dc0bc817f09b200f42db909b0b6604ec2c190a307f60a8c20884670be612cc44387d704aa20a425181930bc20c741fc86f500fe21ea151c17708ce17cc0bc817f09b200f42db909b065204ec2c190a3094209542f0859107f20a2c15682af05d224ec12b87c70fee3a643f542558846314a0bcc03d0b6e0ca42d9858302fe0fec0bb80070fbe22c44598193097e17cc2338255110212b426886af0c361854822884905f20b6c094814f02f605e492c831d063201dc1558f1710490956208817e8277160c0bf90a309a60fec0bb803d000e13642d380e90216041c19782af051a17842c38337091216f41df82550be219043ef88b11092064c25f8467208a0a8c2b7872f0e5218643de84a90276226a320c4d307f612cc25186410cb2119c232865d24f2106432882190eea196c83e88368cb3064c25184b30be2134435790b30cb2185432e9045108a10ec06380db0f5e0bdc932465d8946227c426843b05e2031c06d92650f8119063f187cf08ce0bc4822856f0e4d122626c909b065e169c2d984110912103420783f9011a3b3c10b85151fad12262088551082e1904003815309b2426c1fd84190912119c45887e310ea20dc4498885116e04c41cd851f1929122690d8093000e054c24487df111e22bc3b8883320da147c03d85ef8ad22d9a244c09309121f5c3ec87e10eb21f341cd848b8a3e01f45b0448983261224435887b02620c4c25090168913064c2448827105204c4057448983260c7403f86f515ca122c2448b5c877f134c1fd88b3117a17cc23384110fca064c44384a12166228421b843b193e154444a8e9910710cde01e800702160cbc08382af051a161c2c1817f02ee13642d385b10b6e0efc32e833702aa05342f7465d89a6237219bc65d000e042c08382af07f60cdc3f288a10f8622f44438193097e129c92c85f30d5e213c30a913c866f197419b840b0c810cde003810b020e0abc07483fb09b20cdc09485ef8932102c1d34337800e136419b92591df6053428b807512061eaa19bc5ef066e064c19d87e30fb61f3c822856d0e4d19762338465113d190625f84bb0fb10cde2f885ef09a21abc30c861b0c2a1d0419b87e3208a1f3a19bc17b066e0c4c73a85c28bdf12a4256887c877f134c00383bf093204ec0a643bf89a613642f78437077e327c1d345ef89a6136421c840b077e0e9a2c1c03d000e15d42c1810b21de041a2ecc4d90812103428845838aea0a440bf90a302ee00f426c82c305021f442ec8583088a0a242f788570c82023c04984150836029c9228a7503f2202a320cae7040e01ec412876506663f422f7c2911fe2103c412808d040e2b9a2c1c2910fa249e420c840b0b062baa2ecc17f214605dc7ab8f4c8b071d9403d88568587305c1618d31088e34f2161c449089634aa140c27d050647820bfc20502fd089e60b91f120b105fe01e817f044e0df492a4227a39e00f4113817f058613740bb8293000e042c2d382810b6216dc170846308f20e1c1c785830f1e218c42c886510a60aa417584a90b3715b42cc4583982e16d4366829b0b06227c66688a10afa070c2b7878b187d160e2da8f61085209f461f429b986a09f462f428182ee089c149803d02fe0b0c003810b182e473c26e84d90b3623bc0cf83a908f20e1c1c78ff1075a0a042da86cd0bb210743ce88b110660a6c2be81af186e160c60845d9913e33343cc857d053a070c61b858396163d0461f4281982e1f4442f8859050210741298c091876160c4e0459b982e41648f0827d0fa2217c2cd88d71fe20fc429383f308f20e3c276808d05020acc12081ce8b6b314c13e8c2c8b37305c3e8885705c211e41c3838f10b20a0420e82531812311c61d89c10736160e00f8eca8aa3085c10c8237011d0b0e2cd859082ff473c0bb82270526001c0858591058615440e987f10f8e20043c1831908ce15f414e89c7186e309460d8c1102fe190408980c7213105fe25f865b0dce05fc227804f040e42122a8c2270b2205dc149800702161b4c1138591000e042c0bb829320b200d416182270b2205dc1498007021600f42bf91e104fa1f443c788630fe212fc23482a9204e01047b885508aff0dfc92a45518fa21d9483e882506663fc411a808f04290b0e113859102ee0a4c003810b007a06f412b8045058615446088c051806302c13e886309be218412290630a4e14a44128093040e2b7a2a8c00702160a4c12b8591038a31642bf837f0aa115fe92a85519886111462542c3800e089c0858177007a0b0c92a8c1685870dfc60b42579376095c1614293a18245dc3bf422782ee00f4003832f044e0d2c14a81c7055a0aac1578107052215d42f082e1042e001c149838708f20e3c0728551123e21143fc8919231226a22a8c54d0afe2e745d68bbb041226dc0e187c701da1e0a149c463000e1544149820b071211e407284e50a9a15fc5d68bbb041228e40e28b9c8aff1f6c076879889cb247c422889f113a246426f8bca84171394731820b1376095e0e18c188417))) (q (q (ReplayFast.packedGroup 6 0x93627f82f520861c6439c85c10de615bc2b687570ec609343b6453d883614f213bc06114e609da295c0ef044d082e003810902fe20043f887830afa03bc82c417f8586095c0bf820b10c614ac4304583800e04243b787650eba1d4c0778256827700f469980f1027516061198580846f21544418869046e21022a3c54709da08d42c0c40b0cfd03c62a384d309b2168427680f1081608d4298453d89b2103c12a80870a6114e600381430b62054213cc4d90a2a22e43bb888704f2207a268c7b1019a21921f0c84f108220240ae87ae8563215c448886b108608de2fa8147861e49b209dc417000e00f419a828d0276436c08490710252134c2d18d3321460fec2d3921b028e095411b88b70ee6119c0cc82b11fe2434c448881b097610444418c6519d622bc09f87be856313641df423784aa134c2d184d9046e0efc8698411103a1dd426c888500e6145413cc0610a0229d413bcacd088a2ae212ac4d9081e3f442984237851a08dc26f82550afa136420584110a62085486982350fd201cc28a875d0fea01842808acc84ab3b143f84237851a14641fd84d9046e1d94841871b0c2a0efc233821524be434c11a880b0fe2259c135883d0346339c2228cd8846f119c14e857d16e235146cf8597040e1cb438e90830a7a1d8410e8214828f486c003803d21b6042442d88a9028e3b143fd4147853a229c28c83fb09b2137c117853d077e1c6439c8723007a41c419a821521a608dc40b876f028e21bc18790c4828f00f42d385b3027a22ac3dd84ff0de504ee26985a3027600f419a828d1a6614641fd817100ee0f9c25481d105be0b8c25f81fd2102021c0a3825510b622a43fd88a70ede0a7415884df0a56066413c4255a436095429c8863116e1dd42c0827684f33b6c91a827917450a6630b86df0e3a02741f083b5211109de44984d909a210441d3888504ee3bd468f8d3918e2014c1cd82c90c1509de0cc822f053207140e48ccb12c609dc858453987f6178c2c188570a7222422f1c2a70eca1dcc2be84df045e260c6a28f3f1bd9160e20884d9074e160c42a85391105160e0cc84bb08ce0fec267849910be22bc29cc57d0a57137c268cd4519e6070c91a4255a4360fec2d388010fee1ffc3ae84670976066420887f504aa200c26785b10ff9133e76984a11f49051e03b84d30b46428c01e8181099e051c11387f0828f134c12b81471276048c2089059044e058c9088855088a1d943d8805f14b9133e45487fb114e1dbc12b84df006a48d225fc3e709b2024420d853089530f9c254413b807a34cc19a90a309a603a40c590db07ce04ec2d1848905be12a610980ad0121122601e8129066a0a342d3834905c60b5c0e881d510b621bc45487fb053a0c3c2f982b1058e0a0c13f82d312a23e82163c20b0d0e347a105c27b199607146f641d581d20b0c0bf90e519be0c3413d886310a61fc42f98467054e0b1c0e281bf0b2e251478f417f81d23d5c225828119ae387c0e287f082770f9c269867f04261684078c54709da0e340e740cd83aa12c4332403d82fe134c06681c70b4204ec0bf90a3007a178c2f080f10816082a19cc235042d095625685f509fa40042e2420b8aa20cdc10587d9105609543b5807905472b8c570820915d9095604a91a48417154419b820b083205de0bb87cd00fa1d62105c4d915ce2bb41ec8ae9040710441d3417780fe01ec3b04147982a301c0e28c4281e300f406685870bc204ec0bf90a302ee0a4c91884cf008614e401a8147082e05e4078882510c2136420c840b08221d9442b83a700f2147c91a8339030f0714586417989b21f443e681af0832102c20887590fb20e9c49040cd8276160c0bf8177007a03340bc81870bc617842c8821905160ab414a82ab055e0ba449d820b01da11a410187c6841724ec17487830f42119c101c4170415061e0bc80cd0276160c0bf84d302ee00f41488293030e0ae40218eee830f0a441748147040600d412a87d10fc60a7423382a30f9a06bc1108187082e1f82151c29d0666086410a8529043a1f8426f818704f637b212ac03505d203c4431846704aa0a8c4128333043208547f885190a5208dc42b88610eca137c03d923485470a9c01a81fd04420a8c17184890bda0d14831886109be061c5b882071b3d122626c85e505be15241dfc40b0a610a8e110831d054e17cc0c983fb0bfe3e6430b873111fe259c3b2841b10c109560c9834306960d1c15a8f170bda20f412a882484070a440a382e909a63bbc1a1834b068e0ad478b85ed0406064c078882510c620f412ac31d04aa202c0d18ca71622081c65c425587f613640fa81f709f60f2c2a1851110c216cc39982e510a5080e3e887cd138606bc65381cb1a8905e693c817e828f1fc407887c6819b05fc93c813b0b0605fc01e80cd0666086410a904f0a5608d411b8c1118362bbc1748c59038a1f1c3fb807b0eb903360bc813b0b0605fc85184d302ee001c0668c25052230dc6088c4518362bbc1df804f104a209c3e6883706320a7412482c9097e119c842882317fe05ec0a6865f028e191408a8788819b05e409d817f02ee00f42f185e10b220a2c156829505560abc174893b04ae1f1c3c187f30fde1fac0668ef51ea2308a066c20303ae0b2437f825b019a30048b38ade82f304ec2c1817f007a0ca40bc82a304aa) (ReplayFast.packedGroup 6 0x2b663581e703d2295a021c4d905ea16c484d813b0b22274c2d981c7082e178401e83352146169c18582df043a02b410c907107f204a443b840f0bea010c11e84ad056241b406e85c10bc6066411b8c650736122c4188465105d178e3b282490ecd171625a8199014208dc318839b094246122e0c8470ec621044228465079706646324043882e0bd409d8591038e00f419a830b05be13642d8909b2146178405683f904320f2c12080428b6f13742d242b18ed60664158440f87f2224443088731096092483643cb838e0cd418582df0832091a056c13b0b22071c01e833505ea0c2c16f80ad081e05bc1e585d28a071ffc3f887f30fde17d486843cb879607cc039440f8276164417a8007095a274c20780e4895b071c26989d90b49103e09d8591038e00f417a840f0302134c777846b871a1692207c591038e0cd418582df02da103c0f885d2881f02b426983e580e6239c2e943c18ad2289217ac13b0b22071c2f0803d066a136417a83bd20e211ac1e0897b0b790f0626c83c1082a103c94543c1878201cc0b68349042e12641f28090878310240488217069205b41e0849888d700f41de90710276178419a84d91d9e0c1c16f823d198e05ac04883e50b7a1ab48288d22877b136409f83bc85eb105c235841105ea07e420c807085eb102c17a4443897e1da219ecbef06790efe5428a7b0386263217ac5a7007a04ec2f084170886104403a846b214613641d38419094612b43ab87ab0f6e1f0c53a806105ea29dc1ed83be895b13641d384a300ea12fc25684d9074e128c25f80750b4e16dc53a8a7702ba140c9008ac9150a29ec1ec8033034a3fa22dbc4d9074e128c03a85a70ebe206c409827909fa16dc55b839b103112fe6b980630ebd11ae26c846a8887105c26c844308d71044288444388d616dc09d8591082e178401e85a70822428c1fd8f6b00ea106425f8769110621fc44387b5110242542fa84ff1ae612cc53a8ab9088648ca25fc0750832136484d90a3097e17041fc8077011617143d587c304522fbc03082f5080917166b985c51036207c11884fd05ee10122e2c22917de0bcc5648a93150a101410488388b8301d420c84d92136010c3fb87a90fd21ff41cd8d7314ed010e0e3800709d618cc0e88043046a04240a144bf8ee61ddc3ab87710ebe13f40318a7702ba123455c446b8276164420b85e1007a0cd485184d90b4e106420584111eb6144403884a304f21d7419c833a84f3136428881f904f21eac3db8a7517de0184235427989b214440fc8d7304f212b640f889514ea2fbc235427989b214440fc827900ee0864838812902ba204c03e880689471364288807103f21da4441887b110e1ed484a84ff1ae629d4235ca7707b22b2213cc1f91ae64a1c17b83bf1036203413c84fd19750efe1148bef08090cee0fc87730ec21ddc3b387570ebe075c27e8f5884f3206c3d58d730ca9088e0508231044620d211cc239042d093619a834b050e085c0a1c09121b504ee20b803d066a34cc09d834b09b2050c03b833a828704ec0e38143116e09341a3834b007a34cc28c8279103a07dc0fa84fb06ab016486742798276071c0a188b7049a00f4699851904ee1044442427780c2140486741438276093413b87210c72050c1df8077094600f469984bf07ce0eb438e8199038e486c19a853d068e0d2c28c90a309a60fec235827900b201cc2fd81e111220d5425d84ce84f30eb40cc84d9248a07d42e98279095a1ac425d8813112201842fd44a3868e0d2c45385fb00b201840fa881688d7119c237846b114e1e6c44c85fb0876016402f806101b607d43d543bf807a0cd4699813b0696136419dc215077d046e003811b02120aac072414384ee1c8412681990276071c90d803d1a660d1c1a5851909a60fec26c833b0822203c441887f03ee07d423384fb0a2201640a185b1219e220403b84b320e2186477c849f087621f219dc7190e7200f419a8d330a7a04ec1a385a708220cea1dec13d0b790cee0f084d9110601cc28a85d3110e13fc17a86f30b8a1ed425190ab110109de126803d1a6604ec1a3834b0a3209dc453908909f607dc2e98411102e2fbc43f4277849a00f4699813b068e0d2c28c84d308ce09dc19d83bd03ee07d427d88e72112220a1dec411101d0cee1a3851907f60cec844904309f6174c2088886867710444414277849a04ec0e3921b007a0cd4699853d068e0d2c28c83fb09b2169c1d68277077a07841148061067601cc28a873f0ba6185c5f7809d21122a4c5428077040e085441a43bd875a0d1c1a58355211213f427d81f70ba6207a1aac3470696136440d88af215a07da19dc3ad09b2078403080730a2a174c5f79089152629ec45c81e5095a171213bc3ad0332428c1fd84d9090a12cc250909b0d621b6c19d81e100c201cc28a8a750ba609dc5f7835507790cee19d84fb03ee174c19ec81b09fa207a19dc4a107f6422440d81f500b20eec1cd840b1121093609d81c7243600f419a8d330a7a0d1c1a5851909a60fec26c85a70ede1dcc3ba8467049a1d7c0fb81f509f6239c28887690b621dc425984a106761c848ae8703067a1d8478b8ff1234a01dc267433b838e1dd4233921b07f6186482a833b0ea60abc15c82e90bc61d72126c1c70eea1dcc1a3851907f613640f0824d0eee174c2d1c4110a29)) (q (ReplayFast.packedGroup 6 0x71c2c8803d024a186431ac5a724a604a429c863387c229345478fcd14e1186e01e83470c33174c305c347068613642dd85b902960b6a021c417008512fe26c85bb064e12fa2dbcad10ab62afa021c419008502be73183cb194607246774043815e071c26985b7008516861238942897f13642dd85b902962dfc7ed80910692085a021c4110085110e26c88e1047616ec18482de81630d048f74043808602bc0e384d30162164c2d041cd94fa2a540f48ac8824b110c25f880e815b02b452740b1881600f402180af024a0cb40e68ecf038e0a2c07d828d0aea428c26983fb09b2169c1d3851d01220634123807103f214442e489d3095a169416f8f1306c20e3410e8015802a02c425ecdd30ad238da058c071097a175c05883b10c16334c5eb8e1704ca1d8a058c88911061304058460b8762017c6698bd71c2e09943d745d78f6e1dac02f887a897b29245438a951566013c464427987b63fa2123c4d9027e04f42df41cd815e071c01e832d0516010c09284d90a2a102c0e68091030209e410b41cd89b2102c1d3851500e6010c09282190a3a07341c68e411cbe33bc7df8ac2839b00f4196818d008602bc09282190a3a071c14580fb051a15d426983fb09b2169c319824705be237c17185bb13a60c2c78985a508760e0c55285d7199212f44a0829f240649ac18f88cf0eda22740e6888a897b211c42584bd0161175e36e87ee84f30d2487c412589b20492057c04309b202bc092c40b0a5902be021803d0b1a02bc19c822d2146136420c827908161474198821704323b3c0808349069613b420883a700e6145409283850bae33cc5638e431f7e39822ebc4d90a2a01cc2eb85370ee6220c40d806114e5175e67d8d4b159a369471681c508d515e644984df1121049602184d9024a3e0416d91d688d7079c37b444d8116086213cc44d081609e2226cd511a020cc410c8ecf020201dc2768e65038a1d743ff843f8fd2104413b87f484f3024413c4339865a3f9213cd0a309b22dec6d48e311aa2081c41583db04063922116c22d087e22a2057c419015d04ee1988fae815f010c2c6803d000e1364057813b021209e41c6840b0a5a0404235818f06860d140e8427989b2102c296810108d6063c1a18345039d08b622688ad0af6216a09dc32d1ad904061988338816340c42eb40af8086163485183fb09b2169c49d840b082214b41d38101015e20143ae87ff0ff61fdc3fa84bd046215e428d85d71c6239243a683db053102be021893b08160404276858d016222ec45387730f3e15e41168037015e276c0e289ec8163010c49d840b0202136429684ed0b1a08bc26f8279015e1e94058813b0f2d02be01b80ae84f31de43b791a50af204ee28d8e648203136429684ed117e22dc3ba87a11002224c01b851b079502c63cd87a50af21e82057ca33008602bc3bc85790edd02be4fb89e51466252c1fd803d015e229c42d832d05220a340748a830c6a081c41840afa14628542228a24808700f419a813b0aea178420b80430b0e09e4057925320e248a4074810101620f5c20c8091042e3b3c1a4816d082201ca234c2a91615119e50e89cf13c50f2e4eb8cad13d10406607841908d502c620c846b042e022c1a4848b018e05aa057c2790276010c20b85e1007a0cd41de80af03020a2c86b80b10bc203e4034840b049902c618584d90832093420485150ba502be13c803d077a0c2c26c813f213604a420b813b0086161c90d85e10aea0cd485184d307f6169c10c90db02020fe4074862305be02c411e80dd0d1e08ec276839506c210ec063848b07ca02bc3cd87a10ea61e743ca8467079502be90d81970c1622a444288b108d212ec057460b854a11bc585811309be191c3b988350c2e26b2245c8930f2e22443fb82a709be2c2a1f2c8010eba1e0c3fa87fd08de0f2a1e4c21913561d743ff87eb22561fda058c279007a0ef418583350276436c31182df09a60f2405883e4879309e401e83bd06160cd409d90db0c46010c080841709a6001c26c816f0ba614541e48437221904ce003813284f304ec021858704e2105c2f090a3007a13642d38419091609e420882e9071a0ab4607840b07063c8c1d380910a2a41c42f884a306760cf425f82c10b822a143be8a928be3001c30542798916106420b813b0bc200f419a800709b217c413c8ecf03f20f2428885b10b66102c0a8809120e109e62f8848b0832010c20b813b007a428c20882788c1716c42d9815084f3178419a800709b2169c28a840b070a09341458279042e024483888df02a216c419d427983a6136428a85a70692091c10c81811de6174c13c45ff83a6136428a84bf0bfe182c4d5861901931eac40480c90f09186626c83a712060bd453b850107362242305c7ff0a021fa22ffca6b077e32ec3f9427989b20e9c28a84a3067a12fc13c83bf0eb917c620c813b0086105c2f0803d066a428c269800709b2169c2058411072a09341d3828b01f624ec60781d101220d2411d90710a2a04a421b910d1e86174c1f084a3067a2e9225fc443097e1eaa2e0cb5f16a60ec4523433b89b20e9c25182790675122e20c841100e111ae205809085eb220443888af0a0232ea021c03d066a001c17a85b10b66010c0a88191027616444e981c709a612b4073846b024d110e245805d0885122e3ab80610f69) (ReplayFast.packedGroup 6 0x82c40488450d9a2eec09e883f03ae208c10b8215209e0604148420b8236145c8fa80430c3200f40e382bf05c20564358800708f203942318271025213642d3864b048e04fc1de843300e61454668850d0f32227c43e888b1136065c105450d88c624f435088010ff61ff43fa86350fed10ce003847901ca01ac2848045243613b428689410cc624f45ce8bad0d422f2c38487830ffa1d743ff8571019e127c20384328cc71e643fc80370ed9192e28b80430236186401e81c7057e0b840ac86b1000e11e407284630252169c03780750cc606048b08089010e0a441b7858d0bc20e542f886ad09ba192c2cc466388f2153c00380e508c613ec0e3829506960d0c26c8215130e199401a838f0a12198c32588a10cbe1ee42588f548a2f010c08d8619007a071c15f82e102b21ac4003847901ca04a41a3834b09b205bc366854f083a0f4428b85f10b1a0a440c085fd024a1b4e5268a50883b11e42a78a79092a1b4c3fd87f9083a1ff2369c4790a9e1a8466788148d9b001c072884d0f1a1fbc40488450f5e49ac179870a8d63001c23c80e5038e0d1c1a5838706c20e244b983cd017a05bc272878d0cbb1fbc3d780cb135513962a789ab10021fe43ae87a90ae2017452d415980860b8423c811b068e0d2c0fa909f068e0d2c0fa8007008600f40e38619057e0b8423c80e508c60a541a185a702b20a442ba858d0bc2085c34386ad0f321fe444f84e5077a22843dc856f0e51139600380e50be2142c03484ed008a197427246af97e237dc12d8cfe8d5b2eec5d686a10f0620043f580cf0ae208245f846a1975a2e7493581c512820e3c5e5468788f21fbc411884524d62e745dd8bad038a082451c838f136d05660038043007a071c30c82e108f203941a58343030208540ac84ed0cca21343f7884b1046211426f8bbb175a19f610390e116a1199627686630ff2227c417889d09be2f2c6508cb3040e2c22331cb9d17762eb45e590f7038a081c3f5450d89da001c07288a90ff61e6c44c8847049a15c40678bec82b300f40c080e9068e0d2c0fa805900860b8423c84630252046c27d850b0a1a0ef447e8f79006a197c0ac8899108e23ec3dd465f8f1a1e643bd87050f4505660e38295022a190c39c8edd0cbe1ebc0ac88448cbf194c3e086ed0f8518d625d85f3162d0f061e089cc8c33071c01e82ad05661864123822d1e2618ce78a80ef800e04242c8861b01de1e843c687990f1e15c42a7897081df03bc431883d10b215c40678bf481df03bc60d8b83239a032c3d7461b800e0424454885b1132211c2b88fe312e1186600382ad0212071c2c882b30686010c01e85ed21b60b841f7847901ca0a6c2db88a910b622644238571019e25c22dbc52b10c620f442c8571019e2f745c6844b17e9166e1f686c48537001c08485910f361e843c687990f1e0b0c2b8857d1c663964223829a89ff174c1de43b389fe1e6c1d982c289ff0dbc0cb84ff11522294446820b10fd13fe0cb82c30b3e14ac431885f10aa082e2f98c6482af001c084820a8237055c1a38043007a174c30583bd02d6494c17084790235082e3c187f10ff645f4113417f800e042486d807707de14642c884ed04164934022817f0b05082e03b83ef0a32164427684d90a62021c022820b0b05093645484df114d055e1a3803d0c32093431a82ab0b6e0d2c021803d0b4e055c2938fb482af0b8423c83470ba6118c00380e1069607dc0e3829502ae202442687af0fde213c422884b05e6137c2cd4157838e13b41a385d3069607dc14a8ba5205e153c4d58035008a022492680b920e203a402c812909fe04443218edd02ae1f043df87c30ade1e1a27fc79f0f0a13fc3d1424d807a0d1c1268fdb000e18d415580e10b6e0d2c0fb81c7052a010c26c85a70ba6182c929907105c2188c2318fc50c36155426e838f070e11e4319884d0f5e213c48088450b3712ac2cd4633868e174c1a581f7174a0adc4a0859924d62e745dd81e90fd116660e382950f72228444f84b10ade166230dc00701c2136429884ed010e01142738ba5205e26ac23c854f9fc645b43cc44e780de20243d787ef1096213c3b1805d09fe0efa126c0070c6a0aac07085b7068e0d2c0fb81c70686010c01e85a702521b1417084630c3616342f08287049a436c2f882170a9e486c31984e7108e202442187af1096213c25d83ff09fe48ca273c4ed174a246419e902f09ce1974051838907a611e45ce887c8cbb250408789aa8c6713b431983d30146197c5e589410cba072c3f4465f9086208c3f7884b0a3e398a32ecba50346319a319c4ed07c22e945e5833d110a220c26f87f48c37010c01e863505c21b140948007055603841a3834b03ee0d0c26c85a70522060410a861b0bda14e42988555071e0e1c05d8f67079e0494319465981c609b231ac00700860b8431a865188f2038a31ac5b7038e09b415f45b7868600f400382ad021216dc4828347069607dc01e8043000e16dc31a8075055a04241a182e10322063c36280a3079e0e1c0e94645908e20f414082c28c83340c66546358696010405e45b7800e0acc07082ad0212071c2c88347069607dc1a18043007a01bc320818f0c8a049431a822d0b6d19161a18f1107a6424c2f68fc28c830d1c1a581f700de0d0c021803d0c820f4c362818a8c830d1c1a581f700de))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc3558f990c921a8c398811305a61654063825f21921a1a0f7c7a10f121e443c181410be60c4417382a703de0c52113c04305c211e423f803d048e0cd405e815905be087409e813f00c604a42d381810112022c14585910bda0fbc29383ff243608ac14082270f350a0615482810a56205c437883105ce0c3c0eb83148503216c4058853104a218442f876510b20b9c18884b3093e101c35942278b221e3c0a085c7044d08f614082c2845706640cb875283ab02f4021803d000e0fdc86d87011f3a0422031c04305c211fc031415986160ef2043c23d04660242031c03d02b2061405e8181051616441b7804305c2118c26c85a7060208b403184431df6021c0ca852d1d9e1474718911718b5065626c850b047e237c2dd40878b2208b4454885b115a22343fd8847053a0c6c26091cd0bb61d2c163861509ba165a031c03d02b2061405e818105160c04116824700860b8423185a700c622a442d87bb115a223440b85f3053a065418d84c105e6176c3a587510c2a3e642cb821d0456137404383ab114d018e0ac803d0602091c05e818500c6021c7a18181051608b402182e109023c4c052c47901dd021e26c88df05be17242dd4063807a0c041238159030a02f40c0828b0b221b141b7812900860b842d38063079e0f4c052916100de237c16f81cf010e0b8c1c381d50511018e1b78591058608b42318075078e1294092808707a220743e0806311090f4603a836f0586129423185f3053a0f4440987ab100e203c41084c1032a0c5c29083fd095e3c721e8c36f07a21204295877a87a30654179806310f620a444484c1062e148410f8f04878f218c42b88670f62202c42a85f309820ff46754301807a05640c280bd03020a2c2c886c506de04a402184d90b4e17b41e383bd04260b7c17183d1060209b424485310a26021c03783d3024a057416182810866218a140c281094b298c13d8aa682bb1eec455881702ba21fa244c3d104da031c01e8159030a02f40c0828b0b2217b410982df06020b8c46f83c7077a0dbc094908107fe17cc244885b0f7622ac4378831102e0a740ca84b1061e087c32b448986de00f40ac8181030a02f414585910bda084c46f83d105be0c0484083ff04da0f1c17183bd0d8a04a402185a705860a242448541086615f421ac27b061910ce06387b110ca202c268815d0ada215442c8435079d0a262c8836f0866214c412880b03ae30941448c2088670dbc2c882c307fe15f475285b487ff16444548863106e21d440e82c303ae0a042e38c2487a3010c170848102b200f40c280bd03020a2c2c885ed078e0ef41b7804305c23c4c23c829b8b220a6c2db861a842713641098fc8878f13642f8830b05be174c109854482b3010c170848102b10f0e107820d1de905660ac80bd000e010c170826d02ff11e4886415982b202f401e8335000e436c084828d0bc208642c3857501d21b141b7812900860b84231847901ca05fc1e18081111620bc44e906d0a3e1abc12e825f174d020610c808111261e5c4158571019e1abc5e0820d15b502068368081023e0f1c357842d04ba2e9a1e3c3df07b243dc58343c3a436211c426878d108a210c42582a9032e12ec1ff86370f5e04fc42483b3893e42ca1cbc47904321994343417f89d205fc022838f048a415a0bfc4e9000e11e40728219072e0ecc1c3817e876713a400380e5072a418c8298361069208fc27d83cd0a1205bc4b9865f09ca197219cc7ef205e2e920acc04305c20564177c47f0b190ade2a780cb0f1905660ac803d048e010c17080bd1f3a09340c7834109020adc0218156856f0b8400380e304d211fc077424d800e40ea0acc03d008602f42ba8f9d239e08b208dc57509060ce411640bd808608140e3811b017a00f41a18007068e3f6c0c882ab055a063402182e10696136423c80e502d6056430585bf056e12641268f030a1214b410b86870a3a1abc2a7855d179d0936003847901ca13641d390730112022c022817f8d0e1ab4331894082b302f41a3803d0686001c7ed81910556010c170847901ca05ac0e3811b0316188c1568463031a0a541a585ed21b20fbc0ac85b121260adc1ca824d006a011404380a303ea0f44252817f173a2eec5e5883f1012075c41142b788f20d8428786b0849b001c0728295068e0d2c1ca8035008a021c05181f507a20934252817f173a2eec0e281410fde1fa43d480cf05da079c7a3417f908a1e643dc854f05de35d47a34159807a0d0c05e83471fb606341f7811b000e064415681c721b20aac02182e108f203940b5818b0c4613ec1a584d90b4e16f424c907307860f1c1ca81f5006a0114043824d022e05640bf41178f061fbc3fc81171005093677a8bad10da20540eb882e82b305640e28b9d113221b440a882f03ae13520bfc00708f2039423181c702fe0adc350859882ff21343c6884f108a1c943d7415982b239a42ad8e5082b3071432040bd808602f40abc47905c102f60038159055604240e3859104da1864094811b06960d0c021803d0b4e038c123813f077a05842f690db05c2146486c80770b360fbc0ab820b06c20e2428480bd02fe160c3cd824d114e00dc91a420b8b22055c1708463000e042486d839507a20114043924d0765056630c81290236071c1a58343008600f400382bf05c211e407281590d62) (q (ReplayFast.packedGroup 6 0xfaa044c08906920d2c135803d08e60b84208808911b20d140c78087082e136428a821303160d2405e811b0ba640a20aec54f02770adc3d7411f935602b43f4411b8b0a17b205ec03d08e60b8405e80dd86f6116a05ec03d08e60b8420b8411011223641a2818f010e136428a8213012204040c5834b069213fc05e40cb80c229cc1df40bd807a11cc77782e105d210440398129000e1a2479a8371087225cc27286cc811300f4239808908b902a61f287f6811300f423982e10822105c46c8043000e1f5403180910312436c0c782472052163c28e834100e2274c0fa8f35095a04941b8837b06f2039c5308a5915862a8c4c78a87187a2ab2031c331042d010e01e810320b60cb486b829111b211cc17087d50832085c048403d80860b8423f8089017a00f48278f9d0112018c02182e1007a001c26c84812076099c92991cb01520fb48eb40a989b2494c57c818a8117047c6e38f691979022605e804305c2001c23c8481221a00f405e804305c2022c06e80a908fe163403180070902099c1bf837d03a60dbc226927506e615d413680890d0d02a608d80cb0151045600382db05fa0be407040cb807a0cd403180bd00860b8404580dd000e06442c8922902fd02a601e811b066a018c05e804305c2022c06e80070322164491490710aea032c044c0a90f4201dc00384790f3244f42b8872d0d5e185c08a8c0f09d21e243cf851f0f2e02243a989630bf600d402c8f231fde057208ac7a108f21e642b887830d420e1c1c4894113d6246c0e48cf0815300f419a8063017a010c170808b01ba001c0c88591245241c403b857501d2118c150815702be05a401a838f0712011408a80a90276192483186ad0e5e227444f89670ff105a605e804305c2018c04580e9007a03742ba907100ee001c0c883350b2248a40ab815f09b225040ca854f019e05ac0b4894305fa198c03585bd01124a2a0cac2a108c6044c324872f032a44f42cb87f909ba26aa0cac89f10021a841c389aa82bf0a8423184e9032a073c0e98f230692090426e816b0a9e044c23486431dba057a0cac2a108c600d4020838f022a074432186470c920d2411d8edd0c2e1cbc0b5854f02be44f444e89630ed9057e44f87c10eea2074255815e8197010c17080cb08f209b442240cb807a046c19a8063017a010c170808b01ba001c0c88591245215d4074842704da21343c68195181e208c06581d103a60d2411d83891fb620245dd81d7107d032e26e838f08d2073c065834902d61eba0cac0bd000e00f402182e100c6022c06e811b032209b419a859124521e343f781d5032a0e1c27682390d0d07561c4804502761a1a0cac06309b20e544d5836101961ebc0b5816912860bf41e291e883230cd424185870321046e01e80bd00860b8404582ef01bb001c7ce903a8117018c02182e1007a494c0c5832d0662164c04580dd023606546f18d1f1ad6372461b8209088e20c20cac03d00860b84031925303160cb408d80dd0b26327401e806324a6062c19685930c0600f4031818b24a60cb42c990591cfe439208dd25308fe08b206ec0070116136401e806324a6472c0c5832d0b2616ec02182e101ba395c08d822d032a11ec4e980e50b410656003811b045a11ec4e980e30b26037408d822d0c8a11ec2a7856917cd03766fc8c331bbe3d5c68d40b790ae209429088668117136401e806324a6472c2df818911ee1262031c04305c200f405b8247066a06540c080630bda11fc0ea406380860b8423f803d016e091c05e819503020fbc04583bd01ba1b8409f80630252010c2d3850b066a0c1c16f823b09da0a2c06e82e10ba607cc0b78c9f0902082a0cac03d016e0ef404580dd0dc2091c19a806300860b8405e800721b649c41fa92750bc20a3205bc08b00860b8405e803d000e02dc23f847901c642840ca81ef209e3e7408480ef21b608b20f7c19500860b8423c847f017a022c00380b701c6428403183f707ea0df41b9837f0dc2074c6928396832b010c170847908fe02f40458007016e038c850803d030a060414581d503de03bc1f785ed0459034626c81950a5d02de02182048117010c1708481000e00f404581810086018c05b83f703060b8405e8109051a11fc82740b7807a022c0c08183016e018c094804305c202f4003847906fa49d41b9837f090211fc07181d3051a09b482786cd083a0fd2045c0b70252010c17080bd000e022c23c837d06e60dfc240847f01c6074c4ba826d01a21b34077854f14f226ac224891f0ff1022e05b804305c2120423f8479011609b40f7c0bd007a07bc0c2828b053507be0318043000e0fcc24a925682bb1dec3c2805d0ea5022e05b80630252010c17080bd007a001c26c85a701c2038c23d81d504d6441c7ce834105c60c140a8818f0b7612542f680890116149c03783ff0a260e94219815d024a08f20eac0bd17621632068c8a910b61eec44c884701a215c44b840b780860b84240803d048e0cd405e815905be087409e813f00c604a402182e108c6001c2d3847f08f2089c86d81d501d204241b1837d0afe0dcc05b828d03a615d42f0844d07ea0e640f7828905020b9c0eb831104be0b5426488b10d4a12cc353428190de21b4140887084bf0b9c188825e851320c4419882f050312cc24f844f09261bc4374425f855217cc0cb821d08c6) (ReplayFast.packedGroup 6 0x1ecc3b3805f10d1062e7a1823b0696062c16881c305d2160458e8a8d11b214720c5c99b133226941648ec882772bcc4c981c315e104b63e3875d0fd61fd43ff87ef0fe61ea403c82e5025612bc02f865481a3134c00a808d007a13641bd88d9071a0e9c29885a501a21f1c3ae87f70fe61ea403d812b15c9034626c8531074e0054046803d01a216c42f6858b02f2103c43b813b025a061e0bb83c3105504b626c8531074e04b42bc85d7148904b628f8ae5025a1eb209dc4d90a62023408f81770bde41b2068c4d923ad02661fd81f909b2144418481f51e8608ec1a5821d002a4914064808d03c200f42d386e1022a034446c851d02760264472838d2072047c0acc17716da061c58e411f908615e46a78cee8133236404680af07060ba408f8589013205dc421859f1a25026604c89a2827714743e3875d0fee1fac40287f50ffe1314816807f05321d32097c2d113410376269811901b9047e4eb8ce319a629f458680970c51045600a80070b6616c40a9411383f20324288411191b200f2080cba1085a10c46d84015807a11cc00a40df97322eec8c3884481930c243ad40ad84fa3af2040c56901022e8440a4015a1fa0052054c58508bd026e0038658811313943f7408194a22e6c0f38bb880873bd44e481e713110056021803d000e13642d388d908e60b8420b8411011203f400a921b020202b408880df0252054404085110a2a49142d98f390a62163c28e88e505d202a41e58e631a82189c6618ba28103022406f8181030604a404d803d01fa001c08880e10202005426c88d908e60b8420883a7082e169c0fc8125019214c4071851d0be217b41f084570102293421d906d11150326088803d08e60b84208810103f2049404480df0302060c094809b01fa001c07080ad082e005490d88d909b2169c10c821512d214b42a382350a72239408f80a909ce29bc06440df822202b4080803d08e60b8420b80150136022407e84d911b2104406f8fdb0b7a16fc8388091248a174a06fc00701c211cc1708411082e236426c834106920d1c0c680df0122073c92282e903f2049408f80c902260bfc2738a6f0671044e48181f9024a001c07085ff05ea1ed40978868822302b408084d9022205b47f68fb0822300f404480fd01360404056847305c2105c00a88d90822010c09481830302056409e83bd0ba6486c11584d9074e169c28a924503ea14c410e834b0476062c34782e90152119c313920304b2131c77a40ad8202026c01e808901fa136446c847305c210441d38417022216c428880ad027e1262056c1f909b223641d38007024a038478a836102ba02b452a8a5314ae0ebc4074111820200f423982e10822105c46c84d90a5a12fc08985151fae0442089c03d11b2136423982e1082e14b425f8101002a026c04480fd0822001c18481f5213a42ac11d808701c2239417483c908760d84332813a820300f426c88d908e60b8420883a700e201cc1838101048e3f6c8eb4101807a11cc170841100e604540f8841709b2144427d8071060e016400a921b0136022407e822b07f6236402185a7066a16cc2d882df057e044c0c680770122040428c8191033a433c45b879f11220654441419d84561dd43a9876b0ed2065623784b5099d06463b890cf115d062e11b82b10736217c424814710e1044e19a80fd045613641d381290302434c29885ed08ae21dc2078169046e0ac41cd811282d308941188760822708dc15884a1096a044c1dd4115807a11cc170841100e601c418388d9016207dc043818d1e620ef2089c4930dde1b6200ac08909b200f446c847305c210441d38417002a01c40398307022602c40fb808704660634298811b048d044e0e3803d09b207cc54683270306475a00ac1c7013600f404480fd09b2236423982e108220e9c20b83fb0b4e044c2888515248a17247d18a8d0b4a07d429880910a3a15d422b84dd071a0e0c1a2821d031a091c7898014822700f426c88d908e60b8420b81130692045429685d3097d057e409881b0a36208208ac1c7151a00f2089c1c7007a2a34088c1f9007a11cc1708411082e236426c852d00c612fc048851d01c60494123830b02d9038e0fc8a49152a07344658a868137026c13640df88e60b8447280bd871a074204dc03d08e60b8420888d90136105c26c89d30a22022407e83a7017a038c08a85e50a5902f64e981c7007a2a34814409b807a022407e80e908e60b84208841707f6236402184d9017a057c27d85110a2a0c141368f431df6067406381f506860a5447282e900b201c40c680df00ee0244031851912d205a408981110c8e185c04d87750eca1d743b984df1295044e089866282d31e843c1879f0ea6137c2fb411388da044c323871d02d21d7484487fe82d300dc3ba87730ed608bc26f8b9682bf02f401e808901fa136446c847305c210441d3841701c614b419a826d022b136408a84991f8216f2071c03d11b2038c0488f4300c5038e0c68341068609aa05ec03d011203f423982e104da02f4472838d05663d0c0e840bd807a11cc1708411082e13647a180bd0a2214541828fc703e902f601e847305c2105c46c84d9011206040c18f43042a14c4094921b01fa10441d380070b4e443c05e8fc1077a40a409280e30bda115c21b833b09460e0c0a5833d03a60efc05440bd82c2))) (q (q (ReplayFast.packedGroup 6 0x136402e82df064616ec2e98115007a017c00e816f11c605e4039401d9e2a238c37e815d2482136403a801d01cd04b602e803d002a001c26c834105160a3422a82e102d60bfc18585bf029a1264208812c82d701741a0828d007a0a2c22a82e109b216e42dd82d70932104401e84d9025b23641d34115807a13647a182ab24ba23a4135858b060a16ea02ec03d11b20172075c007020a1f3c41e88450f1a03ac48f40e7824a3c2a068c3c3147e082452040bb846a073c1a18216813b32d41038ca2813307b40f38da080bb017c00a803d000e136402e82190aa2023c1a083331702174c00e80bb05c1007620d801c80bb017c00a8093013204a407380d1022a201c3e6882b104a1d840c9831909861004114817d0cc2196c30b809d00ba1eb4096816b10460bb414b8f9b127224cc12e892e825b20943e68007020a1e2409580eb03ce2b8a08ac0e7002a024c096811482d70c0c67240b181622d52096c0930aba0802095cb01160a047c8898ade823f047c5864115822a2de2068c1790079026600a803d01a2026400a809300be04ac582820115ee2c9440387cd104e04c40f481e710662d0c5218ff9093104ae04c80150126017c00385ef025a05ac40387cd105620942618249104605b477a8af504f604ac56e87ad0c7a04120b6c31903260b9c1648af315e224ac0be827303c63eaa0b5c61d05920824579412d904e4834104861c81cf005401e80d182f2032204cc0150126017c01e8099025a034428e832905b60d2417e80750bfa01d404980e681a3024c0688075127e039e06481251486157452540d1800e0bf488282db02da0d0c039910708360b8423890ec817711d423b858f020a418203fc823108601fc3e7409980be005404c834905fa04b40ca4099807a11cc160801500be0b6c1a18345220e026405d8efd007a11cc00a805f032a05b487e807281770054049805f000e039c072816d017601cc20c873481770054049806b01a102662398093000e05ac0ca84111e12026406480bb007e04140ae818a832b024c03a85fd01920494524418b979e2ecc5df8b8b15b2061e015827b1185017e01e805f02f311cc87e41598fa2215c03f8824825f41b4100882a81630824593405f807a11cc02f4079933208244cb405f802a00f4058850b061201e402f813b032a08cc86981f711b240da08fcb0304122c0202fc03d11b2017a08acb3504122c7a088c0570d01037601988f280bf00540478219019202c4285805f0a3a026202fc4d9007a02c42d888ed05c216cc00a808f0432032403c83090a16017c02c838d02220d0c83b80dc822300f47918a8d09d903761bc838d09ba0d2c0e381f705d213ec2a9840f0bee05da03cc0b10612142c02f8059002a00f426c85a700f208ec0e981d1055a07dc01a8343038e0acc27d850f11b2023c7fc90d30a62032406e858f0b6616c417083fb06f6103c0bb887702d2433c088851f0b8a1f34098882682231f6443581310561037626c853101ba17b428e40dd96f2155c5bd407981620c24285805f007a01e409780dd0686169477d88d9002a00f4047811b0432011408a851d02b2047a06ec12f00f2044400a811b05c2017c76780b10a160c240228115002a016401e85a701b905de3b191a50bc641b206ec37b07f614740228035011a037479a84590dfa03a42ba817902ee18c4111928f0ec105de3a2865b205a219c44b817718d1045601e811505c2104403880dd02d504be058850b002a00f426c812f0276434c0c8413ba512023a097c0b10a1600f426c85e511b214b203cc0b10612142c02f8059002a23443ae87ff046201e411981f709f6143c09787f50a324574867871d00ee434c78b90cb064a3bec28140798ffe101c11880150f8e169c3f58079013a18c43a2865b027616cc2d887f30ffa12e409890c6827740148168804825f02c428580150f8e017c02c803d09f604bc3f5821911b2023a097c7ff0eba01e4867851f11b21fda058c2e1082e02c208dc08f043202bc0c382d1025e26540e28996816304b402f813b01620b841fd8059002a00f42d38071060e07dc10e834b047608cc0ce818d023649640c5418d89b216e485b85ba8317063404684ed03aa07bc113818b110a210426f820a844f486c3f088b70ee6212c45c8193063a0a9c04e82f12161062e0c5884f109a13f426f8b6a8317082c26f8775031622f2105cb41161209745b741ef904620d441c8761031620a20eac177023e23640c3411f89da236408f419d80be04ec038830703ee08cc0cac03d09b2064646c8530831b1f1c3ae87eb10061fd43ff87ef00f2062e17884fd080904ee26c88e70a21017e02f812d91c600f202fc1f9007a136402f850b047e348c79280f9068216ec09d812d0836490209dc5291d9d04b626c85bb0b7a005401e808d025a0e9c2ec852705c20fdc22885ec825b0054003814d0931034604c80c982ee1f643b58079105502665bc855d1689017e01e924103f21364288830903ea3d0c11d834b043a0d1400a92450192023427d803d07f60264663816d01a204b402f813b031a1d643b087730ec6064c18983c30bea062a0c6c01502ee00f40c6807911b220aa0c6c015007a23643ec418b853e0b9476c853a82771f4c3b38079104d017e0fc84d90a220c240b68345198e0324922813b031628f45828b030592) (ReplayFast.packedGroup 6 0x23bc90b83b910660fb41038af68337005413783a1050213640cf82cf0336485c2d6887883370b3c14083bb09b2067c1d0801504de209c0cd848f1a2a08241038ddf07da2cfa0cdc2cf002a09bc41383b310de0a041dd83a103360b3463f8c6d088e081c1048bfb15ee0bb464242cf85020eec26c83a9033e0e8400a828f0b5e16ac1678c6d044e0e64477921707720fb457b8207107240fc4034399802a230481f8820844f00540f381e9044e42fc1cc43bb874231cc2478d6087730ecc00a85e708fe41d20cdc4d9033e00540cd83e9040208648ff8833104e41d42d785e710750ece26c828111b2067a1d5c2cf18ed0b361d0801504de31ec1668dbf091e21c2140c3a1002a09bc24e8281075648fa140c015093a09bc63e83b3050221c21d9c3a118fa0b3c6af428f802a0a3c65543ab9f1631da1d2c4d90a6604ba1d0c0150aca37921cdce8b23350e661cc839b187231e21cdc2cb0592326a1cccd651bea0b3c6414397826a031462a8ddc86fb2ef400d8cb086030c0446941df80ae077a085c457021508361be820f041a34221becb1904122caa19fc1f7220207e2166c2cd1aba476463a42cd867e0b341678dca867f31ec1658c90867705c431742cd859a0b246c1433783d224a2195c9811bdd0c9e27790330a82491218ec6d70d820e842108e8685e7428c1794315888e3a42189c01109e50c3e2f482150a65061e1658186860b156c5094301809e014c57e42f79ab62ce41038d0e85eb27c44cd820713bd03860e187ca81030384520808116050bce1be82e085e3096c8d442ef80ae00447ae42eda1260fb47be849a84f30144307402d805a014413c42eb84fa0baa15dd0390b4a0aec92d42eb85921df20dcc24b03710b6e13e82cb0ef90b5e10791db05ab3b9401442d3802a3b7a163c7ed0fd6002a15fc35108b50ade59882cb16850ace5bb8e2f07b6391a023c3b903da011c7c2429ba0660ac41eb829a856313bc7b742a984f607ba153c04f040e399a14fd0dd053b125c0a9429b875a3ffa14cc2990536244c2b98916853715c42b7891485332444487856d121900a60268029201d0a2690c8d1485030a046f284911b990a06246848f1bb109ce8928b3e84bf006c12f4267838a006c745916a84c7158c708425f805e479212cc0c1191909562ad8e08848f46746d8424183d236d2114c02504fa08a211fc55d1c0908f62b4917484730b0411bc4850e0102c611b80b1162908de6838207041a349a117c457129a046413342298022070c79542279516299c54482cd152d088e024905e807711941d94027804e00ea06fc43d01bd04be1fc812e8027004c8b4420b896a42e20fdc02b0ce107be0278d0c83d700940fd401d884e0072066c2f70199078e02b91c483ab00ac31541ad818249fa0cec4c52509065606189568327015c0ed419180ae0e8a083c0c3020d063602b8eb083170b24128417d83f208ec7de40418832010471e403b839200ec1b44179804e3c9c86f416d803e07a4337868b1d5206b40ee81db053e088412e826306221aa20b5c01f075e07a402b8e971d0e121c35d86c11d021bec76081dd03b6141c75481ad0622088417585c3053e3f82096c25b16190456198832b020901ee43d87d700f61da207fc7c9102601ec3af40f187b621ea073c97f077d03860f581e703d2291a065c0730fd6201c41480cb0ec1034604e82071a9234dc69781e907b6204a04ec3c3013901960fe811f00ca0344040880f0b820ed41dc8b4c8103079c0f68b3080cb2dcc5b08fbf01c5017e67b8ce107b2336a02ec2c911a500f64048785019e205200ec0e71faa15b44264015807a00542398064802b007401e801500be017423984d905c203c4070808081e30f9c23e813a81c30c9485d406580be007400a803d0bca0384170405d807a03c4239801d002a00f4170805d06820d2403240f1802a017c00e803d0bca038492040df84da037c5dc40e189b201942a482350321019626c80e080bf00f400a805f00ca1364135801d06823d0c070c8d908e605e4170808f082e4192032c05f007a0ad40038015022a041400e81c721ea418202fc05f007a05e423982e1082201cc20b84d90a2a23641d3801d0faa41fc1b8837b00ca20243f7876301962102032c05f007a05e423982e10822136446c83a7082e145400e87d520fe0dc41bd843701fe005493c85311e2e3e8c078925f0ba607f403980e101ce0194096902f038627aa096cacb1c8a2dd470a88db1b4503fe03988150ff21db4065887c80cb2fac0738a7f19aa33e45878097001a0ee403240e78ae63f52070c05f238e27348a489d0811302ac12a40818a5e1034299405d803a017c26c85bb0ba6150c29684090a29007600e92410079007600e834700be136402e85d3082205aa02ec015003a0d2c1a18217066e00f402e8589055a0ba4157893b09a641e408a805f000e06340708f67016a10ec0ae89731356022200ec03d00ba41e408a805f000e136400e83450692435c14680ff08aa115c17080e705820b6c09685d3031a16e40708485092a10ec0ae8411175e01d41b08080825b13642a585a281cf017401e9079003a0d1414690d708aa0b841a4805f09b216ec0b685d2803b017402f803d000e136409682df064616ec2e9801d01ce05b6471816b882e1452073c2e111d611dc886401d825a)) (q (ReplayFast.packedGroup 6 0x26144cd8995134e265c4d0801703ce01240e282cb0c0d010605b819b002a001c0a9804121ba0cd417080b9031e1154311817e817300540208007033602dc0a982e121ba02e4095c4730b2102e60cd821b02c600ec00a8041000e02dc0a983350bd6084c16f82e1055602e2020c041025649042c64041800e066c05b81531f26065c82d8040832f0934170412b800e066c05b81530256086c0b0816300760a440c7906106de08b40bd828d010e09a410e834b058649643c7886310a6219c42f883d032e1caa146c29103ea09a418682c310a6157406a4269802a31846128c371822298c16581e7101904ae10d80070686496417080b988f2039205bc19b043605840b1803b002a001c26c813d028a0b744a7834506520c8c049853303ea163c08280b9019204ac05b815916922c8413d8aee84370b8400386508137026c13441ff802a0a8413f819b000e086c0ff81508437005424b91cf0542086c170801505da066c1dc8347051a0604145847302910a361dc8349002a00ec26c83a70542086c2f582151b4e14c210dd1cf002a0a342c7821a82f705ec456428d85e60a848e782f9051a0a2c081858c85f300541a385ce85e70a84176c27f0336005400381ff029909fe00a8cc482b30b9c190827f054502de01d80b7101629240f38b32825b00ec049883d016e056409642e7907620dc2bd882485cb096c41e42a1802a0d042e7412d825a2b6214cc98d141e0ec450f428193ce27540e28a2c807747fc01d426b9ec60282124c80b101a203c1248aa8844b1d8c4048061108107fe18585ce834307e400a833d1d4e3c1a0adc33d1d6d052e2e5833c82671ff43fc875d0ffe1fec0cc81a0803b007413a8844819f24b456d8207176901a6422883f104620240eb8bba8083163418d403d868a0d2416e403b88160b8446c806901d2066c0948015000e120423c903b032a041c0c18281019e0ab46b680410aea16341158fd304d604cc45487a1113e00ec7af814b027e01c40ad803d0f823bfc329884c8267066c03488d909020654067829924e203a423c8107000e40ec1568041030635b42ba80150b1a3f4c135828103fe0ef47af814b00e204cc1c781d10476432401e8125108a0574369413388f212040e981cf1e4604cc26e90c90f32057423441ffa43611e4240819b09b204f409f83a9215200f444e886d105e1e6440a822506220b9c7908f5309ba3c6a01ec4790902118c00a8133006a0e3c1c481d1069243242e78bbb003a00f40ff413388f2120400a81d3039e13741c383492192173c5dd801d007a04ca14cc2f306fe074a135c007221900ee90d88a9113e22dc4588775080e00ea067c0690902001c81d8479019e0aac04d826a852b005417c82dc819f236400380692076066c2408195020e060c14084790252005426c80e5019e0e6409e82dd170e057417d82ff0b1a3f4c2768513067226ac1c486650d990a0600a92171e2e163414640cf80d2066c46c8481020e060c00a80cf1fa60bb213ac01d1faa15bc44f41f7978235a412d8cb681ab00546fe8e73059636aa067c479000e1204072819b00d223640ca846301d2486c27680cf01aa19944118845173a2eb45dd81c50cf9035623c8007090203940cd806911b2065435a838906c205444d580df215200f2067c7f30ff21ffc3c187eb0fde08940cb82a106220b94067908c80d3005446c840b078e0a441d5857523fe0b842c69075090211e490b832f0a4e0a2c90d8295055a0aac03487f310021fe43ff87830fd61fbc112819706220b9478f913c80d30f1c14888d9075647fc2c6832f05160d1c00a840b05c211e415585cf000e120407290750a4e0ab4276921721ae136406a815d02de01a406f803d03ee01b428840df84ea3bd2034c4790902057400380e50712011403480a3007a19945dd884481ab0f241e3829111b20eac8ff858d065e0a2c1a3801508160b8423c82ab0b9e001c24080e520ea149c15684ed242e118c2ba819b135600d41c4804501be49340a6828101aa05bc0eb8069053207fa1e4c3c7052223641d591ff0b1a0cbc1458347002a102c17084790556173c003848101ca41d429382ad09da0a540cd81290792095c1c48045123e493443687db108a1e6448c91890dfe22621e4c00701ca1fe43c187ef003a033c5c643c791b20c6c8ff8590878b0a4c82c431b802a086a161c435058505ee45285d50b26216c00a817b10de16bc7008d5904f631820bdc8a5096e17542c9885b0636066c0948015027a0a4c4a787dd184a306c0bd88310412177a1dec40b0336005400381511e1a0e641a481cf03a20e3c17043bb8b26436c14943b9802a173a19ec4d90a2a0cf47e54141802a2b3c5508a4715262a140c38a5e807b00f40a0882f019e208a0ffc1410e3e07fc40e43b3a31a483c5c143ab87320c8c14543a1802a125a1ccc01524f50bb62c6821a859f1ffc402851b0fed026e181809a8337066c076c0151915035600380ed01a90a4e8bb82930f3503ce0198ec71d7503b643780ed01e508361068b60822b001c26c8219022a438a166d04102090a3e00a8c5d0596308a140c54d106109be28e80c9134500f601e81fd03ae0504113c86d019e20fa0cdc01509360e8400a826f033621c41d5801504de066c438828f050213641d4819f074231cc6368227103240fc45985a9116a) (ReplayFast.packedGroup 6 0x86400e803b09b20e9c039851506f20e0c07180d10162011c6d0406b8432007426c87610822025c039851501c501a6010803b03363e5c10c803f003a005426c806900fe10440398515010203240c185eb0a3a073404c8097013a1d82034c03f003a24ec010803b03363e5c10c8069030601141374069843200ec00a85eb0a3a268c4f489d7140e27e451d82cb040e209c8cc82951045008601f80e9003a00ec0cd8015000e1364296853103fa29b419985751e66011403481810a7a0e9c78b925f042a434c16e823500e6145449d85cd067a0084084858505d2125c0a8816f24b2031c24582b300d602b414091c6815b01fc53a83db1a6a374467089491ff501fe3c2875f006e1fa2035c0b901020adc16889088043007400a82711dae0ba401080b901020b443f44021804201ac50b8e2519b634b453a918280d70054035807f1a32159c6a6407f837639dc33983db0cce338455b919b1b1101ae5168ac11a7e33b40088097038605e2034c4110039011601f819b002a001c1668106807f0074208806b008a019401d84d9074e046400e801524f200fc1bd807f043204bc064806900d6066c00a800725020a7203fc03b0336005400384d90a5a14c492f833305ba434c0a6807302dd019620b801c808b007420b801d0822011403f821900d60074269803b0336001c26c83a70742054c0a78399007a049c925816101b602d407c83610192145403280ca80ff01ac00e803b0336005400384d91efa3e5c02084151afa054a022c06b003a00ec0cd8015000e1364298807f1f2e10541d38497008901fe01d84d90a5a00542988333003a066c0038215007a01b60a98203092d01ae074801d09a6066c00a818101f6060c07e807f00da0d241a5803d082e049c05690dd00d6005401d8219019d02b600e803b0336005426c85750b2617ac29e853103fa0e4c8698b8f082214542e6833d015a2ddc04082b7101902b626c851500760e9c0cd8b8f06de005400380ad02a204942428ab7156239f454983db1d4502b626c851500760e9c0cd8b8f06de00741fd80d901b604fc1b08133077e089412481a314ea25fc0788ce080db00ec07e819b030603ec0c0801d002a085403685930b2217ac33f903880db066c0c08183042a005486e806d0abe00ec05b801c80ff03f40cd818301f6060408c807f0159033e28e855e816f105c28e40ad8b26007401d801509b2105c29682190a3a029415e822d17e635447388b7b1bf236a4680801b169502961c6801c80ff00ec00e801509b217ac20b853d0a62497c869841100e614540b785cd00fd026e00a8b7c80ff04940d0406d8076066c00a84d903060c3a035c03b002a1364298852d21ba3f9a034c51d16f901164a78152803b081400e4041807a00ec19280630aa100f600a803c803b473c0ff804100d201ac196804507560a441458347055a0aac03682e100fe11e400e407f88c615d404d847900fd026e00a8bd117822ed45fb8ba9059621d43c887f303861c7a03fc15d02de458c23980ed00760dbc61a8dc71bc22824223810f0f3501b6148905b21b61632022c06b00d201040ff803b033613640c0810306de0c6c143815701360074022806d02ba04fc0cf807f00363eca03fc0151916371c6ea802d168d01b600a8bd113722f045da8ba9002201fa022c15703fe0104035831b050e026c00e819b00d20b840818015065a16342f581810076136401a838f07122f6403680a50a62090c022893f048a0b7c2aa816509f605747668117038a2ea2052cfd1219a011203fcbf716962b6a036c0151cd637ac6a18b6f16963672021c04313de2032035c069008207fc01d819b002a001c26c806b01d2060408482e1088211c422a845321ba09b408a801d0a6601fc09f813d033e0e94052806d01aa0b9c05b8d57166e39ba052c01517822ed45fb8adb05b62fd203fc26d003a05747668bdd17822ea45e88bf5015a033a035c069008207fc0cd807f027e0b84075806b1bfe00740ae80e480d703ac034807f05c2066c09f904b008207fc00a90dd014a23ac0ae806a814b08b405240eb808209b203fc04104da01a40ff803b0082066c00a82e102564374830807f06de08b409e817b20b211e4161830d19be0b94035407f802a4374830822d0c6501a6020819b002a001c034814f02a6253c1cc82fd24b20b7419483230b1e041403f9061078901fe01d84d90a66024c1738201025a056413e807f013a0f0c6894069a48201a2072d1ad17a102de05b826d04fa0b2c0fb883c816f3bd41658d1c80db089c3c8406b8b1e09b400a806b0766218c432885310ce20f42b785a917ed01ae00a8ef5176a2eac5db82cb1ce901a60ff804102ae066c083801504da039403482930b2202dc035822d092e314c8e68c5f1d7e242c422406b83360514136803b002a001c26c829f14da0e9c75f809300d603ac06490f7123101a613680070076066c00a84d907560a4486b814d0b1a0594197849705be0e9c75f806d00d6023c78b80c900d209d487b8b0e81cb066c083800701ca0eac148814d0b1a05bc197816681cb066c08380150526164405b816f028a0d04183817e816f1644136819b000e0534077906b045901060cd8015000e086c0b18161016e010409f815701ca44347a182ab068607d40829241052616440bfc2690bd208b205cc0151332)))) (q (q (q (ReplayFast.packedGroup 6 0x8400e803b002a13641d683a7006e00fc0fc8511248a0dec18480910a6204bc0fa8345007a435c0c785eb104e2094064851d051e09ec58e4037875a001c01d84d9074e01640068035003a066c09480150a2a026409283850ba225fc40f88130ebe206c01b8077011e258c09e813f0c62203440c86ef041500de0228807007613641d683a70042170487f80fe8047086481a8214800f01640068021003a066c00a800709f607e419e85cd0ba20bfc1a08125029a02ac0c7400d803a105c02080210076005426c85310a5a29b400681d30e2208d40e781c7016a008400e8f350b21003600e8419002a007401d804109b214c42968a6d0042134c01b810d1dde048491880ad06960d1c1cc82b5055e3c5c0638591011e11040b8804701be095c02f800d004607d4208801509b214542e6833d077d008e00e819b002a0f8c24b8ef8801b005402c804903ea0034011802f0085008e006801501ea18fc304801722850036011800d0c75017e5d189cc808f486c0cd81290ffe1d743f887f30fde06641189047028e1a642ac80d2806f010401b8007033600ec26c85310042007487f852d0666005492f82dd00d900de00e803b09b2080c023803b011e007402084a9002a1364298852d0666066c02f8411006e13b41c181c705be440419381f90b9601fc19e83bf024a25fc0b18303174a210201bc03b09b201042968531066600840cd801501be095c5d1806104f601a41658037027a0b7413f82fb00e20494288833d150901a600a806880c32e8c010801d002a189c1d58061006e0b2c034cd47039632a201bc767006e1e42030cba3002a070c0e48cf480bf011c00e841100be119c06f8057139a008412b80df002a0f04030827b2289018600a9145008a005401781c513ba19d202fc01d008212a400a803b09b214c4296833309da071c16f9101064e07e42e5833d140a159c51b4047803a0104254807700761364298851907f61ffc3ae8231008e027c31c87210a7613ec208833f238d011e3ae87ff003a136420887f504ee01fc19f84fb06aa4912020c01d0076066c00a84d9008e02b4032805f0706106420883a700c2086402090fb011e06140318ecf069201cc28a85cd067a2a0414c807f12fe2b241df82ce80c300ec26c801d008e019402f8411074e106417480ad016a011401084d3002a1fac0489203025e01e428e807d0bce02a476b80c90776264202fc065008e137400e80bb0832011441a80210076066c094801500d21d84048818f0bd61f34064851d1e9220ea023c01d082e074c022801d0076066c0038099008e02bc163875d0ffe086403b808f030a3b3c21f404783a6011401d8015000e011c16390fb059d011e04c81d3003a00ec08d80df082200ec03e821900c6021c00e801521f6057c1a4804109b20e9c0398515008e17341b8833d15020efc03081e700be1daa03ec0210076050c28e4047807613641d38045002a01cc28a80cb00c6010487d834902be173419e80e71501011600e803b03fa011420c8090808b07f4010801d00760054023867f0402026c05680b100f202d404b809d0832011406481c3245a3bd46a982cb00f90116010801d0076136420c841101920e9c0c780690089025e0588096816b0de400e40b1808e026c056803b03fa007433f8021002a0f0c15180650a3a436c2f385eb06860d1419781cf0526161417440ad804200742698eef24620ae4174409b803a0e34023407d807621ac03e8766812f00ec0fe801d008e19fc04d8200808f07f401d84d900ca14c400e8411003a025c01d84d9074e080402381fd0042007486d851d070a0dec058809b013a007c05682071a5e00b469b40ad9afe00b46c540998832007204bc419007608040fe80150192026c2b38b371645011e0fe8021003a00ec26c81d3008e025c032841908220e9c04c80c90236047c10682a30fea1ffc3fb8011073a147c58e8ffd0401026600e8411083207f4032809703a60084269803b09b2063c86d83430a3a3bbc057806b0eba01cc28a87e90132020204bc01d00764812023c1fd003a00ec26c82f5008e42d403cc021002a268c4f489f91476061c4e24021803a105c0104047878601e2022c0ad0eb9008600e8419004100fe00e841509b2044a010c021008a00fc00e83fb0076066c00a84d904563e5c10c851d008e01ac26e841106f20e341d3812f012e02d406480ad03061dac3ae87610ef21d4c3b984f70442130418f82a50e2e3b6c3a282e30bba0b741628766816b086404d812e815b00ec04c882b0fd6480c50c83db1441026601d807d0f2e1fdc01b89e9040e27e204bc0210076066c7cb801d007e0864022851d008e01ac1c680151e4613ac156858f0abd01ae10c803b002a001c03581d3015e1d743fb82c700fa2df4100406b8076136400e8411074e0fec01a893b06f601a41a6823b02fa074427d834707320ab40fa840f02ee0164118826b0a75011e01d802103363e5c10c80450a3a007400a84d9008e01ac20880730a2a038c09285d1067a2dcc67b8d491cbe368404c801703f501ae00e803b09b210441bc8383071a0e9c28a8a191422268c5108a2b146901a600e8343068a02f40e74045802a17ac19a8044808f008401d819b1f2e086428e804701362d12023c03b0042066c7cb82190a3a01a401a81d3037a00740358411013a) (ReplayFast.packedGroup 6 0x7c03e8003000204a47038d6f1f722f5417582c9131638443be81df187609c4342822f24ee3b0c7768e9a82af19ec34584cd034a064a0a9c0db0296053603e80d28297036c03e814482930f6c10381488053083c01486c706d505260888191034a1b3c4b584cc828f178427a91be828b15a407d413d8046387208ac569091a004400b80030002231410783dd03aa1b3c0b981751d8625ac387808320163ad42918407038206fc05085610d3618c206dc13d2252036c065813d0229050e8fc8dda822b490c01983db022a481a095c12b1ca904c6741895c822b04a4103818d022a04c4180414189ea01fa09ec13d224903966db80e51b6503666c580d91c8104fe6e791ed1abd04f606580db212e479a097c033009a17e41ef8356822f4024345813f214e1b2c804867b18de045c7d48271025e12f42a08ee112d21f541b6412f806604bc6eb844506d1036e06d8133804644ca076c55d16c5036e8928133027a036c026802b0c1e1c1c345867b0cde032c0a080ed028645947598377194a06a428084e11f6d050e026802b028503b60658141009a00ac30086d70c1e1a2c0a28ea122ca03b46ad4145809a00ac307867b0287050c103901300ba379a0a1cd9900e635920a0c04d0056183c345867b028245946c381c51d1a0d946af4141805636248f68e3e827b013401586010dae032c09e8351024a23141ba81411d42467a0a0c55b05a639b209fcc6f22ca482a09ec04d0056180436b860f027a04fc462834f009a00ac307868b05a638a48b28d7e827f1a2c70d91651af104f6026802b0c021b5c89185691b5a3a846e14133807644c2097c5630aba392a096d1bd1b5d04ae2ae8dde824f032c92181258196479a091d13516b103de13d80f6823f03246ee411d85a6364a082cdc313fa37140f481048237076486f4117a2ce0f7c0f4801c820b00940e18f4f1da237ba00ec2090056013c8b381151a0a0a9c2fc91f9003a079418c871503823b0c8578e79203503ce060811d032a0414220827101e50456027802b040e18b2089cbbb06b9043622a82ba82130e3c1c38a0c820f2ef41338d8e8207070c6948f4e81ff007c8bc40fd815617e207dc01f233903e600f8d5a81eb111c00d80331efe447c12f40f18066005c2fc861f03860c4c65f801281df15745b740ed80e635c2075c55d1c9d039e1698e4c81cb071405540e383d20c4a020c053008103864fb8b2f019e366a06fc25d0139036e2ad8e2b1b0207a46c0916716b503660e282a681ab15a491040d3803e36c205fcddb153e2cfc05f8d6081a30cac92440cf83862e2475640cb89f20d4c03d40c983d2459a05fc01703ce07ea05ec3d91efe108c75840bb9302077a05cc01f07b23dd205bd13903d61b0a05ac03307b2015c00d818d08463dfa059c3b103ce132a058c3cd1f2902be1d7831c815b07840fe819280c3455c03040ab92d63a0c2f084f500663aec86f827103fa3b8475785328153009417740a58a6e23e204fc05703d2023a048c0570121027601287928137079c1894099817e01f204bc3d900f21b3c0c8405b838a00cc1ec836700b6401c36140918c1a43c2047c1c504123ae4342868312d6199c72e90128113107c78c4007800e4982043c0070ea902060038fac80ff001c7cf407d800e3baa005c007001501ee00384da807b3dcc35f803c80f30f641ab4073838a01a2006c033038a007c006856b250501b680f8ff50d720f5c37c853512d101ae019801f04120f6403140698c1e3a3433d81b880cb12140c8406380b64242030d173192d017e02b85e11fe6430c1eb81fd06ae1a1436781df04720e8a023c3af23ee00f2022c61f21d5010e003834f1ded01063068dee807f07848fe82b0804f0eb4013403d80ae05b201dc00706a23bda01bc1c3204100c60038ef6804f07841584023800e3bc2007c00f021e009a010cfa71f22038200ec02b1a4100562f08ff2801b3e2475d4007803a104401d801500ca008c006800709f60084109833f00e6052a010c00d000e13ec01d806509b2008c298852d0666005492f90d30b9a01cc19e400d8076019426c80230a6214b4199800d01120072003c03b00ca136401185310a5a0ccc0068021003a00541bd800704660cfc92281f3038e00c479a814880630034010801d055e1c4449d4007803a0034032803b06f613641d38007008a008400a80730a2a2a845498a5f156239f455b8a850062015c13d867480470194003800d003a00ec00a84d900460864055808f0662018c767834900e614542e6815a804700dc0328007001a00d40228021003a134c1fd803b033620d404c8761012205a405086390e42008c01e807102c200fc035853b024613ec1a5833e807f011441a81690ec200ec4158007003a0fec0cd8129002a147403e92810f9a032441384c3202900f604c8023000e01143b0801d07f6003401a8065106a05a405086390e4200ec00a84d903f213ec2889089061214740fa83450bd5008e00e800d00ca00ec1c28091008a20a426c83a7000e00840398515004500de052800c8047201c5398140800f00740328411006e01640068045003a00ec26c80071052491401e80b30156008a01ec059212a07e401d819b002a04942e88887007a023c09e813f10d222042d5897c807b42540228829004200ec87f807b010100de02c800d008a)) (q (ReplayFast.packedGroup 6 0x1fe1d8901e800f032c0148061000e01f403f404d82c2081c00083db029212140268ef880ff006c00b801f00022ce46d78a99178605840118dad07b6356c17b8149090a0544026c14f05820cea016c4f50bc21cec380400784e600b4003802900c201346ed81c5005601fc9138d61040e07ec80981e10cf619cc33b86d50cce3a040ef82c10e02121475580bf1bc20eb4808901d179101fe6ed81c500563c3c809867b0ce619dc36a86671d0235840ef82c11bc2404403f80bf1df22f2203fc48520ba377a026c04d00f7071401582a723290136003915e805b001c0658b3d1b9e071401582a71abd009e27a85e1217a051a003c07b09ea001c02680290b4e009c4988933164a2d0c5a3807f167e00b459c4027800e020c003802680f7001c02680cb00f60d8c8368081168a2c945a1820903d20e7c08183af13360e2c59c4083823e358200ec0c9003a37c2040c0511ee901ee003804d00f62d1459d8b25168608240f481e30d06199c7a78381133501ee026800701963c3c0118dc320da35741cf8105075e058a013c027232900b6214803c804f03248794007809a032c03d8007005a2cfc6b083db00a2081c1ab86850d9e009a016c02d00be4652016cfbb00a20f6c09886850d9e4654103802783b6009c7ff400789e2033c065802900c2013403d854109e2020c040807f249e25a40038dad03fa0f5c6ae8dc7085203541d682b103c200b408882d9046d035674a8ffe80f7035401d83f920da13c403d8b4504322c94104882c81ab03541b183f907b613c403d82191ed9035604b80d189e2033e0038dbe812f13c400391dc810713c400380d4809b032c8e4402da1a641ec8194029812e036c0658029009a00b404180878ad2449a041c083003600b42b48087038a0344067900c81cf0b4c51440d180120344070c2d31931034680580cfa4de19ea043c00917c6052c0734083805a00cc02a808300e603ba041c0550066183c33d802d0012484c84b8082805b00cc02a8009005a006c0438b3f091a44dc2238e9d02e5021e00d8009010e46ac6ed81c501da02861698dde810f006c2468115062a04ba016c02d167e0154019860f0cf619bc85286d7001205c404381c522a6404c74681a9052e43a4070408785a62db2026c0a1225202840268011003e000404b85691682071459d80cf010e2d12067cb3b022e0344067411793320ddc59340a1809a006c06580db012e00a40508569022e052c2ae92471ca9045e5f1815b23610286026801b0196036c04b80290142376c8d581c501da377c0438dbe81db0f7410782d52015028602680cb01b6025c0148009022a02840e282d316d2359c19b8df081b300241698dc48143013406580db012e00a408a801b003e454407480a0809b032c06d80970052015402680d901da2d645b28c5500e62d3c0128377133d03b62b480d9967e04d45a080d901da009459d8b3906ee266a076c1c5091a015430786010c0a19bc33d86d70c9a06a480981e101da466c75581d7075a04dc2ad815500ea292a076cb29010e2cca070c31700aa1814326848d164a06340eb81390ac21a7c63440d9968204d4592809f019f2ce40218b42818b071424680550c1e3ac433d87072026147c270404d8196036c04b802900aa002401582790cf6013490985690107020c133900d2361020e2d3808301cd013606d80970196013401440a181b6002416980970252389c70983770312398c0e980e0809b01340158085038a0a9c9238d66810b491c6f4404d80aa00ac30086d7118a050a014c085009a49cc0048029024603da014c01b00520f7c16b8569236d0216026801f002246bc6de8daf06ee27fa026c08501da0134923802b01b10136015804d0c1e1a2c8fc8e7b1b0d021659e804d0056183c33d813e8107015401586051dc6180436b82790e2619ec10783dd019e47ec6858167010a020c2918525037e0674201874d0c2e1c7405087470a7d025e06d80cb018a045c09681452252006c2b4848d00aa002404b817385a62d1204bc0331d3a111c04b8ad2828b04b408b912900660d8c2b4814482e30f647294145891a015400482d320da3ac2096d273022f00cc004804d022e007c00d812d07b605140b8817502e6052c13d8ee7040e04720bad1c102ea050464c4175a4de1a2c73d91b082e30514008801f1b6205961c58a00828b006c2468115062a15a4097c00905a64532096d243022e048e00d8569005300241698028822f013401986010d9625740048117025e03de1698e368053374c6e691d107be00a2062c0db018a04b4091837516ad031606d80cb018a04b402a8009028a0044067816506ea05b407b836f07ae3a7c0b7c2d31c1905b6004816985a636da0b2c01102d2487a0a2c0db01960314096816502da0dd411e81451b6105b60b2801b243e08fc2b48c4100fe052c27a8e2082cb05941ba816d24260e044f940f7888203dc2b48c3b08ae098a0b6c38113f505960b28169a42648220b3c3dd1e5105964fe8163871636b2096c135001244cc0188396818b031409683751c39031600481351c3203140188e3482bf070c012806882bb157456d415b8056081c16480bb20250566368913881c301340708c570432081c0b9890682a709946ea414b87ba0b5a06dc0db029644a206dc14b01b600440a9913f0196036c00d814b02a6) (ReplayFast.packedGroup 6 0x359a015ccfd00ae00ac4d740678ad2032c08b8033178e10ac02381c303d63cec339811b0009011e0658a22807b00a402380670ad2015c03d812900f2456c215803b004a07ac002403b8b4e249c492803b140a00f40b5407980ae27f4045809c80cf15a402380291aba0d444f88bb9038610ac0188d65075e3cb47c640478052032c08b8569019636f44ff8bc706a2070c21580311ba207a479d4029800e01ec01a80290046049c0238d7700ae01fc0598e030066019c5558109014604b45c783ad03c2132c7068059221230ea033c07b0052008c02380b31c0601fc0938d77018e04a401980570b4e158c2fc80671c2201e4705805f1c1902ce2b4807f808e091a02cc1810275011e093800700f600a4089804700b202cc03f803300ae157455e90d5025902ce02c80d5008d01662b480478226049c003807b005204a42d3811d12ca258402c8a9f071e04b44738ddd008e378202cc00700f6008c6df800b019601640f380b30762033c6ef805f1bc6045461684610522112c141885c822b002c26b8023030204544a6411d824e044c08e8028825b05848ef411d80ae01ec003804d0066044485280af0ac2156c05e8df3023a05841c780a311ce01c208ecaa700be2a8a08ac4730a821164927896924c6491201fc427203100a608e8029006600fc6bb8057022a36c45ea85630c1e17e403c8e110cde38347bb805f1c1504568cf803f823a00a405f8007022604ac01f80b980ae00cc852860f0aba1b043378be904b63ddc74481e1017247f47ca40b980662ae405c8114807f04ac5e48057006617e403c8ddf0a0a3a2401f917e8257015c2b48033214a158405e80af00562f345e9805f179d044e8cb9206817f00cc089812b017e35bc1788bd4817f00cc03f804b017e2ef2095cdb11ac22f241d881e70c223782089c569009600cc0898d5b03ce429430782230dae1a2c0fe820903ba36dc160802d2275044e02583b1022604461d8804b006642941ae86d708422332014c029026503560118e228193008c6df4029823a03242b4812b0102001c096807b085600a401781310046028c61481811f2e02341eb80d5075a0e3c0fe8e931f2a370c0f081f1022204ec242821705b23e4a098c381153500a62158028825b008c5e2412b8ad2048e0118d5c8193048c0648569070236b2064c1e700960ec42b4812b08560d7476a80c90d8104ae1c08bc4824715a41c08d5c823b032c92180cb04aa032c03d8117000e04f408e803317c215a42158a9d0146447479b8c2b07ae3e5a08fce89209a0d7208ec033023a2f7c1788dcc823b00cc5f082f102a646a208bd1b51abd045601f8aba805710ac01541138066044a056c0231af500a602b8601005101ee056807b00fa007c89741079cf601e43424105869e0472056c07d015903be0e18033016e096c8818ecb21ce008413d83b7094e10bc8dd40ed80660f640ac8dee81c7070c0198fcf036e094c310867a81b7070c0f38953020619a40fe8e8320660f5c89c40ad815a01ec06580612486015406d8d6f00ba36c206dc0cb00c201ec05680cd2485033e1ea81f91021033602a8033019a481c02e91111bb90176019860f0d2e1a2c02e806922b206bc0d1818a819b00cc02a85f9240e48ac03c805f025500fe30086c1007e3a22056c0ad004601ec71140ad804602b2064cec10c2606c2056c07b1b7d02260658dcc80f715a403e80fb019601848ca8053009a429436b807b069e474c0b8838b05a6281c02180e31be101ee03d91d281070bfc779858e80f7014c019860f0d16429436b848d1d621af40b8856100a20f5c1d68db71b7601ec27a85e11b6a14cc0f48f2e8103008c6d6407ba06602b4158405180660224015404f82e2359a026c02323b900ae85280298d823e3a00ec0cb23a5001e00e802900c2001c060802b0036057456a402b803a032c0148061000e0304061802b167e2b5c5ae8aeb04b600bc13d8b2d246e183c337869704a2324c7c3402ba24a00760148061000e0074015804d003603048bd8bc8809b013c2b4801b003e000c06080c3190201340e28337008637ea027c01b0ad247ca015c01d0056032c0148061000e030c03d8051009e081c307867b2026312c1548dda80a3361402880c91ac101ee00e8569005601ec02782070c1e19ec809915e803b032c0148061000e030400e801f003602045ea8c4d06ea2f6c06d837c8103004400d801f018215a45e1838b135d0076065802900c2001c00e8083010203340288d84819b020c01580090c1e19ec91c91db0239020e0158dcd04f21a2c6b0916516d2377200ec0cb00520184003856906be04d401580090c1e1a2c0419165019a0dd41698b6920da0072066c0311b69020e09a808306ea356a064c02b0182041a03dc07b1ac5020e0618d5d1abe30742239086809b309c5e18db305ee097a003c007009a0324893404d80fa020c00d801f000e032c01480610192033c02680cc819f0324067808281b7081c9378156809b036c5ea804d1c0d036e00b801f2315033e00f8d6e819b0324041801f0046380a043c043144d020e0038083010d01fe02b90a50d8201fa041c0830199005671a8e3b002a38da066d1b3000d03262b48006817f031c1d881128107001c040c207009e00ac469824f03dd019e00286250c021c341da81ed0a0e3a24033825d0199))) (q (q (ReplayFast.packedGroup 6 0x183c0628e8d118e1584337867b04c201240d49153043e0c5c14282110d221a7201dd1eb009e04ba01cc03322a2006c85286cb00be0212013c125000a004c003802700b2156c01c8dc7007601848c980c306ee010c4df80a9186100ee00d8045091a00ec024802506ee491c0218a07009b027c5024049838a183c3048eb10cde19ec32783d70352404c0fe81d70d1a024a01dc04500760094023c37713e100ee24686091d663ac437183ad07ae0d843c0836e807347ac0978043013e452a013c045026a454400d8db30ac2009c0128dc100530ddc5014027826a36cc617848d0c123acc75886e3075a0f5c1b08427084a1104013836f1885009e6e08f331bd900162b48004803b005c562400580fa03ec00e8027000a00bc02b855b0bf23a0c88c80231b8d009e014801d000a001c03b84e312b6356c09184470076009c88e835900722a240308bb9075a04b44f840298026457a002c07d00090086024839a800b013401983630026001c065801d000a071401d80211ab6309c54c802900362f0c023856100c236ec24c804f1b6e1f542f08afb0e023fdc041404f806643c477481708053015c0e280330026001c0278061008e2f0c05a8028809f00cc06280298bf215840728dba804300140e2801d009a00cc003805b004e018401080570ac215dc741896b1f4e454c22082711f0230cc0558c368043013400e802700c2007c002803b000e3074544802913e2008403c4027803e009a01dc1c5009e00ec6ad404f809e4652002c01d009a00cc0098d631b66007c002404f803e0442014c181003e00cc0518f97011a0f5c0fe8062804f015402840158d92017a009c015024e004c027802700360044014806700fe017403080c100f501762ae810702823952015c00901c100a6013801b003e005400980671ade00a412c8bd48053007c00d91c1001239fc0b74027809e00cc00a81270026001c015806700ba018406180c100e2015c014838b004d01c602e8033244a308413d910303860e2c4fa405d8066015485286cb00be0174082402b809e005409380130012001c033807100c2030c06080bf00fe015c01480810056157405c8e0e8103396c05c89c080ff0054033918080e303348ba40678ad20052027c013002a15a402783751c45013e2b48e230aba31547074015809e01c40338d6107160052033c071000e004c093804f00ce00bc069808100c2030405f8de11ac23d2c6d88a9f0202015c132811f00fe2802040c0cd1b6101ee1c589b280e3013c03883751b7d01c60278db10026013c6df80d1072d019e8d5804500ce36c46f08265013a0592033c0452356006c03380cd234d019e8d58dbf1bc2099404e83811401017e1ec8366809f049c009800900be00cc027919500ae01c403080c122b6006c46a83d900cd01c602b8447006601be004848d1d3a019e2ad8066809f017c0938013231e00cc004848d009e44dc00d855b031a0f64033c2d31bed013e019800905a6013a02fc01300b20dd48ee4059826a4672027c045232647ac00d86010dae013a022c055247500de029805c806308241ec80dc80573e1c10480e6805300440e18ffd0066037c842860f0bf207f433d8e831d7609c400c8c50804f26cc00d860f0cde3ddc043401594020d3c0508209020607a40218ddc802701f400a8013003e45d42b480158026004400f9141002603fc00b801f01f236c4065800700f636bc0118dad00162abc0b0838f014604b403783ad11ce078426585611b6e36ec02c82bf1dc2413c86b859d11be009a009c00700f6032c0148015005600dc01281c3002615a47038d6f00ae008c7018ffd1876011c0188aaa8027070c012807b0196004c2b48069038600940118d7b00ce2a4403883ad1d96407c12986b9008a06b2009c5691b0a008c70c8031156a01c407183ad0026076479e40378ad244fa015c029005636c406583051b5e02046ad8057062600dc12040478302363402382c103fa02ec0db403b88d6254c6db85610cd202ac6dd403780ae0c4c852908503c21b5c0fe8209053636da015c015005201ec00380cb005603245008d611b9a00ec01b8ddc8077070c0768ddf01b6017c54f8de32046038c61681fd008d00ae03d802b004a007401d8005004101c60e1802502c2407403881e1012a442c7a7400580ae001478c841f0d6e3e3a010c00700422a24033c04b01e100860e180e303fa011c60e844711ea00fc010404783023df404683d7014e03cc170403b8246015c04b831303d2008c6e140318092026a015c047005633f402b8033214a158405e80af1416281c02f8a04805701ec09489f113fa00ec2148a08802b00a4065802b011600547038bd51ade283412d8066802b032c018913f002a02cc12d80b71d960e7404e40b3838600cc5de806980ae01a200acbdf1b0a25e44bb825b016e08a47e783d701de082400a4031819644fc0e180b3019e096c8b5809d0cde015c35f8d7b06a200c46c88bbb1ee5033e06580b3177a015c0af40b3838600945ef8d851c3245ac1a8866912d637bc07b408b805600a40658a011b9a358402b8bc900ff070c012803d8a0a3a32015c569005200ac01e89fb004a070c5e18d5b00ae183c33790111b71019e02b809c807b032c12a402b805200f40338569005604ac03cc1c3177210ac05b8f8f0ac20f6435c8d6b0156) (ReplayFast.packedGroup 5 0x82412882c1004a3df47c983d700c90096629802d189d00763358e810cd225ac0da824f03bd005e0e2916b0cda1a543358e8104b601541338033015a015400b400d800615740068009038a000c002801d17260b24029860703d22da45f2401d80120714001916b0cd63a0400e8003000a032c62380c300c239ec012401d800607148b5866d0d2a19ac740866f04b6002400280570c1e0274019801700c2323c0618c5513820ddc61d4017859225bc0c540098012000c2ae800d800a3652004c0030aba07147fe80050196015c71c4003800600146b04003803a001400980070196002400180170022034c6e68ddb153e28049238ddf013e023c6ee81e10161002600280131bb60074004800d000a032c0178dcd01220282012c00901ed0076002814d000a007403e8db0803b001400680131bb6032c6e68d6100ae071400e802f00d6377c81180fd1bc5008603e8bd4801f01f46b7400b80160d3c701400d800a004c065800f006600346ed91a71b9a46ac0e28055003600f2006c00f000a30b4009800500fa032c1b183951b9a376c6b0807d1b6201ac6ef83631bc200342ab82711bc61784770810d0b1d003e0028013000e003c00e8d610042491c6ef4021a356006c06391a700aa04a46ed85190122027c04780251bba07840f38a0109e22a7c0518f95222a0d242e48412803b0014064400f811200162b48027003a111c0178125000a00240098007005200e401d801b001e01041698d67140e015c01080f5232101060138013000a049400e8029019600e4223803b001e006c0e28363000e14641ec80b51f0603744f8804b03fa2a24747840b07e100ee0e28447001247cc01882d323c500e66408d63016a0212014c01d004e0494002802f00aa111c037401d804e00bc0928005026a002400e802901b205a416983770086359c50382ef1be100a60028125004e0074003802900c2030401c801b038a00bc0748135002614640488d5d1ab6011c1bb804306e6043c0e9812120a602946b24039826a00248f98bc305a6010c8f1809f1bf500a62468055005e0024014803901b20b4c1bb8d67009200445034039826a05b2014c02f026a0314008802923ba0ddc021804d008d00a65b48d5b013e36d200ec027005e049400281350026007400d8d631b66370402b85f912d602140178def038600a200ec1351902358c6e08db3010a123402a802f007237bc020867b0cee004400e86d51d023aac75c83ad03c20d841bb807501ae26d201cc55b03860ddc51840278ad2049400280090026001c0228027007200ec0308b912326030c05a82d3186500ee01981c5008a01dc246803b0036)) (q (ReplayFast.packedGroup 4 0x400240038ad2000a002c56522e1000e2ae8c8b1a7633a4000c0090196001400186e5000e006c00f8003000a000400580c122dd002e2ae807d1c1d000603081c5000e004400d801f0006001400980010042003c2b180170046002c03e8e11141a30ec006801504e2454c349818a802b3d1481d8441072200c43ea8e0c801b069c12591591302454a000d1810022006c00f80010aba005c015800d002a1a2c73d400d97fa003200bc27b201a19dc33c8e810d2a45640d3818a801b2f6c4d9837717a9001e00380098006001400980ea800f006400280cb1b0a032c0028019003a386400b8bdf0012311c00681c5000e009450d8119004e06040ca902524ed009e00c80050196000c00e8e19006e0182012c0cb000a006400e8009188e005c5ef8013006a02641ca401d801a008a00cc01900660034001800501a9006600b800d0006001400c8bbd003a0094030807d1ade485402d8d93038a02ac03686690d720ec40d5835b007e2a42012c05500e500760568019838a01a200bc0cb000a000c3728003001a00240028007002e018400e8019006602b200cc007000a000c004800d002e01842b181c522d6007461081810cd225ac7419103202609c40fe8d97021600646bd401d838a45ac33686950cde1b542b1825b00ae099c00e81fd0366) (ReplayFast.packedGroup 0 0x140018000800b000c1444001a3aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28680 : (runProg 6 (evenMask 217) (s28680,get4 s28680 0) p28680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h57 h66 h67 h69 h82 h83 h85 h89 h100 h105 h110 h111 h114 h115 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have good : Claims4 f s28680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4302,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1151,(R (R Z6832 u89 89) u105 105),Z1151,Z1151⟩,⟨(R u48 Z2039 48),(R (R Z7307 u82 82) u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3319,(R Z7732 u89 89),Z3319,Z3319⟩⟩,⟨⟨Z321,Z4602,Z321,Z321⟩,⟨Z1377,(R Z6958 u82 82),Z1377,Z1377⟩,⟨(R u112 (R u100 Z2286 100) 112),(R Z7438 u89 89),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,Z3515⟩,⟨⟨Z550,Z5163,Z550,Z550⟩,⟨(R u96 Z1556 96),(R (R Z7082 u82 82) u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2750,(R Z7562 u82 82),Z2750,Z2750⟩,Z3764⟩,⟨⟨Z761,(R (R Z6644 u105 105) u122 122),Z761,Z761⟩,⟨(R u100 Z1854 100),(R Z7175 u83 83),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u57 Z3015 57),(R (R Z7657 u85 85) u122 122),(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4056⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4366,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1206 32),Z6859,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u57 Z2089 57),(R (R Z7336 u85 85) u105 105),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3357,(R Z7778 u105 105),Z3357,Z3357⟩⟩,⟨⟨Z379,Z4666,Z379,Z379⟩,⟨(R u32 Z1425 32),(R Z6987 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2350 48),(R (R Z7495 u82 82) u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3589⟩,⟨⟨Z613,(R Z5973 u82 82),Z613,Z613⟩,⟨(R u32 Z1582 32),(R Z7105 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2807,(R (R Z7587 u83 83) u89 89),Z2807,Z2807⟩,Z3831⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6742,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z7208 u82 82) u105 105),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R Z3101 u122 122),(R Z7678 u85 85),(R Z3101 u122 122),(R Z3101 u122 122)⟩,Z4110⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4434,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u96 Z1244 96),(R Z6889 u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2189,(R Z7363 u105 105),Z2189,Z2189⟩,⟨Z3432,Z7804,Z3432,Z3432⟩⟩,⟨⟨(R u65 Z437 65),Z4730,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1466,Z7022,Z1466,Z1466⟩,⟨(R u48 Z2409 48),(R (R (R Z7515 u82 82) u89 89) u105 105),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3641⟩,⟨⟨Z650,(R Z6221 u122 122),Z650,Z650⟩,⟨(R u96 Z1643 96),(R Z7122 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2867,(R Z7619 u83 83),Z2867,Z2867⟩,Z3878⟩,⟨⟨Z991,(R Z6772 u105 105),Z991,Z991⟩,⟨Z1954,(R (R Z7235 u85 85) u122 122),Z1954,Z1954⟩,⟨Z3180,(R Z7699 u89 89),Z3180,Z3180⟩,Z4178⟩⟩,⟨⟨⟨Z263,Z4498,Z263,Z263⟩,⟨Z1321,Z6928,Z1321,Z1321⟩,⟨(R (R Z2241 u105 105) u111 111),Z7397,(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨Z3464,Z7835,Z3464,Z3464⟩⟩,⟨⟨(R Z506 u66 66),Z4907,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7055 u83 83),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),(R Z7541 u82 82),(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,Z3699⟩,⟨⟨Z702,(R (R Z6505 u89 89) u105 105),Z702,Z702⟩,⟨(R (R Z1763 u66 66) u114 114),Z7148,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u57 (R u49 Z2907 49) 57),(R (R (R Z7636 u85 85) u89 89) u105 105),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩,Z3994⟩,⟨⟨Z1095,(R Z6809 u83 83),Z1095,Z1095⟩,⟨Z2001,(R Z7269 u122 122),Z2001,Z2001⟩,⟨Z3248,(R (R (R Z7715 u89 89) u105 105) u122 122),Z3248,Z3248⟩,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1161,(R (R Z6836 u89 89) u122 122),Z1161,Z1161⟩,⟨(R u112 Z2058 112),(R (R Z7313 u82 82) u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3323,(R Z7745 u122 122),Z3323,Z3323⟩⟩,⟨⟨Z335,Z4618,Z335,Z335⟩,⟨Z1405,(R (R Z6971 u85 85) u89 89),Z1405,Z1405⟩,⟨Z2302,(R Z7442 u89 89),Z2302,Z2302⟩,Z3522⟩,⟨⟨(R Z562 u67 67),Z5316,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1560 96),(R Z7089 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2774,(R (R Z7570 u83 83) u85 85),Z2774,Z2774⟩,Z3800⟩,⟨⟨(R Z772 u111 111),(R Z6718 u83 83),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u100 Z1859 100),(R Z7181 u105 105),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z3035,(R Z7662 u85 85),Z3035,Z3035⟩,Z4066⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4386,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1215 32),(R Z6865 u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2144,(R Z7344 u89 89),Z2144,Z2144⟩,⟨Z3380,Z7787,Z3380,Z3380⟩⟩,⟨⟨Z385,Z4682,Z385,Z385⟩,⟨(R u32 Z1432 32),(R Z6991 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2360 48),(R (R Z7500 u82 82) u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3614⟩,⟨⟨Z618,Z6005,Z618,Z618⟩,⟨(R u96 Z1602 96),(R Z7109 u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2822,(R (R Z7594 u83 83) u122 122),Z2822,Z2822⟩,Z3860⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z6748,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1922 u69 69),(R (R Z7212 u82 82) u122 122),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z3109,(R Z7683 u85 85),Z3109,Z3109⟩,Z4126⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4450,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1255,Z6897,Z1255,Z1255⟩,⟨Z2205,Z7375,Z2205,Z2205⟩,⟨Z3437,Z7813,Z3437,Z3437⟩⟩,⟨⟨Z471,Z4737,Z471,Z471⟩,⟨Z1483,Z7027,Z1483,Z1483⟩,⟨(R u48 Z2461 48),(R (R (R Z7519 u82 82) u89 89) u122 122),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3649⟩,⟨⟨Z657,(R Z6293 u82 82),Z657,Z657⟩,⟨(R u96 Z1649 96),(R Z7126 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2876,(R Z7623 u83 83),Z2876,Z2876⟩,Z3882⟩,⟨⟨Z999,(R (R Z6793 u82 82) u83 83),Z999,Z999⟩,⟨Z1962,(R (R Z7241 u89 89) u105 105),Z1962,Z1962⟩,⟨Z3193,(R Z7703 u89 89),Z3193,Z3193⟩,Z4194⟩⟩,⟨⟨⟨Z287,Z4518,Z287,Z287⟩,⟨(R (R Z1354 u82 82) u89 89),(R Z6935 u89 89),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2249 48),(R (R Z7408 u82 82) u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3489,(R Z7840 u122 122),Z3489,Z3489⟩⟩,⟨⟨Z512,Z4918,Z512,Z512⟩,⟨(R u32 Z1522 32),Z7060,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u100 Z2673 100),(R (R (R Z7549 u82 82) u105 105) u122 122),(R u100 Z2673 100),(R u100 Z2673 100)⟩,Z3718⟩,⟨⟨(R Z719 u110 110),(R (R Z6522 u89 89) u122 122),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R (R Z1789 u33 33) u36 36) u51 51),(R (R Z7155 u105 105) u122 122),(R (R (R Z1789 u33 33) u36 36) u51 51),(R (R (R Z1789 u33 33) u36 36) u51 51)⟩,⟨(R u57 (R u49 Z2913 49) 57),(R (R (R Z7640 u85 85) u89 89) u122 122),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩,Z4014⟩,⟨⟨Z1102,(R Z6814 u83 83),Z1102,Z1102⟩,⟨Z2015,(R (R Z7275 u105 105) u122 122),Z2015,Z2015⟩,⟨(R Z3260 u111 111),(R Z7719 u89 89),(R Z3260 u111 111),(R Z3260 u111 111)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4336,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1172,Z6844,Z1172,Z1172⟩,⟨(R u112 (R u100 Z2067 100) 112),(R Z7318 u82 82),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z3327,(R Z7752 u105 105),Z3327,Z3327⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4634,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R Z6975 u85 85) u105 105),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2315,Z7460,Z2315,Z2315⟩,Z3540⟩,⟨⟨Z586,Z5441,Z586,Z586⟩,⟨(R u32 Z1574 32),(R Z7093 u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2781 u114 114),(R (R Z7579 u83 83) u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3823⟩,⟨⟨Z777,Z6732,Z777,Z777⟩,⟨(R u100 Z1865 100),(R Z7191 u89 89),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7668 u85 85) u105 105),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4398,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1221 32),(R Z6871 u122 122),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2156,(R Z7348 u89 89),Z2156,Z2156⟩,⟨Z3392,Z7792,Z3392,Z3392⟩⟩,⟨⟨Z395,Z4698,Z395,Z395⟩,⟨(R u96 Z1446 96),Z7004,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z7505 u82 82) u85 85) u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3618⟩,⟨⟨Z634,(R Z6125 u89 89),Z634,Z634⟩,⟨(R u96 Z1606 96),(R Z7113 u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2836 u115 115),(R Z7603 u83 83),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3864⟩,⟨⟨Z942,Z6754,Z942,Z942⟩,⟨Z1931,(R Z7221 u83 83),Z1931,Z1931⟩,⟨Z3134,(R (R Z7690 u89 89) u105 105),Z3134,Z3134⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4466,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z6906 u89 89),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2223,(R (R Z7380 u105 105) u122 122),Z2223,Z2223⟩,⟨Z3451,(R Z7821 u105 105),Z3451,Z3451⟩⟩,⟨⟨Z478,Z4768,Z478,Z478⟩,⟨Z1488,(R Z7034 u122 122),Z1488,Z1488⟩,⟨(R u48 Z2471 48),(R Z7526 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3665⟩,⟨⟨(R Z669 u69 69),(R (R Z6405 u83 83) u89 89),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7131,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2890,(R Z7628 u83 83),Z2890,Z2890⟩,Z3886⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R (R Z6799 u82 82) u105 105),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R Z1972 u110 110),(R (R Z7245 u89 89) u122 122),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z3208 u110 110),(R Z7707 u89 89),(R Z3208 u110 110),(R Z3208 u110 110)⟩,Z4206⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4534,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1360,(R (R Z6948 u82 82) u89 89),Z1360,Z1360⟩,⟨(R u112 Z2269 112),(R Z7421 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3496,Z7851,Z3496,Z3496⟩⟩,⟨⟨Z531,Z4922,Z531,Z531⟩,⟨(R u32 Z1532 32),(R Z7068 u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u113 Z2712 113),(R (R Z7554 u82 82) u122 122),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3735⟩,⟨⟨Z724,(R Z6541 u105 105),Z724,Z724⟩,⟨(R u100 Z1845 100),Z7161,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2962,(R Z7646 u85 85),Z2962,Z2962⟩,Z4030⟩,⟨⟨Z1137,(R (R Z6818 u85 85) u89 89),Z1137,Z1137⟩,⟨(R Z2024 u111 111),(R Z7287 u122 122),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7723 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4350,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1197 u83 83) u85 85),Z6852,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u112 (R u100 Z2074 100) 112),(R Z7326 u83 83),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3337,(R Z7769 u105 105),Z3337,Z3337⟩⟩,⟨⟨Z374,Z4650,Z374,Z374⟩,⟨(R u32 Z1418 32),(R Z6982 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R (R Z2343 u105 105) u110 110) u111 111),(R Z7473 u105 105),(R (R (R Z2343 u105 105) u110 110) u111 111),(R (R (R Z2343 u105 105) u110 110) u111 111)⟩,Z3564⟩,⟨⟨Z593,Z5606,Z593,Z593⟩,⟨(R u32 Z1578 32),(R Z7099 u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2787,(R (R Z7583 u83 83) u89 89),Z2787,Z2787⟩,Z3827⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6736 u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1871,(R (R Z7203 u82 82) u85 85),Z1871,Z1871⟩,⟨Z3078,(R Z7673 u85 85),Z3078,Z3078⟩,Z4094⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4414,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u96 Z1236 96),(R Z6878 u122 122),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2184 u105 105) u110 110),(R Z7352 u89 89),(R (R Z2184 u105 105) u110 110),(R (R Z2184 u105 105) u110 110)⟩,⟨Z3397,(R (R Z7800 u105 105) u122 122),Z3397,Z3397⟩⟩,⟨⟨Z403,Z4714,Z403,Z403⟩,⟨(R u96 Z1456 96),(R Z7017 u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2405 48),(R (R Z7510 u82 82) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3633⟩,⟨⟨(R Z644 u9 9),(R Z6159 u122 122),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1630 32),(R Z7118 u89 89),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2862,(R Z7610 u83 83),Z2862,Z2862⟩,Z3874⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z6761 u122 122),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1943,(R (R Z7227 u85 85) u89 89),Z1943,Z1943⟩,⟨(R Z3152 u121 121),(R (R Z7694 u89 89) u122 122),(R Z3152 u121 121),(R Z3152 u121 121)⟩,Z4162⟩⟩,⟨⟨⟨Z247,Z4486,Z247,Z247⟩,⟨Z1314,Z6913,Z1314,Z1314⟩,⟨(R (R Z2236 u105 105) u111 111),Z7386,(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨Z3458,(R (R Z7830 u105 105) u122 122),Z3458,Z3458⟩⟩,⟨⟨Z497,Z4773,Z497,Z497⟩,⟨Z1508,Z7049,Z1508,Z1508⟩,⟨(R u113 Z2517 113),(R Z7533 u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3671⟩,⟨⟨Z693,(R (R Z6450 u85 85) u89 89),Z693,Z693⟩,⟨(R (R (R Z1735 u33 33) u36 36) u50 50),(R Z7138 u105 105),(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R (R Z1735 u33 33) u36 36) u50 50)⟩,⟨(R u57 (R u49 Z2898 49) 57),(R Z7632 u83 83),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩,Z3982⟩,⟨⟨Z1045,(R (R Z6803 u82 82) u122 122),Z1045,Z1045⟩,⟨Z1989,(R Z7254 u122 122),Z1989,Z1989⟩,⟨Z3233,(R Z7711 u89 89),Z3233,Z3233⟩,Z4222⟩⟩,⟨⟨⟨Z308,Z4550,Z308,Z308⟩,⟨Z1373,(R Z6953 u82 82),Z1373,Z1373⟩,⟨(R u112 (R u100 Z2279 100) 112),(R Z7429 u85 85),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,Z3503⟩,⟨⟨Z541,Z4948,Z541,Z541⟩,⟨(R u96 Z1546 96),Z7073,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2724 113),(R (R Z7558 u82 82) u122 122),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3760⟩,⟨⟨Z746,(R Z6603 u105 105),Z746,Z746⟩,⟨(R u100 Z1850 100),(R Z7167 u122 122),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z3005,(R Z7652 u85 85),Z3005,Z3005⟩,Z4046⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z6825 u85 85),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R Z2029 u111 111),(R Z7294 u83 83),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7728 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z4286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4306,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1154,(R Z6833 u89 89),Z1154,Z1154⟩,⟨(R u48 Z2044 48),(R (R Z7308 u82 82) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3320,(R Z7734 u105 105),Z3320,Z3320⟩⟩,⟨⟨Z323,Z4606,Z323,Z323⟩,⟨Z1380,(R Z6963 u83 83),Z1380,Z1380⟩,⟨(R u112 Z2287 112),(R Z7439 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3517⟩,⟨⟨Z557,Z5173,Z557,Z557⟩,⟨(R u96 Z1557 96),(R (R Z7083 u82 82) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2754,(R (R Z7564 u82 82) u122 122),Z2754,Z2754⟩,Z3793⟩,⟨⟨Z762,Z6665,Z762,Z762⟩,⟨(R u100 Z1856 100),(R Z7177 u89 89),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z3018,(R Z7659 u85 85),Z3018,Z3018⟩,Z4058⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4370,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1209 32),(R Z6860 u122 122),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u57 Z2095 57),(R Z7339 u85 85),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3359,(R (R Z7779 u105 105) u122 122),Z3359,Z3359⟩⟩,⟨⟨Z380,Z4670,Z380,Z380⟩,⟨(R u32 Z1426 32),(R Z6988 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2351 48),(R (R Z7497 u82 82) u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3591⟩,⟨⟨Z614,(R Z5977 u83 83),Z614,Z614⟩,⟨(R u96 Z1599 96),(R Z7106 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7589 u83 83),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3832⟩,⟨⟨Z894,Z6744,Z894,Z894⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7209 u82 82),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z3103,(R (R Z7679 u85 85) u122 122),Z3103,Z3103⟩,Z4114⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4438,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u96 Z1245 96),(R Z6890 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2191,Z7364,Z2191,Z2191⟩,⟨Z3433,Z7806,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z443 65),Z4733,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1471,Z7023,Z1471,Z1471⟩,⟨(R u48 Z2410 48),(R (R Z7516 u82 82) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3642⟩,⟨⟨Z651,(R Z6237 u82 82),Z651,Z651⟩,⟨(R u96 Z1644 96),(R Z7123 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2869,(R (R Z7620 u83 83) u122 122),Z2869,Z2869⟩,Z3879⟩,⟨⟨Z992,Z6773,Z992,Z992⟩,⟨Z1956,(R Z7238 u89 89),Z1956,Z1956⟩,⟨Z3181,(R Z7700 u89 89),Z3181,Z3181⟩,Z4182⟩⟩,⟨⟨⟨Z267,Z4502,Z267,Z267⟩,⟨Z1325,Z6930,Z1325,Z1325⟩,⟨Z2242,(R (R Z7399 u82 82) u85 85),Z2242,Z2242⟩,⟨Z3465,(R Z7837 u122 122),Z3465,Z3465⟩⟩,⟨⟨(R Z507 u66 66),Z4908,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1519,(R Z7056 u85 85),Z1519,Z1519⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),(R Z7542 u82 82),(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,Z3703⟩,⟨⟨Z703,(R (R Z6506 u89 89) u105 105),Z703,Z703⟩,⟨Z1765,(R Z7149 u122 122),Z1765,Z1765⟩,⟨(R u57 (R u49 Z2908 49) 57),(R (R Z7637 u85 85) u89 89),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩,Z3998⟩,⟨⟨Z1096,(R Z6810 u83 83),Z1096,Z1096⟩,⟨Z2006,(R Z7272 u105 105),Z2006,Z2006⟩,⟨Z3250,(R (R Z7716 u89 89) u105 105),Z3250,Z3250⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4322,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1163,(R Z6837 u89 89),Z1163,Z1163⟩,⟨(R u112 (R u100 Z2061 100) 112),(R Z7314 u82 82),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3324,(R Z7749 u105 105),Z3324,Z3324⟩⟩,⟨⟨Z346,Z4622,Z346,Z346⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6972 u85 85),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2304,(R Z7443 u89 89),Z2304,Z2304⟩,Z3524⟩,⟨⟨(R Z564 u67 67),Z5432,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1561 96),(R Z7090 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2775,(R (R (R Z7571 u83 83) u85 85) u105 105),Z2775,Z2775⟩,Z3813⟩,⟨⟨(R Z773 u111 111),Z6721,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u100 Z1860 100),Z7184,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z3044,(R Z7663 u85 85),Z3044,Z3044⟩,Z4068⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4390,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1216 32),(R (R Z6866 u105 105) u122 122),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2145,(R Z7345 u89 89),Z2145,Z2145⟩,⟨Z3384,(R Z7788 u122 122),Z3384,Z3384⟩⟩,⟨⟨Z386,Z4686,Z386,Z386⟩,⟨(R u96 Z1440 96),(R Z6994 u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z7501 u82 82) u85 85) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3615⟩,⟨⟨Z621,Z6111,Z621,Z621⟩,⟨(R u96 Z1603 96),(R Z7110 u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2833,(R (R Z7598 u83 83) u105 105),Z2833,Z2833⟩,Z3861⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z6750 u82 82),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1923 u69 69),(R (R Z7216 u83 83) u89 89),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z3115,(R (R Z7685 u85 85) u122 122),Z3115,Z3115⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4454,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u57 Z1258 57),(R Z6898 u122 122),(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2209,(R Z7377 u105 105),Z2209,Z2209⟩,⟨Z3439,(R Z7815 u122 122),Z3439,Z3439⟩⟩,⟨⟨Z472,Z4740,Z472,Z472⟩,⟨Z1484,(R Z7028 u122 122),Z1484,Z1484⟩,⟨(R u48 Z2464 48),(R (R Z7520 u82 82) u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3651⟩,⟨⟨Z660,(R (R Z6349 u82 82) u83 83),Z660,Z660⟩,⟨(R u96 Z1652 96),(R Z7127 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2882,(R Z7625 u83 83),Z2882,Z2882⟩,Z3883⟩,⟨⟨Z1005,(R (R Z6794 u82 82) u85 85),Z1005,Z1005⟩,⟨Z1966,(R Z7242 u89 89),Z1966,Z1966⟩,⟨(R (R Z3205 u110 110) u122 122),(R Z7704 u89 89),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩,Z4196⟩⟩,⟨⟨⟨Z288,Z4522,Z288,Z288⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z6941,(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2254 48),(R Z7410 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3491,(R Z7841 u122 122),Z3491,Z3491⟩⟩,⟨⟨Z518,Z4919,Z518,Z518⟩,⟨(R u32 Z1523 32),(R Z7061 u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u100 Z2674 100),(R (R Z7550 u82 82) u105 105),(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3719⟩,⟨⟨(R Z720 u110 110),(R (R Z6524 u89 89) u122 122),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1791 u33 33) u51 51),Z7158,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u57 Z2956 57),(R (R Z7641 u85 85) u89 89),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4018⟩,⟨⟨Z1105,(R (R Z6815 u83 83) u122 122),Z1105,Z1105⟩,⟨Z2016,Z7279,Z2016,Z2016⟩,⟨(R Z3261 u111 111),(R (R Z7720 u89 89) u122 122),(R Z3261 u111 111),(R Z3261 u111 111)⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4338,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1184,(R Z6845 u122 122),Z1184,Z1184⟩,⟨(R u112 Z2070 112),(R (R Z7321 u83 83) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3328,Z7755,Z3328,Z3328⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4638,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z6977 u85 85),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2319,(R Z7461 u105 105),Z2319,Z2319⟩,Z3555⟩,⟨⟨Z588,Z5491,Z588,Z588⟩,⟨(R u32 Z1575 32),(R (R Z7096 u83 83) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2782 u114 114),(R (R Z7580 u83 83) u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3824⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6733,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u100 Z1866 100),(R Z7195 u105 105),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7669 u85 85) u105 105),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4402,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1229 96),Z6872,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2159,(R Z7349 u89 89),Z2159,Z2159⟩,⟨Z3393,(R Z7794 u122 122),Z3393,Z3393⟩⟩,⟨⟨Z398,Z4702,Z398,Z398⟩,⟨(R u96 Z1450 96),Z7005,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2402 48),(R (R Z7506 u82 82) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3619⟩,⟨⟨(R Z639 u9 9),(R Z6127 u89 89),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1607 96),(R Z7114 u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2839 u115 115),(R (R Z7605 u83 83) u105 105),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3866⟩,⟨⟨Z953,(R Z6757 u105 105),Z953,Z953⟩,⟨Z1933,(R Z7223 u83 83),Z1933,Z1933⟩,⟨Z3135,(R Z7691 u89 89),Z3135,Z3135⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4470,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1307,Z6907,Z1307,Z1307⟩,⟨Z2224,(R Z7381 u105 105),Z2224,Z2224⟩,⟨Z3452,(R (R Z7824 u105 105) u122 122),Z3452,Z3452⟩⟩,⟨⟨Z486,Z4769,Z486,Z486⟩,⟨Z1489,(R Z7041 u85 85),Z1489,Z1489⟩,⟨(R u112 Z2481 112),(R Z7527 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3666⟩,⟨⟨(R Z670 u69 69),(R Z6425 u83 83),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7132,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2891,(R Z7629 u83 83),Z2891,Z2891⟩,Z3974⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R Z6800 u82 82),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R Z1974 u110 110),(R Z7246 u89 89),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3210 u110 110) u122 122),(R Z7708 u89 89),(R (R Z3210 u110 110) u122 122),(R (R Z3210 u110 110) u122 122)⟩,Z4210⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4538,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1362,(R Z6949 u82 82),Z1362,Z1362⟩,⟨(R u112 (R u100 Z2273 100) 112),(R (R Z7423 u85 85) u89 89),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3498,(R Z7852 u122 122),Z3498,Z3498⟩⟩,⟨⟨(R Z533 u9 9),Z4923,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1533 32),(R Z7069 u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u113 Z2713 113),(R Z7555 u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3756⟩,⟨⟨Z735,(R Z6557 u122 122),Z735,Z735⟩,⟨(R u100 Z1846 100),Z7163,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2965,(R Z7647 u85 85),Z2965,Z2965⟩,Z4034⟩,⟨⟨Z1141,(R Z6819 u85 85),Z1141,Z1141⟩,⟨(R Z2025 u111 111),Z7288,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7724 u89 89) u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4354,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1200 u83 83) u85 85),(R Z6856 u105 105),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u112 Z2076 112),(R Z7330 u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3339,Z7771,Z3339,Z3339⟩⟩,⟨⟨Z375,Z4654,Z375,Z375⟩,⟨(R u32 Z1419 32),(R Z6983 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u111 111),Z7482,(R (R (R Z2344 u105 105) u110 110) u111 111),(R (R (R Z2344 u105 105) u110 110) u111 111)⟩,Z3572⟩,⟨⟨Z594,Z5636,Z594,Z594⟩,⟨(R u32 Z1579 32),(R Z7101 u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2795,(R (R Z7584 u83 83) u89 89),Z2795,Z2795⟩,Z3828⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6737 u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1873,(R (R Z7204 u82 82) u89 89),Z1873,Z1873⟩,⟨Z3086,(R Z7674 u85 85),Z3086,Z3086⟩,Z4098⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4418,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u96 Z1238 96),Z6880,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),(R Z7355 u105 105),(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,⟨Z3424,(R Z7801 u105 105),Z3424,Z3424⟩⟩,⟨⟨Z404,Z4718,Z404,Z404⟩,⟨(R u96 Z1457 96),(R Z7018 u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2406 48),(R (R Z7511 u82 82) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3635⟩,⟨⟨Z645,(R Z6177 u82 82),Z645,Z645⟩,⟨(R u32 Z1634 32),(R Z7119 u89 89),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2864,(R (R (R Z7615 u83 83) u105 105) u122 122),Z2864,Z2864⟩,Z3875⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z6765 u82 82),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1948,(R Z7228 u85 85),Z1948,Z1948⟩,⟨(R Z3153 u121 121),(R Z7695 u89 89),(R Z3153 u121 121),(R Z3153 u121 121)⟩,Z4166⟩⟩,⟨⟨⟨Z257,Z4490,Z257,Z257⟩,⟨Z1315,(R Z6914 u122 122),Z1315,Z1315⟩,⟨(R (R Z2237 u105 105) u111 111),Z7393,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨Z3460,(R (R Z7831 u105 105) u122 122),Z3460,Z3460⟩⟩,⟨⟨Z498,Z4804,Z498,Z498⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7050 u122 122),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R Z7534 u82 82),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,Z3675⟩,⟨⟨Z694,(R (R Z6451 u85 85) u89 89),Z694,Z694⟩,⟨(R (R (R Z1736 u33 33) u36 36) u50 50),(R Z7142 u122 122),(R (R (R Z1736 u33 33) u36 36) u50 50),(R (R (R Z1736 u33 33) u36 36) u50 50)⟩,⟨(R u57 (R u49 Z2901 49) 57),(R (R Z7633 u85 85) u89 89),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩,Z3984⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R Z6804 u82 82),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1990,(R Z7258 u105 105),Z1990,Z1990⟩,⟨Z3234,(R (R Z7712 u89 89) u105 105),Z3234,Z3234⟩,Z4226⟩⟩,⟨⟨⟨Z309,Z4590,Z309,Z309⟩,⟨Z1374,(R Z6954 u82 82),Z1374,Z1374⟩,⟨(R u112 Z2280 112),(R Z7435 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3505⟩,⟨⟨Z544,Z5045,Z544,Z544⟩,⟨(R u96 Z1547 96),Z7074,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2734,(R Z7559 u82 82),Z2734,Z2734⟩,Z3761⟩,⟨⟨Z747,(R Z6629 u105 105),Z747,Z747⟩,⟨(R u100 Z1851 100),Z7168,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z3006,(R (R Z7653 u85 85) u105 105),Z3006,Z3006⟩,Z4050⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z6829 u89 89),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2030,(R Z7296 u89 89),Z2030,Z2030⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7729 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z4290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4310,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1155,(R Z6834 u89 89),Z1155,Z1155⟩,⟨(R u48 Z2045 48),(R (R Z7309 u82 82) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3321,(R Z7738 u122 122),Z3321,Z3321⟩⟩,⟨⟨Z326,Z4610,Z326,Z326⟩,⟨Z1383,(R Z6966 u83 83),Z1383,Z1383⟩,⟨Z2295,(R Z7440 u89 89),Z2295,Z2295⟩,Z3519⟩,⟨⟨(R Z559 u67 67),Z5176,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1558 96),(R (R Z7084 u82 82) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R (R Z7567 u83 83) u85 85) u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3794⟩,⟨⟨Z764,Z6713,Z764,Z764⟩,⟨(R u100 Z1857 100),Z7178,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z3031,(R (R Z7660 u85 85) u105 105),Z3031,Z3031⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4374,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1210 32),(R Z6863 u105 105),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7341 u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3372,Z7782,Z3372,Z3372⟩⟩,⟨⟨Z382,Z4674,Z382,Z382⟩,⟨(R u32 Z1430 32),(R (R Z6989 u89 89) u122 122),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2352 48),(R (R (R Z7498 u82 82) u83 83) u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3595⟩,⟨⟨Z616,(R Z5985 u89 89),Z616,Z616⟩,⟨(R u96 Z1600 96),(R (R Z7107 u85 85) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7590 u83 83) u105 105),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3854⟩,⟨⟨Z895,(R Z6745 u122 122),Z895,Z895⟩,⟨Z1899,(R Z7210 u82 82),Z1899,Z1899⟩,⟨(R Z3104 u122 122),(R Z7680 u85 85),(R Z3104 u122 122),(R Z3104 u122 122)⟩,Z4118⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4442,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1247 96),Z6895,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2203,Z7368,Z2203,Z2203⟩,⟨Z3434,(R Z7809 u122 122),Z3434,Z3434⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4734,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨Z1473,(R Z7024 u122 122),Z1473,Z1473⟩,⟨(R u48 Z2411 48),(R (R Z7517 u82 82) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3644⟩,⟨⟨Z654,Z6269,Z654,Z654⟩,⟨(R u96 Z1645 96),(R Z7124 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2870,(R Z7621 u83 83),Z2870,Z2870⟩,Z3880⟩,⟨⟨Z993,Z6775,Z993,Z993⟩,⟨Z1957,(R Z7239 u89 89),Z1957,Z1957⟩,⟨Z3182,(R Z7701 u89 89),Z3182,Z3182⟩,Z4186⟩⟩,⟨⟨⟨Z270,Z4506,Z270,Z270⟩,⟨Z1327,(R Z6932 u82 82),Z1327,Z1327⟩,⟨(R u48 Z2243 48),(R (R Z7400 u82 82) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3467,Z7838,Z3467,Z3467⟩⟩,⟨⟨(R Z509 u66 66),Z4910,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1520 32),(R Z7057 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u100 Z2671 100),(R (R Z7543 u82 82) u122 122),(R u100 Z2671 100),(R u100 Z2671 100)⟩,Z3710⟩,⟨⟨Z705,(R (R Z6507 u89 89) u105 105),Z705,Z705⟩,⟨Z1783,(R Z7152 u105 105),Z1783,Z1783⟩,⟨(R u57 (R u49 Z2910 49) 57),(R (R Z7638 u85 85) u89 89),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩,Z4002⟩,⟨⟨Z1100,(R Z6812 u83 83),Z1100,Z1100⟩,⟨Z2007,(R Z7273 u105 105),Z2007,Z2007⟩,⟨Z3252,(R (R Z7717 u89 89) u105 105),Z3252,Z3252⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4326,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1164,(R Z6841 u105 105),Z1164,Z1164⟩,⟨(R u112 Z2064 112),(R Z7316 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3325,(R Z7750 u105 105),Z3325,Z3325⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4626,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z6973 u85 85),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2313,(R Z7446 u105 105),Z2313,Z2313⟩,Z3525⟩,⟨⟨Z565,Z5436,Z565,Z565⟩,⟨Z1572,(R Z7091 u82 82),Z1572,Z1572⟩,⟨Z2776,(R (R (R Z7575 u83 83) u85 85) u122 122),Z2776,Z2776⟩,Z3817⟩,⟨⟨(R Z774 u111 111),Z6726,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u100 Z1863 100),(R Z7185 u122 122),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7664 u85 85) u122 122),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z4070⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4392,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1218 32),Z6869,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2146,(R (R Z7346 u89 89) u105 105),Z2146,Z2146⟩,⟨Z3385,Z7789,Z3385,Z3385⟩⟩,⟨⟨Z389,Z4690,Z389,Z389⟩,⟨(R u96 Z1444 96),Z6997,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2362 48),(R (R Z7502 u82 82) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3616⟩,⟨⟨Z622,(R Z6113 u82 82),Z622,Z622⟩,⟨(R u96 Z1604 96),(R (R Z7111 u85 85) u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2834 u115 115),(R Z7600 u83 83),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3862⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6751 u83 83),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1924,(R Z7217 u83 83),Z1924,Z1924⟩,⟨(R u57 Z3117 57),(R Z7688 u89 89),(R u57 Z3117 57),(R u57 Z3117 57)⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4458,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u57 Z1261 57),(R Z6903 u82 82),(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z2212,(R Z7378 u105 105),Z2212,Z2212⟩,⟨Z3445,(R Z7819 u105 105),Z3445,Z3445⟩⟩,⟨⟨Z473,Z4751,Z473,Z473⟩,⟨Z1485,Z7029,Z1485,Z1485⟩,⟨(R u48 Z2467 48),(R (R Z7521 u82 82) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3661⟩,⟨⟨(R Z665 u69 69),(R (R Z6357 u82 82) u89 89),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1658 96),Z7129,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2885,(R Z7626 u83 83),Z2885,Z2885⟩,Z3884⟩,⟨⟨Z1014,(R (R Z6795 u82 82) u89 89),Z1014,Z1014⟩,⟨Z1969,(R Z7243 u89 89),Z1969,Z1969⟩,⟨(R Z3206 u122 122),(R (R Z7705 u89 89) u105 105),(R Z3206 u122 122),(R Z3206 u122 122)⟩,Z4198⟩⟩,⟨⟨⟨Z293,Z4526,Z293,Z293⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),Z6945,(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2255 48),(R (R Z7412 u83 83) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3493,(R Z7843 u122 122),Z3493,Z3493⟩⟩,⟨⟨Z519,Z4920,Z519,Z519⟩,⟨(R u32 Z1530 32),Z7064,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7552 u82 82),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3722⟩,⟨⟨(R Z721 u110 110),(R Z6525 u89 89),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u100 Z1796 100),Z7159,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2958,(R (R Z7642 u85 85) u89 89),Z2958,Z2958⟩,Z4022⟩,⟨⟨Z1114,(R Z6816 u83 83),Z1114,Z1114⟩,⟨Z2019,(R Z7280 u122 122),Z2019,Z2019⟩,⟨(R Z3262 u111 111),(R Z7721 u89 89),(R Z3262 u111 111),(R Z3262 u111 111)⟩,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4342,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1195 u83 83) u85 85),Z6850,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2071 112),(R Z7323 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3333,(R Z7760 u122 122),Z3333,Z3333⟩⟩,⟨⟨Z353,Z4642,Z353,Z353⟩,⟨Z1413,(R Z6978 u85 85),Z1413,Z1413⟩,⟨Z2341,Z7464,Z2341,Z2341⟩,Z3559⟩,⟨⟨Z590,Z5492,Z590,Z590⟩,⟨(R u32 Z1576 32),(R Z7097 u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2783 u114 114),(R (R (R Z7581 u83 83) u89 89) u105 105),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3825⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6734 u82 82),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u100 Z1867 100),(R Z7199 u122 122),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z3075,(R (R (R Z7670 u85 85) u105 105) u122 122),Z3075,Z3075⟩,Z4086⟩⟩,⟨⟨⟨Z141,Z4406,Z141,Z141⟩,⟨(R u96 Z1232 96),Z6874,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2177,(R (R Z7350 u89 89) u122 122),Z2177,Z2177⟩,⟨Z3394,(R Z7798 u105 105),Z3394,Z3394⟩⟩,⟨⟨Z400,Z4706,Z400,Z400⟩,⟨(R u96 Z1451 96),(R Z7009 u105 105),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2403 48),(R (R Z7508 u82 82) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3620⟩,⟨⟨(R Z640 u9 9),Z6153,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1608 96),(R (R Z7115 u85 85) u122 122),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2840,(R Z7607 u83 83),Z2840,Z2840⟩,Z3868⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6758,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1934,(R (R Z7224 u83 83) u122 122),Z1934,Z1934⟩,⟨Z3141,(R Z7692 u89 89),Z3141,Z3141⟩,Z4154⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4478,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1309,Z6909,Z1309,Z1309⟩,⟨Z2225,(R Z7382 u105 105),Z2225,Z2225⟩,⟨Z3455,(R (R Z7827 u105 105) u122 122),Z3455,Z3455⟩⟩,⟨⟨Z491,Z4770,Z491,Z491⟩,⟨Z1490,(R Z7042 u89 89),Z1490,Z1490⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R (R Z7528 u82 82) u122 122),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,Z3668⟩,⟨⟨Z671,(R Z6433 u83 83),Z671,Z671⟩,⟨Z1712,Z7133,Z1712,Z1712⟩,⟨Z2892,(R (R Z7630 u83 83) u122 122),Z2892,Z2892⟩,Z3976⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R Z6801 u82 82),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R Z1975 u110 110),(R Z7250 u105 105),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3211,(R (R Z7709 u89 89) u122 122),Z3211,Z3211⟩,Z4212⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4542,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1368,(R Z6950 u82 82),Z1368,Z1368⟩,⟨(R u112 Z2274 112),(R Z7425 u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3500⟩,⟨⟨(R Z534 u9 9),Z4924,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1534 32),(R Z7070 u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u113 Z2718 113),(R Z7556 u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3758⟩,⟨⟨Z738,Z6577,Z738,Z738⟩,⟨(R u100 Z1847 100),(R Z7164 u122 122),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2999,(R Z7648 u85 85),Z2999,Z2999⟩,Z4038⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z6822 u85 85) u105 105),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z2027 u111 111),(R Z7290 u122 122),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7726 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4358,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1201,Z6857,Z1201,Z1201⟩,⟨Z2084,(R (R Z7332 u85 85) u89 89),Z2084,Z2084⟩,⟨Z3351,(R Z7773 u122 122),Z3351,Z3351⟩⟩,⟨⟨Z377,Z4658,Z377,Z377⟩,⟨(R u32 Z1420 32),(R Z6984 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2346 u105 105) u110 110),(R Z7486 u122 122),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,Z3577⟩,⟨⟨Z595,Z5797,Z595,Z595⟩,⟨(R u32 Z1580 32),(R Z7103 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2796,(R (R (R Z7585 u83 83) u89 89) u122 122),Z2796,Z2796⟩,Z3829⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6739,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1875,(R Z7205 u82 82),Z1875,Z1875⟩,⟨Z3087,(R (R Z7675 u85 85) u122 122),Z3087,Z3087⟩,Z4102⟩⟩,⟨⟨⟨Z184,Z4422,Z184,Z184⟩,⟨(R u96 Z1241 96),(R Z6887 u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),(R Z7359 u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,⟨Z3425,(R Z7802 u105 105),Z3425,Z3425⟩⟩,⟨⟨Z405,Z4722,Z405,Z405⟩,⟨(R u96 Z1458 96),(R (R Z7019 u105 105) u122 122),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2407 48),(R (R Z7513 u82 82) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3637⟩,⟨⟨Z647,Z6193,Z647,Z647⟩,⟨(R u32 Z1639 32),(R Z7120 u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2865,(R (R Z7616 u83 83) u105 105),Z2865,Z2865⟩,Z3876⟩,⟨⟨Z989,(R Z6766 u83 83),Z989,Z989⟩,⟨Z1950,(R (R Z7231 u85 85) u105 105),Z1950,Z1950⟩,⟨(R Z3156 u121 121),(R Z7697 u89 89),(R Z3156 u121 121),(R Z3156 u121 121)⟩,Z4170⟩⟩,⟨⟨⟨Z261,Z4492,Z261,Z261⟩,⟨Z1316,(R Z6925 u105 105),Z1316,Z1316⟩,⟨(R (R Z2238 u105 105) u111 111),Z7394,(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨Z3462,(R Z7832 u105 105),Z3462,Z3462⟩⟩,⟨⟨Z501,Z4904,Z501,Z501⟩,⟨(R (R Z1514 u85 85) u89 89),Z7053,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2628,(R (R Z7536 u82 82) u122 122),Z2628,Z2628⟩,Z3680⟩,⟨⟨Z695,(R (R Z6452 u85 85) u89 89),Z695,Z695⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7145 u105 105),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u57 (R u49 Z2902 49) 57),(R (R Z7634 u85 85) u89 89),(R u57 (R u49 Z2902 49) 57),(R u57 (R u49 Z2902 49) 57)⟩,Z3986⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R Z6805 u82 82),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1993,(R Z7262 u122 122),Z1993,Z1993⟩,⟨Z3235,(R (R Z7713 u89 89) u105 105),Z3235,Z3235⟩,Z4230⟩⟩,⟨⟨⟨Z310,Z4594,Z310,Z310⟩,⟨Z1375,(R Z6955 u82 82),Z1375,Z1375⟩,⟨(R u112 Z2281 112),(R Z7436 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3506⟩,⟨⟨Z545,Z5158,Z545,Z545⟩,⟨(R u96 Z1548 96),(R Z7075 u105 105),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2748,(R Z7560 u82 82),Z2748,Z2748⟩,Z3762⟩,⟨⟨Z748,(R (R Z6641 u105 105) u122 122),Z748,Z748⟩,⟨(R u100 Z1852 100),Z7169,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z3009,(R Z7655 u85 85),Z3009,Z3009⟩,Z4052⟩,⟨⟨Z1148,(R Z6830 u89 89),Z1148,Z1148⟩,⟨(R u48 Z2032 48),(R Z7300 u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7730 u89 89) u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4314,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1160,(R Z6835 u89 89),Z1160,Z1160⟩,⟨(R u48 Z2050 48),(R Z7311 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3322,(R Z7741 u105 105),Z3322,Z3322⟩⟩,⟨⟨Z334,Z4614,Z334,Z334⟩,⟨Z1396,(R Z6967 u83 83),Z1396,Z1396⟩,⟨Z2300,(R (R Z7441 u89 89) u122 122),Z2300,Z2300⟩,Z3521⟩,⟨⟨(R Z560 u67 67),Z5194,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1559 96),(R Z7087 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7568 u83 83) u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3799⟩,⟨⟨Z771,Z6714,Z771,Z771⟩,⟨(R u100 Z1858 100),Z7179,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z3032,(R Z7661 u85 85),Z3032,Z3032⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4378,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1212 32),(R Z6864 u105 105),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2136,(R Z7343 u89 89),Z2136,Z2136⟩,⟨Z3378,Z7783,Z3378,Z3378⟩⟩,⟨⟨Z383,Z4678,Z383,Z383⟩,⟨(R u32 Z1431 32),(R Z6990 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2359 48),(R (R Z7499 u82 82) u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3613⟩,⟨⟨Z617,(R Z5987 u89 89),Z617,Z617⟩,⟨(R u96 Z1601 96),(R Z7108 u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2821,(R Z7593 u83 83),Z2821,Z2821⟩,Z3859⟩,⟨⟨Z900,Z6747,Z900,Z900⟩,⟨(R Z1920 u69 69),(R Z7211 u82 82),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z3105,(R Z7681 u85 85),Z3105,Z3105⟩,Z4122⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4446,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1250,Z6896,Z1250,Z1250⟩,⟨Z2204,(R Z7370 u105 105),Z2204,Z2204⟩,⟨Z3436,Z7811,Z3436,Z3436⟩⟩,⟨⟨Z459,Z4736,Z459,Z459⟩,⟨Z1477,Z7025,Z1477,Z1477⟩,⟨(R u48 Z2460 48),(R (R Z7518 u82 82) u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3645⟩,⟨⟨Z656,Z6285,Z656,Z656⟩,⟨(R u96 Z1648 96),(R (R Z7125 u89 89) u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2872,(R Z7622 u83 83),Z2872,Z2872⟩,Z3881⟩,⟨⟨Z996,Z6777,Z996,Z996⟩,⟨Z1960,(R Z7240 u89 89),Z1960,Z1960⟩,⟨Z3184,(R (R Z7702 u89 89) u122 122),Z3184,Z3184⟩,Z4190⟩⟩,⟨⟨⟨Z272,Z4510,Z272,Z272⟩,⟨Z1330,(R Z6934 u85 85),Z1330,Z1330⟩,⟨(R u48 Z2248 48),(R Z7406 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3488,Z7839,Z3488,Z3488⟩⟩,⟨⟨(R Z510 u66 66),Z4916,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1521 32),Z7059,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2672,(R (R Z7546 u82 82) u105 105),Z2672,Z2672⟩,Z3716⟩,⟨⟨Z718,(R (R Z6508 u89 89) u105 105),Z718,Z718⟩,⟨(R (R (R Z1788 u33 33) u36 36) u51 51),(R Z7154 u105 105),(R (R (R Z1788 u33 33) u36 36) u51 51),(R (R (R Z1788 u33 33) u36 36) u51 51)⟩,⟨(R u57 (R u49 Z2911 49) 57),(R (R Z7639 u85 85) u89 89),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩,Z4006⟩,⟨⟨Z1101,(R Z6813 u83 83),Z1101,Z1101⟩,⟨Z2013,(R Z7274 u105 105),Z2013,Z2013⟩,⟨(R Z3258 u111 111),(R Z7718 u89 89),(R Z3258 u111 111),(R Z3258 u111 111)⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4334,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,Z6843,Z1167,Z1167⟩,⟨(R u112 Z2065 112),(R (R Z7317 u82 82) u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3326,(R (R Z7751 u105 105) u122 122),Z3326,Z3326⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4630,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1409 u89 89),(R Z6974 u85 85),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2314,(R Z7454 u105 105),Z2314,Z2314⟩,Z3531⟩,⟨⟨Z567,Z5440,Z567,Z567⟩,⟨(R u32 Z1573 32),(R (R Z7092 u82 82) u122 122),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2780,(R (R Z7578 u83 83) u89 89),Z2780,Z2780⟩,Z3820⟩,⟨⟨(R Z775 u111 111),Z6727,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u100 Z1864 100),Z7186,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7667 u85 85) u105 105),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4394,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1219 32),Z6870,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2151,(R Z7347 u89 89),Z2151,Z2151⟩,⟨Z3388,Z7790,Z3388,Z3388⟩⟩,⟨⟨Z391,Z4694,Z391,Z391⟩,⟨(R u96 Z1445 96),(R Z6998 u122 122),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2363 48),(R (R Z7503 u82 82) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3617⟩,⟨⟨Z628,(R Z6115 u82 82),Z628,Z628⟩,⟨(R u96 Z1605 96),(R Z7112 u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2835 u115 115),(R Z7601 u83 83),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3863⟩,⟨⟨Z941,(R Z6753 u89 89),Z941,Z941⟩,⟨Z1930,(R (R Z7220 u83 83) u105 105),Z1930,Z1930⟩,⟨Z3121,(R Z7689 u89 89),Z3121,Z3121⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4462,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u57 Z1267 57),(R Z6905 u85 85),(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2214,(R Z7379 u105 105),Z2214,Z2214⟩,⟨Z3446,(R (R Z7820 u105 105) u122 122),Z3446,Z3446⟩⟩,⟨⟨Z475,Z4761,Z475,Z475⟩,⟨Z1486,Z7030,Z1486,Z1486⟩,⟨(R u48 Z2469 48),(R (R Z7524 u82 82) u105 105),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3663⟩,⟨⟨(R Z666 u69 69),(R (R Z6389 u82 82) u122 122),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7130 u105 105),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2887,(R (R Z7627 u83 83) u122 122),Z2887,Z2887⟩,Z3885⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z6798 u82 82),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R Z1971 u110 110),(R Z7244 u89 89),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z3207 u110 110) u122 122),(R Z7706 u89 89),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩,Z4202⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4530,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R Z6946 u82 82) u83 83),(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2261 48),(R (R Z7416 u83 83) u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3495,(R Z7850 u122 122),Z3495,Z3495⟩⟩,⟨⟨Z522,Z4921,Z522,Z522⟩,⟨(R u32 Z1531 32),Z7066,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2708 113),(R Z7553 u82 82),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3733⟩,⟨⟨(R Z723 u110 110),(R Z6530 u89 89),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7160 u122 122),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2959,(R (R Z7645 u85 85) u105 105),Z2959,Z2959⟩,Z4026⟩,⟨⟨Z1119,(R Z6817 u83 83),Z1119,Z1119⟩,⟨Z2022,(R Z7284 u122 122),Z2022,Z2022⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7722 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4346,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1196 u83 83) u85 85),Z6851,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u112 (R u100 Z2073 100) 112),(R (R Z7325 u83 83) u105 105),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3335,(R Z7763 u122 122),Z3335,Z3335⟩⟩,⟨⟨Z354,Z4646,Z354,Z354⟩,⟨(R u32 Z1414 32),(R Z6981 u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u111 111),(R (R Z7471 u105 105) u122 122),(R (R (R Z2342 u105 105) u110 110) u111 111),(R (R (R Z2342 u105 105) u110 110) u111 111)⟩,Z3560⟩,⟨⟨Z591,Z5506,Z591,Z591⟩,⟨(R u32 Z1577 32),(R Z7098 u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2785 u114 114),(R (R Z7582 u83 83) u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3826⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6735 u83 83),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u100 Z1868 100),(R (R Z7202 u82 82) u83 83),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z3077,(R (R Z7671 u85 85) u105 105),Z3077,Z3077⟩,Z4090⟩⟩,⟨⟨⟨Z158,Z4410,Z158,Z158⟩,⟨(R u96 Z1235 96),Z6877,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),(R Z7351 u89 89),(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,⟨Z3395,(R Z7799 u105 105),Z3395,Z3395⟩⟩,⟨⟨Z401,Z4710,Z401,Z401⟩,⟨(R u96 Z1452 96),Z7011,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z7509 u82 82) u85 85) u122 122),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3632⟩,⟨⟨(R Z643 u9 9),Z6155,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1627 32),(R Z7117 u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2841,(R Z7608 u83 83),Z2841,Z2841⟩,Z3873⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z6760,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1936,(R Z7226 u83 83),Z1936,Z1936⟩,⟨Z3147,(R Z7693 u89 89),Z3147,Z3147⟩,Z4158⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4482,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1312,Z6912,Z1312,Z1312⟩,⟨Z2235,Z7384,Z2235,Z2235⟩,⟨Z3456,(R Z7828 u105 105),Z3456,Z3456⟩⟩,⟨⟨Z492,Z4771,Z492,Z492⟩,⟨Z1502,(R Z7046 u105 105),Z1502,Z1502⟩,⟨(R u113 Z2516 113),(R (R Z7532 u82 82) u105 105),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3670⟩,⟨⟨Z692,(R (R Z6449 u85 85) u89 89),Z692,Z692⟩,⟨Z1730,(R Z7134 u122 122),Z1730,Z1730⟩,⟨(R u57 (R u49 Z2895 49) 57),(R (R Z7631 u83 83) u122 122),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩,Z3978⟩,⟨⟨Z1044,(R Z6802 u82 82),Z1044,Z1044⟩,⟨Z1977,Z7253,Z1977,Z1977⟩,⟨Z3232,(R Z7710 u89 89),Z3232,Z3232⟩,Z4218⟩⟩,⟨⟨⟨Z300,Z4546,Z300,Z300⟩,⟨Z1371,(R Z6951 u82 82),Z1371,Z1371⟩,⟨(R u112 Z2275 112),(R (R Z7427 u85 85) u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3501⟩,⟨⟨(R Z538 u9 9),Z4926,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1535 32),(R Z7071 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2719 113),(R Z7557 u82 82),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3759⟩,⟨⟨Z745,(R Z6601 u105 105),Z745,Z745⟩,⟨(R u100 Z1848 100),Z7166,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z3003 57),(R (R Z7649 u85 85) u122 122),(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4042⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z6823 u85 85),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R Z2028 u111 111),(R Z7291 u122 122),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7727 u89 89) u122 122),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4362,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1203 32),Z6858,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u57 Z2086 57),(R Z7334 u85 85),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3352,(R Z7776 u105 105),Z3352,Z3352⟩⟩,⟨⟨Z378,Z4662,Z378,Z378⟩,⟨(R u32 Z1424 32),(R (R Z6985 u89 89) u105 105),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2349 48),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3578⟩,⟨⟨Z600,Z5800,Z600,Z600⟩,⟨(R u32 Z1581 32),(R (R Z7104 u83 83) u122 122),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2797,(R (R Z7586 u83 83) u89 89),Z2797,Z2797⟩,Z3830⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6741 u105 105),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7206 u82 82),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R Z3099 u122 122),(R Z7676 u85 85),(R Z3099 u122 122),(R Z3099 u122 122)⟩,Z4106⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4426,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u96 Z1242 96),(R Z6888 u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7360,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3427,Z7803,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z434 65),Z4726,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1463,(R Z7020 u105 105),Z1463,Z1463⟩,⟨(R u48 Z2408 48),(R (R Z7514 u82 82) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3639⟩,⟨⟨Z648,(R Z6205 u105 105),Z648,Z648⟩,⟨(R u32 Z1642 32),(R (R Z7121 u89 89) u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2866,(R Z7618 u83 83),Z2866,Z2866⟩,Z3877⟩,⟨⟨Z990,(R Z6768 u89 89),Z990,Z990⟩,⟨Z1951,(R Z7234 u85 85),Z1951,Z1951⟩,⟨(R Z3157 u121 121),(R (R Z7698 u89 89) u105 105),(R Z3157 u121 121),(R Z3157 u121 121)⟩,Z4174⟩⟩,⟨⟨⟨Z262,Z4494,Z262,Z262⟩,⟨Z1317,Z6927,Z1317,Z1317⟩,⟨(R Z2240 u111 111),(R Z7395 u122 122),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3463,Z7833,Z3463,Z3463⟩⟩,⟨⟨Z504,Z4906,Z504,Z504⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7054 u82 82),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2646,(R Z7537 u82 82),Z2646,Z2646⟩,Z3684⟩,⟨⟨Z697,(R (R Z6481 u85 85) u122 122),Z697,Z697⟩,⟨(R u100 Z1749 100),Z7147,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R (R Z7635 u85 85) u89 89),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩,Z3990⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R (R Z6807 u83 83) u89 89),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1996,(R Z7265 u105 105),Z1996,Z1996⟩,⟨Z3236,(R (R Z7714 u89 89) u105 105),Z3236,Z3236⟩,Z4234⟩⟩,⟨⟨⟨Z320,Z4598,Z320,Z320⟩,⟨Z1376,(R (R Z6956 u82 82) u122 122),Z1376,Z1376⟩,⟨(R u112 (R u100 Z2285 100) 112),(R (R Z7437 u89 89) u105 105),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,Z3510⟩,⟨⟨Z548,Z5160,Z548,Z548⟩,⟨(R u96 Z1549 96),Z7078,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2749,(R (R Z7561 u82 82) u122 122),Z2749,Z2749⟩,Z3763⟩,⟨⟨Z749,(R (R Z6642 u105 105) u122 122),Z749,Z749⟩,⟨(R u100 Z1853 100),(R Z7174 u82 82),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 Z3012 57),(R Z7656 u85 85),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4054⟩,⟨⟨Z1149,(R Z6831 u89 89),Z1149,Z1149⟩,⟨(R u48 Z2038 48),Z7305,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3317,(R (R Z7731 u89 89) u122 122),Z3317,Z3317⟩,Z4298⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28680 ok28680)
