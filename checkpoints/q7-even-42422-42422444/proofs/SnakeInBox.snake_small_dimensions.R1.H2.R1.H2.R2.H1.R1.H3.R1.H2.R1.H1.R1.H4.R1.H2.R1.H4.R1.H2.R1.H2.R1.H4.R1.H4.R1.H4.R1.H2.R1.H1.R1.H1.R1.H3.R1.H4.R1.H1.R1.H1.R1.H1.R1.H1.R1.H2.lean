import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s28335 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 783718705078321192) (lf 1335435) (lf 1335435)) (node (lf 7583703057) (lf 738668412871671822) (lf 7583703057) (lf 7583703057)) (node (lf 1089988771796639938) (lf 7453232284685629177876) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 16846250203) (lf 130849266253874) (lf 16846250203) (lf 16846250203))) (node (node (lf 10035389090458612408332) (lf 918836589504331834) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12416622745) (lf 16778535034) (lf 12416622745) (lf 12416622745)) (node (lf 51133398212635) (lf 8781397861293667696666) (lf 51133398212635) (lf 51133398212635)) (node (lf 3473695) (lf 1126030756914511942) (lf 3473695) (lf 3473695))) (node (node (lf 103914386186389) (lf 810731499300306968) (lf 103914386186389) (lf 103914386186389)) (node (lf 466977) (lf 1071933684510670860) (lf 466977) (lf 466977)) (node (lf 1876163) (lf 1125990074983727140) (lf 1876163) (lf 1876163)) (lf 3162451)) (node (node (lf 11879653541) (lf 981880382318559262) (lf 11879653541) (lf 11879653541)) (node (lf 8634058124478159274122) (lf 9529802766) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 127554489745446) (lf 16577896691) (lf 16577896691)) (lf 774708755769425936))) (node (node (node (lf 9597722763) (lf 819749701120606252) (lf 9597722763) (lf 9597722763)) (node (lf 168229171806259) (lf 10805739540) (lf 168229171806259) (lf 168229171806259)) (node (lf 134704470319301) (lf 909808493555761172) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846282943) (lf 1126027458379579442) (lf 16846282943) (lf 16846282943))) (node (node (lf 1243039680132513813) (lf 927853684363739212) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 94905178124558541550600218) (lf 6051198665889813790732) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407790235) (lf 1098962979258777626) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244331) (lf 9224480033421971603530) (lf 3244331) (lf 3244331))) (node (node (lf 270367) (lf 963856087935860764) (lf 270367) (lf 270367)) (node (lf 1614019) (lf 9224443970540092112908) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 1071946878650204196) (lf 66528037642313) (lf 66528037642313)) (lf 3473761)) (node (node (lf 26941055131685) (lf 981896874993221662) (lf 26941055131685) (lf 26941055131685)) (node (lf 43435743043599) (lf 7453367389375915655182) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641205973) (lf 107756837699626) (lf 136905641205973) (lf 136905641205973)) (lf 783715955561054232))) (node (node (node (lf 112709673787531) (lf 900815593925050414) (lf 112709673787531) (lf 112709673787531)) (node (lf 1098981675520925844) (lf 11006910500) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 12618104422856315822150) (lf 1107966880113016852) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 3482023) (lf 9224281871739832057924) (lf 3482023) (lf 3482023))) (node (node (lf 1253401) (lf 1117009268907638868) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 738667307521572876) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 111061009776666) (lf 1826911) (lf 1826911)) (lf 3506491)) (node (node (lf 125906229502117) (lf 6863008536317934354460) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302198343) (lf 693632412638461966) (lf 5302198343) (lf 5302198343)) (node (lf 1925227) (lf 135250937036836) (lf 1925227) (lf 1925227)) (lf 3482023)) (node (node (lf 26941189349391) (lf 7822230229749414133804) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125297806) (lf 115458251046926) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712130803) (lf 945866977925742634) (lf 16712130803) (lf 16712130803)) (lf 878304192388087836))) (node (node (node (lf 43432789811215) (lf 954862087988478004) (lf 43432789811215) (lf 43432789811215)) (node (lf 1107989974287311014) (lf 945863679390810145) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901705) (lf 738675004102967322) (lf 8120901705) (lf 8120901705)) (node (lf 3424537) (lf 1126010965704917062) (lf 3424537) (lf 3424537))) (node (node (lf 120407060603019) (lf 774698303697960976) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228341807) (lf 1071933684510441484) (lf 4228341807) (lf 4228341807)) (node (lf 761937) (lf 747687702794911780) (lf 761937) (lf 761937)) (lf 3424585)) (node (node (lf 1384489) (lf 9150566931048665137180) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 747675606824828942) (lf 15638143177) (lf 15638143177)) (node (lf 16175194287) (lf 882796791127900198) (lf 16175194287) (lf 16175194287)) (lf 3539321)) (node (node (lf 131404458745999) (lf 9298140900131284402234) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448465) (lf 693635709831168020) (lf 14027448465) (lf 14027448465)) (node (lf 136905775325369) (lf 1099009158747635754) (lf 136905775325369) (lf 136905775325369)) (lf 107214061027358)))) (node (node (node (node (lf 581647) (lf 900812295390167080) (lf 581647) (lf 581647)) (node (lf 16174686383) (lf 88520216068110) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369477) (lf 81367216242708) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727732084797) (lf 1044946171204288562) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14026940559) (lf 963872585778118714) (lf 14026940559) (lf 14026940559)) (node (lf 16711622809) (lf 6124958620587021942796) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694859) (lf 84667093303322) (lf 67626072694859) (lf 67626072694859)) (node (lf 3195173) (lf 8781596046065551425610) (lf 3195173) (lf 3195173))) (node (node (lf 720662262378037388) (lf 6641602569237720039448) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96718788214909369626001440) (lf 7748542315054057996300) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1925283) (lf 1044925280483164196) (lf 1925283) (lf 1925283)) (lf 3293523)) (node (node (lf 15637749925) (lf 963869282075574302) (lf 15637749925) (lf 15637749925)) (node (lf 51132458639373) (lf 1125977980355821582) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880275) (lf 137450094542886) (lf 16577880275) (lf 16577880275)) (lf 900809545336029200))) (node (node (node (lf 13624270987) (lf 927836092177694764) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 747686059164614682) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771093) (lf 1071938082557018132) (lf 134704738771093) (lf 134704738771093)) (node (lf 137455464202430) (lf 1126030756914511922) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 117110136348821) (lf 1117004868713644108) (lf 117110136348821) (lf 117110136348821)) (node (lf 137451705696443) (lf 7231790286609372577804) (lf 137451705696443) (lf 137451705696443)) (node (lf 1126021967331803290) (lf 7453367395972985421850) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3506477) (lf 137453047332946) (lf 3506477) (lf 3506477))) (node (node (lf 1319069) (lf 1134992876326076444) (lf 1319069) (lf 1319069)) (node (lf 46734412161093) (lf 666610814874189838) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621361843598065704) (lf 7748542328248197529636) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3162467)) (node (node (lf 33538124898317) (lf 1080983764853276702) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465358) (lf 909805195021041678) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664330421) (lf 1071964470836232234) (lf 139104664330421) (lf 139104664330421)) (lf 878304192119652376))) (node (node (node (lf 112710479126669) (lf 954858789453594670) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499191) (lf 909818394999078950) (lf 1499191) (lf 1499191)) (node (lf 14967038163) (lf 9002920916466635718676) (lf 14967038163) (lf 14967038163)) (node (lf 3178765) (lf 130855037943876) (lf 3178765) (lf 3178765))) (node (node (lf 1515673) (lf 1135024764781297750) (lf 1515673) (lf 1515673)) (node (lf 12685107381) (lf 90169349013516) (lf 12685107381) (lf 12685107381)) (node (lf 6376054863) (lf 9002956948562189631514) (lf 6376054863) (lf 6376054863)) (lf 3408193)) (node (node (lf 1026919682631049378) (lf 8043618171436002656284) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1646665) (lf 84671925010446) (lf 1646665) (lf 1646665)) (node (lf 8255266891) (lf 882796790993469478) (lf 8255266891) (lf 8255266891)) (lf 3277173)) (node (node (lf 61026049810471) (lf 9150395803058917769260) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436465225) (lf 127552879132686) (lf 5436465225) (lf 5436465225)) (node (lf 16577880279) (lf 1107996566926999594) (lf 16577880279) (lf 16577880279)) (lf 954852741669879836))) (node (node (node (lf 43433863667727) (lf 981891933230809140) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655833) (lf 111059332055110) (lf 3825655833) (lf 3825655833)) (node (lf 14564384969) (lf 7748371185964799000602) (lf 14564384969) (lf 14564384969)) (node (lf 3244315) (lf 1098993765584617542) (lf 3244315) (lf 3244315))) (node (node (lf 119859250954395) (lf 927820693310259216) (lf 119859250954395) (lf 119859250954395)) (node (lf 4228243487) (lf 909804095509250060) (lf 4228243487) (lf 4228243487)) (node (lf 663585) (lf 8781397866791225835556) (lf 663585) (lf 663585)) (lf 3162443)) (node (node (lf 10920724719606218145828) (lf 900812289282998302) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 58829174317131) (lf 7748380186566983991310) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040714415) (lf 9002893904764476096550) (lf 16040714415) (lf 16040714415)) (lf 3277179)) (node (node (lf 1071961176731410574) (lf 88520216551438) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948553) (lf 9002704743684521541652) (lf 16174948553) (lf 16174948553)) (node (lf 1121531562716496056) (lf 1126035154961088554) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 107214866432030)))) (node (node (node (node (lf 13490135185) (lf 954870334661230632) (lf 13490135185) (lf 13490135185)) (node (lf 11879653521) (lf 1098956383061966862) (lf 11879653521) (lf 11879653521)) (node (lf 46734814781461) (lf 945837291111530516) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020102025498824769596) (lf 1107996566926999602) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14027202705) (lf 1116994973108994106) (lf 14027202705) (lf 14027202705)) (node (lf 67624059232283) (lf 7453124193896525578252) (lf 67624059232283) (lf 67624059232283)) (node (lf 104576584825608357357961242) (lf 1071941381091835930) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326245) (lf 9224416983027188301898) (lf 3326245) (lf 3326245))) (node (node (lf 34636696870927) (lf 774704900767727644) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564833) (lf 115458116829196) (lf 1564833) (lf 1564833)) (node (lf 16443580645) (lf 7453367401470543560740) (lf 16443580645) (lf 16443580645)) (lf 3424599)) (node (node (lf 32438747504683) (lf 918836583665713182) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082829) (lf 945833992576712718) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727597867061) (lf 4698030122) (lf 68727597867061) (lf 68727597867061)) (lf 981874338628845584))) (node (node (node (lf 24740957921293) (lf 981879287706239020) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025317) (lf 10335035418) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098997070630109332) (lf 107762072190996) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1056893) (lf 945863679390826564) (lf 1056893) (lf 1056893))) (node (node (lf 116560313385109) (lf 981897979403911246) (lf 116560313385109) (lf 116560313385109)) (node (lf 137451705688218) (lf 81373255860236) (lf 137451705688218) (lf 137451705688218)) (node (lf 8389369947) (lf 909811792090808346) (lf 8389369947) (lf 8389369947)) (node (lf 3162419) (lf 134155988795496) (lf 3162419) (lf 3162419))) (node (node (lf 1368227) (lf 6862963500321660567580) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 8781316789903305113614) (lf 117111747322053) (lf 117111747322053)) (node (lf 136905372803273) (lf 9224281854147646013476) (lf 136905372803273) (lf 136905372803273)) (lf 3309923)) (node (node (lf 846773498580074636) (lf 8043618178033072422952) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405666967695) (lf 1107963581578133518) (lf 131405666967695) (lf 131405666967695)) (node (lf 9150688575524852891828) (lf 111055641034794) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 89620666892316))) (node (node (node (lf 918820095555379338) (lf 1080959579020197934) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 65424633258023) (lf 1125991177113255974) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 8781596016378737475604) (lf 1777753) (lf 1777753)) (node (lf 3440913) (lf 9224444001326417690692) (lf 3440913) (lf 3440913))) (node (node (lf 1269787) (lf 1117024659922944112) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 747674507313201164) (lf 12685058221) (lf 12685058221)) (node (lf 14967070927) (lf 9224416956638909235226) (lf 14967070927) (lf 14967070927)) (lf 3522881)) (node (node (lf 3691323431) (lf 8043681221830785957916) (lf 3691323431) (lf 3691323431)) (node (lf 12101532535098593321030) (lf 6125057700878335901710) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16040943819) (lf 11140415526) (lf 16040943819) (lf 16040943819)) (lf 3277175)) (node (node (lf 91277957943850287122137102) (lf 8043618184630142189620) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965261) (lf 134149948997646) (lf 7583965261) (lf 7583965261)) (node (lf 66528440393833) (lf 1098993765584617514) (lf 66528440393833) (lf 66528440393833)) (lf 981891931620196380))) (node (node (node (lf 95667176464522) (lf 837769597188259894) (lf 95667176464522) (lf 95667176464522)) (node (lf 3825541145) (lf 1056838) (lf 3825541145) (lf 3825541145)) (node (lf 16711885013) (lf 9002749782979330211866) (lf 16711885013) (lf 16711885013)) (node (lf 3391773) (lf 1071984262045827142) (lf 3391773) (lf 3391773))) (node (node (lf 15944730714125) (lf 7600842263873569800208) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292335) (lf 1098955282677383180) (lf 12819292335) (lf 12819292335)) (node (lf 1826977) (lf 90164651442212) (lf 1826977) (lf 1826977)) (lf 3293515)) (node (node (lf 101716168335525) (lf 810742494416699422) (lf 101716168335525) (lf 101716168335525)) (node (lf 1486246157188972619) (lf 9002758783581515202574) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 13577380161131920359472) (lf 7748542329347709157414) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3416479)) (node (node (lf 3288719401) (lf 747686058225090572) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 7231862348601457147924) (lf 1728595) (lf 1728595)) (node (lf 1702428837122228314) (lf 13153894450) (lf 1702428837122228314) (lf 1702428837122228314)) (lf 116559171977246)))) (node (node (node (node (lf 13423018128) (lf 1134999476013858856) (lf 13423018128) (lf 13423018128)) (node (lf 32439284441139) (lf 88520618557460) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400518164) (lf 1107966880112787476) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980541628) (lf 1098993765584617522) (lf 16980541628) (lf 16980541628))) (node (node (lf 46731190542357) (lf 981894680869027912) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924949035) (lf 8781289767206029213708) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003676356811) (lf 945840589646479386) (lf 138003676356811) (lf 138003676356811)) (node (lf 3457321) (lf 137452510462026) (lf 3457321) (lf 3457321))) (node (node (lf 10551960982613844549658) (lf 837755296490438684) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1515697) (lf 130851279847436) (lf 1515697) (lf 1515697)) (node (lf 16443547813) (lf 909817289648947236) (lf 16443547813) (lf 16443547813)) (lf 3318163)) (node (node (lf 1342130966160048171) (lf 981886979388424222) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 114362968260748) (lf 1098956382189010958) (lf 114362968260748) (lf 114362968260748)) (node (lf 1675407238955171892) (lf 130849266090026) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 89620398456856))) (node (node (node (lf 1206988891270283277) (lf 1135001675037114412) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 134702859460757) (lf 90164651393057) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254355) (lf 1044916484390305812) (lf 65426915254355) (lf 65426915254355)) (node (lf 3252619) (lf 1107993268392083524) (lf 3252619) (lf 3252619))) (node (node (lf 1753240) (lf 981901277938794580) (lf 1753240) (lf 1753240)) (node (lf 4094124061) (lf 693631311784656908) (lf 4094124061) (lf 4094124061)) (node (lf 6241820701) (lf 1071941381092065306) (lf 6241820701) (lf 6241820701)) (node (lf 3309875) (lf 137454926381166) (lf 3309875) (lf 3309875))) (node (node (lf 160532187643941) (lf 7600842270470639566876) (lf 160532187643941) (lf 160532187643941)) (node (lf 1026932878649893058) (lf 6125012664882062114830) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1117024664621449416) (lf 127554355527716) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3285391)) (node (node (lf 103365704188044) (lf 6862999537914772619308) (lf 103365704188044) (lf 103365704188044)) (node (lf 131406606491791) (lf 111060204470286) (lf 131406606491791) (lf 131406606491791)) (node (lf 205616728432726) (lf 130849266253866) (lf 205616728432726) (lf 205616728432726)) (lf 783715955829489692))) (node (node (node (lf 1171471) (lf 837768497676632116) (lf 1171471) (lf 1171471)) (node (lf 12819292327) (lf 344097) (lf 12819292327) (lf 12819292327)) (node (lf 5973401625) (lf 134150351650836) (lf 5973401625) (lf 5973401625)) (node (lf 3178773) (lf 13556596806) (lf 3178773) (lf 3178773))) (node (node (lf 50031738740763) (lf 702640708720492560) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091053) (lf 8781397853597086302220) (lf 16980091053) (lf 16980091053)) (node (lf 1827023) (lf 137449289236506) (lf 1827023) (lf 1827023)) (lf 3293509)) (node (node (lf 819750800968704162) (lf 8043708243428550230044) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 128107668906181) (lf 7453223274187839537166) (lf 128107668906181) (lf 128107668906181)) (node (lf 61030076637231) (lf 909818389160411174) (lf 61030076637231) (lf 61030076637231)) (lf 3424633)) (node (node (lf 131403519221903) (lf 8043708259921224646714) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965201) (lf 9224470993237368012814) (lf 7583965201) (lf 7583965201)) (node (lf 136905775554793) (lf 15972810794) (lf 136905775554793) (lf 136905775554793)) (lf 92369915805726))) (node (node (node (lf 113261375774858) (lf 954870335600754742) (lf 113261375774858) (lf 113261375774858)) (node (lf 12416639145) (lf 1071967769371164705) (lf 12416639145) (lf 12416639145)) (node (lf 16711884953) (lf 747682205236772890) (lf 16711884953) (lf 16711884953)) (node (lf 3522845) (lf 16375513158) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736280084) (lf 8043483061248158040088) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516145) (lf 107761535320076) (lf 516145) (lf 516145)) (node (lf 122060287901856) (lf 11006197796) (lf 122060287901856) (lf 122060287901856)) (lf 3359055)) (node (node (lf 128104984289447) (lf 963864884028997662) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634058124478226456770) (lf 78070023536654) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132507124957360) (lf 115459861659686) (lf 132507124957360) (lf 132507124957360)) (lf 734172510832263184)) (node (node (lf 3288702993) (lf 76974471561228) (lf 3288702993) (lf 3288702993)) (node (lf 185823505596499) (lf 90169885884436) (lf 185823505596499) (lf 185823505596499)) (node (lf 16980599019) (lf 111055641034802) (lf 16980599019) (lf 16980599019)) (lf 119859854393374))))) (node (node (node (node (node (lf 1597579) (lf 810740302842593320) (lf 1597579) (lf 1597579)) (node (lf 11879702701) (lf 747686058359308302) (lf 11879702701) (lf 11879702701)) (node (lf 1089990970819895490) (lf 7748380189865518874644) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 16846119099) (lf 134148203790386) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956877) (lf 927843788759089210) (lf 9731956877) (lf 9731956877)) (node (lf 16711622837) (lf 5460875833932270125068) (lf 16711622837) (lf 16711622837)) (node (lf 67626206978075) (lf 9224119719063502241818) (lf 67626206978075) (lf 67626206978075)) (node (lf 3490079) (lf 1126034055449444422) (lf 3490079) (lf 3490079))) (node (node (lf 103914386186381) (lf 837753097467183128) (lf 103914386186381) (lf 103914386186381)) (node (lf 1056825) (lf 1098955282677547020) (lf 1056825) (lf 1056825)) (node (lf 1876131) (lf 90164651507748) (lf 1876131) (lf 1876131)) (lf 3195219)) (node (node (lf 128104984289445) (lf 837768490630152222) (lf 128104984289445) (lf 128104984289445)) (node (lf 1679437) (lf 1071934784022069262) (lf 1679437) (lf 1679437)) (node (lf 16846332147) (lf 8781695105466144456742) (lf 16846332147) (lf 16846332147)) (lf 783715955024183312))) (node (node (node (lf 10403029131) (lf 837764099630121004) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 1098959680723755028) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 945837291111596052) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577847519) (lf 15972810802) (lf 16577847519) (lf 16577847519))) (node (node (lf 99516339658901) (lf 954875282128011340) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001394393243) (lf 6124985642184786214924) (lf 138001394393243) (lf 138001394393243)) (node (lf 1126021967331868874) (lf 1107970178647736346) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260715) (lf 127557442535506) (lf 3260715) (lf 3260715))) (node (node (lf 270365) (lf 981870486713778204) (lf 270365) (lf 270365)) (node (lf 1663171) (lf 9224470992137856385036) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 1098968476817080356) (lf 66528037642281) (lf 66528037642281)) (lf 3490145)) (node (node (lf 26941055131661) (lf 981897974504865822) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028197556239) (lf 107761669537806) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905641074869) (lf 909834881834975274) (lf 136905641074869) (lf 136905641074869)) (lf 878297595049787416))) (node (node (node (lf 95118293049483) (lf 918829992434565166) (lf 95118293049483) (lf 95118293049483)) (node (lf 1098979476296204436) (lf 91270269976614) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804250415315) (lf 1125981278890934292) (lf 135804250415315) (lf 135804250415315)) (node (lf 3514795) (lf 115461874925636) (lf 3514795) (lf 3514795))) (node (node (lf 1261056277933719577) (lf 1135023665269669972) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 4094009373) (lf 738667308058443788) (lf 4094009373) (lf 4094009373)) (node (lf 6376087639) (lf 8781559990880253329434) (lf 6376087639) (lf 6376087639)) (lf 3522875)) (node (node (lf 810742502202319010) (lf 7600896313666168111132) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5839069255) (lf 7453178238191565750286) (lf 5839069255) (lf 5839069255)) (node (lf 8255299691) (lf 137449960325156) (lf 8255299691) (lf 8255299691)) (lf 3506545)) (node (node (lf 61026184060971) (lf 7896017206044386557996) (lf 61026184060971) (lf 61026184060971)) (node (lf 1071978770998050958) (lf 8781596013080202592270) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130775) (lf 13556596778) (lf 16712130775) (lf 16712130775)) (lf 900809546141335580))) (node (node (node (lf 43433863553039) (lf 954870335466537012) (lf 43433863553039) (lf 43433863553039)) (node (lf 1515577) (lf 1098986069003108385) (lf 1515577) (lf 1515577)) (node (lf 5973286937) (lf 738675004639838234) (lf 5973286937) (lf 5973286937)) (node (lf 3473689) (lf 1044950569250865222) (lf 3473689) (lf 3473689))) (node (node (lf 120409073885339) (lf 783705503086919696) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341791) (lf 1098955282677317644) (lf 4228341791) (lf 4228341791)) (node (lf 761889) (lf 7453232293481722200100) (lf 761889) (lf 761889)) (lf 3457353)) (node (node (lf 26940786663461) (lf 9298140883638609985564) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874766045380) (lf 7231871352502177021966) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16040943823) (lf 7748515307749944885286) (lf 16040943823) (lf 16040943823)) (lf 3187075)) (node (node (lf 855780697969049742) (lf 9298113888429124780108) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432137) (lf 693635711173345300) (lf 14027432137) (lf 14027432137)) (node (lf 136905641238713) (lf 1108016358136594474) (lf 136905641238713) (lf 136905641238713)) (lf 98966985670686)))) (node (node (node (node (lf 581671) (lf 918826693899681832) (lf 581671) (lf 581671)) (node (lf 11879686313) (lf 909815644944941070) (lf 11879686313) (lf 11879686313)) (node (lf 64327403610195) (lf 882786895388819476) (lf 64327403610195) (lf 64327403610195)) (node (lf 14020102025499227619388) (lf 13556596786) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 114910844559503) (lf 981886984287633466) (lf 114910844559503) (lf 114910844559503)) (node (lf 9150418326558640242840) (lf 639588115719241740) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 50033349713947) (lf 909811792090578970) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227941) (lf 9224317903835385970762) (lf 3227941) (lf 3227941))) (node (node (lf 846764701413228692) (lf 7822194189957278826520) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1564861) (lf 111060070252556) (lf 1564861) (lf 1564861)) (node (lf 1990851) (lf 11006263332) (lf 1990851) (lf 1990851)) (lf 3342675)) (node (node (lf 15637815465) (lf 981883680853491742) (lf 15637815465) (lf 15637815465)) (node (lf 100344237589254090412032012) (lf 882783596854001678) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846315731) (lf 9003083055948826001446) (lf 16846315731) (lf 16846315731)) (lf 918823943845543952))) (node (node (node (lf 13624369291) (lf 954857689941966892) (lf 13624369291) (lf 13624369291)) (node (lf 64324987412501) (lf 882790198017556506) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 1098959680723894292) (lf 134704470204565) (lf 134704470204565)) (node (lf 137455464071358) (lf 1126034055449444402) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 98966516727957) (lf 1135019267223158860) (lf 98966516727957) (lf 98966516727957)) (node (lf 1126004373065261210) (lf 666609715362562060) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1126020317460381850) (lf 7748515301152875118618) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3359023) (lf 9224444009022999085138) (lf 3359023) (lf 3359023))) (node (node (lf 1319065) (lf 6862945485923151052828) (lf 1319065) (lf 1319065)) (node (lf 178125984563269) (lf 7453151216593801478158) (lf 178125984563269) (lf 178125984563269)) (node (lf 136905372803301) (lf 111061680865316) (lf 136905372803301) (lf 136905372803301)) (lf 3195235)) (node (node (lf 11068316686594672459788) (lf 1117012562409111582) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 100949364644900102929432590) (lf 1044913185855422478) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298276040563618513108) (lf 1098986069003108394) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 900809545872900120))) (node (node (node (lf 112711552868493) (lf 954870335063883822) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339772796967) (lf 945847192018108454) (lf 31339772796967) (lf 31339772796967)) (node (lf 16577650899) (lf 9076707892761608142868) (lf 16577650899) (lf 16577650899)) (node (lf 3326221) (lf 134153572876356) (lf 3326221) (lf 3326221))) (node (node (lf 1777817) (lf 1080983768276009050) (lf 1777817) (lf 1777817)) (node (lf 12685107373) (lf 9002749775282748817420) (lf 12685107373) (lf 12685107373)) (node (lf 6376054815) (lf 9224317877447106904090) (lf 6376054815) (lf 6376054815)) (lf 3440961)) (node (node (lf 1368103) (lf 8855274910680699322396) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 8781343811501069385742) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255266859) (lf 91264163069990) (lf 8255266859) (lf 8255266859)) (lf 3342709)) (node (node (lf 61027123585067) (lf 8043618180232095678508) (lf 61027123585067) (lf 61027123585067)) (node (lf 7583965263) (lf 8781695092272004923406) (lf 7583965263) (lf 7583965263)) (node (lf 16577650871) (lf 1126010965704917034) (lf 16577650871) (lf 16577650871)) (lf 954870333855924252))) (node (node (node (lf 96216999387275) (lf 1080962877555081268) (lf 96216999387275) (lf 96216999387275)) (node (lf 8120639543) (lf 115459526115398) (lf 8120639543) (lf 8120639543)) (node (lf 16711885015) (lf 8560027925209495666714) (lf 16711885015) (lf 16711885015)) (node (lf 3277083) (lf 1108000964973576262) (lf 3277083) (lf 3277083))) (node (node (lf 981886983818403978) (lf 981863889644011536) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819325111) (lf 945832893065084940) (lf 12819325111) (lf 12819325111)) (node (lf 106390194915959185433296928) (lf 9002758795676143108132) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195211)) (node (node (lf 10920940896786848227366) (lf 927833887449874462) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 58829979623499) (lf 8560036925811680657422) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317913600174) (lf 909818389160575014) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3309947)) (node (node (lf 1071961176664227982) (lf 88520619204628) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027399313) (lf 9224065672569438814228) (lf 14027399313) (lf 14027399313)) (node (lf 1121530463204868280) (lf 107756837699634) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 109962102112286)))) (node (node (node (node (lf 13490266257) (lf 981891932425502760) (lf 13490266257) (lf 13490266257)) (node (lf 16174686377) (lf 725164212334313492) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158293) (lf 9932455956) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067245757) (lf 1126010965704917042) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7674638256168252850316) (lf 1135009371618508858) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638576115755) (lf 7748272099076415275020) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608357357895706) (lf 1125984577425588250) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211559) (lf 130855440597066) (lf 3211559) (lf 3211559))) (node (node (lf 52228882915343) (lf 783712100156686364) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548473) (lf 8781596011980690964492) (lf 1548473) (lf 1548473)) (node (lf 15638241477) (lf 7748515306650433257508) (lf 15638241477) (lf 15638241477)) (lf 3473751)) (node (node (lf 58827026571307) (lf 927843783054671902) (lf 58827026571307) (lf 58827026571307)) (node (lf 112713566560397) (lf 1044913185855258638) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528305913909) (lf 111055640870954) (lf 66528305913909) (lf 66528305913909)) (lf 1080953530431176720))) (node (node (node (lf 42333143965709) (lf 981891932693938220) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702591025301) (lf 10805788698) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098995421161226388) (lf 9002893894868871446548) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1056889) (lf 13153910852) (lf 1056889) (lf 1056889))) (node (node (lf 116560313417877) (lf 1080977171206242382) (lf 116560313417877) (lf 116560313417877)) (node (lf 1548349) (lf 8781316788803793485836) (lf 1548349) (lf 1548349)) (node (lf 6241869853) (lf 945840589646643226) (lf 6241869853) (lf 6241869853)) (node (lf 3195187) (lf 137454523727976) (lf 3195187) (lf 3195187))) (node (node (lf 1351717) (lf 8043555121041219354652) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 9002677718788222386190) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803241) (lf 115459727441956) (lf 136905372803241) (lf 136905372803241)) (lf 3342691)) (node (node (lf 103365905588388) (lf 7822347321140702724136) (lf 103365905588388) (lf 103365905588388)) (node (lf 131406606491851) (lf 1125977980356050958) (lf 131406606491851) (lf 131406606491851)) (node (lf 9298262528114529304756) (lf 115454224416810) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 107212852936732))) (node (node (node (lf 918828891648401546) (lf 1116988376039227438) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416639143) (lf 10805100586) (lf 12416639143) (lf 12416639143)) (node (lf 5973401685) (lf 9224317874148572020756) (lf 5973401685) (lf 5973401685)) (node (lf 3457297) (lf 9224480030123436720196) (lf 3457297) (lf 3457297))) (node (node (lf 32437673631771) (lf 1135039058432458864) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058205) (lf 7231871351402665394188) (lf 12685058205) (lf 12685058205)) (node (lf 1827035) (lf 130852219371546) (lf 1827035) (lf 1827035)) (lf 3547567)) (node (node (lf 3691372583) (lf 7822338307344378200092) (lf 3691372583) (lf 3691372583)) (node (lf 12101532535098593321028) (lf 738668407033200654) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16846250187) (lf 1125991174495354918) (lf 16846250187) (lf 16846250187)) (lf 3309943)) (node (node (lf 91277957943849737030778894) (lf 8043618185729653817398) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436448785) (lf 137448483930126) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955258445950812216) (lf 1126015363751493674) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1080953531236483100))) (node (node (node (lf 113259362508938) (lf 918834390481076278) (lf 113259362508938) (lf 113259362508938)) (node (lf 8120639529) (lf 130852689133638) (lf 8120639529) (lf 8120639529)) (node (lf 14564368537) (lf 9224110711864247484442) (lf 14564368537) (lf 14564368537)) (node (lf 3440925) (lf 1099005860212703302) (lf 3440925) (lf 3440925))) (node (node (lf 33537051025429) (lf 8043618164838932889616) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564855) (lf 1107962482066341900) (lf 1564855) (lf 1564855)) (node (lf 1777873) (lf 909817289648717860) (lf 1777873) (lf 1777873)) (lf 3342667)) (node (node (lf 11342766245) (lf 837764092583575582) (lf 11342766245) (lf 11342766245)) (node (lf 120410416455883) (lf 9224119712466432475150) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192074449) (lf 111061815083046) (lf 132507192074449) (lf 132507192074449)) (lf 3506557)) (node (node (lf 3288719377) (lf 882782501436162060) (lf 3288719377) (lf 3288719377)) (node (lf 50033618231379) (lf 738671707447132180) (lf 50033618231379) (lf 50033618231379)) (node (lf 13946297033705294348346) (lf 1071964470836232242) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 116561319460894)))) (node (node (node (node (lf 13423149200) (lf 783720904101576748) (lf 13423149200) (lf 13423149200)) (node (lf 1378133375436881971) (lf 882786895388745748) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 119311307530437) (lf 1125981278890704916) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846348527) (lf 1126015363751493682) (lf 16846348527) (lf 16846348527))) (node (node (lf 46732801155093) (lf 1080973872671359048) (lf 46732801155093) (lf 46732801155093)) (node (lf 67623924949019) (lf 9002650696090946486284) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003407855819) (lf 1044919782925025306) (lf 138003407855819) (lf 138003407855819)) (node (lf 3506473) (lf 9076870052035007725642) (lf 3506473) (lf 3506473))) (node (node (lf 86441664369572614550798350) (lf 900805692213149724) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 134149814779916) (lf 1515681) (lf 1515681)) (node (lf 15369543845) (lf 945846087204782116) (lf 15369543845) (lf 15369543845)) (lf 3375457)) (node (node (lf 1342130966965354539) (lf 1080966172666970142) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 114362968211596) (lf 1107963581577969678) (lf 114362968211596) (lf 114362968211596)) (node (lf 139104664576213) (lf 134148203626538) (lf 139104664576213) (lf 139104664576213)) (lf 107212584501272))) (node (node (node (lf 1207006484530069517) (lf 810743601377476654) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 134702322458773) (lf 90168611094564) (lf 134702322458773) (lf 134702322458773)) (node (lf 65427317907539) (lf 9932685332) (lf 65427317907539) (lf 65427317907539)) (node (lf 3350935) (lf 1126007667170000964) (lf 3350935) (lf 3350935))) (node (node (lf 14362787992) (lf 981901280086278228) (lf 14362787992) (lf 14362787992)) (node (lf 8389107771) (lf 693631313126834188) (lf 8389107771) (lf 8389107771)) (node (lf 8389369933) (lf 1098962979258941466) (lf 8389369933) (lf 8389369933)) (node (lf 3326259) (lf 135256305746036) (lf 3326259) (lf 3326259))) (node (node (lf 160532187676709) (lf 8043564128240474112028) (lf 160532187676709) (lf 160532187676709)) (node (lf 1026937276696404162) (lf 693632410759413774) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1117024664621449384) (lf 8781695104366632828964) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3375473)) (node (node (lf 846773498580074636) (lf 7379508371979579588652) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1071978771065200842) (lf 8781559984283183562766) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 205616728432694) (lf 134148203790378) (lf 205616728432694) (lf 205616728432694)) (lf 810737553593761820))) (node (node (node (lf 2080514063) (lf 900818892459933748) (lf 2080514063) (lf 2080514063)) (node (lf 135802505322663) (lf 1318954) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385289) (lf 9076870022348193775636) (lf 5973385289) (lf 5973385289)) (node (lf 3277077) (lf 1071967769371164742) (lf 3277077) (lf 3277077))) (node (node (lf 1270064576834273307) (lf 6862891436130552741904) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 16980091037) (lf 76970511908876) (lf 16980091037) (lf 16980091037)) (node (lf 778333) (lf 9224443978236673507354) (lf 778333) (lf 778333)) (lf 3342661)) (node (node (lf 95668787273890) (lf 8043735265026314502172) (lf 95668787273890) (lf 95668787273890)) (node (lf 14564270277) (lf 8560027918612425900046) (lf 14564270277) (lf 14564270277)) (node (lf 1648378493627121710) (lf 945847186716246054) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 3449251)) (node (node (lf 105015105872015) (lf 8043735281518988918842) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448525) (lf 9224480000436622770190) (lf 14027448525) (lf 14027448525)) (node (lf 136905775554777) (lf 16375513130) (lf 136905775554777) (lf 136905775554777)) (lf 94568939094046))) (node (node (node (lf 1187857) (lf 1080963977066709046) (lf 1187857) (lf 1187857)) (node (lf 12416639129) (lf 1071967772794011722) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 7453232287984164061210) (lf 1794139) (lf 1794139)) (node (lf 3359007) (lf 16509747270) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663781805736280076) (lf 756688302966554648) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1056831) (lf 909804095509413900) (lf 1056831) (lf 1056831)) (node (lf 2900074) (lf 1071946878649974820) (lf 2900074) (lf 2900074)) (lf 3440975)) (node (node (lf 12416524455) (lf 981879282806915102) (lf 12416524455) (lf 12416524455)) (node (lf 8043708269824413548682) (lf 909805195020812302) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507124760752) (lf 8781596026274342125606) (lf 132507124760752) (lf 132507124760752)) (lf 89619861585936)) (node (node (lf 7583703085) (lf 725160913396727822) (lf 7583703085) (lf 7583703085)) (node (lf 120410953392339) (lf 9002749779680795328532) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980599003) (lf 115454224416818) (lf 16980599003) (lf 16980599003)) (lf 131952334995486))))) (node (node (node (node (node (lf 13020446858) (lf 819747502097350696) (lf 13020446858) (lf 13020446858)) (node (lf 11879702697) (lf 88520215838734) (lf 11879702697) (lf 11879702697)) (node (lf 1089990970954113218) (lf 91269397528596) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9298289549712696230074) (lf 137447141326898) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 97316511015053) (lf 954865386523361338) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416524441) (lf 5682236762817187397644) (lf 12416524441) (lf 12416524441)) (node (lf 52232909905947) (lf 84665751126042) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522847) (lf 1126035154961088582) (lf 3522847) (lf 3522847))) (node (node (lf 103914386137229) (lf 981868287690522648) (lf 103914386137229) (lf 103914386137229)) (node (lf 401441) (lf 1107962482066505740) (lf 401441) (lf 401441)) (node (lf 1990891) (lf 909817289648783396) (lf 1990891) (lf 1990891)) (lf 3227987)) (node (node (lf 12416524453) (lf 900818886352863262) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921925) (lf 1098956382188945422) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443662547) (lf 130853024677926) (lf 16443662547) (lf 16443662547)) (lf 810737552788455440))) (node (node (node (lf 13624254603) (lf 900814494413422636) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834789) (lf 1098966829697499156) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704470319253) (lf 1044916484390141972) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577847487) (lf 16375513138) (lf 16577847487) (lf 16577847487))) (node (node (lf 117108525703317) (lf 981896879892283468) (lf 117108525703317) (lf 117108525703317)) (node (lf 138001528610971) (lf 666609713483513868) (lf 138001528610971) (lf 138001528610971)) (node (lf 999919527894007962) (lf 1125984577425653786) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309867) (lf 130855977467986) (lf 3309867) (lf 3309867))) (node (node (lf 270361) (lf 1080949679992324124) (lf 270361) (lf 270361)) (node (lf 1728707) (lf 666610812995141646) (lf 1728707) (lf 1728707)) (node (lf 62129453998121) (lf 1107975676206039076) (lf 62129453998121) (lf 62129453998121)) (lf 3514795)) (node (node (lf 33538124898341) (lf 981901273039798302) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028197523471) (lf 8781532962685419290638) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664461525) (lf 945863679390810154) (lf 139104664461525) (lf 139104664461525)) (lf 810737553325326360))) (node (node (node (lf 112710479093899) (lf 927837191689322542) (lf 112710479093899) (lf 112710479093899)) (node (lf 1098981675319459988) (lf 882796797234806822) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14564384979) (lf 7748542319452104507412) (lf 14564384979) (lf 14564384979)) (node (lf 3547567) (lf 9224317900536851087428) (lf 3547567) (lf 3547567))) (node (node (lf 10330573028833030774804) (lf 981902377450422358) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107757) (lf 738667309400621068) (lf 8389107757) (lf 8389107757)) (node (lf 6376087631) (lf 115459056353306) (lf 6376087631) (lf 6376087631)) (lf 3350935)) (node (node (lf 1026915284316102818) (lf 7822257242551085383708) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5839118407) (lf 7748326143371455447054) (lf 5839118407) (lf 5839118407)) (node (lf 7449960523) (lf 9224480012531250675748) (lf 7449960523) (lf 7449960523)) (lf 3539313)) (node (node (lf 26941189316623) (lf 8043591158634331406380) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 9002956941965119864846) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 1071967769371164714) (lf 16712130743) (lf 16712130743)) (lf 918823944650850332))) (node (node (node (lf 3154370575) (lf 963869287243235380) (lf 3154370575) (lf 3154370575)) (node (lf 3825655861) (lf 111055641034785) (lf 3825655861) (lf 3825655861)) (node (lf 8120901657) (lf 738675005982015514) (lf 8120901657) (lf 8120901657)) (node (lf 3490073) (lf 14093533254) (lf 3490073) (lf 3490073))) (node (node (lf 102265051635850) (lf 810727101253795856) (lf 102265051635850) (lf 102265051635850)) (node (lf 4228309039) (lf 1125976880844193804) (lf 4228309039) (lf 4228309039)) (node (lf 1056857) (lf 7748380198661611896868) (lf 1056857) (lf 1056857)) (lf 3490121)) (node (node (lf 31338833174565) (lf 783718697226534942) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 747675608167006222) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 107763280150566) (lf 16040943791) (lf 16040943791)) (lf 3219847)) (node (node (lf 1071961176731410598) (lf 7896161339924160348238) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16174948557) (lf 7748326146669990330388) (lf 16174948557) (lf 16174948557)) (node (lf 1121531563521933496) (lf 1126030756914511914) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 100066497314846)))) (node (node (node (node (lf 144040721170446) (lf 927833893154439208) (lf 144040721170446) (lf 144040721170446)) (node (lf 11879686289) (lf 10805690382) (lf 11879686289) (lf 11879686289)) (node (lf 64327672045651) (lf 81368558419988) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792889672658288700) (lf 1071967769371164722) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11879456909) (lf 981891933633462330) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 639588116256112652) (lf 1531963) (lf 1531963)) (node (lf 67626072694811) (lf 945840589646413850) (lf 67626072694811) (lf 67626072694811)) (node (lf 3260709) (lf 127556905664586) (lf 3260709) (lf 3260709))) (node (node (lf 846764701413228684) (lf 8043618169236979400728) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564857) (lf 9076707888363561631756) (lf 1564857) (lf 1564857)) (node (lf 1990819) (lf 1107975676205875236) (lf 1990819) (lf 1990819)) (lf 3391829)) (node (node (lf 15637881001) (lf 981884780365135902) (lf 15637881001) (lf 15637881001)) (node (lf 12249052440094493409292) (lf 78070023602190) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 2007157) (lf 9224443984833743274022) (lf 2007157) (lf 2007157)) (lf 927831143100301328))) (node (node (node (lf 909811796654784651) (lf 954870334929666092) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 64324987297813) (lf 84667093229594) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098997070630109380) (lf 1125981278890770452) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 137454927200446) (lf 1126035154961088562) (lf 137454927200446) (lf 137454927200446))) (node (node (lf 116558702772373) (lf 954876381639639118) (lf 116558702772373) (lf 116558702772373)) (node (lf 1126004373065261210) (lf 7453151215494289850380) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869909) (lf 107762474844186) (lf 6241869909) (lf 6241869909)) (node (lf 3457327) (lf 9224471030620763357266) (lf 3457327) (lf 3457327))) (node (node (lf 1319057) (lf 8043537106642709839900) (lf 1319057) (lf 1319057)) (node (lf 178126521434181) (lf 7748299121773691174926) (lf 178126521434181) (lf 178126521434181)) (node (lf 132506789388457) (lf 8781559996377811468324) (lf 132506789388457) (lf 132506789388457)) (lf 3228003)) (node (node (lf 97318390243469) (lf 1135026961187029022) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967755) (lf 9530032142) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298276040563618513076) (lf 1107993268392067114) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 954852741401444376))) (node (node (node (lf 112711552966797) (lf 963865988708352046) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508531) (lf 1071947981584711718) (lf 65424767508531) (lf 65424767508531)) (node (lf 16577716439) (lf 9224281845351552991252) (lf 16577716439) (lf 16577716439)) (node (lf 3375377) (lf 135253084520516) (lf 3375377) (lf 3375377))) (node (node (lf 12416393365) (lf 1117012565295038554) (lf 12416393365) (lf 12416393365)) (node (lf 12685107357) (lf 9076536751577721241612) (lf 12685107357) (lf 12685107357)) (node (lf 6375989279) (lf 127553684439066) (lf 6375989279) (lf 6375989279)) (lf 3473729)) (node (node (lf 30239724216359) (lf 9150422815860589019164) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745223) (lf 9002704740385986658318) (lf 57730333745223) (lf 57730333745223)) (node (lf 7181262891) (lf 909818389160345638) (lf 7181262891) (lf 7181262891)) (lf 3211639)) (node (node (lf 61026049810447) (lf 8855274919476792344620) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436465169) (lf 9003056021156922195982) (lf 5436465169) (lf 5436465169)) (node (lf 1117028513516011702) (lf 14093533226) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 963859940924637212))) (node (node (node (lf 113809185431691) (lf 1116991674574110772) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825639449) (lf 573473) (lf 3825639449) (lf 3825639449)) (node (lf 14564384921) (lf 90170288537626) (lf 14564384921) (lf 14564384921)) (node (lf 3293467) (lf 1126015363751493702) (lf 3293467) (lf 3293467))) (node (node (lf 119859250946186) (lf 1134986279256309776) (lf 119859250946186) (lf 119859250946186)) (node (lf 12819325103) (lf 9395650572) (lf 12819325103) (lf 12819325103)) (node (lf 1827033) (lf 90163309264932) (lf 1827033) (lf 1827033)) (lf 3244363)) (node (node (lf 10920940896786848227364) (lf 963862685005709342) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1486246156383649867) (lf 91268994875406) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 13577380161132323012656) (lf 11140644902) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3375485)) (node (node (lf 1450033) (lf 137449759055994) (lf 1450033) (lf 1450033)) (node (lf 16174948497) (lf 6125057704176870785044) (lf 16174948497) (lf 16174948497)) (node (lf 2056315) (lf 909834881834975282) (lf 2056315) (lf 2056315)) (lf 112161125400606)))) (node (node (node (node (lf 13490266265) (lf 1080956280485314600) (lf 13490266265) (lf 13490266265)) (node (lf 16174686353) (lf 747686058761961492) (lf 16174686353) (lf 16174686353)) (node (lf 64327135043605) (lf 1071938082556952596) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980590836) (lf 14093533234) (lf 16980590836) (lf 16980590836))) (node (node (lf 1220629) (lf 927851485340483656) (lf 1220629) (lf 1220629)) (node (lf 67624193450011) (lf 8559928838321111941132) (lf 67624193450011) (lf 67624193450011)) (node (lf 122610245066955) (lf 882790193923768346) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408169) (lf 134153975529546) (lf 3408169) (lf 3408169))) (node (node (lf 52231030431771) (lf 810733698323562524) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548465) (lf 9224317869750525509644) (lf 1548465) (lf 1548465)) (node (lf 15638241445) (lf 107763145932836) (lf 15638241445) (lf 15638241445)) (lf 3359067)) (node (node (lf 58827831877675) (lf 954865381221548062) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 9529868302) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727329169461) (lf 115454224252970) (lf 68727329169461) (lf 68727329169461)) (lf 1116982327450206224))) (node (node (node (lf 42334217707533) (lf 1080958479508570156) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915996881045) (lf 747687708901818404) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098997070629994644) (lf 909808493555925012) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1056881) (lf 1071964470836248644) (lf 1056881) (lf 1056881))) (node (node (lf 14429905049) (lf 1117005968225271886) (lf 14429905049) (lf 14429905049)) (node (lf 4094124085) (lf 9002677717688710758412) (lf 4094124085) (lf 4094124085)) (node (lf 6241820749) (lf 1044919782925189146) (lf 6241820749) (lf 6241820749)) (node (lf 3227955) (lf 9003083092232709718120) (lf 3227955) (lf 3227955))) (node (node (lf 29140078370853) (lf 9297933718055750565916) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 9224038647673139658766) (lf 125908377247941) (lf 125908377247941)) (node (lf 132506789159081) (lf 9002956954059747770404) (lf 132506789159081) (lf 132506789159081)) (lf 3211625)) (node (node (lf 96768634421388) (lf 6641611587432091074604) (lf 96768634421388) (lf 96768634421388)) (node (lf 122609439694991) (lf 7748542316153569624078) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298276040562678857908) (lf 127550328717354) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 756694358065217564))) (node (node (node (lf 918828892453707914) (lf 1135002774548742190) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135802102669479) (lf 111061479538730) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401673) (lf 9224416953340374351892) (lf 5973401673) (lf 5973401673)) (node (lf 3490065) (lf 945866977925742662) (lf 3490065) (lf 3490065))) (node (node (lf 50029859676187) (lf 1135043456478969976) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091061) (lf 747674508655378444) (lf 16980091061) (lf 16980091061)) (node (lf 14967038159) (lf 134150754304026) (lf 14967038159) (lf 14967038159)) (lf 3178821)) (node (node (lf 1324087980348211239) (lf 8043699236229295472668) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107132035269) (lf 738668407570071566) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 882796790993535014) (lf 1957999) (lf 1957999)) (lf 3375481)) (node (node (lf 97318524477583) (lf 8043681238323460374586) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965257) (lf 9003083042754686468110) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955258445145505848) (lf 15570108458) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1116982328255512604))) (node (node (node (lf 927837190414786698) (lf 927841589735833654) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639513) (lf 135248588226630) (lf 8120639513) (lf 8120639513)) (node (lf 16711885001) (lf 747682203357724698) (lf 16711885001) (lf 16711885001)) (node (lf 3473693) (lf 1126027458379579462) (lf 3473693) (lf 3473693))) (node (node (lf 51129237069845) (lf 702645106767003672) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564847) (lf 1125976880844259340) (lf 1564847) (lf 1564847)) (node (lf 1777825) (lf 945846087204552740) (lf 1777825) (lf 1777825)) (lf 3490125)) (node (node (lf 128104447402149) (lf 900814488306286622) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410282221707) (lf 78068681359374) (lf 120410282221707) (lf 120410282221707)) (node (lf 132507192074417) (lf 8781559997477323096102) (lf 132507192074417) (lf 132507192074417)) (lf 3539325)) (node (node (lf 7583703087) (lf 76970511835148) (lf 7583703087) (lf 7583703087)) (node (lf 185823237144659) (lf 7453223277486374420500) (lf 185823237144659) (lf 185823237144659)) (node (lf 1702428286225432634) (lf 1107993268392067122) (lf 1702428286225432634) (lf 1702428286225432634)) (lf 117658683621406)))) (node (node (node (node (lf 13423149208) (lf 810742501865848876) (lf 13423149208) (lf 13423149208)) (node (lf 168228903354419) (lf 909815645347594260) (lf 168228903354419) (lf 168228903354419)) (node (lf 134704738771155) (lf 882786895388885012) (lf 134704738771155) (lf 134704738771155)) (node (lf 16846348511) (lf 15570108466) (lf 16846348511) (lf 16846348511))) (node (node (lf 46732801187861) (lf 1117002669690388552) (lf 46732801187861) (lf 46732801187861)) (node (lf 67623924883483) (lf 9076437672385918910476) (lf 67623924883483) (lf 67623924883483)) (node (lf 120410684874907) (lf 10335174682) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522857) (lf 9224444004624952574026) (lf 3522857) (lf 3522857))) (node (node (lf 10551960982613844549646) (lf 927827290380025884) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1450145) (lf 135249326424076) (lf 1450145) (lf 1450145)) (node (lf 1099005867796758692) (lf 1044925280483328036) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3408225)) (node (node (lf 1342130966965370923) (lf 1116994970222805022) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1695823) (lf 1125977980355887118) (lf 1695823) (lf 1695823)) (node (lf 139104933028053) (lf 135247849472042) (lf 139104933028053) (lf 139104933028053)) (lf 774708756306296856))) (node (node (node (lf 1207006484530167821) (lf 819750800632234030) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 846777897163456660) (lf 11006148641) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 65426781003847) (lf 1071938082557181972) (lf 65426781003847) (lf 65426781003847)) (node (lf 3416479) (lf 7748542345840383574084) (lf 3416479) (lf 3416479))) (node (node (lf 14362787992) (lf 1080980469741125716) (lf 14362787992) (lf 14362787992)) (node (lf 4094074925) (lf 7748326142271943819276) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 1107970178647900186) (lf 6241755165) (lf 6241755165)) (node (lf 3359035) (lf 137455329034356) (lf 3359035) (lf 3359035))) (node (node (lf 99517413531813) (lf 6862999529118679597084) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276964839618) (lf 693632411296284686) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1080992018976014504) (lf 130852890460196) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3441009)) (node (node (lf 1433647) (lf 7527082324569524437036) (lf 1433647) (lf 1433647)) (node (lf 999913480378728590) (lf 9002920913168100835342) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1684412239320891446) (lf 135247849635882) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 819744752848519196))) (node (node (node (lf 3154255887) (lf 918833290969448500) (lf 3154255887) (lf 3154255887)) (node (lf 16577454263) (lf 4698030113) (lf 16577454263) (lf 16577454263)) (node (lf 8120901717) (lf 9224443974938138624020) (lf 8120901717) (lf 8120901717)) (node (lf 3293461) (lf 1098989367538040902) (lf 3293461) (lf 3293461))) (node (node (lf 1270064576834289691) (lf 8043483056850111528976) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 9298010295745849426076) (lf 945832893065019404) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 778273) (lf 9224480007033692536858) (lf 778273) (lf 778273)) (lf 3211591)) (node (node (lf 100066833784994) (lf 9298113862040845713436) (lf 100066833784994) (lf 100066833784994)) (node (lf 15638012101) (lf 90169483231246) (lf 15638012101) (lf 15638012101)) (node (lf 16175194347) (lf 11140481062) (lf 16175194347) (lf 16175194347)) (lf 3473785)) (node (node (lf 131404458746023) (lf 8855419042361449857082) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448521) (lf 6051225691885624573972) (lf 14027448521) (lf 14027448521)) (node (lf 136905775456473) (lf 16509747242) (lf 136905775456473) (lf 136905775456473)) (lf 107213926793246))) (node (node (node (lf 82209907429036952849072140) (lf 1116992774085738550) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 1098993765584617505) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278171) (lf 7748380193164053757978) (lf 51133398278171) (lf 51133398278171)) (node (lf 3408159) (lf 16778215494) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663781805736230924) (lf 774702701744472088) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499745) (lf 945832893065248780) (lf 499745) (lf 499745)) (node (lf 1925349) (lf 1098968476816850980) (lf 1925349) (lf 1925349)) (lf 3457359)) (node (node (lf 128105521160359) (lf 810743593928343582) (lf 128105521160359) (lf 128105521160359)) (node (lf 8634004080183119200394) (lf 945833992576647182) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1085498367650955440) (lf 9002956955159259398182) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 107212047630352)) (node (node (lf 3288670225) (lf 693632416597884942) (lf 3288670225) (lf 3288670225)) (node (lf 133605361377491) (lf 747678905359712276) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980598971) (lf 127550328717362) (lf 16980598971) (lf 16980598971)) (lf 136350381572126))))) (node (node (node (node (node (lf 319503) (lf 837761900606865448) (lf 319503) (lf 319503)) (node (lf 11879702673) (lf 78073983025166) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 9002758786880050085908) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 945866977925742642) (lf 2072701) (lf 2072701))) (node (node (lf 11879456911) (lf 954870335869190202) (lf 11879456911) (lf 11879456911)) (node (lf 16711622825) (lf 6051171644292049518604) (lf 16711622825) (lf 16711622825)) (node (lf 67626341195803) (lf 882790193923702810) (lf 67626341195803) (lf 67626341195803)) (node (lf 3178789) (lf 115462277578826) (lf 3178789) (lf 3178789))) (node (node (lf 6936696433977169445004) (lf 1080947480969068568) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1056817) (lf 1125976880844423180) (lf 1056817) (lf 1056817)) (node (lf 1925315) (lf 945846087204618276) (lf 1925315) (lf 1925315)) (lf 3277139)) (node (node (lf 128105521160357) (lf 927840484519739422) (lf 128105521160357) (lf 128105521160357)) (node (lf 42336231399437) (lf 1107963581577904142) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846348531) (lf 134151559610406) (lf 16846348531) (lf 16846348531)) (lf 837759150552727568))) (node (node (node (lf 10403045515) (lf 918828892922937388) (lf 10403045515) (lf 10403045515)) (node (lf 29140480991253) (lf 738675003700289562) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307415701) (lf 9932521492) (lf 119311307415701) (lf 119311307415701)) (node (lf 137455464202462) (lf 16778215474) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 117110136316053) (lf 1080976071694614604) (lf 117110136316053) (lf 117110136316053)) (node (lf 104466222637210) (lf 666609714020384780) (lf 104466222637210) (lf 104466222637210)) (node (lf 1126021967331868826) (lf 882790194058133530) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326251) (lf 134154512400466) (lf 3326251) (lf 3326251))) (node (node (lf 270353) (lf 1116978477548159004) (lf 270353) (lf 270353)) (node (lf 1613893) (lf 666610813532012558) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 1125990074983956516) (lf 66527500509225) (lf 66527500509225)) (lf 3539297)) (node (node (lf 24741897609229) (lf 981902372551442462) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 9224254820455253835790) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104664461493) (lf 13153894442) (lf 139104664461493) (lf 139104664461493)) (lf 837759151089598488))) (node (node (node (lf 95118293082253) (lf 927848737299611694) (lf 95118293082253) (lf 95118293082253)) (node (lf 9002857885867424645268) (lf 91270270205990) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577667287) (lf 111060607123476) (lf 16577667287) (lf 16577667287)) (node (lf 3358983) (lf 127556503011396) (lf 3358983) (lf 3358983))) (node (node (lf 1253525) (lf 1117010366271782998) (lf 1253525) (lf 1253525)) (node (lf 8389107741) (lf 7748371178268217606156) (lf 8389107741) (lf 8389107741)) (node (lf 6376087583) (lf 8781596019677272358938) (lf 6376087583) (lf 6376087583)) (lf 3375425)) (node (node (lf 1026919682362613922) (lf 7896044218846057807900) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1468220762757857351) (lf 8559982882616152113166) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 7449960491) (lf 91262820892710) (lf 7449960491) (lf 7449960491)) (lf 3178869)) (node (node (lf 25841409253391) (lf 8855247897879028072492) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465229) (lf 9224317870850037137422) (lf 5436465229) (lf 5436465229)) (node (lf 136905775308983) (lf 1098989367538040874) (lf 136905775308983) (lf 136905775308983)) (lf 927831143905607708))) (node (node (node (lf 5301854223) (lf 981883685752750132) (lf 5301854223) (lf 5301854223)) (node (lf 3825655849) (lf 111061479538758) (lf 3825655849) (lf 3825655849)) (node (lf 14564384981) (lf 7453223280784909303834) (lf 14564384981) (lf 14564384981)) (node (lf 3522841) (lf 1071972167417741382) (lf 3522841) (lf 3522841))) (node (node (lf 119857237680266) (lf 837748699420672016) (lf 119857237680266) (lf 119857237680266)) (node (lf 4228309023) (lf 76970511974412) (lf 4228309023) (lf 4228309023)) (node (lf 729121) (lf 91270471270436) (lf 729121) (lf 729121)) (lf 3539273)) (node (node (lf 57727112241189) (lf 837761893560287262) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 7453232281387094294542) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411798191) (lf 8781532975879558823974) (lf 131407411798191) (lf 131407411798191)) (lf 3244411)) (node (node (lf 1071953480082833550) (lf 9298276037806919712880) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027432081) (lf 84672327663636) (lf 14027432081) (lf 14027432081)) (node (lf 1121531563521802424) (lf 1126034055449444394) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 102265520603166)))) (node (node (node (node (lf 11342651537) (lf 954855490918711336) (lf 11342651537) (lf 11342651537)) (node (lf 16174686381) (lf 1071945231530573838) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158341) (lf 909808493555695636) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020102025499227422780) (lf 1098989367538040882) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14026940557) (lf 1080966176089964602) (lf 14026940557) (lf 14026940557)) (node (lf 33539064487979) (lf 639588117598289932) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626072629275) (lf 10335109146) (lf 67626072629275) (lf 67626072629275)) (node (lf 3309861) (lf 8781695125257353756746) (lf 3309861) (lf 3309861))) (node (node (lf 846764701413179532) (lf 756690501989810204) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1564849) (lf 9224281840953506480140) (lf 1564849) (lf 1564849)) (node (lf 1089999767986520226) (lf 1125990074983792676) (lf 1089999767986520226) (lf 1089999767986520226)) (lf 3359063)) (node (node (lf 8560118009301034123428) (lf 900822184887795742) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082885) (lf 909805195020877838) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727597867093) (lf 107756703334442) (lf 68727597867093) (lf 68727597867093)) (lf 963859940119330832))) (node (node (node (lf 1155085) (lf 963864889196724268) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 84671052955674) (lf 101716973625493) (lf 101716973625493)) (node (lf 972894631594852500) (lf 882786895523250196) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 135255903944894) (lf 909834881834991684) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 954862087519273109) (lf 954876383787122766) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 137451571470490) (lf 7748299120674179547148) (lf 137451571470490) (lf 137451571470490)) (node (lf 6241869901) (lf 9224254827052323602458) (lf 6241869901) (lf 6241869901)) (node (lf 3506479) (lf 130857453863016) (lf 3506479) (lf 3506479))) (node (node (lf 1351843) (lf 6641602571436743295004) (lf 1351843) (lf 1351843)) (node (lf 178126521466949) (lf 81373390077966) (lf 178126521466949) (lf 178126521466949)) (node (lf 136904835899561) (lf 9076707901557701165092) (lf 136904835899561) (lf 136904835899561)) (lf 3260771)) (node (node (lf 103915460010125) (lf 6641602578033813061672) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 1071934784022298638) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298276040563618382004) (lf 1126007667169984554) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 954870333587488792))) (node (node (node (lf 774704907479523466) (lf 981880387217866798) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 34638307680295) (lf 1098969579348983846) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568621101266) (lf 115458653700116) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3408145) (lf 137452107808836) (lf 3408145) (lf 3408145))) (node (node (lf 14563877013) (lf 1135026963804553306) (lf 14563877013) (lf 14563877013)) (node (lf 16980091067) (lf 747674506776330252) (lf 16980091067) (lf 16980091067)) (node (lf 14967070935) (lf 8781695098869074690074) (lf 14967070935) (lf 14967070935)) (lf 3506497)) (node (node (lf 3154452519) (lf 9297996768450533867548) (lf 3154452519) (lf 3154452519)) (node (lf 12101460473106039095364) (lf 9224065669270903930894) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16846282987) (lf 945847186716180518) (lf 16846282987) (lf 16846282987)) (lf 3252619)) (node (node (lf 61026049777679) (lf 8043618181331607306286) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448841) (lf 130851414065166) (lf 5436448841) (lf 5436448841)) (node (lf 2039929) (lf 1071972167417741354) (lf 2039929) (lf 2039929)) (lf 981874339434151964))) (node (node (node (lf 113811198713999) (lf 1135006073083625524) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639541) (lf 1318982) (lf 8120639541) (lf 8120639541)) (node (lf 14564368585) (lf 8781388854094412939290) (lf 14564368585) (lf 14564368585)) (node (lf 3375389) (lf 15570108486) (lf 3375389) (lf 3375389))) (node (node (lf 1286173) (lf 6641602564839673528336) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 1071933684510507020) (lf 1564859) (lf 1564859)) (node (lf 1827025) (lf 882795691481841700) (lf 1827025) (lf 1827025)) (lf 3260747)) (node (node (lf 97318121824421) (lf 981877083783626782) (lf 97318121824421) (lf 97318121824421)) (node (lf 1486246157188956235) (lf 8781397854696597929998) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 111225898279995991730552880) (lf 1071947978161831974) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3391869)) (node (node (lf 3288719405) (lf 639588115115261964) (lf 3288719405) (lf 3288719405)) (node (lf 8855378520966094717072) (lf 738671705568083988) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 68727731871803) (lf 945863679390810162) (lf 68727731871803) (lf 68727731871803)) (lf 113260637044766)))) (node (node (node (node (lf 11275534480) (lf 1116985077504344104) (lf 11275534480) (lf 11275534480)) (node (lf 8855234388183685070992) (lf 88520618491924) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 102762974726248130400632852) (lf 1098959680723828756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980590780) (lf 1071972167417741362) (lf 16980590780) (lf 16980590780))) (node (node (lf 29139004497941) (lf 954873083104755784) (lf 29139004497941) (lf 29139004497941)) (node (lf 32439015923739) (lf 78074720927756) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003676356819) (lf 84667093368858) (lf 138003676356819) (lf 138003676356819)) (node (lf 3424553) (lf 135253487173706) (lf 3424553) (lf 3424553))) (node (node (lf 10551816850933027127310) (lf 819740897712521244) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1548449) (lf 127552744914956) (lf 1548449) (lf 1548449)) (node (lf 16443547845) (lf 9002893903664964468772) (lf 16443547845) (lf 16443547845)) (lf 3391835)) (node (node (lf 1342104577880981547) (lf 963872580610506782) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114362968260804) (lf 1071934784022134798) (lf 114362968260804) (lf 114362968260804)) (node (lf 1675405039931916340) (lf 409642) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 734172511369134104))) (node (node (node (lf 42334217805837) (lf 1116987276527599660) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702859460773) (lf 90163309215777) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 945837291111759892) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 1098986069003124804) (lf 3187075) (lf 3187075))) (node (node (lf 1491096) (lf 1135020366734786638) (lf 1491096) (lf 1491096)) (node (lf 4094124077) (lf 6051225687487578062860) (lf 4094124077) (lf 4094124077)) (node (lf 8389369941) (lf 10335338522) (lf 8389369941) (lf 8389369941)) (node (lf 3277107) (lf 135255903092846) (lf 3277107) (lf 3277107))) (node (node (lf 160531650773029) (lf 6862972507520915324956) (lf 160531650773029) (lf 160531650773029)) (node (lf 954875284611965122) (lf 6051225688587089690638) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 136904835670185) (lf 9224317882944665042980) (lf 136904835670185) (lf 136904835670185)) (lf 3244399)) (node (node (lf 103365905588364) (lf 6715425585324827770924) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405532717199) (lf 8560199055398266290190) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023543) (lf 573482) (lf 2023543) (lf 2023543)) (lf 774708756574732316))) (node (node (node (lf 918828892453732493) (lf 819754099167117364) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16577405111) (lf 111059332055082) (lf 16577405111) (lf 16577405111)) (node (lf 8120901719) (lf 130851816718356) (lf 8120901719) (lf 8120901719)) (node (lf 3522833) (lf 1044946171204288582) (lf 3522833) (lf 3522833))) (node (node (lf 50031738724379) (lf 684626310210977808) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 91268860657676) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 135250265948186) (lf 1827031) (lf 1827031)) (lf 3227973)) (node (node (lf 100617059377319) (lf 9298077833243826683932) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399365) (lf 738668408912248846) (lf 14027399365) (lf 14027399365)) (node (lf 62129856700463) (lf 91264163135526) (lf 62129856700463) (lf 62129856700463)) (lf 3408249)) (node (node (lf 131403519221927) (lf 8043699252721969889338) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436416017) (lf 9224443971639603740686) (lf 5436416017) (lf 5436416017)) (node (lf 113643749955257345633878072) (lf 1071984262045827114) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1134996726765027356))) (node (node (node (lf 113261375783055) (lf 954863187500105782) (lf 113261375783055) (lf 113261375783055)) (node (lf 12416639157) (lf 137449758998598) (lf 12416639157) (lf 12416639157)) (node (lf 14564270233) (lf 747682203894595610) (lf 14564270233) (lf 14564270233)) (node (lf 3490077) (lf 15972810822) (lf 3490077) (lf 3490077))) (node (node (lf 33537051025421) (lf 6862891440528599253016) (lf 33537051025421) (lf 33537051025421)) (node (lf 516157) (lf 882782497476739084) (lf 516157) (lf 516157)) (node (lf 1712289) (lf 1044925280483098660) (lf 1712289) (lf 1712289)) (lf 3539277)) (node (node (lf 11879653543) (lf 927836086473162782) (lf 11879653543) (lf 11879653543)) (node (lf 120410416439435) (lf 882783596853936142) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507191877809) (lf 9224281855247157641254) (lf 132507191877809) (lf 132507191877809)) (lf 3383707)) (node (node (lf 3288703017) (lf 88520081850380) (lf 3288703017) (lf 3288703017)) (node (lf 185823505580115) (lf 7748371182666264117268) (lf 185823505580115) (lf 185823505580115)) (node (lf 16980599027) (lf 1126007667169984562) (lf 16980599027) (lf 16980599027)) (lf 119857706909726)))) (node (node (node (node (lf 109962438312080) (lf 878300894926897196) (lf 109962438312080) (lf 109962438312080)) (node (lf 168229171789875) (lf 945837291111456788) (lf 168229171789875) (lf 168229171789875)) (node (lf 119311307530389) (lf 81368558485524) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846282975) (lf 1071984262045827122) (lf 16846282975) (lf 16846282975))) (node (node (lf 1243039680132481045) (lf 1135017068199903304) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 94905178124558541550665754) (lf 9224011624975863758860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855771) (lf 1071941381091901466) (lf 138003407855771) (lf 138003407855771)) (node (lf 3162411) (lf 9224471026222716846154) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 954848888546902044) (lf 1318945) (lf 1318945)) (node (lf 855787295642878112) (lf 137448349712396) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1908841) (lf 11006427172) (lf 1908841) (lf 1908841)) (lf 3440993)) (node (node (lf 1417261) (lf 1135009369000722462) (lf 1417261) (lf 1417261)) (node (lf 61028197556295) (lf 882783596988366862) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028021) (lf 137447141163050) (lf 139104933028021) (lf 139104933028021)) (lf 878296495538143256))) (node (node (node (lf 86321394720907) (lf 837765199141748782) (lf 86321394720907) (lf 86321394720907)) (node (lf 1098981675520925860) (lf 11007172644) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12618104422856315822162) (lf 1098959680724058132) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3449251) (lf 111063828348996) (lf 3449251) (lf 3449251))) (node (node (lf 1753270) (lf 1117009266760155220) (lf 1753270) (lf 1753270)) (node (lf 4094074909) (lf 84671790792716) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 1125984577425817626) (lf 8389369885) (lf 8389369885)) (lf 3391803)) (node (node (lf 125906229469349) (lf 8043591149838238384156) (lf 125906229469349) (lf 125906229469349)) (node (lf 47834058006599) (lf 7231817309306648477710) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020815994978472) (lf 134151425392676) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3457393)) (node (node (lf 26941189349415) (lf 7600869300864496861228) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071971074416656526) (lf 9224281842053018107918) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 205616661053494) (lf 137447141326890) (lf 205616661053494) (lf 205616661053494)) (lf 837759151358033948))) (node (node (node (lf 25840603766799) (lf 927840490224205876) (lf 25840603766799) (lf 25840603766799)) (node (lf 16577388711) (lf 1318962) (lf 16577388711) (lf 16577388711)) (node (lf 5973385241) (lf 9224470996535902896148) (lf 5973385241) (lf 5973385241)) (node (lf 3408153) (lf 1107996566926999622) (lf 3408153) (lf 3408153))) (node (node (lf 102814874558603) (lf 756683904920043536) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228341815) (lf 9395585036) (lf 4228341815) (lf 4228341815)) (node (lf 761945) (lf 747687700915863588) (lf 761945) (lf 761945)) (lf 3293511)) (node (node (lf 100067236438178) (lf 8855419025868775440412) (lf 100067236438178) (lf 100067236438178)) (node (lf 15638077641) (lf 8781388847497343172622) (lf 15638077641) (lf 15638077641)) (node (lf 16175194319) (lf 1071947978161668134) (lf 16175194319) (lf 16175194319)) (lf 3506553)) (node (node (lf 131403384938639) (lf 9150566947541339553850) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948559) (lf 693635709294297108) (lf 16174948559) (lf 16174948559)) (node (lf 136905775456441) (lf 16778215466) (lf 136905775456441) (lf 136905775456441)) (lf 95668450738206))) (node (node (node (lf 10035389090458612408334) (lf 900822190994817082) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416622761) (lf 16510099574) (lf 12416622761) (lf 12416622761)) (node (lf 67626206978123) (lf 91269800181786) (lf 67626206978123) (lf 67626206978123)) (node (lf 3440927) (lf 1099009158747635782) (lf 3440927) (lf 3440927))) (node (node (lf 86322065875085) (lf 783709901133430808) (lf 86322065875085) (lf 86322065875085)) (node (lf 466993) (lf 9395814412) (lf 466993) (lf 466993)) (node (lf 1990885) (lf 1107975676205809700) (lf 1990885) (lf 1990885)) (lf 3539279)) (node (node (lf 15637749927) (lf 837765192095219742) (lf 15637749927) (lf 15637749927)) (node (lf 8634058123378647646346) (lf 1044913185855193102) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132506722107568) (lf 9224317884044176670758) (lf 132506722107568) (lf 132506722107568)) (lf 756694357259911184)) (node (node (lf 7583703081) (lf 738678859104550926) (lf 7583703081) (lf 7583703081)) (node (lf 981902380739748034) (lf 7231871355800711905300) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16846315739) (lf 573490) (lf 16846315739) (lf 16846315739)) (lf 138549404860446))))))
set_option maxRecDepth 524288 in
private def p28335 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3afe31a8ebe88070c942014405864a10121bcc32306f10e06191838082b704c40ad437b86460dea1bfc32306fd0576098815c82bf04c40af4159826205620a2c12f0289051e0978146828704bc0a14149825e05227bfc3211efd1b2e0b583090d961a5e3ad86968e1b088435b819a8da30c24275870d0da11b1e3638308a0030c2436986d09e7b08840ce86b79e7a1ada7ffc0210106014a7fec199029e04da7fdc5490a96370a7fcc02700f13fde21e84891d8f0dc439bcf3707f10f0e27d8ec70e6d0efe0e781cd1a9507ae1e184ef077d079e0f3830f03d5156e2a1855a8d571ddc355473f87b213ac39087410e7e3dd2343c687026d3fd62458ee69e6b11ec77346f18bea3cd43784ff388f60a347874ff18ba216f2389c6fd0e821c4a3a8c7390ea11da639c87689edf3b2c3534ee58a8a3b92343c4fb1ede1a1a7f7c47b07f13fb62a187669d9b152424783708ecf17d476687669fd712347f24fe9834e066a793c5f51e4e0fe27f3c43d1fcb1cbc1fc4fe18a963f827f1c54b1da11cce39984fa9fc30a747684fdf8a9a3bd279cc54d1e713f7614e8eea9fb70d2c1954fd980c2018c4c04fd7891e3f562a48edc818b048c04c82710189166e2cd85a50a1d3f4e10680929fa3134c3174fcf89ae113a066c0cd01613f3616d86169f970f8c27c456f8c6a15ba7e4c3eb0125043e094810e9f8f08340db4fc5858e183a7bfc5131efd3f0e27783989f8311a426a83dd09f13efe09083c700d2194e275865302393ef609182b901ae03e27ddc127006612f407e4fb982460b0c01880fc9f6f08a41168c1e9f6b1614192842508053ece043818100353ec61cc83369f5f09cc0b6465f813212e432f4fad8e86195639286549f5708041ec807c871712bc1c54fa98b023e9e288850e9e3f146478f46778e4a19da7d2c5810a1d3e8e28b850e8d0b0cc41cd46458c8a1a12795c52304e63cac2b84fa1853a066a31ec1230c793e7e22e812304ea026431e4f9d858e12fc306876f0ba50cee28d833a8d331d0434c465f824a197a7cdc30901861b2c330c75b0cc13e6636583089f2f0cc421a4f95824a03140408f938cc21d6c32846f58dea03ea332c7250cc93e4601480048c2316443084f8f89d601f432087208ca719ec38d46418c82194a39dc73b0cf71ddc33d465f818a197c07e4f8d8b7e1acc3a6c7650e993e2e0b98f829e1b0fd4786821c9f13031c05d4f8786860cb27c2c4891ed53e0e0978519028d3e0605485aa9eff0d7419c4f73865e3b4e7b981388caf191432b46398c723b4a7bec6d5065d1ca639484fa9deb13ec77a836c8ce30cac7b981368cbf19c43b8865e8dc7190439f45b58e821b8a2d7c5b509fe16ba7bdc09508691a76322869c9ef300940024f77824a03127bac20107b215c2308c2c10c211dbe3ab86438ee21dba20bc4170c861d5a31bc4fb0c6e1ca27b9c68f0db31c6436c46678c8a199a31ec0f90ce218f432f80c49ee30cac36ac4fb0daa3dbe3b187289edb031c05b4f6b85323c3a7b4c02701d93d9e01380049ecb08b409d4f6389b213e249ac5330bd524c649882bb056e24d2498c931058a253a7b0c6f501f9037e06f80048d53008c029441989d61aa420c4f5582523d527afc129059a3d76175831e9d830c641868ec09eb714540a34f59840606da7abc02300093d5626884f89ea711bc21846c98d920c22764c4fb1d9206623acc32106751c8e011804e8e1b1914393463f8c7e1d6237ac4eb0ce21dc438e46a98e3a190e3b8870c871b190c39184ea83570b1425d81ab071a1aa439286f48e9f34dc2458d308cd31d3c3344d8f8536363a7a8c51306753d3e187830b036d14de29b85ea9e9b082c168813d03613d2e2a983969e93161c2874f4785a208fa7a2c2d104160c7a7a1c6770612190c3674f4194860c7a79fc2eb054d3ca61908f289e7b1ce43514f3b8a9a304a50bca17063d3ce61b68ee19dc2066a79bc6ed0e093cd638c876a9e630b1c79846bd8eee1af2799c54f0a1d0e2e1b3838a9e6318c425f830901fa1b24797c7710ce13cb631a856f1e570c2439f87410d993ca621184029e4f1c14792c74f0ecd3c8e27587150eee1c6a790c5190a1d1c3e3bb870e8df31ddc37c4f1f84760522395c72b09f51b7e38c86de8d4f071c0ce463b8c761a9a78ec54d06e23b840ce46ed8e9e1bb2350c6a1026e18e43454f1b881e3c42348c63b0d2118de31b868702751a7e77e869e9e33103c1fb832f1e2f3b6438046598ec6196278ac0f101b53c4e10f8f0d07ed1c2638c87088e5f1cbc27d4f1189f60fdc397c72f0e0f1ce43834f0f87f20884786c7090e321ae2785c2511ddf13ec77782209e1303c40504f0784a20882782c72f09f53c0e1148f019dee3bfe09d86b11dfb1d8c3434efb9dee3be677784fa9def08a410f46498ec6192277acec70dd93bce1158ef189f6087c777c72f1ddb1ce435b4eeb9d96066a774c3831db93b9e76d83709dcb13ec1cf87311dc73b7c1b84ee18d4a3b7e38c86f09dbb3b6c1b74ec58a8e3b1276dcecd0dd91bae36e86ea9db31d8c36a4ed7852e088276ac02100091b763b286dc9da71a840cd4ed189f63b240ce4ecf8e9e1a82766c6390e5b1cb427d4ec59d8a3b2e27d8ec98d423b1e3a7872c8d271d943494ec583920672761c39f06e13b0609881e29d7f0f540ff85250add) (q (ReplayFast.packedGroup 6 0x17aa157c5030a750916157830b0561090e12283130485451e21e8346a28b03544a74fe385323f8a8a1c1610d0d3de61918f78a2830a64778513f8d76087a769ced30659407e041804e93af08ac77c49a1849210dc80f495592aa268406989d6a27b127c073497b922225ec06b8972a277020c00c51398c8219d289bc27508ca175489ac56f0dc61d72899c29d033944c60138072a25f27840698962a25b0a6479e512b891e0a7478e51299dfa04e2893c48b07ed449631f871aa247103c19651219dda087288fc02301fe015288ec4111ef9446e07f80b2a233140c2808004a22f07347685115805612741bf50f9805643e2889c43d1e414446203832ca21f18ec0ce510d80da0012885c2291df1442605a815ca20f05cc00e46f582460b0c01b86f4a20b046432284eaa2071c7c394413d827a06ca880c299033943fe0c7801aa1fb08b409c50fb834e3d92379c54d1e79156e2a686f306d90f0e1e1855a8b7317442dc50f986460012351c7690d4543de2078f20a1eb0e1c77a46a18d42066a879c6430d9d3dd67ba8fad1f551b5636a832c9dc73b8c35250f185323bba877c48907f13f962448fe49df33be410e50ed8a8a3bd2875c2990a963c2a874c6650185439e39587210a5143960e48ec8a04f069c81350e3834e1a1a870c2990e193dc61a58f70a1bf15a431750dd84fa17a286dc109021a0b4c05850d9859a043286bc2d7036d4356104857aa1a7162c24f8402a1a30bc413d8260a05306f481450cf873e0db283cc24920f14336203847b0805432e124815ca19306f41248f3ca05740ac0a450c7886e4202862c5150a1d430e24f9080a183002c6f550bf80162bda6b0c0091ac142f61928f56a1770c947b350b9850242de13b80b6a16b0b44101831ea167067c858c1890a2a05120aac25102a942be1f2857ea15b113c05c50ab881e301a854c249028e0514111819f043a1adc0cc50a7841e15ea852c0b708da113a851c0c701613c8e791849082eb05d40ad50a1825e0c847b3509f845e051a118c2311f054276203909b88f60fda84cc3e71fa53cc679886a50d723f12833c43707e91bce83386f29fa318141798fd0a12309f42f3468ba122014231cc6390d15425e0cd90958d6e087a849c2971e0d424616b81b29de70a5c779508f88f6100c203832ea11b00245a8508b88421d62844c0971eed421e24b84f8a10b145c19c508388421002840c58b080941fe01180ff01cd41f62a78fa682fb05f4129815ca0f7040c07250798446087283bc39f1de941d61b88f3707ed41ce0ef907182fe056a837c54f1f4505e60eb817902b541b6073812909f141ae20983f49f4f160c7d3502589164092834c35d1ea1419e31d8198a0cb07340cc5063873e0d1a830c6830611417e1ce8078a0bb1a0c360505b8706101c19e505988d6179a82bc0c700394156114821ca0a70984828c27b0171413e041801a9e631c2476f848b20060fdc1c184071e6141363678f2f1f79412e124816102b941262e88596a08f40dc81f4f219e4213ea822c17302b9410e3968f051d9e3bb47e2504182e6051281bc2a3206d40fe2c1854f0c0a1884309831ea07b08c40b88f82a07708ac10e50398a36052281bc2a5063d40d623c80b0a0671d5c321860ca063075c0b7815aa05f05cc0a1502d82e6056a815c223043d40a6124815ea04f1cb47678199037a1ca477e815b02c204da812c3711e6e1d1a811c1df02b54086113900ea03f104c1158f0ca03b0924809c15f02ba06f40b09012a037403c09d82490d16057c76781bd033140662458747052e1c1478790179d9e4056124819d037a057a809c6a103314046114900f9dfe0872806c1370332402e0b081bd02b540260119007864200127d1c3210b063e8a7e2c2971f7f087c0cd82231f63067c0a445bd8ba21cac3a685bc9f3f0b2c0db4f9d881e0fd27b0c2e91f7d3d1606380ac9e63146c19e4f2b825e3d5a790c70907e91dde39787468dd71bac1b64771825e160c7904765804603fc075476389160a5c1b882210eb71aec379474989160dc23a3c48b07f11d060ff8f2a8e73048c7b0473586423ec2398c6311f39197e22f865e8e4b12e47cf471982463cc2062c45f01891b963188fc48c2318cc30846d384fe3d122ebc6330bad175631985d481f7048c07d40f9824603e207ec12301f9174e31985d28c1718c43054081824e020203ec12700f915c631a857081870494061460d8c621832307c6310c1d15b631a856c8d871b4c36146798da619e2362c7250dc91a0e39286828d771b1435d464b8d8a192a336c7190cd9197638c865c8dfb1d0437e46ad8e821ab2388c75b0e211b863ad86e08e2f1dc438b46bf8ee21afa006c77700191c563bb87148e4f1ce43a4466b8e7219aa32dc7390cb51c863b287348e3f1d8c3a344fb8e6213ea275c72709d51c7639084ea8e371c7c27546cf8e3a13aa366c71b09d50c2636783088c8f1b34184400d8c8e0032802c3211da9046609081188237048408d41178242045a03fc12700fd0476090811c9fa704b47e94fc9825a3f227adc12f1eb53eae0938faa9f7b12cc7de4f758c6a3dd27a8c3211ea1042e094810a86730c8419c4093825a024a084c1290211041e0948106821b04a4086437d86460df219bc321066d0cf6190833c88030c9420043ff864a0ffa801c54d06dd) (ReplayFast.packedGroup 6 0x4b408f8129062e04ac49188dd05c6120c4b186190c12167c2ce893f015e256c15a826d0136117c4f5860b125a48244af82012399182e0fe91cc8c130c5c094848312c6185c30c858312460b8c3e887cf120a13dc18e896104ea1194304857f12be17e430582b5127e169c287460b825204b446e83d90402119413a86330b1a13c408f831120021d843a291af0b6e18bc2aa856c8c1304a44b08633062e185c30c858d12460b8c09688dd0fa21f3c08f84f7063a147c83e85110bae15ec3b0895f0402400415b82b5126624fc09e853a890f13c418885f91f5247e2241c12912460b8c09688dd120a13dc15d848312c2121c28f860903f207cc10089331276257c2b090a68c13119413a8631025204b446e892309e2047c18890010d8e1d8437f87450d5617542db862f0aaa4834796895f0abe15844ac893b099a01841d5800b03a1121e13a8465090e18c4094812d11ba13c408f84f7063a0c442bf895f04020f6480087610c12175479685b70aaa18ba304c77502520c7427b857f12be181c148852112a2182c30785d10b1e12ec53f895b12aa161c1988f4b0c09121e1488a808907181c27a84f106360c44241862f0c56179c2a785830c09120e0958482852313c4188812b0bda18ac14884838b8a170c05e42fb8e361c4421f4291862e17b430b812905220bec06c80d70bde24a217dc5ed09e20c4431585b70c5a04b4094894d05f6120c47b80d511b60f641e6894b0abe250a241c75d08ca09d418b85ed0c2e27843188487090604b408f812909ee0c74892838d0a3e1d7c2bf85d30c121b4447c80d511b608044a548f9825a239c100899a85f717b43ae84f1062218b42aa862b0b6e23e417d494d8252267406a894c93c304a48a248f9825a04a447b80d505d2236c49b83d90ac2252a47bc12d11ce0f641e6899b0abe264a3aec129025623dc06a890285f70be417d84870906047c09484f7063a1194892838d0a3e1d0c2bf856d133603544a542918bda13c4188862d0aaa0c5c30b812d023e13dc18e812b0eba15fc47c8291133223cc4f0890d13be277431882c704ea119410083d914b6195c333900102220a567d580f11eed0a46096811f05220a5448280d3135626b4475920f135123e6096811f025204ac4a4896312c2237447c895f05220a54907c63104ea08041ec900114b71d142b6475d8bda13c4188862b0b6e18b418b86170a3e296c3ae520d8aaa04b409488dd237a0f344af855f12b1296e14e8a5aa417034c25f89ac920b04a4095890501a623e2892c63304ea119489285d48ebb1554096811f025204ac4cc88f313c2252448689df0c6212fc13a84650baa1d743af86e3237a27742af89d9099a0f341c6520989ee0c74903c5330afd481603f92038c82191a900c26923ff418408e5145a28a267a835c43d20d51bae1cf8759067a0d241c186eb20c5345e04e832e97f747fc5fd84111a2d47fe207841317e147f60d38136a3f7048c093812111b2004448d40398246049c01c51f98c5641f431751f788aa1324275404d809a043a2d1c2830b4617aa8fac25f231147ce168823ca3e30dfc1ed8380a3df146c211833ca3db02848f5c0d7043d47a635a8705043e0fdc11191e7880e02ca8f2c54709f51416282840486f70e4c1bd517385d605248b98f82a2cf0f6c2c5908122ce100a8f1c41107ed47862a8838086770c8419d51df8cb61a3282ec2e30542417408d51dd89ee0e5c8edc12d02520142793c5431e4d4766095825f016d475e0968072a3ab089c77fceff043d3bc61138ef0a3a7089c10f51d18bb216b2770d0030a9a3b828e7c0f9023219ec33751cd9eee19847cc51cb858e18328e4c5110bb214fa4fbc00b13ed01be1f0806ea38f09fc13b815ca38b12341fc51c3804e043c07241b9802e00741f58fd2836b06d418a81b8a3830c641898277036e050a8dfc01d002e11a41f584f8a19f151486751bd84020f642b74f9384ea11940618f9300fd46ee192832309aa0ef4279844ea3730c948dbc469089d46d602f82e9023946ce19084ef09da0d8a8d8c32106460e5a8d7c2750ba546b624683f6835b06b40d7831e9e2f0fd478b832ca3570bcc26b85cb0c5d1a563218694a35315441db837ca34f09640af51a582e641048169031028e07748d090b482eb05cc28a8175028e41040ae82f104ee42d28d1c51b028d46868ce9107802e3f248835199a33246841d183a51bf1468670683a11c01467e81782772089467613d815ca337185c2d95199972e2e341cf8b8e80df081c0378092a32f0bd486f519585e618aa8c9c46709f145d62679174a3230e1c1955075891241d28c7c185028946360c28146a31705cc8c3518983be057a8c3c14505a2051a8c2c2c902910f061ed83c0a3070b4c02a518189b218b286fc4d921bd45fe14280b6a2fb134426a8404a2f710f48125179893642028bbc3ed042a15ea8bac4691f9545ce13c917184160b2c18f516f891e17d28b6c415065945ae096812b02e6005a8b4c2a901c9459e233916589aa13e2878c54b21e1458e24d837ea2c30b5c08545c78b8e42428afc46b0bd145762258589080114de1438536a2b70b7c13286c8a2b309bc2c885d2a2af07ec2b6515589ae0bcc2e5862aa2a70b6430b515188d211dc05d514f8c2e153c8a6cfa70c31452e08280aaa2933dfc21a42b188f2))) (q (q (ReplayFast.packedGroup 6 0x36409484f7063a15ec07a84c50abe247207ac0c5017a036406b813d022204a43d987b109ee0c742bd857f01ea24a415d84b10c62147c096812b0522047c1c684eb0e361dcc34d86670dc2183408a891b06a60c9c0dd89272412007a0ddc58d025604a447a84f504ea163c7bb8f7b123d04562c6813d02521ecc3d884f7063a15ec2bf80f51252147c09688d9025623d418d8317022a1d84493890f04ea16440fe8faf122a3ddc0998095048d04f6095812911ea118c232891b022a249a088c0bd018a036406b8129025a23641e6813d123902f609680bd11ce04441ec83cd133604f44c94111818a1d74088894d08ca09d415f8129017a2464259812d11ce047c27b831d052a13ac0dd857b05f106ee15f80c50eba04444a68465025202f448c84b3023e0a5427586670cae0e343af82750fce04b447387e909ee0c7420b899308be15fc3e8851f01ea25fc2eb89e103e6018c2c7874500fa26540dd898e88bf02f415f80c50eba04444a6846502522464259811f052a13ac13a812d05f2239a20bc2bf018a1d74088894d08ca04a405e89190966047c14a84eb04ea04b4473813d05f323e433386570dfd0a560628111129a04a405e891909661f9c3f4875d0522130c24284c5132e264c14a85631502044e30d84f509e20c5c227858b0c0a044c201429588ca1f9c09489190fd213c418b83110c5e18b42db85c904d2154c302850f0c32169c2c685a5130646bc4ca8097082d09a627884f7077504f627b831d0abe15ea088c2bf017a1f9c3f480c5027a0a5408884c304d10afe05e87e70fd20a4418b84f7063a18d431889ed1336267c2bf84870c310a5605e87e70fd203143ae845904d3182c4cb41bb825a239c094891909ee00bc01986851321045627b831d022904f609688e709ee0c741ec83d71336263c08ac5310afd04460628129017a2464259811f071a13ac3b98667018a04a405e891909661d7414883170222163430c86e513c104460948919062e472c4cf86190b3a167c4ca898304da2372079c75f0bad02f60968129018a035446d84f7063a02f44a5857b0fa2157c49b807700be283205ec129018a03543e087bf025603cc08880bd12990446096812901aa236c49b83d90c6a131c3ae811f08ca0444366867b2369044609483170962253c08a861681e703cc06280d509e204a418881110c5e18b42db81bb129a04f4258894f022b17e408a413d818a1d742328275025a04a406a88db07b2080431a80f3098e047c18b831d224a1b441c685230ebe24ac2e9858d0c32278449882c1027a24f20ddc12901aa1f043df812b017b23dc30580bc822304b409480d511b60f6431a87c10f7e131c3ae811f0aca15a44a18061022a04444a6860b128e1164329411188ca044208ac1290f821efc18b84b1095a253c4a281138b361862088c12d0252236c1ec82010c6a047c275865700fd03ce0968129018a035446d87c10f7e1d7417c811105d20b9c49b89410fa223dc4a5894d07b23e4a062c1bb133203cc4ee80c505d21f444e740c5825206ec4a48999111a222c27b831d01e627742bd857f01ea44bc16384bf0256243406289df08ca09d415f84f7063a15ec09688f31332047c3e8855f139e27640f984cd079a1b4207bd0330bad03d618b914e81e704ac0dd890d018a277c2328275057e04a44a4812d11e6266408f820107b2044c07a80f301ee3e52089c12b121a04b4479899902223e4a07ac11307b20804368830901ea19947bb41138402045408983090caa199414a40c5857e06ec445888d0256243406282690a6d0afe0dd888b111a26641488129062e13dc18e86350c6227b44ee912f0bf245342bf40c58376198c15f848302562434094894913320a4408f831706121b24332864308be26c406289db0ca218648978699897e1b9222fc1bb0cc60afc241829108bd198e445888d13320b9c29bc8f713a50afe09481bb1292266418b82bf058e2744491912e88bf04ac4868129129204b4479899909ea047c18486c90cca190c33189d50a6e19444ed845f11b9198e332865508c61d12328c58d0b3a44bc25f860c890704b447981fd040226c490489dc8377241424180d30ff21fdc0dd845908ca269c4d5860b89ea13c418d83110b8617a42d4d1f90bcd06ee24180d30fee04b447587f90572241418d811f062e16a44b781fd04e224b44d4863507b2182c16f898d11ee26ac29181bb1f2a020404a80970ca2262c31f86970bae3ebc2c68133048d06ee13881fd02520c5c18e802f006203c44bd8f770376198c09986991f5d182e13881fd0612182c32a86aa925b04b4475811f09ee0c742bd855f0fa2268c03b8981079a3f6417089e9240916a624180d30fee1fe448285a904d209d44c688f71355248e2cf861891ef13d4278831b062217142f491f9212116a624180d3052216a417082df130226340ab88f712460c6c18882609247186c54048f7863a0c440f247d189ee0c7430445a98906034c09688eb09ee0c742d481f3040226044d486098ac215ea2d4c48301a623dc4c58905023e182415c8f990cc240043ba83170fa218642d488dd134923de08f848301a6182415c8f990cc2422448248dd81323dda3e8c48301a60a4490586e513591d8627b831d0a6a15fa3a2c3d70dff3ddc355c0f10101182631a8633135248244d54483920a) (ReplayFast.packedGroup 6 0x41222b6c6330ad9460617a8569230148c65ae851917a148be14b910f9dde1ccc0a9910ea45b0b241204d2da42a34b2915c9ab2453151c74952278a8a1cca912c4151821488e2a689aaa4432f242888bd0a43f39bc2888e7897c72f8c825c2272095429e8538220a43b0c3c0d9521b8a8a15346ec52198a8a13ea90bc4a106fd48562a389aaa427020c02852118d5a19d2907c29904411d4e3848752a41b0bc40f14f439e863eea905c29b1b7d48262e682f32301481610a8213003548061249044931713cc4c54e3f9c7e146c69551f980122d72825c7331df21a44825506da0da1cca758d01d2041269e2a689a69c8f391c28b85131d61417e0de905e8d6f0a5c7bd86b71ded47de69585191d29478655f8fff1691477e1a0832aa39b04ec0ca821ea39715348e0c48b09f63b9c38491a1868a1d1a7cdcf9b234146be6c085111b0d252e384894aa34b37542888ddaa34334fc2888d38a2e73a3428a8d2aa2cf3a342888e94a24f103c893516580122d628b1c00b19c5412e8259014a2b72b2428d8af8a29f345428b8d3e99cb002c672514d8a2e2be28a4c16723f94516685851b1be144e61168e24a25f19643585125802e3f2400e50c988224322890c411081e3162883c519159143961148297034e3bfa86fc2271569432e1148227182d43262078c16a14f0374848c66d0d71422611589a2a10709248c4506d8d22405281fc4a10701405611381389fb306f43324fd1852e3baa723ce4b0a22391a7d7cdaf195e0a5c6fb4fab82be09e40ad4f9b8a3214547584f9582e6408a7c9c25f20893dee14b819a9ee711ec7884f4b82ba43240ad4f4984fe063a78fc017069205843384ea784be05725dbc411044e3dca599c2271df12a068ef809e94ff10547534a77840e0c7a52dce770a8e36da528c40f082230fa519c19f1ffd288630c8fd0943313442544a0d87b60e5a4f6c20f042a014a4f5c2d1036527a611f82d3015927868e3831e93bf03bc06d49dd8696152c36a49db88ce10d24ecc2c9047d2756047805293a7151c39949d19e0a3b9c383834507f126c680982490e1926660bf808f06be006a4c5c39700a924f61c884f8922b0bac4cc4485927a121448a80d71315121606c8484927b24f44e880d5130526b6166810a93570a5c4d4c7331dde18ec80a49a7852e3bea4d2c99f1776151c5bd49a3852e087a4cfc5450a9a2e0a4cec38123e245924cdc25313292666176815e932f13cc21a499582f605724c9cb4316960e7c5a0499180a20b5c029498f886a10024c6c39f177114c6298867e930305fc0ae497f825604a4055495592aa2ccc1138b9892df1b6c1974963849205624b0c13912bf4484346495b85ea18b24acc6910d7625224aac229045a2c9a4a8c2291291253e77e8ed90e3e04e419685270b2d2536245836e92971a3c35c894982720584865821c928f07245be43718a9a0dc24a2cbb9128715345c0494188da02c249fc025075a0e441be493b888a10023a2c49b0e8a459c1c0493786961b5249acbd30a922ee2499c4890a923c422e7c4370492173c2e6493185361234787492d894e02f2495c29b091a3c4a494cb810a962f4a491c40f08222cca48fc12524011bae2a286ea923705cc883473f8c6a1cfa2b6c1250ad9246623991488deb12f437a4917804641b23b1c54d0ec51d063198740921b04948924905879247da47cc173234123de8b591a491bb14648b948db856a456a3fcc0bd207d1b0e1ed86c28fa3161484146ab84021aaa328c1f50ca11f0613c91c08ec3153c7a4438b878e0e2a32bc2870cad167e232859e85770f6415d475d897e472a1bdc02506f51d162a991628e6f15341b645a785de169a026c2d70099168e23885a282eb45ac0ba42b185120ac22e3c46b0b8d1bfe28d83388dcb04bc78f46c987c2024a361c4f307ba0ce419b851708611aae1ec807d1f5a0aea332c25f02bd198e23085210ba9197e10181e28caf11c449a46558502029c12046518aae15ba305cbab17960e7c5db45f9840a0bc40ab81e28b930c6418a823c8b4f180c269862c8b3f09d42ea456d88ca09d47cd45378d060472298c6610185121e2c5850e890b034c49f4483834e18da22fc6050b0e437a20bc54721c90f0e361877485f3150c1e142bf876e478215dc2010ad90a5614c854b1dd502f609480e9017a28ca148c0fb04d344e404042478a22176429c41bb8a22176429d413d8e6e0dba089c4891db90446136865e81eb0e8c0e6855a818b28240058a02817b044c09480c5017a036406b83170c3224a415d84b1022204b446c80f5124a0f6431a8291023e04f436786430c1d04f609487b3025623d43d8813c8227044409480c5017a036409680d711b203d449283d90c6a1ecc09588f50f620a4408f858d022624a425882bb0c1a1dcc1c6813d88b21194490860b124d044e09480c5017a036406b87b30f620c5c30b85830226169c08ac5f90a1d044e06280bd01b2035c0948915062e185c3d9812b11ea1ec42fc859b123e02bc04d8a208223031405e80d90252035c3d9812b11ea1ec427883170622130c2628921123a0444317862d0b96172413489170aa6143c30286190b4a169c48f8915015e026c10c8a18822302f406280d901ae04a4262891d0ad2158c3d987b109862484148811322aa29dc0af800b14a103d606280bd01ae)) (q (ReplayFast.packedGroup 6 0x29640118f571e7e06443ef47dd82421f6c3ee8f5691f700fc0938121008e01b63bd877d1ead012616992ec807f012401f806d010625ca036c06d11f525ce09381210ef61df400248fb8092048409287f38f361e640024049807e296409281270242008402487f311ae01ac47f819121b2240a3f9c03f004201b60638108809300fc01081270242012447082d70219012601f8021010e435c01f806d010e049409088fd04f600447af812112e625d44bb812511fa29645188297016a25e419f8a5c807f23ec06388fb144e28dc52c8109007e0234024827b1ebe04843f981911e7f1f9c3f480048fe7048450d4049944e0424046803f11f61fcc169804894371f6c3ee80048093289c08488fb007e023402487f384f6047c090831f05e2286a024c8fb144e0424024808d007e0044090830b05b61fcc50dc7e10fbe00123f9c1e302621fcc2399119000a0ce4192842e8fe7048419b8f3f22ae286c3f992c2a2af0c949614f3fa2324b0c28585b2944f049c0908a2711ce0b3408580c711f5289e51b88fb14b2031c090812711c2064447185f911be042c16988e50286289a51bc12702420b5c483877b0efa0434021800491f70494093812111ae23ec483c2d7008e043247dc1270242049446b8a5909d20c14180811f11fa3cfc481819111fe17e4178820703d2078c47d8555029628dc18f82d3120204d40b486970e7a455c2b08906946f048409288fd14b209dc8cf8901144f04d45138297146d3f4e0238fd294fb064447f4a6d80920432531c33f14d91dbe3b785d694c3287c47d4a3d8652319a511c3ed25d5287e09a8a3c9437286c5308a1f082a29f250dca231436104c5314a23881e1044511512f8416435a79fc2cd1e7d42ae169810ea12b0ba408d4f5d84ee3d7271ec297212a3dea6bfc413045644bc81d4d7783ba469a6b8c407016106e606381b89ad304340554d2989a613e2655d1eb07ed32a65a28bb5091e2f1a633cc671952122c2468e40995339142478e3c98cf32bc655848919511d3e3a78c7318d21224633474f8e9e123c2468d2898f731ec6bf8c7d091e35c263dcd69091a122463d4d699aee320a6b1c3730951300e6018d631ad2104c5ff4c03a5e642ac60152f3882a10446be52f1850202da977c3ed0af94bb6051810aa5d7085404952e98b0a100a973c2f104120c7a972c46713394b8e23384cf09f14b862d582d504794b3e9678758a5bf0f7496ec3e100314b5e23592d6a06b40d42d852db870e0dba96cc0cb01754b5e23c80b8a5ab00246a540a98b5a16ac2e682d304ee02a411e50778a8a41da969c2a905d602fa968c0e704893cde3a38f3712994b3e19e917508054b36281827f050614fa965d1930eb14b260988d50a58f0e4c19c52c59b52073c6a44d7b838e07346bd52c382620012912c40f24494b060e381cf1b313e0e11d8f82a57f47c41cd491f85ce247a7b0c4cd1ec11cfe093873ea1c3152c8705229a43648a2243c323090d1d162a9874491f30c6447c51d18a2247427d0c54b1f414af609890bca267152c89946518796194290bc02b242d40fe015903e927f154449f52bb825604a40568a14a57303fc07252b7850208fa95ac54d1cb14ace2a389d30c763dea956c0ef255940662a690189f4f0c8c09885531f4d1bce14b86f2a56333cc11d8c0ea55f06240a345cf881e08a42cb83f50b9e0872956c22301654aae0988f9186463e428e8c58123a14aa621e926d8a8a0e7c27d8f210dbe418c1948ef486d749b41b544838a8e120a6a3c00b1a8d396e2a685471cb54a9e0058d50a54b153469552a38016337a4a5c94b23c54a862a291c0a53f0d2c21e8f16a42f154c90b503f8aa640fa145c18d05154a762a38e76a5371af4150529988224a0a94bc41112654a5623385cca527051c0a4817103594a4612d81db02bd4a3e109857aa51b001c5d9528b97ae15145df52898aa23e92943c43d1e4d484690880fca50b122c6e552838e523c8476c8f86a5034a04730854d1b7d4a062a585491b61409621e839f204949fe2468e608e5f10f48e285490e5d0dae208870b0db61ccc8f1836b065d49f62a48732a4f7001c5be4f09880e3c2293cc27904c149de00e80190422063a93aceed0a8e3c12939c007167548a69148dc2a4e30e1c56b526f894a02f2936c22712b149262c09248a02f0a64396901721e144be897809ea4d749ac6e985431b9d49ae2a585471d5549a669485491a6d498e9318dc10a92374a931c54b0a9a3a2a34fc1a723fa1a7c7bd4ffba4c63fec6ef5267a4ca3ae62a485451d71499674c85431d25498e2a5854d1d31498614d8dde9e9705fc7a5525f870e069c770525d8cd2036a92dc22924a53bc614c8ef0a4b31c3c220525782a2087292ac007178124b62a484891e350aae1888317055624b26bbc48b1aed2a065408138a49310bc924495f92be4052929c9590e65494614e8feca49f154c1c049e1a2d62782926c5812491492e14d8220a49317642d8523ba35a1c1491d870aa48f123c1b75245800e2ed28a9d1530b59410621785b093c3462c8168173208205740a3820305e22782921c299190542d68e390b4a4830bbc317523f846e052291ec5b30b560a0c8af523b9d9e1aec7e25239852e0a6c68044878aa6121a91bc007165148d60038b40a467001c5c64d238456348a38fc6b10e3e) (ReplayFast.packedGroup 6 0x285c51289a7143904a6113895e80bb27ec4ff805d12bd0316094812b084602b202ec9fb044e27fa00fca6f003e1cf48ec80c4803f29bc00f85670e7a04ac05b825f00164aec3628a14803f29bc00f873d23b2002c527401f8e7a0aac8ec805d09ea0c6c09684f7063a04ac28b85190a220d8c00f405d8ab6476453780c5025602dc05c84370492476427b86fb0002000c011802b0ec201741cc877d067a101c215869d001628541118227029228d23bec00b148a29349368a488ab7156c39e401f831e007a2adc12b016e097c09580b9086e02dc1248a6f062e0c4415380bd08f6156c0058f0f14520a5c521473d89ea13c409590ac8e2f0c5c18882a68df704a40728ff301cd1b164bf840704461a7609580b70172092421b8f0c8acf04ac05b89a101710aae1558129062e0c443f482a900560392155c4f10555156e09580b704be292c0058a6a81eb15340cc405d8efa45ac02e831b062e0c74188812b016e02e4130844b0e7a06da062c00b149501961c18ee080bb03d4096805d00e2475c2b3839d037a019418d8129062e0c74188855b018a1e6c07280e7051a11ec78e86fb1e81156e3e087dd0fd10316192858b0f650196533800b1491017602e8a670012282a02ec6c509e213dc1de83110cbe031402e83a1000e291a02ec19f00ca1a7402e855a8d3b1c5c1c191db0d391c5e094893900be2472032c12d11e2019447446fb8016294a362c6fb14a51a7601989f713e103d618b831d036e04b40948051070613c427b83bb23ae067c07a871714a903d607a8a7314f61a7450740f58fe603d43628a088fe729240038a0a8f8313c418b83110f811fa6278831706220aa425180bc8f3713c418b83110f351f760948317062244f48b447c1855a12a405e473d89e2008c39e47b38efa04bc18b831d0a1e06dc28d91dc8f53151c832473d894a1cf23d1cee303311e7e00b817f06c51e6e153926e8efb0c5c18e81b28e7b13d4278831709ee0c4405e8917054d1c5e38b8a73141203d452947178d8a1bee0048a048d8b1a745078a0303920e7c2ad469d874203d42ad81c71499109e21384f88d2f145495745ef816a0072274c5151eb645c40a444e78bd2457c238840089c70574102815e89bb05dc0ea815a892711b4239840087572d9c5b7839f16c90c1614e829918c50c062e6862a836310bc842843082db05b4658927f1ca905b60b68e6d091e32ca0b6c48b091232fa0b5c367095e050e3678717092500fe0b6803f0246049c09088d90f661ec40a1806b0009050e091803f0242050c09388d9001e243c0b68089010e1ec48fd87b314b213a427383050602137448985ef124a1a5c37d86c502d6138c0d8416b8f621ecc02c83510dce1a740b581c9075606c2364c33f07551a5e0908123007e050c0b691fb024e2364007890f09d2139c180863f0dc21b2448e86970b6e171449385270ba91b2609181210f621ecc093910d11b11b1628f857e8d2f138c1a8851f0a4e249c23c90dc8bdf048c0908913024e236427484e7060a0c0429285ef02d607242b787430d8a002c1a845ef8a4a1ec43d986970e7a19440d8d10d123905b60a1803f14b213a41828123024e04840d888d923f6003c511890f124a14942f7891d0d9201bc1068913122205b434b873d0ae105b6182830102d605b40e381a713dd17be29281270242048c46c84e909ce0bcc2f786511d7e244c2aa8695840e07a22f7c7430d8a0d44271c33f09c506c60a1803f0246049c09088d923f6003c047808d121e06c428f85250afe24920d8c123007e04840a1812711b2003c487808d23f617bc0d881230242243c27484e7060a0c040b5869b0d8a0d0c1a845ef828600fc091812109c702d449041b1829648340a789128287048c092803f024223d208fc205002d041e6b4810681bf01b406f80050f3a06443d040df8f3e06443d1406d8f4e1ea4002403f824a01b409080df007e008c3f940df824e0484092806d11ae037c47e82d71f8d037e090812500da1e6c3cc803f14b2047c06f89030efa29f208fc19f036229643e081270242049403688d70f361e6401f811f02860b4c27188ff0322037c48141b182420494036879b0f3200fc52c85ef036223f434a82cd05a6240c480819111fe29843becf670bf11a5601f806d024204943cd879901be29640368121024a17bc0d888fd024e235c08f8903032223fc271827704f2298448041b185ae06c22f7c1270242049403688d714b2083410388fd11fe0644481803f02420494036879b0f32037a036c0c700d9138e1788a7680db138c008806d007e17bc05a8121021e0c5416b8a1b12f225d401386c914c625da2f7c06d2156067c2718011001e01b405a8a590242050c3be82cd0d2a26144c48983032225f403785ef130d1df6036810e8d2b0b340cf814302421a5450f89668d2b067c0a18191143e04844b4896512da01bc4b585ef867e27d40d38a3889c701b401f812702421f74471810f062a0b5c16682db05a6239c4768121024e239447082f10efa1dec271830506020bf40708f6711d617e40f185ef11be052c09a81690d2a183a070c0e100091f861f984908fbb01b401f8a590242049c3be877b01be239c0c888e105ae043a036c03f024e0484036803f04f623ec3ee810314b2047c090808d1ebe0c7c17889730fd206443f049738242)))) (q (q (q (ReplayFast.packedGroup 6 0xb3c16a89b905c60b6c49780d30c66048c159831508ae046433e867b0c8a3cbc62c80fb120a1b3401789bb07960f1c4e389bd0d0a2da262cc2d505b20b6c49782cf1372034c17181190cfe1c4422b830b097212cc4e089c5189213b423789bb067e11042db85fb0c55312616c82d505b624bc259879b138930b6366867b163d2fee08c867d1e5e19ec3198123239e03ec04a842f17f61b3423084651376242419889bd002200cc4774bfb87920f1c4dd8331137929de2ce85e694570b6416782d513720b8c08c867d1e5e191433d84f3078a0b6c4978123056612f48e780fb012a00cc47783ed07d60f844e389bb137e18d448286cd1386118423189c91212167453b899d889610c239ac0d312e10276159867d1e5e03ec017864505b20b5404e881f080e242c16d899d002226ec22d8bfb09d618d44e383ed14463d9c515873507352fee16c82d5062a0f141e783d5137a271c5b4d0af20d20e6a58fc9b905c6034c08c4a2b921602744de867b00220cdc4dd83cf0652116c51586cc9217242c48480991381242e04e809712152ade02f81f300fd174e22e85d294f704841e6806114f529f61f984c305f529ee26686528deb034c26586f494ef11e414485e68d9313243644a73824a11941c648ff8b8641622d4c5c308d6135c2d443d987b223fa537cd1f1b6e29ae0d38afe8e6b101c1a48f910e69299e23684f694c70e0c194833715f116a62d4915e94c32da46bd8d4e94bf073c0e48b8894bb3bb43838769043e0fdc2ca85f294ab0bc43f94a5388ea293e1ee84f6949b29340b38eb50452387a526cd8b0452357a0ffc1ff03ee20d206fc00101bd1cee39d811c9497005c1f5801c9493140c2b9853c948f2d4477d8b70948b14242b9856a94870a2413e80b6947f140c8454a37900204d440d47c98136025c3e44a35826209e45094a31842604c4097846d050a13dc2b9818e945304c493c4a278c6a07fc36345d38b2609bc2e94a25825e028c11e4a1f819202da50ec00b000e2ec250dc4270eb1285e286841f0801285613d8a1385e60982507c1310172434405f460f8a1a1004267840287a70f4c25d807d0c1e190c3274a0b838e07243554a09825e04c4000800f050a032c0c784f704160f6c0294797813a026c3cb4a05800214241c8837d07c201424cec99d1039280e46a88c30b2621ba4ffc50d0a0604bc121828125c127ee000888b01aa3cfa4fbc50307c60f9429c40cf819e02b240ac815102e148440449f1916a0cfc44e49ef8456342a4e6cbfb1a2634d420a8bf69343001c5c54989891e26224cec82b013a1eda4c4c29d1115261e6cb82291bb526169128da50826302a4c1d0c91b5525fe5f48227194125f662482271c1d25ee352866d01b525e62818001067a015457c8b1b082a2ac23b7c4610c2309bc30885910edd25de16c820f825e083c0d9457187a215c24bacc312242313a4b9c973044e44e24b9cc27045231624b6cc2d0452317a4b5c001025e0b2c4818051041a06ca4b4c1a715ad259e93a821e92cb4a146e9495f99161224646493f80024b4249ecdf1070e382a488c12f12222ada49ccaed052e2b7a493c0d3061219dc07c4925963e2bb414c8ade92432444636491d801605b248bc8931122163c44249138f920ca43e24911957e069c647490f806200cc4134903825e06d2480cd15070e34aa333c12f0b910c0e13985230ba909b6228812504da025c04c89c51382271c26184710c6a13ac4e4866704ea030a136c451024a2404261826d09d618d418189cd01ae18f2136c6790cce3ef47bb826d1371240622889cb138a09b431e80d312f523fe100807e91fb0c5418c8240820f108c00f4043818e02ac02182d7020d23ee0148025152d23d606380b891e33a541148d2a91db05dc0bd831e91d70b6c08548e994321012473c5850842007a472c31304fe35a2471c467089d23862448ee691bf332c14c8c9891bb001c5bc48d9815602b411184071e19007e00f840091af24fc27b401f803e4b3a3f9c01f21691fa600f92ca884f007c21347dd803e464a3e0c01f25cd1ece00f92e48f3f007c4ce479b803e34a23bec01f25c51d2600f8f5c89d3007c2744745803e4a4a39ec01f0e891c5e00f893c835b007c0d646fb803e46fa369c01f22e91b1600f88dc8d6f007c8b8469d803e411a31cc01f210d168600f90368acf007c7e5455b803e3f02297c01f1ec513e600f86d289ef007c27c431f803e0c7a27ac25f02ba173429782870b4211c42f5413d8a92122409e42bf80520afa278c39f1d990c7690d836c863700a48d44317834e18e48fe4311870e400a155c1a70d6d055e3368f14825b08a44b0412b9dfa43f2062c4111e2d02f62a2874880ef069c79c401f803e297a02ec1a71fb9007e537812b003e02e4188812d00ba0c6c05b844b04c2006427a812d09ee04ac3cf405d803e0c9418d812d062204ac06280b7002e02e4124816108960984961916b00ee02f4013805c817b1c5c05e40778636007c09580b7062202e4225826122d60c94961812d002e058412480c500ee00a402e4077803e031409580b7049204b400b816101720c6c188844b04c245ac03b805d8012017203bc01f064a031409580b7049204b400b816101720c6c188844b04c245ac0ab813109e20c5c27b831d1ece01dc25483bb0a9e3e8c51f81291426) (ReplayFast.packedGroup 6 0x167453b85a90bd617044e180f3012a3ef479786cf08aa26ec1aa8405085903ce2798405086102be1f8843080ff17ec16c82d500fe004c277881d103e0c2c30a85a5015e0fec251862d251218aa057c2d905aa272400984ef103a207c18589c30c5a18ac7d28563137e132404eca2b12e101fe2ce85fb0c29004e16c82d505b624bc00984b3138a12f44de84b91382207440f83150616134c3cd85fb08de11c4239862d13762724484807f138e42bc2ae833080ff0c2c16c82d505b624bc25989c509a617ec316862b0b6e155425c89c109c2207440f8521226e07d44da85650b361852009c07f09ee0b6416a8013137602744e383d500fe0b6c49782cf05660c2c057846b08f2270c484826d0bf618ac2ed8614815f0b6416a82471382114408a8013137602744e383d500fe03cc16d892f02460c2c4e4852104e20e3427586cd0ebe1d0c33c8715015e270c1cd862d0c5615542db856f05fe17521cdc2db05b20b5449782cf137217b42fd89c501ae1f82057c2db05b20b5449782cf13720acc185846d1212242c0578fbd07a217ec4e2427185b20b5400989bb013a271c4e48521048e045403f82db125e0b3c4dc82b306160e6c4e1846d1212242c05783d10bf609c21e8c62b18aa16dc2cf8757184a3cbc14d80f887370b6416a84cb12e1091e16c82d5002626ec04e89c707aa01fc18587dd08e2091c23989c3139217ec48485210c5a18ac2aa85b7226e24340fa84c9136a15a44df427589d619e439a80f8822b004c04e807f0616045413a807f09ed09d616c82cf05aa26e416d892f138a035c00989bb013a271c1ea807f01e6048c1598451048e2704138847908da14e44e1851107e6130c30a86cd0bda29ca138c9c1137224bc4e280d71376271c1ea890904da270c23587251391091e16c82d5002626ec04e89c707aa01fc16d892f059e0acc3ee89c308e609b448441158bf618ac1238614813b01fc16c82d5002626ec16d892f103a0b3c40f8315061602744e481150aba157c4df83c904ea15fc19889c5098a09c2198c5fb0c563ea430a427585b20b5400989bb00fe045404e89c901e60c543ee84f7138611cc48482750afe0b6c16c82d5125e048c40e82cf1372207c159855d0ac2157c2cd89b5137e185417089050bee400428781f10a5a26ba138c68512e1045618a857a813b0c542bf807f05b20b5440e881f062a0274185811509ed03ce16a82d9103a207c18a830b0c6a18cc4e389c909ee027407981158bba18ac2fb811481e70c542bf409d8a5615fa03fc2d505b20b3c4dc82db125e1cd427684c1002626ec091807f11de25c404e80f3066213ac1e4827086630b5416c82cf13720b6c497873509da26ec29784d309ae26fc07489c3067e28ba079c2d905aa115426b89c2813b0acc18a86790c8a03ec298802f00b2024a03fc2db05b20b5449782cf002626ec1eb84c1062a25c458f80f30d02027432089c907b201fc4e381fd240e26ba079c4ed0661004e16a82d9059e26e416d892f002623bc07984f70e6a0e6c26083150a5e25c44df82e302360f34340864107b22adc4e3860913690e6e4b8833180c209c629789be81e70b5416c82db125e0b3c4dc82b308a211d423b8bfb139203cc484401385b60b6416a892f059e26e415980111212004c228847517f62724079c2750e6a18f2009c2d505b2004448482db125e0b3c159831509ee30b47e48059002626bc1388331012a03cc4854331937224bc39a863d01f2116433789c30cf62da2079c2d905aa0c546168013135e3f2427b801112120c4c079839b086a0cc47bf89bd0bd62724319846507e2130416d82d905aa24bc09182cf13720c5430a857f0bda125c4e389c507a2035c7914a738e2a12421cdc2d504e213dc26082db05b224bc09183150b1a167421089c9073618cc23289bd06c6147c2eb875f071a0f1c1e889bf138e0ee42bd40f384e213dc26082d905aa0c542178f5306623dfc2c6859d137a15fc4e489c70c66148c23283d114e603ca616c4f7005e0b6416a82b305b624bc16789b90e6a03ec337867b12e2130416c82cf05aa26e4171811896d313044dc84cf12e21214298c2e30235027629882d905aa28ac04e89bf059e26e416d892f01a60acc33e8f2f01f213645b489bb09ee2fee237847712152da6159853105b20b3c16a89b905b624bc069867d1e5e03ec0178645145602744df863302460c5423084eb07ae0f3c1ea88ef137a271c049857b076e0e62298c2d905aa28ac04e89bf059e26e417182db125e034c26f84b9096627044e284d109ee11cc48482750a620462515c2d9059e0b544dc82e305b624bc069830b09de13cc51584bd096626f44e2856707ce0f941ed89bb11de271c4df852100c2046c34086e3237a15542fd862c94570f1416c82cf05aa26e416d892f01a618cc0918685163e19ec366846113760f8c51589bc8d0b18cc09189c108ba30b204ec2d9059e0b544dc82e305b624bc069863302460acc34289c316d202743378f2f0cf6046c03088ef17f6270422e87250d9e24241e4801113752fee26b87dc96d30b5416c868513860b6c49784b91892119c4e0409d85aa0b6416789b905c60b6c49780d30c66048c15980f916d2270422e8b1f013a29ec4774b6985aa0b6434289c3059e26e417182db125e034c15984670fba11245fd468585b2)) (q (ReplayFast.packedGroup 6 0x27ec06b80d30fed0aee37182ba95e318d431988d0959713341a94a7789ae4902539c14d0aae2dba52ac2eb04c128ae1748a7a9443133c27b425b88ea0d8a12ac25b04aa0c7a4f9c55309360de24f4c9b7045608a455049e38b1210124bdcfa1053a25ea4e4c33d06720f7421349c7870e477c77a472381fe1c8a4e2c3f516f92576063801891cf145c47346498c923b6401e832f01de479a4abc15f031d254e4ae8953096e12e44ab495392ba254c25f89e292bb12d425d84bd12b9270e48a831e9383000c072409d824202724dfc5c50175026604b809910c126f6109818e813b0f3c25a809c937711e414485e8930b0a1c0a4818e930726144c18dd09373308c615840f183926de56590df15e126d624487668daf1b5c37690ce929313dc27684ef0c72162c4a449af871e13da4cec34b22d903161a580c492e3134403c49498892101249dc419020e143487c442188424ba2497c0ff01552466014873c921b440c824426983f209a2485c02506460014484850907c20df2484c05122c2014a2e4c5c90d31241611391ec91df0f741f5807291c30ebc1be48db8b16041a40fc44525b11fa63ac87e189fe10023eec54911c11ece2a483a111c11e6e8c381b68eaf103c94f474989fe05740a3815b14aa05123a1d29109c60c7a39dc1db234d1cd626784a88e4b152c8a0471d8532425a38ac58b064a3cca37bc48d091e3702373c4fd14410bfe0bf82fe8d9f080c0d946c9886e02fa042c021010a1afe18f85a120f5021601081d9010a01c214fc2b50432236c35f829e81f3035407c469985921d22342c4d107b613da33ac4750bcd195e26a87e88ca3009439e464f8a36278231ec471252918260058db68bef089c4a445dd80122e022edc5531f450bfe0ad832106ba3dfc00d83e7258601ac02082fe8baf07540ac45d586160c540f144438b12100422184f68b8f107c49d45c181da16d607382cd021d16a611481a7201d16962e890e68b3f069c07a459d84ee0984185823e8acb096405b4563818e157227ac0c7016202b48e384f48abb007400b83eb06c514b60638401016202b422482d3047e09fc37d452b93d202c227ac2d3047d1396013894489c30c5418c823e8983031c05680b1020242dc11f44b39a3608a4734441989fe127420c8404892f13fc22584f522b912462258e5e88c710948694459a1b602b220cc4ff09fa127401583d58f66100a1e8c46d01590e6e04480728717126c20142699f7200c4134435981a603e21aac3c90d9101ee2c9807a86a7194403482e90e750d3e17384cd02390cc6185831503d10c1e7ac8203061607a217fc20701250a4617a862a84eb089c1158c7084e3002c65b426d88d213da123c4d3094507f68de8fad07b1045626a80b881e716142128400815f048c25f90f30d31027622d8329083101fe1ac8f5080f709bc2eb401385b20b5416d8313061624bc0918013078a01fc4e084b901e601ec47783ed07d60f841f389c7137626fc4de8635065202744858247001e1c744d785b50a4a0d4a04ec2d905aa004c03d88ef00fe27041f689c70c6a0c2c1598313059e26e416d892f01e612e41e2812304ea0b6416a801300f623bc1f08247137d01ee16d82d505b20b3c009807f00f60c2c1598313137224bc07989c109720f14091809d138e0fa41ef83e513760cdc4df89bd00ae0ca4123803313e602bc275409d86260c2c15989b901e6270425c83c5024618d404e8033137a0f6c4df82470d9a19ec58f8970813b08044e084b9078a02043278f2f013903ce4e0881d103e117422989c90b52270a03fc01305b60b6416a892f02460b3c4dc82b300fe271c1f483ed07ca26ec47789bd01e61394230845508c627244e189090b3a171c32b82b1123226dc4d7809505be07f41338f4281e70b6c16c82d5125e004c03f89c707ca26f425e83df137e0fb447783c502460acc07980951f7619d433c8641022a13ac123c4cd12e1045616d82d905aa24bc009807f138e0f944de83ed11de00cc1e28307010103ce16d82d905aa24bc009807f138e0f944de84bd07da23bc01983df137e0fa44dd84f3078a0b3c4dc82b3015e1bdc07986e7064e0d3c1c5833f138a270c07dc3fb036103ce15982d505b20b3c4dc82db125e004c1e2807f138e0fb447783e5137a00cc25e84f307d226ec05783df137e048c4cb842f0b3a272431984eb120a13144e183fb138902be33c809d8e6a03ea03fc013078a0b6c16c82d5125e048c16789b90c6a01fc4e284b3013a0f8c1ed89bb137e131405789c3120a115419f86790e363ef43708095069e0d441938521132e16744e440af85b20b5403f89c5002602741ed89bf098a0f8c4dd83e711de0b3c4dc82db125e035c259863509e613bc1e28123061603cc7de8095022a27242308521071a1b343a18715237a155431685ed0c2602bc248411585b20b3c16a89b905b624bc03f89c501e63ef404a801309e60c4c2ce899d14ed03ce16c82d500fe2714009809d07b626fc26283e313760b6c49784b30c6a0f14091881d103e0c4c1858f2f0d9e11842d489c8813b0b6416782d513720b6c497807f138a035c2598013078a0acc4de809d098a26fc1f088ef00660804148409d85b20b5400980f3013a2722079c2d905aa0b3c4dc82db125e01fc4e284b30c6a004c27983c50246207440f83130616) (ReplayFast.packedGroup 6 0x5ae17e800101da14248f883c50f9a01e415c83ed07d225dc029816b0fee22c444c8791114a20c419f8061006a2a3a0b5c00100f212fc0b587fd0fda1fac3f7877b0c6612bc0938bfa82d70d4c0b58633112227c406c8a2e857312fc00080ed0a1247c41e282b907d60bec22b88cd0ffa224442988b51152234406c83670aae330a17dcaf1000201e407682fb0fee222c45888cb0f22213c45282e30aae018453d8bc3134a12d478842fb800201e40b587ed0fde1fec3bd87df06ce155c0318bba85732bc40008079097e03b41a9843f057205ac3f687eb0fde1fec3ef84af06ce155c53c8bfa82d704840b588831142036417184af220905ae09082fb107e210c06c816a887f000403c88cd0ffa214c17d88b485fb142400091f1078a0f6c1f183e507ce27dc3e682fd06a7115c22a889c85fb2bc40008079097e03b41a988cd0ffa0bf445a4353800201e425f80ed05720d4c3f587ef0ff61dec3ef8521067e018c5d5435385fa220c3c688451166225406c805f0a422d1a17ec2fb107e1e0c06c806113250bee09082e900d2194c4c9848108fa2ed215cc7f71162226446582fd109d02be27984ef078a143428185090c0a233c46a876d098618cc22b85ad015e0f6c1f183e50f9a10fa057c7ff0242140c45584af14fa230c216843113921f3445b8f6110a902a605f813105e602e413d82610b8a186c417861d09de0f140e080010a1204bc2f685fb0c060ae405484df06a60bec07780e5094a0df450283df07ba0f840da8af1015e1ffc44988ab0dea20e2057c0af09961fc43f687eb0ef600cc531435389be13cc27783c50ace0f6c1f283e70f9a12fc578843f0c2204843068353117e174c45a46118fe21dec25b812718450d4e090860d06a622f42e988b28c1b225c42088950f1212dc5154353824214841a98849108a174e25b8bfa86a704841748353115a1e3425b805f0ca510fe3ff88d5113e22dc469885505fb14841a942fb89be02fc05c827b078a0bec3ff88c30fae23544558121099612d43ba86330e3621bc31f85d285f7137c05f80b904f60bec17e84cb097e1ff43d883df07ba1dd43fd87eb0fc6148430842fd8a1a140c2d580bf017209ec27783c505fa0344252843f0c1a23d4321409d8c6221b443087e310b6163c04e464392160422306c0b313de1eea21fc0b911ea27fa17ec50d0a0616ac000812f05fa1dd47a380e500aa24843db42fd85f610fc09082fd0ffa1fc43f191590b1e40ca26fc45708a622fa25fc4cb09921fba21fc63105f613ac38d838d0c8a18fc3b9843f0ffa45643f1443f82320bdc17189170c190bee25b84bb114502a627984ef0a1a140c000812f05f6129407280a5015210c217dc4f309de143428180010a120bec05385ad085a0e3c4e4837c85f713cc0008509085e1b0c1c7837c8573180c2fd80bf02620bcc05c827b04c2171430d882f0c3a07042f683f1218645e48ae82b905f612fc3d887d70242132c3ea863309e613bc1e28131025e10fc387875522b21b343dd84bb014e199c3e2856707ce27dc87f44bf817214342818001025e02940548109132e023c1ca890885f7000422b84550faa227405283eb07c6242408442b9878a213415c82fb0996034c17181190cfa19fc3218711087e137c22b8455239e235444e80950eba16341ab899685f7048c1e287fd0ffe18cc22b84bf05f613243f783db07be0f741f081eb0fda1fec3f5877b00b214840198f74909b048c3f388911126132c3198457097e0bea417c1310b6e02fc50a80b88feb081c0f1461d8c3a02fa3e6c131000207940f3820700e51b06098812f24ed187682882f30262098405c861d18b1070609880bf01720bcc13d82610c3a070462a84f68b93140c29f83e9055d0f0e0e381cd1b050ad615a81310785070609880bf05e602e413d82610c36289442681c1038a09d415a83c399622d8215ac131038e07346af427596ea4b220e2c0011a45070605f82f3026202e413d82610c36289442688f50b8a231c3fa850d0a0604bc2f681c10b9222240e280d101a61f3447588c90eea02a413a41c5a5920ba409781c510ca08f4169824305660b543e6858d054223241e1875c838b0ba4319812104de0ad415086c10d7a1a0c36381c5022d1726463850d0a0604bc2fe85c9119216b413ac8650b22432c67e41c18fea02fc1798131017209ec130861b144a213417488f50b8a231c09785ed04ea22242fe86030b922324462886509620b042c884c71a2609bc0e04275878a231c31987f5024204bc14682e3052e0a3c0c8882f23e621941378275063e07b404886470f1e190455b427590ca231c2868503000204bc16c82d7119216b4072859104ea2fa2512c131144a0792691c08900e12dd69608b74996307245cb4a25812204c400081e7040a23bc00d47758a1a140c09782d3047a3e0411f476d80020b2451280e7054d07063188121026218343b687750cf6400408d81ed00b207046584d1381a2035415382cd0f9932c618f85d51099322e644843d1919317e94d86c697e72fcc1138229187d2fce6918bf298b3032c27b4c55819602e2624c27f13b118e631c908094ab04c452a4c2d82620eb41d781e6985702942184c238fea1fbc3f58bfb88aa0cfc1e492590d9927be097897317f227bc69f4b6987c2006a4ecc12f13b12c7e1d884f693f7))) (q (q (ReplayFast.packedGroup 6 0x2a2c54289a7152115ee00082cd135a0a9c086830d00a627641f684f708ce2502298c00100f20154511878d053e1e2221ac7f70152083c09783e707c60bbc3b982a713ee006c18a831312ad024e00085090c060e02048c00100f202a4284809101260e041068a2107ce1e345e740938122000403c80a900f6024c3c683e705fb1fdc107c4f7041b11b405b41119076217c03487e2812704bc3e28b4a8123000403c809101260bbc1534093808e140c000830b062a0c4c16482cd00aa2c6414f8093144613cc08880b3016e003c29e86f50bd61844757411189e6140c19c80a9086a1d7447f800f0b92174c7574091808e044418a82cd0fea0242088c0a9008e0a9c186830f13b2044410687f5008e024405280b6841b000402380b3016204343fa801100a50446234800100f210dc284810b01220e0c1f186d31f2e13dc3cf860f022203f43c64111969626945dd8f3717850246000807900aa3f243c6829f1531011e0548091008e11a41f587d681fb004405b40cf8fca21d4034883c808f033c00e80470eea1b02067c9030122023c054809d88da1f5a023c9030122023c28180a9008e14e423587d6808f240c048808f041a011c2bd407ba33209d442240479206024404182fd0a0602a404789770fee13dc235846d008e119c3bd80990a1a16c40258953019e114428f802f041e25ac159855f00f6217c3f1885d10de133404e407b8a060ce409780fd00f62fc460e8229186503f63d587c30222225a03dc91301fa19bc339867b0c7e01ec3f88849115a221403484cd01a614c203dc32900f51eb640680690fb101ee03d88a88f4707245bb479582622d940e48b788f27226c2ab8894812302a4048846d08d200623bac279016d174e308881485fb04c417a865e812304bc048897705b21dd42e986cf05f919f62a687a285fb1424097856b0a5e0bf40d9457196a607245a8408190a21e0c421867d0ae23eb404042b5970a07245b84275856a09d22e9c775012225dc054850309ae1e4c29c85d30ee51e4e05484d709ee0d7c3bac131025e1dd4105877f831e09e48bf477581220b64481801b002e02a400084d70f5a13dc1f180510977031c08542c180e60abe1dc8b1e82d704c45b58bcb03922dfa048c903000204bc3fb84f701220f944f6868a81231fdc27b80a90262000428485d301221fd41ed80730cbe15ac3b98131025e27dc00d820b08fa063a048c9030fee174c27b83c5005e02a4000812f0bda014416b81b303da0c64105820301221dcc3ba877f000201c42868503055e16b40b584bb05821e54454885d0a461dba160caf10ff623443c9886b11a60484174827300fa0b0490147958a1a140c2d6879510da148c5e447958ede148c3ca882f11a91dbe0978b9316b608a45e644bb907621543c1882f108505ae28685030b5a05ac3db87c90e1e156c41d88551086214c420861109761dba3dbc2af0036156c3db4091800204bc48187f700a20b5c0d9820304160c6404884f68eff1f643bf88011032202c401805f105f0b041e947f5815211a43fa47f789ae02a23fac0a907c61f5e26b84f68f1b05ac3f7878d00be21123e7c7e70f0e017c41f47c982d61c3c42247c597aa2eec5c189a716bd1ede098812f10be18745268d3a8f5b00042fe85fb01d91e964dc8413082a37ba3cbc41122251e4609887f48f1f022427b478b95922bb41148b1a8f1304c45448a8d04a22a723bdc50d0a0604bc05685ab04851de61ef83e506f919f60fa82010f0512fe09884bf152d026633e80990f751dce2e1862e8edb2fcc7018fb71a051d7615382cd059202aa398c57b0a711c4623c89be8e1f073c0e692c88deb27bc40140998cfa02643d246c382624b2460188851056064442446ab876e40fa33ec7970f921eb233cc12f256d191618a81e48ba704bc185921c853f174c14f88268c8704bc2f38aa48c3b22d429188b28c2318444688525113918462918527113512fe0038ad685bf0d5c19c429f8ba612fc3db412397722e8c1c38a9681af20d441087b710461e0440e88310c6a080416f812301ae0a7a306c9391115174e30680310ba518363bc80350f89179e5fc81a71561174e25f878a89d7058400d44df80162b5a25fc90f006e1e020f9c3e307ce006a040c081040207cc42844b5806a1aaa252c01b08fb0a1400c443f825e1e3c3c0878d0f120cfc537443184f20a1405d43538a463cb217ec203041629141ee8a4885f713cc2f3826e858f04c428483e10fea15aa15cc52303f907661d880010a1201d41f6856a81170ec400081d9011601d2137c5730a060d7c29c41c182620004102839b03c505ae0b587df00c61dea0b5c06900c21e0a07cc3ed015f0fa400d40918a12188418f8577012215ac1ee801a815320bc30e84f3078a07042868503026214242f680bf01720bcc13d82610c361714054840502d61814057876d0c6216b407c87f7119a219c09084cb08ae456413785910ebe1cc41c687cf096e30ac45c40f989e60f140988001098612c415c80f908ae114c1a982fb11de0fac33781e70f2a19ec8da885281f3048425884c30c6213ac38d8a7d0cf218fc17d915910c210c404a80a50f760b1c07c42fb896222fc43684310582025405280f90fa90ae63fe87e308ae0b048ac8591206505ae284800123e20bcc2f685fd02d60f840f58a2500e1) (ReplayFast.packedGroup 6 0xc605491ab006101be0548131025e172c2ce403180de02a401884d5008e000403e805307c2083a037c12f022201bc270809280df17b40548047006201f4067811100de156c28183390a1a04c40008509015602cc236842d07f644f40f686050c320bd432241ed82620bb432282a681ab1f8c40e87bb10ce0354488406f8262079c02c806f053e156c2818339025e090c0f6821993b608644bc8860843304bc4f489b7045a2b0a0f6c12f04860a7c2818339154a2a9c55a8ab315422aa42a389e91e0a20743c2885b0f76217439382c303420ca41e985988223033c054803100fa1354023820f025e0f141f081c5053e2c6407e881b0f721e0c42184bd04d202544f78243107503f6098870f15120724545408182220202067c0cf026207b40c580910152033c018855b025e140c03e80fd07c200640008071018e07ac90b8108842b33ec0e38ce883f3069c6ec405f8fb6017c3c041ed819e02a4018855b025e140c07e83e100320a14098818f062a064e063810e82232104429852110a103f626a855b09ee119c235846d00320844037873112ae0c4c13f80cd021d033e054803109aa156c00d86fb07c2299a049c13101230bd40f2407d815200c426a83db041d01ee00586c2806300c417a87cc8063011c000812f00f20244068809300f603f440d87df108a20f43c1812105ce13341e681f902361a0433d864100fa00c43dc80b7019e20ec15e82650d8e28445038229140103f60498091207e011c2f680fd051a000403c8111024903f60008079024a07b406880e501fa033c05b40fd90b2217c3f180fd1039033e169867880f7024c048903f01a2000403c8047015217b406780ed01ca1fdc23d807b042a064c0924215825e20f441f82191076090c169823f04fe028c37d4193934a04c40f68193042a0eac7738b66842b26942ac41fb8f462e920c9c7e5104221d443880fd899a0adc0c8905c819f024404980d10546033c1318a43032617ac07e41118222000403c8275134a3bea0c9c28d000201e4048903f01262694097819316a604947684193819e290c0498091000201e402381ed10361f7c422883d0326214c51b82bd099a18cc142891f0f4107b613a8229022103f6023883b10be1f8c42b881d10da048417384cd03de18cc84a867b0d8e0b142fe886e819f024c04880d1000201e4023813113b216841088215019e03f40888125045221ac42f885714e6200a092c131025e15c45af411182620ad45ea40fd90361f7c422883d10762004428812105ce133413282bd144e19ec08d40cf825e2d5413a8a371075024e048903f000201e403d80cf0122000403c812f01260a3410c80e50222090c27082d30cf208fc07f827f2249024e067878d0122011c04987df108a20fc17382a30326049407e826304ca2764088412590360af40928c490221064e023881b03da07dc0fd85a1100221440c692ee824b206c0008079025e0b0c15e87b90222090c270867901fe449207ec7df099a048405484d714ee17f430185c3086a21544278853108218c425883c908c21b42049c0cf012240fc02381310e1e0b9404980fd0fde1f6c0f781250fb205346ba83a11add049602387db0f1a02a410885a104c6290c142827f0ffa1e640888633024a119415e8f990c7e29dc2fe85b722b21ffa07ec70f019e1e34048804700d220a407e81930b42290c2e485030262203429d814d0c3a360a0c9c70f0f1a04c4097821109c22034088814d026a33a207ec50307da08542be85a11486063407e853e8127064c3f34091812602448bb878c832701a44414091800201e45ca8091000201e402381930aae15ec40d87df108a20f426682191076174c59d80d30f72012405b45d385ce048415b8131025e0a5c59c8b3713fa046c12581a120c115ee0988b81052e072459c45598e5205348944557825e20fc44185590aae07245c28efb16a5155e098812f148d064e0978192812702440008079008e04bc049857b0c22183c2ab819396962e0c5af8bd5052e08a410f8823107e3bb40c98f048aaf174c2ab8829108a21d40c882192592217c0a6827f1019184600080791729183e04880930af6000403c8047025e2f3c2e98557105221143f788750322086459d885f01a608fc16987c68aaf2bc42ab87fb11a220d443d885102421334173826b056e07bc8ff4557825e155c40d87df10a620f415b81fb02421334173826b04320c2448f883b0d061e84121811b0146034c3dc45d3911e20fc2ab88828af715ec05440938152024c2bdca4311fd024e2bd80a901221fdc3c68435008e17242818539019e174c04981110bd719e405b457b815202443fb878d086a011c28685030a1204bc1858315062615ec16a82d30c0a1dcc29c89570ba617ac1f38a2108da00722f5c001025e0154757870f103621141d28a6e8af70c4c05480910fee1e3421a80cf008e140c088857b08d617ac29e85c9801e02da2bdc313062a140c097853912ae174c049443588d20fac27b40938262024c1e1c70f0786375a049c12f107e28dc10c8d088123000403c80470152140c0978091012610d43fb857b05de1dcc153831506260b2416680550b923f2429c89570ba6183c088870f146e34e2307c76f02d620ea2e4c00100aa01e43c6829f152d15ee0008079025e15ec02a8a230f1a0a7c5468a9b150e)) (q (ReplayFast.packedGroup 6 0x9fe2ba853a84d313541de425583aa09543a1426784be02fa119c233019908662149034842b1444924420f8b1a1e92089c549022508362a49074819f101c06741ff8a8617c20fbc49911ad07ce191928883db3e5447b41238a923fda08cc3e5072d045e01584e481af162c1c540d589a2358a069c46f0acd02a62c19040812717642c085110b560b549264091836a082c345405f93a618ec3d4405b88d613da023c27704c100c60548047006213b423585030a1a119c2d885ab0c2611a4279846d00b614e429f92cd042607b4947405b8df609fc3604047808e000404880d500b6017c08c83ed00a6045c3ed882900c21e0202fc05b024602a202dc0a90fae0354048805900b600c402380a90a1a140c0988001025e17b4277805f0aaa034c30d8ec10baa18840f182c704c207cc1f1805314960d7c4dd91b70126031c14f913d0cce0a9c2d8826907f6035c3218ac9044e2bb2049c093006107ce06a84ef00be188402d8264822f04bc0048a6e8123016c05480910ab613545b484f6812302a408b84d700bf017c02d84f703e600041cd850900020df409881e7012104460888b8082470f943eb4117822e016c05484d709ee18841f18264822f02a400081170582135c3c7411780b6045c08cc7f709ed045e023850900021554098812f01f2186c2b586211d8217543c8826100a62e0408887db10521e0441a8821099a0aec3c482e70d020a7c08d80d1021904465ae81a7152d017e02d80a90a1206f406a805f09ae15ac07c84f680bf02a43eb8001037a035403c805f00b6011c0f980010a120df44ea850305be01ba06ac05b0152135427b80d50151017e0de805b0152017c26b84f701a603562ad8b6881a714242b583ed0f19017e02f81c70e1e04c46c2405f81021c3c02d804700021fdc27b80d307c20f6c029805f03f22c62069d2c901021c3c0de85030f1a1eb41f583ed02ce14f46eb405b8152135c02d40818e1e04c4097821480df04945e780fd0102069c5c0405b80de016c09880d30e1e37640e38d8481a701bc02d84f7037a07140988b6d170207245e740818246209a02dc04701520004284808100b61e7c24c84f701a61de442840d389ee071400085090f3e206c06988450d0a0f84421878300a600d425f40d389ee1f7c0008509073a0df41f183e70f061e3400c83d9016a193441e867b069d016e05484d7008e020403784f7038a016c1f08091908a02440698e7707463962069c3a507423a4a053cd3d1a560e7c68f405b838a1f7c02d83c1108a1e34048cbad131a2f3a02dc783103600040298843006a016c54b408180de04c4102809080df02a426b86210c3613dc0379197038101be05484d709ee04c4284812f00de15ac52283e907da11f44de406f8152135c27b81c5008e186c51a8621000204bc2ad855f07c20f6c0298fcf016e0a14037831f018e029c14f913d01a6190c53780810c060b2406a8009150e089c5464081800244f401880a90ff20fec04040d39042206c02f8788814f00c41668109093e1fe2037c0470002014c018831500de024e0878463021901be18a8a35016e011c00080a9006217b489e82a7018e01ba040c911127221fc4428a63110101be14f8315050a0004029850d0a0604bc11e818b22be16c41fd80d7122227ec30687b101b21efa018c0470152140c0008509025e00c40378081012a090c069811109ae186c05384f7063208441098093009e15ac2ad83db053e0ce410c40a781a6029c037411180de081406980a7806202a408884d70c42029c27b41118c3600c2069c06f006202a423680d281ef20743ce809b1055020603780310c3628d48bf80a90062186c0378a3509ae0204023820d0125033e0678a030b1e21b2049c0010a1213dc17d80930aee0c5410282110ad6156c1ed86c100a6064a069c61b146a02da045c46707a102063fb806f0062011c05486210c3628a410780010a120f1405383190aee022c102821111fe0bec2b5804f0ab60f6c360829f018e0204541864300bd029e514917f012704c409782fb031d01be0188047015204bc2f680930486138403780950fee044411f89d906160acc16982d50c3623fc05b846d014e13dc06987f10fb21ff43f287ff08ba12dc2c78267058603dc29187fa81a70f1400080e50aaa0af41618117102e201c3da8819101e034c2c78cd4822f0b9c090811904ce0a8408b81ff06a620d208bc12103ee191c36383090dc619ec35e8677022e148c2b741178fa6045c44742c38abe15841f285308543048408c87d5106e22fc44888d503ee12dc49341198c6218cc46a411781a604c408c81170542136c02c819106b2078c3dc42bd8242208443e880510e21ef443b81f70c6609cc17184b9124d0446049806f25e1024e3fb80a9012611a42ad80310aaa011c09880010a1213dc21a83c507c623bc1f4861b06fa014c2b586211d82098482c811104d20b0c3f6882710e622a4453880b02420b9c15e874085871434281812f13de041c15a893d120223c411483871c950ad6097878a84d31f8c40e878510d6217c42e80610969044605480930062186c8db40cf8b2a280a049c0a901260bf4067830f04ca00c2067c0310152033c236811106161fdc27b8265803603e404482c6822300c408881ed8c420c7a088c0c9019f02dc049c5ef015101f6603800b187d) (ReplayFast.packedGroup 6 0x1c5c34546898cf200c412283470cee00043338509003e0df4369887f099e04bc44886bd14421c5c1f289f7036a223c41185210d12342235ec3470cee00c42678445094d007e01882450cf20d1c33b84cf094e0fec442850d0a06007c09880d50ab6220443f832921823552345c1b51046342c344cd970d0b069c5764677868e19dc01882450cf2222441f86670a1a0004284812f09a64604253837d11061004069847110fe1c5c19f8a6f0d0706d441146778062091433c8889107e0d1c333850d0a060004284889109a646044ad8561094e0df4441888f0802034c43f8539067e14846fe4645888a13da1a3c031048a0d1c33c888a868f191433383d50cee0d1c0de8fe119390d1e33c866707aa19dc2848001070219140188245026220fc1a3848d1ab607240e38e17076e2e421a3c6790062091441f866707aa19dc0988c77038e072459e8347193d19e601886308cef1914642848d1b290f5628680010a120f54202467380622862333c6450062091433386731bf219dc445848f192d19de01885d88ce7199c3228031048a04c433986771312002c6ac46778262351a339c131001631da337c00b0bb1199e018864d89a612a2323c12f048600c412285d90eda2162322c0311c4d190e28684930c83111405c46318c6218fc9308c8e8c7f0a6414b8cd88c63365c713829d1939188652e8f048c3b0fa427b44438b12110c24a84028a0b0bbc316438b8a0a44521bcc55106f20eb41c54619859e185a1d7c29b043d0e6e1d7839a8c23108c3f0833c839f18440e781cd1a9918465b381c916f5183e2aa8a61039e251a306c55106fa0dfc1d6856e8c0700c438a45fd9af62f0a2fbc4230fd117662ec8d91241632222ecc5f70bb20a7470245f7992e0a6465f45f191fa0b440db40f181e225ea1ffc42307fd17be81c918f245917ae1f183628bb30a6c14b8dbe8baf2c440d38d328ba7082c7cf45d18ab64b1a2dcd1c3194d16661ab8089003116564ef80b28b1f0cf436987588b030d5c27b457d935e27cc527833885fb059c17e457b805223822bcc1bd20e115be24a84f68a533ebc294829d05323252294cd8f190d144e05a8558882725d42898e430826392a289c41114fd05c63f9865e82df05bc0b8831e846f05bc0b885190e8a08dc18f44bf834e1a4431d900c897b18d4318863313cd0f362c186130b59082610485610af10d1e01483b700f10d0e7198a51079a39a2199c4d500e506560ca8aec857b3e743a98ff0832b140c280857106662ac40ca83270a26456c00284bd02c20d1c11581390d1e1c24344874d0e422c5c1a18b1d092e2bfc588800920da0af408b8abe86870d1c2e8852915fe0d0c2dc44bd868e05741248581207506561998ab10ae20d1c2c684ff032a147422e81730af6057406080cb016a09246bf898f162106561a38333156208ac2b884bf097a260412490211df2065456f43338ae20d1c2c685030a02001406383330af61474838817f0ab10cce063857113360d1c2c683270a26146c8ad8b170a5608a420383330ade092412f821d0e3e2c722b7c5010a0600144ae815f00d615f454b44bf8ade15f454b8adf0b0212fc2b8c4fd15ad12fe2b786b11dfa1aec2c784bf0ae204e40b0815d02b6408c12481bd1632151c79e458f864e0d1c2c6851f13a614747ca8b188b0315f456f8a970d623bf435d834722b62be4114851302722c5c0b0816713a62b5c8118b188afb002457f456f868e3bdc1108ac9049213f48228ad6868f15bc1a38b1a8af740b40b985588ae312fc11482ec89fb002c57f4347868e2bfa26fc0c70ab10d1e883858d05da13fc1a584df16220d1c21b840101e6101c558832d0db61a4435d800b0ae22b5a1a3c58d09be2c44176834b220e0d1c27e8407084a0cb40058ab10db62b5c35d85718bee2bb227ec57100162b5c1a39107027205840ae84df162213fc2008511064e11141b4c0b50ab90d1e2c682ed06961a243478efd0dba1b6439483471fb600241b484fd11f62c2a2b8c223220e2bb411390a31561137e26f858d05da441c1a58aed0ae210dc21e8b1d1d4e097c0b08f89156210441138ed28ae31634176834b0a0614040628f171562101c00280c70162159411c83c111da15622b7d14d1635156600e801700d6081c7e444fd870613f41ce836906fa2c2a2abc43d1fd514fe0bb85d68a770e84091453180561cf2272c5c70ac5136e0188760897f2c5c25ec515159112de207928288bf153492942ed896e12f48d791a508be459c7cd8e470a06140476a82ed070e487c25f86d91dbe0cac1a08736897f1a3c35291fd2016167a22fc45f235e12f6005921e88bf117c25bd2210012487a258c02b2585117e014845d8a024b0a176cb1b0a222c5a153c2ed06620a9a20ac46d14410f6623583d387ce28821e8c04b21310956011866520f609521e6c415186d0f06476815a876b008c95c4065809e01440cf80648757108c212851c87370ed427b438b876613da1accbc5000e35f21a9c28523390d3e1848e1b091e381a184c48b091a384a17ec25102510bee14d913e85c7024400d42c78a96153472042c592b21d2a15dc2bb229d0b0e23d82be845b08b424142bd8d1a3bb4347865d082632ac0504013894240fc009845e8577146472541fb857607ec5b142bba58a071c0e68d66854316b42d9847121b9))))) (q (q (q (ReplayFast.packedGroup 6 0x13dc63e846d08e6035206cc04900c2007c018824502622d3c59c8299107e07245a583b3075a0e4427b83d5111611b42398b4501ab22241f9888480c701240308031048a143409880010ce602040318f3f111620fc09084c705d2035406c8b43169e046c59c89fd091211fc33d81c919520ae447483bd0ab62d041e283e107be21fc3668787111e0d340fe40d981aa0204018824500c620fc03087cf038e0f8403a82b907790356018824500c219cc031888b0102012459d83470f9e0ae41f083bc80c7012405292730062012403140a5803e00c4098924325910206030803123010126030801f0062091428685030262020414b8109009219cc1de888b07c20f741ed887f067222044fd87bf01aa1f3c2ea810b014a100c51e888481ab00c41228081003e0a5c02480610ce6222c08483bd07c20f7c44783dd0a060f6c19c888101aa15540008f3f098e27ec3df84af0f0e080431a8127078a143425a882305ae042c08680a5005e100c4428f8f18ce102465440d58f0e00c409881e7107e1f3c0fd857b070e123c5058b728093007c04082970062091403081090a1a012424984f707ba21fc1ea80d5110204c41d68503067230b441f81fb065222141fd888908aa0f7c44783e10f0e000479f87cf09960364079851f1eea0e2439f40f3824a007c01882450562168c0b580f310b20d2c1138b2881b321fc4478503112214e4290816a8093042400f8081052e00c4122850d0a0604c425380fd111613dc236847308f22224442889107e627ec3df804901b216c42c983588213007c040829700c200c412281310002142427684d509a20ae4444888b13f61efc13a83b306fe079c41f837307e62214052842f072604221b9c1310c1e17f213ac031048a007c14b806109a2222c15c807504ea2624246924484eb018415c80750062091400f829709a2222c0038bbf091632a2040c01f00c200c412292c901020dcc339827511160a6c0038b8886e7020400f806101fa0e4420e829b18b200c45c4806102620ecc0f383730e1e0f4c3ef441d80c2020407e8391259200c412281311116107427b83b303ce20fc221848d14be3792221c1310c1e373a20ec081006209142368473111222141f9841596fa00246d9439189a2107207ec0310002142427784a723e10206030801f006209142868503026204bc24982b909ee0f741ed8339082a11ec2548c2d075a110c43f8881107e03f40fd8329110a0e440408b528723089c11483911fda30542128de081fb01841d68c2d07b60f8401882450f0e220442c883f00921efc502803301fa2b82221d2c9087f00c4337441580c2143424982b909ee00c412280010a1247c44fd843f082a036402486310f7d036642c87e301b2219a21fc01f0062091409792391a0233cc247888a882b1434201801f00620914113822907220a6c44587bf091e029460743918062306c2128de6857314348be4063803e04c414c8b4f000e320a030c67907b200c412280010a1204bc44182b906fa0e04030883f082a10fc20e839100c61a0a21fc2b9000214242698380883b00c428684a7092613da031c19f000214241be812f07220f9c1f18063087d1056097841507220f9c0da87871046018e031811080c3142400082b907020df4018824511060f64098812f0baa1b3c41180010062091479f850d025e134c17a84a70f22124c3c3871700c2044215cc0310c9a000401882451e7e220c1ec812f1116107423684d722aa13dc15c883f00d2110c313862d0b860c34187857b06ce22044fb83e707c6255c00d457b8262073c5dd444388da13dc284856b146203e215cc4d700023cfc44180310262079c2b0829105ea155444785c30f22070444882b90f0d10762218031048a220c444850d080a222c0b6833f10fe0f6405f827b00023cfc09885c5112210740f385d500221f042fc85550f0e223c15cc80700c20ae220ec44307b200c4122888311121434202888b02da0cfc43f8477068e01d4284883f039210742b586230c39110e1ec80bf04f604c4509441d806209140e38b4b177626245eb43d9806202e48aa80b687a74b240188c9314be03644274373803e00c41b982970532336a1b9c01f0062324414d8de4868f00c413a895f192509d637b803112c901d601884ab003e09140988c7b2592222c14b9242803f00c400085090cce0d1c00f81bd00ea09d41b9837d0ad60f9426984f70c86129a1b9c01f00ea09d41a386670062000426880d5094e190c3064075803e06f41a38667006214341e984a700ea0e6c2498373017101d61b9850d068e00c400f81bd07a6129c20086670a120914000837d00ea19e406983e710fe220c44484f7067e285c20e864687a700044b84373803e06f41a386670062000426784a70af60dcc1ec8075088a0f4a1ecc667068e15ec1b9801f0062133c25383d907f606f428685030a1204bc13a856b07ca105451084430c560c2c1868645047e08f42d58fcd0115191600f80b10216026432240f781ee06f40c880df110a026c42c4645826230245fe81c7164d15ee33383470062133c253801f0c8a0004284837d0af60eb413a43d9899e0004284846b09ee0f64306857b04e90f66267846b09ee06f4000850906e60f641f280750ad609d200fc3470cce00c412280010a1204bc33c8677099e007c1be868908d6) (q (ReplayFast.packedGroup 6 0x128c1fd8a3f017e090c2fc856b0f1a018c088895510390046026850305be03240378001006a14241be80c7009a01a4477801100ea01e602684ef003e00c400086270c5a141412e80ed017e112c2514075806a007c0188131000214242b585d505ea0aa432f80e50d52043a034c001006a14241be804d07de022400780690ad60bd413240698a0614f401a813100f207ec03488b3112a203429283c302d501a603c85030a7a01d403d88090fb20d2c034805a80f704c40f3803500f61fac3c9806916de059c031407b8696149402d80690ff501e609881e70a0614f401a884510a22104400852500eb182c03a8e8f074239c203ac3a50746395a037c001006a14241be804d003e140c098812f07d203e41f68339137a01cc2b981e701221e34354806e80b71e545d7404d80b602fc026827b003e000406584f709a603b407380791ebd01be088806f1035016e04e804d809a290c03a8079003e000405c805b01ce3d7c05b40798062035203ac01f000203b402680b900b7133c02d4063806a04bc5af812516b22d5c1cf8844809b007c0188001009a039c07682cd0185013603c8063006a007c018850d0a060004284812f0172133c3be858f019e13dc2d58243013602dc03e809901c6111c22284a306fa013403a82f11452007203ac12f048601ec03a808080fb04c403e407980c61434281812f00f216ac05890b70a55033e267826c80f301e43be80b880f301e400f800101d901e600f8079020200c4061c0c3055101e601880cf09ee037c03c893e81bf007c00080e4819f02b40558131025e022c21480cf0b3a4b62067c12f09c2007c28680010c7a1a6407240c385d602da031c03100c6185a052c39f21e901e626780b880c7007c00082db059e039201ac079006a018c05284d508d64b7427b40a580f200d405c407980c6156c03c8a52806b0004052801f006a0394031847909aa13dc1ed83e112d60a7c00084d509ee0f6c1f08051019d00d60318479014a135427b83e107b6007c28685030002030c07680f70206040416b82db05a603ec2d980df13de00d207bc06308f2029426a84f707c20f6c000812f032603661718052818700c416682ef05510296031847901b213dc03cc079014a0b3406140d9818e018c521801f0062140c0988001025e0f6c1f0801b01b23f3404886a92156043c1858315059a261406f803513de4744079c261017d00d63c2881d006a217206fc031025e2b2457689251562089c42c40d980020f6c1f08051025e06d414f80cf826215c2061c01f0002134407340a580624b4c03c406380c60f6204dc0cf0136218203dc86110b220ec40e81911305018e06580c3014a018c03c84f707c201ec00d40a58186007c2818001014a01e407284f707be0f8429c801b018604c4097818f0d820c545048192814b030c0188503026204bc05284d509ee0f7c1f085390036063c06ac30f062a0aa2052c0c3006214342818131000204bc05f82eb14aa0aa40529209062a0b3416582cf0a5e16b41ed83e104de014414f818f09d60ad440140c387ba14bc2ad84770171029601882c90551026e0678a030b2222fa040c12f182e366c1138cfc80f70f8423e40618532018203cc01f00021344076407581ee037c424809b107501b60d390e080c700c418683130551012683c80b0803f007c21f8048803f012400f92c9052e0292024c04900621434031806d00ea188c312807903b213dc2238711060101e6018824500c615a444180791112132403686230a1a01d4312830110e21554024805900023cfc173811d0d021bf41aa887f08ea23bc27b40798062091403185691106158444783cb0c6a01b4311807510e216dc2aa804900b200042e1889104d63cfc0398121099a0b9c21a887f0cc611843aa875f0df219ec1c683a902360d9424084a9111501d6018824500f222448aa807480f31714036407580ea018c018824500f246042af883f03ea223a03cc031048a220c03680630c46222422b85b70aaa012402c800100f221fc05c88ef08ee13da03cc4c9067e0d54389844080eb00c4122806d0b8a22448aa888908ae01240318623017201d40ec8c5880eb01b42db80630aaa01240188245000215a42b0888300e6223c00783cb100e0c0c291913480db00c4036829109ae283a036c031048a000479f8063009220fc03c8071038a0edc1dc855f0a5e19cc8ca888f08a2222c0fa84c700620914438883f05d2018c2aa804900b2007c000811d0cfe1a0433086ad03a2092c0a68807001e030c03640638092018c03a807b017d01d603a8063017d01d6018824500c6012428682f30102482405c8479073619cc4748075123a222a040c13120a501ee000807905e21f32031c4d700620914031895b107d018e0189155037a0124018824500c61e9c236800100f2071426a84f680c7030405b40618a963dba024c0490172012405b80610ab6012496e806109aa156c040804909ee190c223806304f20072031c0630a12000403084d50062129c1bf84f708d6119c281855b0cae09142868131025e098418580d507a229b4045823d0b6201ec32340d580920062031c04900c2018c13480b880c7012496f80608093012404080632592002c644406380c6012403080d901aa001c05240d580620914098883f0f9e071c38783e119020e441d983d51116) (ReplayFast.packedGroup 6 0x31c0248f6c82870e0c0cf80c707a1037e00580df028636cc61b8dfb06fb089c2a681648287037c19f832906fa050c2a68dff02a230ea0a1cc0d1b2236841138027082205442a28adb0106050c6dc836105810df60a78da1070e3034208832f0db61aec6c8822724ae2eda06fc32905c6002c06f4143a276413c06081611501037e2f680d101be30d46fc82271caa38bc0688c35082229a46fc8a6502a2050c1be40df94b2368c6c98dc114ae037c60743d59ee63da21e9cae7134e2c0a1e8c0831e3e44ea1e7ca770c090f2e348863b1ff90f0e2a680d4877336e456d854501a90ca600583b707520b8c02d8db7077215542a682971e160ca21dcc2971d8a39da1dbc00b075b0b8c72c43a9801637fa1c8c43d0eed0e361c38f18871311ec77241658e66059477c4151844e41b40a88ef8829f069c2a6873321c618ec0a780f486fb1a3c35c91cc82cb1a440a8813882c7031c49740df844e10440a1868f0d72405409d816502c6037a0a1c6d90e120cbc19683f502860fda06fc21d043e093c06f4379a23642743b24143898612bc22a83cf02850dce0038b94817b0e7c05e4367886e23d21acc38712dd0d560c79124869b0c542708d6880833dfc1ae8040868f3b3c8f4433f80160ae219ac2490d910ca673b861b1cf50c0e0038bb88603002c6fd42ef880e0fcc2ca42eb89360afa171c00b05c50b9e11482971e010b8e0e082b885bf0c8c0c942cf82c2438a15cc00717590ade19a8378821f101c08742b59dbe0dc2148c229090509b620880f6813b02745a2421b837a258a06fc2b718bd02760c98abc813711ec794405b80b608046608c8f0a9a31b464e825f20963db45f3405b99ae0804660809b01be027415c826d05220b8c17f82e70e5a1ccc76786bb00b60b3c16f821b05690b3e06f829105fe0b9c02d87330d761cb476782cf04363352167c2cf197d016e6528ca1192e07f402d853b193e09248c48b3c85c70fc46318c7318e20c143a7862084db0ae404d82011982037c04e82e305d61cb43998ecf0d760bbc15a826d04360b7a136c26d19410bbe17587330d761cb476782ef053e332c10d8cc885df0a7c64c426d8e5a1ccc15a8ecf0d221aec136821b84520a648809029043509b65f08c9721f62ae408e826c85d7318c6398c7118d20c1417f8c6b0e561ccc768874d0d7606f40ad815f02c209242d2903b1fe20d245ee84370bed0b8e6308c8d190a412c14f8bde8573026c1008cc101be027415c82e3003e13ec38482b521de10f45f18c9685cf32d46688c9b087a14ec0868f85168e420c66742e38572026c66080df013a0b8c39986bb003e042c64c88df23a62f92171c10b19190ae604d8201198231946308c6318e60ae4244843d0a7604347b58b37210631ba15cc09d021631a215acbeb20963292148c3f101be322c7f28c92813702741008cc1056a335c6368c9d01362f9c11382b88137026c63682910a2e07cc2158cd3196e10f437542df92fe494a167c99b018e444c203852a8573026c92942b5813a08046608cc511ce327404d829118d90a7e21184f48523496c66a409d813a32b2137c54504d5027665b826f013a0804660809b25322f9c13dc25f1ed909be04e8cb718da32b4660820104de09ec66e8cc10912152427d8ee70e120d14877427b887a03ec652926d0012336c5a7918901be092488992530102101c11190a317d509be1008cc119ae026c21e84fb0dbe1c24954911321ee0fe4203847b04ea334c64e8cd504de333213ac34b1ee20d9c8a3426f8b0614440bc9253044616c42d985e30c26270c3fc426b873e49b494183f31dcd03e636b8fda80f7112c03d409d998a32b466080f901be09ac399863b199a037c6478cb71ee218c40048383070e02740cd426d80122cf2135c26b0402330466c8c8f24fa18ec06f8c9d0af24402135ccc501f332b4660858b01360c9465b80d501f109962a486f106e108061388c7e83fb0e7c3ee41fb844e0872000c0010bb507d6000900683e7000483741d9800207ca070c00101c1071600090f8838300047c841bb8002121a0c9c0011da905de000907c82d7000485e4131800242ea097c0012011049e0008f66824b00042cd412380023d5a08ec00120090016000800482370004287410f9dd20cf203ec07d1ed904361cf812282171f4439a84208213031c0588407126503ee2a480fa81fb0a6478540fb887a3f9207cc001157e3b540048b4881ef0e1c7be40e3870e3f6a06fc5490a9a324a06ac38701873b748668f7c813b067c8f0409b8a9a323a03ac40700e9026628c89e08123103c889401f8002145c19080c7000a10ac19e8f4501620b4c00f404180822572040c22708223c3203ec95d20ae084413c818e80f700042c48325092e278c28784d30c0212a203cc001218901d611190a280df108c296406982b643540dd406384be260202dc43d0b7901360008f78806b0d6c2c040318002401429f88ed25860c7c0ac82810ab1007e022810c802302340bb801680030f6402680350a1200441f183e507ce006c000856b05ea0702000c01f006a0004026801107ce01cc27983e507c613bc098812f03ce1e3403c8717036a044441487db1036209441a8acb03f60d2c02d401f809a00441f183e7003600d4000807307ca031c277801f0062140c284812f0eb20e3c1ca81b50b82))) (q (q (ReplayFast.packedGroup 6 0x3ec94c8c5a8bb738443cb8c208a07176c82584111c52384c2818e2c8bb731341358c5c8b8b17148968ded1bea04346f945c59c82394c728839f087a3b1a2e1c0a70b834aac2dec1df1f56408c8c484dd0b6f009c0768071099e003c05c45798af244ca078c1a701e116d60d38fa08a5b14b46e645afa09636522d2c5e71825168e70b8e29185236646f98e1f082227722ceca5107ed0d7e8258c5321e23042034c17f23920d7c03442a98552039a076c0ed1ebe039a2cdc0270b6a3da22ccc01706a60c7a2cac0a71a3d07fe30381fe8b27123c7724591864a064a2c7c4891faa416c78845818196111c05c455b891a0a6c94344cf899e128a053c0a71a7901ee192807a814f029c67c44cd97de275c67e407b824e01ea22bc3250a7d029e8fc80a70ab6115c1928193073e13345644265891e0992053c0a71a290aa616689150551156e2ad91650ab634142ad85470b02016c14b800b1352338a2c0c13108ad15f622588f4855b0b34156457b880e11ec97444579a7a115c69945038a8a444a22bc0a708ae09bc68a44c1818e26040bf907104b21a5400b445799f2115c2608d0500b6002c28144c189820c8c004853f16a91306004804d03822cdc08892b288af13042a38009001607146828b5919c6115c2b8929917e915c60638f6d0492096412984dd11b2040418f44c1814e07146884457886e10f41338d2e8737429405f429f88461302053cd3d014e342a132c29d04c9029e67c80a70ab60a7c1cd805b08ae04742bd445788b2115c0058bec88af002c22b44598846031c22c445791ce115c675439b8ab6029c14f81310af50a7e8fc85470262239c02d839b053e2fe21cdc8e71de634fa053c39b014e33921cdc0a725460e6c2b8457b801642321cdc55b06420e6c1cf85471fe915c6053855b22c5029e67c8d330ab648a41908d2b014e15c46a091f90cca049c0de8c6d052e122c78e45719a560c848bd839b80b600240938b5c805300a41cd924e8ac3049c00f41078a2e1614083455f864214fa22bc45713a5156e0e091f889630c8c258441b883618e229fc029000914ee0058d1e8a73432c0f98c1a81ef103c07b4523834e148a297cf6101b9019e14b854d00cd14b62eb811d17811496911805a8903031c2404523a03a16a2290c19f1dda40aa059c23b0165143e003807d16b914360d3805e8a130a6477545038a06338a282c2491ed9140e6968cf289eb35c419644f3874643b2275cfe302a643c2273c1c72265019e7828ee70cd6019c06e43ef8a9a33e21aac34d06aa0fbc89240118aca004418f44e1853a0c5a269ced120be3b9a266c3871fbd11062c2842509ce16ba115c441044e08aa264c54d0a96384a263c42919e5130e0c08144896b153493244af9bce415468044a9891e1d9a253c1bd225512461c38fd6890f123c7f64481a05a05cc2ac800485f30be4727447f85a6090223ec129189511e6865925288eb43c45df446b8a8611aa236c227075d11ae14c911688c3152c81344578d76422222ac54b202d11462a581a7202609248704443844e3002115c22b19d511065f68229180d02ce059843f828e44bc0a4422f845e3d6a214c5491a850f061b283c088431504176811a8783152494541d7863e075c1e0441d84522432204c54d0a92367a1fdc51b0bdd0fce20d857c841f0c9c10742b788360ada1f7c28511c90e2e24e838a84d30f7413443d38a92491a03ec13300f90f2e27f86e68243048432943b9891e49421dbc1a703290df603e8d1e85fb0e1c7b840df8ea61d1a03ec00b05fa01f406f8db485fb002c06f82e300fa395c005807d076e037c19f837d05fa01f41d483b701be0cfc171805b134e398c19281931ce6031c212845886fb04c473142fd80fa0ea406f837d187101f600583b905c636c41e5858b07720bf406f833f05c60f4c2e38949064a064c0a58afb2292031c098807d0d1e166422c83490db2444471743d385c630d21e5c3b9076e0b8c1f943b980160cfc1e983cb02ce0ea41dc83ef064a064c6de80c70262094422c8961084a08a46dd43ef85fa30ea1dcc3d307960c9417e833f181a064c2c5915d0846368430d83b887a70f2c1d4833f0a9a05541e9800b064a064c0a78b0487a70b8c19f83a902ce0bf41e5854d00160c948ae844b2186016c14b86a1034e0fbc0c9842507a50fbe0c98aaa82ab059c0aa43cb80160edc73241559e161cac3998693079606440aa4087810e01c217ec16707520cfc1718227202a0bf4347865d07f60fbc204800b0922430c20e805a88130fec1f783b705c637021f7c3a902ce40543468eed05fa089c1db82e307e6002c24890c307dd0fee1d482fd02ce0cfc17183fb0812002c210805b2186112c6de4421a02a1a3c32e8227083b0c946de819322ba3c2456d440986fa0ea21fdc3a9076e0df40058db287e7002c72a43f18a82046a1f7c9a300b50fb606585ea87cb064c57f43df83262b9a1e8c6f320be1d8a087c48b021e3c421dbc00b076e36dc2a68733079629ac1d4854d02a230ec2a687330796067c19f82e301060f44391848b00b50f660b390e287a3153476e8733070628cc1e5432980163962107c9b9041e104470c40df867e0ca409880df06520cfc0a1c02703e9037e0058e33076e182419f832901be002c0a78aff01060f440a1872287a3009c07f92128093) (ReplayFast.packedGroup 6 0x4f62a583d323ea155c579406d853a12341228ae91bda069c0fa89cb1e9a010a035c29d0a96123402c814b09f6429c386806d0cda1c2417481a50342036c8d681d109724842019c06505520c149558333048a02f493382f700b600cc6cc8d9103fa364a019c29b24ce12ac10682fb068e368456d81f5091a1994035826711e610dc8e2813d0e0a00cc92e434785361234184876b0be90bee6d18efb003e371a106c29b091a499c17d820d08fa36e2106c29b06121ae410f8223041a0e446f1420d853612341cf84f11d8e0834377866b05dd0bee6d88dc50ab6372217bc05b05ee04341a38dff07a62bbc1cf82fa868f0a745748fe90d4a1c2412f86c92389043614e848d068e0434573916f0d463fa2086c3d315de043457943d3853a3fa418486a4868f37e470892871c190bde27d8709238a10dc13384fb0e1247148d68453053a123433680db097203bc06e84cb1dbe025402c834723823b341e983c7081227e4090c73905ee0482204c43708110d1e2538afb068e3fa2253c437087a2c34204c0bf049201b205ec06505524aac05e8daf1b7e324c6e58d9f09160ab48c491f5049237a421e83f90e161aec00f84ae817b0aa418292ab066602f48c4902300b609240b091f5081213247028e13072238b2204c29704421ac435a8efd1d9e10242a691fd161d102614b8fe9161e47045834333848a12ac010811d000a14a4633888c817b016c19980bd069e38147098af51c52069c1cf8fd90cf902f6933829709f63b7c05e81a713610cce02d9267066638147098e2d204a38a2199c05b24ce26aa05ecb21161e02f45834305860a47d42ca4305855210241828ced19fe33c4630843d014e420c49843058552102418292ab0e9e129c8c4805b04920ccc68f84b5056a343225ac43d2032342a199c3331a31129e0538d2108fb3c9c21b862904b202fa204cd0f1a4e31cc0539189255634046989019087a097c6a243bba556498a1cdc0a71a350aa6154806486a710242648d928553009c0028323055103361a991c702f60074066846f0ab90d7e476859885530aa40eac4cf11e9055e23680f1a1223c52040c2271295019603280811a3639b46d98c371bf6089c14c821f0d621aec77e813913a605848118e66810301940408dbf255636c42448c0d19e2364411380f100b61764236892b0d7210443368da11e2a047456d40f1810201949558db1181a36fc94b81431b4102069558065250202040788c1f186a0a644da40f181024aac03292811a3e055c02d816d01e21ccc78886bb082211b46f5811d15cd055e04092ab00ca4a0468f8ef11bf24a5c0a18dea81034aac03292811a3e310c8258e0480cb4aac040815700b607540328cf51b8230446e98d9508da1ae476f84f123ea373a032d2ab03aa020403243459db613c2132c6b51e4a17d20eac0812556055c02d826503aa47d4156848d07360d147728c14868b0c2435c846d24323662184cedf0e12468476642ad9b964a846f2426582ae47d4955808102ae09140ea805b095612d4132848d053a22348e082ac85f7129c33242ad855a405c61042ad891a03c40c9904b15d109968e08e13209631320ead1f5014d055e95582fb24c6055c67a85af1821055e955808105f6019602d92630956055c0ea82652312408c0b082ad053a123c032830921c62aba184c48f049203c48788aea855b09241af8e1a84cb0c2414e848f00ca099462880f1162501960c9802101062234032891505590c267558c531c360a5c113896684cb0e7c1324157a556020425580a70e9e2fdc8c4824918d234dc14e82451a0e223490781930d72055c56342fb81024aac17d830900b60eec8c4847d068a30646f485492096367223ecdc91b963fec2ab43bb87763ae41c88de303fa37a21ddcdc91b9649942ab4345887a1d1c38586bb04921cbc60d81fb1b3d0c2617d8081014e318467f8d01231210f4124893119d90bee9558081068a0bec8c4902300b609240b091cb0612132470885571c250c2614b82210d721c2423e843d238a04a462642fb896a0bec8e0805a85f7330417d83091c223834709829d250d0bee14b84fb1e961c241dd8e9b1d42312c11382fb13a50eee21e91c51d3a31342f18227023a120c587434581024aac05391890492016c1998429068a34342ab8d0e868b1d8c1a29018866734146988d2f02fb10f44984081a55602048fa8332810305f42e192ab0b7a009c0fa82a908f6133c05f8249010249ac6088b331b2902061dd8081182a306c0868c188103020426981fb0d721c2487791e3087a36b2269cd99021a3672040cde91b3e02046d743bb9b92303c6c98da3010310f4040439ba4ca303c8258d9282fb17040be41d5988a412c703417d83aa4aac25a85c3004e07d41cd817d055211ec77284d30b460a641dd42a9804e0aa47b4417d804e0e6c043817d20e226040de80ed08f60eec7f18ee51c2d0eee7728eaa87373a247458c451c0e089c14c896683ab4aac0ea8333a522009c12f8ea704ce23b42e4844d00e60eec1ed84a31322166a0ead2ab096a170c0138333010f07540434333804e07d44cd85b7037a140c1cd80bf02ba172419945b79336056c2db815e8bc73a447508e41189a10f406245dba0962ab215ac489241e3e1435c83450569171604180168a070924076847b0b8a140c87885db03fa)) (q (ReplayFast.packedGroup 6 0x1240348033064a01dc0ef9189204605dc7d5824902c204a44b08223188e03167da85fb088101de0248069245201240348dc300661cb4767832500ee016c14b8fe9010f064c58540778e660c94231904b097e064c556406d809234ac034c919006501269558e0b25563fec6e190171d3100de22b8033806e385401b8dcd00d2012401b92ab00ee153401980870bae26ac036805a810f450c8114077a55600dc7434069806e34ca02ec4bf06b1012601b8e15006e4aac73292290092373474380330e5a3b3c376805d1d4a390c02d90cf014a3dec1c18a33162101767528e43014a01dc58840499b9a0164296922902863f4402d4037806e4aac01980491bfe382c02e8d9680cb438c576405d8a9a408c0b08d0b2382438c64e806d15d9012601b92ab1c16012402d8dff2542388a024c0371bfe00dc9558e0b2452050c711826b1be100de01b92ab0092016c02e91890492396468f8db70a9a0a5c1e8870d004229aa02ec05b2452396468f805d1b6e122c02c829709f638cc92f866d1dbe1c2406d80dd129a1d1c1fb91e30972132c1c28a7108a6048202ec11d14de36dc2458d1f052e13ec71e866d0e12088c113874707ee0bbc61d4049806e00cc024902302c2462412481df1f56009c03882110b42039402e8d1f025230ea02ed02303be009c03882111f5604046bb831e809300dc95592291cb236dc68f8e77244e486482589a924a612fc3848c3b051a088c1bc8afe806f00dc9558033009247d48c4824900ba016c03291cb1bba10f406f85be80cb017402d91890492370c14b8e97044210f47c6405da04605848c4824903be3eac01380711ff208441ce85a101da039423d805d0252003c6bb81d7020202e479d84371d8d017601381df1f56408c03882110b4203948c480ed02c209248388d77223217fc2fd81d712c204041698229054225f2024d2ab00660194024805d00b6370c2458ee51bb1017691484fb0e12097c13384e3086e3fbc02e404980ca4aac914804900b6370c2458fe71dca378a024c065255648a40198069009101de26e802713361cec35f406989f63b7c6ec80271d8611ec043805c80933c1477681431b92368c8898411080e0124607405d80ba3da2032d2ab245200dc0198065021a4a4426e806901060d7c18982a304a901a6914807700d2050c13d825f04ce404c21b81a70b4a2be40628b1680d341c44c08069037a09243998ef90c7608a42cf8b1a80ef09ec75382cf0bb50196955922900ca016c8e0922a80cb01dc9559229006e050c032813d1d2e3adc1358e4c827b412c7f3847b20fe311c618826b18ad01960a1922909f63b7c09e80651d6e2c747268387219d01960a187291db201947578b1901c63922032c7291dfa10f40a192a900ca15c4618413d8e6612fc5854077a55648a403b805b010b0a5c7a540779302092403b8f4b051a3da423d8fe71dca3ada03bce971fce3bbc23d828d1ed100de67c80a7255600cc03b92a5006e0214086c9ab00b5021626e80331aee077c7d581d70642142c28080030c36462412490230b4201b47fc8f69036a01c407283b108f617ec007810121563d5405c82a108ce10dc4e68f0f109606444164037a54a186c8c48249000a049c010805b052e088435c866d1dbe1c34695848b20320dbc06d843d006e2b3203bd073014d01b60ef8fab1aee0212014c499005101ae21e85be80cb089c09d81a715f101764cd85a0806701ac15480332556016c03283bb0956091402e810d032601b403b813c821b408c0b09189049204340b68d951b820a6c2478265044105b62708b10821b374c58a869f1c35017612283bb095601740c9806d021a04f66ca8dc10536123c446410d895601de14e888d202e0d3a036cdd31356386a02ec07700ba36cc72a8afd0bb205b492f405d80ee01b402e8add1b9e02946e0407780da01dc6d28d9505363bec00f8dd080ef399402ec05d16120d14589406d9cda374c58a8eab1d16386c155839f052e3ab403b8387003e3912035c2a900664aac02d84ab07361d3c9349189049234dc67a829d1a0e0914446870d0326175a019c2a9255612ac0198065012a01b42aa81df2312091402d8249060a0434940816d0bb222344e78193027a01ac6d88d9115b608843ad92da80d706940358ae6821b0c1495582a900da016c81181612312092412284ab021a47d4246817d0326223414e829b1b3a03ec6c9417d82fa03ec18486b903a2492c6ce41d18a920ad41e98af282fb07446c9817d1b9107462a5829d0aae0c5c586410da5560aa402d8e991ff64702036c2a9255612ac019824500da04340b6805b0bb2223409e819303a236c42488ada83a30694573921516010696228925f1bf104f67308dbf24be064c583410d806601b49559267055209142558065034a016c13d8557021a37241358de2821b123414e888d0326155c08691c11d3604f458641a580664aac93382a900b60ab40d2826b1356384a0d2d1c11d3901b6154806c827b069c95940bd85323fa2036c0a71a063194690921519e100ce05e82a900ca0c1495584ab00b2052c1228333006615540ef918900b60924036813d1b22364c1a986650722367209ec48d053624c485389cf09960ba40e985370d5d01b6955805b091a408c0b091890492077c2aa8245012a152c14e89cf00d601b409e831715cd) (ReplayFast.packedGroup 6 0x92401f8e590a9a3d2c149828f029638cc73c8a71081e08a4808895912c206843a586cb04e6165a02fc013000236dc02f80670a4a029695e8e6480cf000472c405f800236dc0098e590156017c033805b0a9a02947198d7709f60206384899b03ae0c54081869d08f60fdc0408c3b080e3d12052c54d1c6639bc73c8229081e10744a78e7b0d621c0405240678916019a02fce33025a016c73b805f09e6067c1b58383223e30ea055cdb70002004c06f8e59015607cc4d38e7881bf04b405540c58546075a055c12f00b5004e6db800100262bfc0d392b52036089c1118e591c66017420390a3187502962c382c50b9d004e6db801303e602940558b00814b07cc2868e76802736dc000801300b60294581822908be2bea055ca6f00bd02960d380a504524ad480d40a5834e3974071854d1cfe3ac480d9013187e088c4cd8259018e075c08080aa80270c84068802d258500065d68d1f1b6e000400980a50ca23992052c3230aa63e9c2c1811b14d6399424d80d707560494302828d23aa30ea009c0011b6e0294026801302fe26048388249018a1cf42899178818b013473485a915f9004e009851d0375004e02685531cd212cc57e81a70a1a16a478180c504920a3414b899502be32cc6bb801303ad02960008db706464b0c015804d014a037c0858e69024232ca085c60309360adc06b40a58a8e485408540019b6e154c19181290b063e9c0268001014a046c6bb813d038a32da09eca6b052e3bfc0ca8223044e043461d8709019a031c0eb80b101560c5420382cd21361fe2052cdb7025a154c0528cb6827316b415084710bd20a1c0ac830d063207a2096c297253a445c73b4129809a36dc19192c3005632dc73c8121852e29bc781410d834e1a3c35286b923fa065c11081610435042e55d85231975038e2868b0281bf39fc65c90e5160103562a38bce818b07141738cc6814b128490b802b257d026e2088e6680f708a42c6802f018e0d34892816102f604e44b0852b0d1e0924203870920ce3e22036c23922950046063899b002101a623d8ee880cb00cc0068049a55601ea01bd1f5001b00346ff800d1b2e00cc1928193001a012401b854d00ca408c30181611a16438c0ca4065806e00cc1928193001a012405380690a9a0192034c54d0e661a44473858b0d0a388c7128f651dca026c613406595da388c0528df0801b0194024803706ca00cc192800d03be462481186031f5609240b0819320e201a402d806d025203546068961044608a40628dba81ab153406f406da44633c2006c065006600dc1b2832500b2064c098805b00da36dc192819300b2052c2a682971e0a1ccc7688eef1dda18ec172821f03363fa411281a113f227d4582824d001a1b1a036c14b19e2349451d8a391a422b142a682971da23bbc959800d0396070c12681a90d8d019601980490b1600dc192806503be46248118603049205840c9907100d201b409480d50a9a06544b08223045210840718da706960e1c338810b0a39038e0f9898681ab180c036812906ca016c06f8ef90452088c83887330d22162c09b80e3021636ac06a8ae282173eac06285a481c717b422c853881bf0a5c1db870c80db0fbc838836500b626ac67b8ac100da0bf4677406d83e611642664065809200dc0198325032604c4032921b06ca016c053806d0e6613ec348863b0db2037c6eb8ae101c636a447384591bc230540fc8f6481bf0a5c7f48b1880db162c83882ff130206f412486f315c203546d4406586ca00cc098805b064a029c2c585451dca3c1427d847b0cb63bb436f9081080610dc233840720c60d2403280df120a01b4044c9490112257206fc8e71e5211e2032c5451355012601b836500920d4c019832500ca340c6c88e0507be438c0b080df2046380206fc3b90262325a032c03706ca01241a98033064a043406f902302c2064c0328d9681bf043406f803706ca01241a98033064a01a402d81930e6613ec31d86d91dbe04f4085812109e238846fb80e315e9042e1b2810b025904f66cf84f11b3104b61b2805b025a38a42da8aee825b0d9402d84f115ea38ac2418459045a25b2090ce1f15de038c6f9410d8092342a06fc037009200cc06f8d0320e60d946c88353064a38044e984bf07bd037e839803706ca01241a980df00d2016c24787331dca18ec2bc8d9881bf00cc024803706ca0d4c1928e2903260bfc57a80a51bed012606f80492312092401b836500d2016c7fd92611ddd037e01b854d06ca01a408640dd873a3cd203bc3891f6901b660580a503262a92024c03706ca01a402d8077009236fc6dc85d9090d012603b8033006e0d94024806900b6037419281931d7213ec76f83650216037c03640dd9d721cb437680dd01bf13c46ec40dda4b6379a043c3250b0a144408d4077806e0d94034805b1d7226aa036ceb91bca2b940528dae809300dc21483650b2a4624124804900d304c4019404980b648e47774037806e382c034902302c246241248049025a01b401980692312092401b8cf3254a26ac777805b051a127c7b44069809200dc0348e0b045200cc1928e931b86120c043406d809200dc03691890492382c7fd910b1a6243c4679406d809200dc0348e0b24ce1ccc35d8e991b860a6477b4049809200dc74a4069814e3462024c06d00ee01240348e0a80ef)))) (q (q (q (ReplayFast.packedGroup 6 0x377c71380e1000e33640938bd2804701ec190853f1a86008c03d8321024e1d3c08b832100f6049c02d8a411a6633e46958d3f053a1cb44998fd70fba3b44334840d081614ba092c149234610fc2e980ea8243410c66041178642158201ac111006a1bfa088c38f006a286a086c00b1cc1042e28d858e81c3146c79840cd819a13a206fc91b0001035647c800080cb0194000400d801a0002066c187045d03160998000806700cc0004031864200c2043c519079501ee03d8b5c80bb101c02e407f8912188203dc0070002339a03bca6f082d01d6213807f09ed018e40f860c800303840008b5c80bb0a5c06d92ad043d00969528cf8804710a4263854b1a61004e2f483cc802300942a981f706fe0e041d98716800303845ca80e1002200040098023257a044449a872d0e663b3c348813702c2056c0de805d01ea2e0202ecbbf16f61184548402380b624d44d58b808027008c00080e1002201ec0268111009a24a42a88733209601743488585010e04dc0b084e5002501760e2815e804701340708111096204ba000c10b000203840088023022e0174301894500c64af48698111080e2e048098249202224dc176406381c2004402e805b170225144d5405d809a126c298811117022d2414b8f031dfe2f441138fb5165d008e00880e100f6008c95e853121a6101c5d189a517722e0402e8a968047004407080010046016c4d289ab02ae018c5c1807716f5018e4d5812c8047000403d80e100222e8c06a9179009a008c8d589808047154c2c5917901ae06ec24d83250046018c2e583b72025018e1e7812502bd008e06b8407126e2dfa008c0e1172a037c08b80e100020044090802300c612c449a904b1302092403a80c508ea0ad47a58bdb051a3f9c399847b097e1d9454f40c596f62e2407d8b8680eb2c9459582b51669008e25889352096008c13d8935018a2c92011c4b1126a412c03a873324a612fc111802302c6031680b8b348023000403d80e1022e037c00884b1178225140628063130209240bc904b165e03343998f0524a63bbc25f87070ea2088c146837900d62a72066cb8722263f9c92d840708f62e14119869c818b251409e80cd018a186c03a87331e0a494c25f870704460de401140c5854a0312011c72b0dba2a545488023153901d639586dd16f62dfc5c3802384ea3f9a008c0df022e0384000801109622f040bd807502f64a640be827b02f605fc399929902fa3c14383810d24a612fc111802302da09ac54840238046048c88d83792232142c30c813880272cd459280671505004606f811701c20004258801317862ed42a2839f21ea3b94549847b20962cb43b282a3002101d682584c102f9004e00080e1022e037c25889a500ea412c929801302f901d64d287330d22044494c9283027601d40be417f934a2e0c1358b7a82fb2694595826b166104364d2925b17aa09ac5de40df81c22e540708001021a037c090cbc708aa2df206fc0df00b6037c49a817c81bf013406f8b3b150a11845a740df809a24a482589ab01be09ec59240df97122a2c5c3848d0536037c21e8f0f0a0a2c92086c11701c20004086805b02422ed49118b7c824300040708117021a016c4a28120821b2d24026817f1f4e04445c082971dfe2f2454b8223044e0d2c0868b2f0db2031c27a417f809a04445c082971e062f420becf050e0e3bb48e08bbf08da0ebc8d68075165505ee1e0928b0a862eea0b6cb8317ae019c54c4121a3822ee208bc07b01c22e8a03dc07b021703845ca40e3a2f2135c1f9407b81c201ec0718117257a0d944a2816c81c701ec473807b01c2042c071411781c6038403d8321024205ec95e81c525862a445de8b7b0452069c08b863682f701ec07080e3021604860908bb88217057c4a2810b125105b647381110e523bf409d829f12a9038e0b680e100f6239c071416d81c201ec0b692bd038a239c5488b7b17760a445de416d80f6239c07080d502bf496c5a68157a4b626ac5c240d581aa2e02090c5170b0a048203dc07b01c2055c4a1904b24b6494c111816d202e2f440f9815f166905b65c28b2502bf031c21580b082af000403d80e102ae267c7828eed0e523bf428b895117a1055e0ab839f179d055e4cf872d0dda0c741c1833d01c610ac09ed04b165d038e4cf925b17a101ee03d80e1038a2ee203dc0e100f601345dc407b81c22f04070813d1692044400080e300f60a5c4d58f03125207cc5e8407b803e01ea071c157052e038c77f415795162c9411380df12b22e2438581f30c362e148358b86827b038409e407b951601ec5c2413d822204be5a48bcf25662e02096d04b164904a632486e882430c8c080c551023502f62a580bc81c7089c59740e1801200060008dfe80bf3bb402f40df891a0a6c0ab40ab864a36ec052cfb5084a03847a2408588463ca427f833c81030e4c24e8419071617441bd4001800236dc22a8e7c80cf152c76580bc80bf1c1c14d91c5066a0882009c22302c500066ff8d1f175a019c02f8013000236dc72c8081014a016a040c54d0109019e02f80131b6e000405580671302092483881bd0de6016c09180df05fe15344c0824920e206f4379805b05e2266471980810d4a1ae40cc81fb033e30ec1cb911e81bf41c44c082f1133207a4046820323621aa2055c05f0a3e36dc00082ff1302) (ReplayFast.packedGroup 6 0x1a431d81411c2a3c143b4866b0a020a6403090f11fc60274127824b037e123c06d87190be5050670d8ccb052e1a9c0c98bc6821b14047038e8b00c2064c5da405d802201fc7fd80f7021a0174008801f1e0a01a43b48141091218c42fa41419e0a1c1c75e912719b10176090810d002201fc7fd80f7005e04cc00f8f050e661cb43b4863b0dda01a4633852903360dc476e819d078e06fc0d585f300ba37da034c17f028201a202ecf051dda19ac6338caf00ba3c42086c121002201fc28080f7021a3a7c707806103262ef2086c01100fe3fec782870701ee04840b6840f021a46b4660907f1c1611ec0af417fa23624bc239842c82db1404008801f1bda39040308193174101fe0b6807f1c2905b6090816d0532152c0bdcf050e663bb431d8fbe80d341fc034911e80ff01fc090816d02f624b42758e2482fb152c91d417b9d2a01fc090816d081e382c2a584fb0e1243c419a83f482db05b4008800b1cd905b609080f700fe05b40088ebd0a9a004439687331d9e1aec0bd819b033e0524111821f1c4d05ee0088e27051a153420780111e2211ec3b2863e82db0044086412180fe055c6e680111ff604846e141578022377a090c4891e36376a089c00b1c7503de00880f71ff604840ab8085032a145408984fb0db24644751834b1cc9044e089801109f61b64005832f081e3a0a0abce87026613ec36c91f70266448c8b9834b1cb1048600f801101ee04847fd81571c86004400f8e4f091204cc00f8f05057645140afc29914b9055e0998e3e8243369c6e68dc3010a044c6ef40cf870e033a07bc1210016380c005812100fe37ec6fc8ae700220d4c07b412180fe0044005815f02da04842758eac8243004472e8157070e05ec14c848902423b8429086ee82f70044741416d80fe002c0af816d002205e62758e6c82db0044940836721ed058e0038ba882bf36ec6d98011081e36c40af893315c9057e008838d091236fa0abc4eb164501fe00f800b1bd6002c00f8e3702ae007c718801f00220b1c0ad829900fe007c717415b803e004471d4157803e368209ec1d51ed1022636c8edf02590046008808912320cfa09cc00b01c10226044800b0022007c0618325000e064c5d640c381c2396471980850b16030a096c387211e0c42044c0890c060042044c609001603340088e5b0b160c9400384fb0db204b45c68df907be46441a485c7011104b60088e5b208632dc09882b88237049c5d74111864a049c5d44107800e07045c840cf8c921ca2008c011075102161c38194806b06b40a24013838207140114011806a033c2c185190dca3e0c11d820b001602140708a5b03b2086400881b70626004a042c0cf0a3208ec372819f001636dc82187330c760ae40cd8085196d033e01a801f019e002c73d8e6504a238cc7378e7906ce0af207fc1c111b902161468084819f002c067861b14b5033e30d80cf00160cfc6db80ff0a02064a07fd043196e03fc01080e50b4e039a067c33f0382007c0058db70e523b6419f8e331cca39640678aff0a020e1c917832f081e049c65d40cf9b6e410c71987291db21cb43768cb71cb22bfc188838708f60cbc7b4840f051a3b1473f4035806a06247c140a383c201c2042c02701ca0ed421f40358a2a00d42a7833f010a0c8c15f85ff0235021601a800b0c36038473d8251010a3be201ac33f0016028c01a8e670392151c399863b0382395485980f4806b070406781071cfe396c28a90f71e36410c21b847b006a32e2083d0b3082d033e00f8e350a8e072428a818921523db2066c01f1c65028e005833f1b6636ec6dc80a3038236c2051c01f1b42151487b8f1b086e11ec2458c89006b009c01a80b8810b088c34b40359ed2039c15280a3019900a60e28b40803f007c03e802911b6146c29d40298052002c1be801e8053002c01a8029064214fc91940358052002c04280350a9a364201ac035010a00a428d800b0642049c6fd810f192d0216014800b1bf100d61b98029867e007c04280290069021619f8321024e146c00580e1019e410c0428cc4819f146c06740e1a56a36da067c3211b6636c4087806e810b050c070406f824e3222014c4ed005100d628d8034803f0c8400f804583260cfa011d0432469007e011801f08460cec8f783e30732008c00f851b23de04442248138803f008c0838423003e0d5c3ac84ff00dd007e01188f5020e007c04283fd00dd007e011801f019e108c1908005008a3d12067c423025a0e6404280cf066d04b61cc8610803f04b40a5804d003d04e621181390bee0ffc1ad856e82730d5c1c78336825b008c2119068821700245ca404180162c1a011c10b0045007e02081c5003d01060e081c5018e0d52011c2e30c1201047fd8023064204b4751816721c6001c5888193178104b60118ffb00820c840968e8d07b2001c5858193177104b67fd802300820c8409683d9000e002c09bc3e5175904b61908eb31cde1f741d080051792009c0c98ccd07a62c5a03acdff175a018473e404180820d747bf8fc300ea0f9c4ae4041864201040024117801236da085c2e31ff6045c096851b0642042a070ce59196e03846ff412f801639f2090c4892005042e093810b1b9a38548218cc482170c84093851b0216163c6e1410b8a36042c0908e0a825b49540858302822f3fec1908ea91d32)) (q (ReplayFast.packedGroup 6 0x1cc5068ffe814313ec36c89c6813b2e445c687971715026e0378519035a48fc01e4095864614640804085835a130c0f2407f9efa15ec76e406f830a08c201cc51b0109004601c806f009a0042037c039000e07045ca404585a601fa01cc609065200e40378501008901be1d480390a9a001c821800b00de0a3465b8bad01063da406e913080ff008480f4079853201be2a6817a80d314540c1827f0aea19d429e405f801648da021c00b251901062a58e7c807b0c7c0d684c2807300441d4402783121e6c8584011801600446db4023902221e40a6884a80272d245979089246100461718011027200e2008c013000e1404008812712890046009851b0022009c011403b97922e8c4ce9230807348bc138402789d6146c27f84fb00161b6476f8e5901862c1c0968e3a804714040ca800700160014013809d173d004e00580110026008c01e8039038a151c1908cb7187639dc14b80070076136c3348e7b0d6a424a01ec139007100ee57f8bad1cee0b0c78a4039801600e48218cb68073004c005800721422eb2011c0230053152c09740238016008c2759043197d008e00380230016010a011c1430027002c008805f00262bdc61780230a8e153471a8e2f0646136c71c8007173e1aac15f8ca708f60a5c07890928047004c02f80232086329a011c011000e2e7c014819f0072470c01182a50446051c8c686b68073009c151803a8053009c8c78145029206042d091c305a60392011c011000e425c71e8b9f051a16e2009c00b0026008c2a68afb000e0704547402380222aac0039043151e2aec098802715fa10447908f110daa10dc23d8349017202fc7d980c901d9004e02f8013064a162c1f8858b000e00a401e8baf23ca1b6476f8039004500f60988457000e48bc192807923ca1b6476f80688053001c2c580290e5a13ec01186ed0db200e6298812d022100a609882eb0b1648bc660872d09f61bb436c812c8027001c014807f0026004404e910f051a0a5c149828f0072395461a8cc108220f5201cc3870072088c39984fb1fbe3b747be8ef90c761b64262847b095a092c0a9832b01ea0f2422d81a31ed228b451786d0807300440a4819f082e3df404d8c3c8053017c014800700820382014c00702f60a5c01c81c1005100e614b828d0022027430d80a104a21cac77c874d044601bc0a4819f0072330404a802700770b5c07240398e66192c01c84fb1dbe1b641c38fdf23220c447be803d00760f5c262845b095a345c82640a19cd631041368e5e813b001c92a816304da2ca204ad1c3198101fe2a38e5b03822eba02fc05f001613ac050854d000e48bc5d98131197d017e04a90bf012a002c0088afd160e2aac14c800708222a3c0be81c115762bec013805f1f6201fa04ac095001613ac71d40958022025400584eb01420e1c04e40a19cc20704946409d8a9a13ac88e8c42812b002c0bc408581c6035a03cc11b197101d6015849d024a17c485583fb01d501be3198a7504a216ea02fc223043e3c4c35c847b0cba028407780e6808307045d640118022002c066401180be0104008832503260dca008c05f00820044037800b1c0a2b9c64b8007171a115c2488df880df017c020813106e5017e0208325002201bc02f8193001601d202fc01100be01e47fd84ff00de01040058e5909f6021436c8edf025a2c1c0308fd7151e04c455d40798022010402f800b250201bc2be80410022410c04a81310bb201e204ac00700222ecc07e8bb080df01bc0058041064a064c46e406f80be01041928011001636fc56d8db1070e3f5c03788dc80bf0134020805f003e052c20c851509fe031c272857d027e06146b4830b04c23db202fc00b012a00440e081c500bd025600580fe80f33c2c65e4069991233040968aba80bf008c2a5928c80bb0c942c48078808713ac5d940418086010408380410086004402e81c1000e13ac5e3405d8082070493d804380ba08ec372804106460014015804280bb004400f860900ba017c2a5811280bf007c02e805f008207044d0405f80ba182402083230022007c0e08005005614a47828ed1038e2e9c02f8b3e80bb182402e854b002204ba02ec0410c1201740e08323002200140158f050e661c1c31d8069081e001c5ce91ad167901a67158b9909ce328202ec04103820c8c0088005018e00ac02e90f7086e02e202ecf05000e2f6402f8b4c808301a470a809500d2004402e86e500823fec28c819f20861ccc31d819b051a0ed446f40959b9a01a6008805d0dca01047fd819f013a1ccc31d819b051a0ed4318404180820c0402e80110082498c372819f00d2142404a406980220104931806900ba1b940cf823b003e2b740678da4812b0044020926300d20174372819f0476007c72280cf16290106034809d00ba1b940cf80410912036c03f809500162b9a04ac54d0dca067c11d809481b7010402e8069013a1b940cf801f00fe4302020c05d00d2027400880db00821534372819f0476033a06dc00b02b50276034805d02ae08ec0844095a5b60e1c094407f8a9a1422034c06900ba1b940cf801100fe152c0038295171e1ccc31d8fa103363304146813c80ff017428c823b00d200447098007177e01fc09e86c51ed901fe6608ffb208501a60058db080bb048400880f700fe3fec02e810d0a0200bc00f80950e66) (ReplayFast.packedGroup 6 0x17c8dc80bb08620276084826080bf000c08a80728047008c070805f000e0c941918b8f171a2e445ce80fb1735017e0038023143a009419280231e0a1c1c02f80c7064609447858ef9044624bc058805b080e23d414b84371389017e02f8007173600941928321013a2c9a02fc05f00f502d61928321085d021e19280ff018e021c47a80b5016e46cc13c8019011a063a05ac32501fe46e44718019016202347a44087818e0c842b1801d08d202e2011c02306160c3412e80871eda08f2043c02304ba021c19280ff00460c3418780b5031e0c84285850101ba045a05ac0230616038405a861723a102d6011825d010f046c19283210a16031c058863d0859008e04380b513d6008c0438101022d02d60118087016a045a089c3250642000c19191d1042a0b6c4c540b5820202d485c831e816b0c840018323020a013c05a80548203031c8a5831f04ae048414540238046044c080811680bf009402f4117804a0ea403d805f82a2017a080c32106461c8c88f80b5811e0e5a025c50b0a0216c416a85aa8047021c08080e1064a03fc190804b025204b4223812f0192031c05a818f0866008c4c18117075104be19280ff0642157405b8257031d04b605c832301c20c94255805b00f60324063831f1e8e0b5c1658485000e2552094c19f010e04a418f82d705962702094c3210a16095c06481210b9a111c2ae8161004a1a1c03d404b810e012c094831e8097021c096804b011e038419280ff0642142c280831305a20b640c791530b664b5c12d85630361044e070866f022504b619280ff0642000c094831f031e264400b83ed003504a612b8a1e810f038419283210a16140418a8319011a04b4094820b002e006c063823d010e466a094c08d02021604097818b0252006a097c08d0006014c027812d06320c5407083250642142c28085eb0032031c11e842f1f9a16ca096c08d0202038419080030a0e0c8c096820b0426014c1cb84ef07b615ac316412d862a023400b8319018e08fc08dc321064a10cc03d811b06420c94005834282530c840018323042e014c1f4839682030c840018323025202341018205003604040294129864a03fc0f141258642000c0468203003617ac029412186420a1c14485e10bbe157208bc323022e016a08dc97310c5045e14b811386460c942558245123a2232088c869102604d4419410980060422086c025238104261788070820f0c9419181eb14c2211a080c3e3072d03fe28089e1006503de0128ec8808335dc02040f5804a1ca2074c02509f5035e012815081ab067c817409f80222db404f8175004a2e340088b6d0102004c4738b8b173a161428c8b931e0a0d2c3b486d5080e462c9748401012e11ec91e81ff172d027e012801300222db404088e70b0a146404f8b4f167e2d0406a8b471e0a0d2c3b486d5080e462c9748401012e11ec91e81ff16950356008817516d9027e01280130a32027c8218b88813f00940088b6d0a320a6c7828eed043e088c0604081892e278203ac8e71276020403a4057804a1a5c8588223033e1c72009c0e1002600045b64013802603845b640138026278200ac32511b6239c002809f01aa0e5437f83eb00ae06bc06b809f072a1bfc8d18745002a159206bd0b90481015e81c918f08fe015a06ac09f09de239c46d8603005a127c06a903907f642ac07440d59e9e18ba009c51b01aa05cc0b58515026600942c587330d762e04272801317290356816851901aa0cc418382f503d205bc103845d205e005c32a90d301ae00b206ac1732062146428d858b02ba035489280f701e3124c05a898e81c3004428740c182e6051a04fc949088a03c204bd0311aee0c7c1298d7702de0572043c46f085d00de01b800080d70a041428146807300e448c80008083146481e8237006900fe2228c54807700246ab4029848600cc2e2801700f63f4c03e8c0310c61ebc3e5822b012e2ff2012c03b002200a4171807d004900a60148609007500a6014803b81ea038401d92ab1252045c004804080771504070832301ea03fc00080870ee21554062836502e605d44f0864f205a40c43a4815d1aee187c22e8249007e01340e280d50ab203dc18f80c1056202d48bc861b0866032c04f902f05ae0b64165860508f60dd41bb8209007613dc4a984bd078a104c08083f700d61c0c3808e7b1c661d3476c85bf0b760cb421c843b0e361b3437086f906a20e9c29389b28203385420a8ed7198901ae1fb87030e9a04040358e4c82031c0476c81010012248a080c32d1f0e0d044f2409f8a82088c16482d50c0a11ec01d821d1c2a451410783f70e02196476c809f065a307c1a58c2480771ae4384803b1cca1674719403b8d721c24359874d007601ac1fb8ebb081e393201dc6d9189e002401d408781ea03fc00080e101fa00040b9802b020240b40ae8331054e3a9c043410193c2000207fc0e1255603d207ec45d13c1038607a8065245203847ca8009128903de81681dd02e63e540eb8235205e06b40dc40f59aa215340778d7281e3162c20d840081df35b40e080e28043020c01082c081cf00cc66f40e58022347403e8e7481c700245b640dd8432158a06dc4eb0751033e5b680091ad90336010808305be01c4061c021019a030c7ff904f11de0e5a061c2050185033610180c3810600840f2830b0366))) (q (q (ReplayFast.packedGroup 6 0x4400480b6808302640648041002249c42c280f300b23602020c8e701ea004407b8591013e01046b040f78a32004447381ed1ac903d628c816b03da004409880ce81e7352c1e18ad481db003c56740eba54e36da06ec00f15a503661468028815b09440564043801e010a069c493131d017e245805e819b000c93840cb801e49c204bc403080a107c4ed403d870e1b6476f9191068200f203ac41900e9009e28a802680d30c64034406180c20ea203dc07b075102060408000808703840214037812e00da064c0111ae5030e19280fe80470a5c01140bb815e352205bc06b18f102d609580f4816300446b64073845201ca057c8e71b0d02b611380508153067c07b40a39ace120c6a440a181d23b7c36f8ee5219e11ec1c183390692431c831409d881e014a04dcd6d012604340048d6518fe050c5b64025804a12a2049c0250141024601289d080ff009403f408f804a3baa046c0250e39022e012810e810f00940484085804a26aa041c025135101ee012815480e700940b24071804a09d2037c025253101b6012928280d70094821405f804a3c6a02cc0251ee101560128f7a80a700947be4051804a3be2027c0251df5012e0128f04808f00943964045804a3f1201ec02506d900d60128198805300947774023804a0672010c9691aa10076012910a8007000c091401b804a1cca00cc025096d005e004859116d9003e0c980038a020c8419280ff002e04cc0088003061a098c0c2806b213e463c037918d0b8a10cc601828302e2212c3d78811118207c4232816921d21a6a001c501002e004419280ff0642000c00c801b013600d40d6803d003a00840c48149056608d42ea82d30bca10cc601804f1096221c41688c1001e0b840f7856d0f5d006e00c8325008d006600180190106006c0518021802e14040d6803d008a052200dc0190106000c03882f50a02005c19280ff0109006600b8011064a03fc1918b6d0032006c0f581e70162041c42380bb019a1ecc6a981cd1b19006e00c83250646189400e82470035007600b8501035a461401e401b8032005c008832501fe140400183230c4a026c0d6803d029208d416980868033186c00b832501fe0c8c00880fb16d9005e01180c3002e188c00c808f18b10066011801b04ae008c061801b0242006400e80170c46142c21a85cc8037006400e8017011a030c01186230c4a000c18f801b00da04148a580ad1e8e034c02a401b8046030c3128017011a0c7c00c801d011e188c19080030036090c02f80d30126096c025401b8046030c3128017011a0c7c00c801d011e141c02880530ad6186c039805900f6008419280ff0642000c191801b0222015416c857f06c2474405a8c0310c622bc3b683a10139006e08189070151006600b808d011e030c283805100a615ac01186230c361894010832501fe0c84001832300320634299831f09460e5c00d805f0116040c4838c7b022600a2045c3250a161404001832300aa454c35b8087805203ac63d405fa3e6460a00dc003020a452c27c80548033030c283805100a615ac19280ff0eea26f200bc0c30a0e0144029856b00460c9407f83210a16006c1f4805f0032005c1b1825b137a11a413c85cc8037030c283805100a615ac0118625064a03fc190800306464814252801b063e063c4c88573072d017e061850700a2014c2b580230c4611dc30e40538186008c311862500e6016419280ff0006078c102820300be023400d805308ee159a039c05100420c9407f800300e62db2011c05102020c94011804785e6022c05f80cb1f9d008e02380b701ba0144061832501fe141c0f1856b0046023c0574047816e037419280ff0efd008e05b832501fe0324276862b0196021c03d8321003a096c8a880470045032619283211f9e03641b184310192007206ec05101860c840018507064603742b589ed0aee0e5a06ec05f040a032c09240b7864a02dc06580c91f9e036417980be81b30c947e780ff01e502de045808700f60c9407f80b70172098413e827722aa0634011408b85e602da043c0510186141c063808700be15ac2ba808b05e63db2045c0c7064a022c00e83611f9e23d2045c325031a23d418f8fcf020a022a00cc0190a6a005a02fc32501fe0bd40f1808d023d014606c80dd00be46ec028405f81ba017c06582af0185037606e810901b203b4028c4d900060c8c1de80b907c20f6c02840ed80060c8c2268269077a0f841ed801900a301444c884ba80bf017c8dd80b881b30c8c06c808f011a020c1de84d709a203b4064811481db000c07640d981ba000c03880d881db03b405f40d98646036426c83bc81b3000c1ed83dd01b104461908323023103762b480c3864603740f5811106420c9407f80c282230c8c0f581098106000c03840dd80420c9407f8323020203745b64101800601ce041807281f707ac06ec1e70162211c00480cd877e35ba05dc1cf1ae902c60588d6b074635ba058c3a5074235d2054c325064612ac63d8110813b110c6ac4029864a0c8460184331175008e00e832506421404011843308de02a2011c017011e008419280ff0642142c28085b1180600a44318811026a20b2010c023064a03fc19080cd013a008c2c08020813b008c041832501fe017c06480cb013a0c940018073017e1354227405f81060c9407f85c52276) (ReplayFast.packedGroup 6 0x1400081330066002c00b401b8016001200bc0171ae6001419180090a7e009200bc017000235e200bc3650266001404d801700120434012805b001e050c569806f01222a8c23d8f6d1ed2092406c4017800a005c0868c76802f026c0018ad0800b006c00280171a3d001600f8db7000a053c0104005800a006c06d8042800b001400d40218002005c0198ad515b62b1403e8080802f005c058401f875a006a00ec00100664114124902d037a029200dcd6d002f0004019902d208a06f41248db71bfe00040528032802b000470a400d8a3202ca003c0011b990016003800f16f10006002833f000200346b64013813e3572006c00101c6001600280110a76003400080ea801b0034002800f09f90036006800500fa00040098e4f1cfa006c09882008027019c1d4400d800a239c00f8973001e0ea4008800d01ae179a006c3a900fa00340468ebc801b01cc1d4400580023574000801306ca003c0028ce700423544098805b001a0b9c057401380020102002c00f000a04c40064005800a0c9428d81270002027c6a8400d800235b456b8d65003631fa002cd5d000301240068175001a000400286030a36162c009817302ba00fc2b180f10ab900160068013000a193c4f0817309fe0574202809706d1001600a800d00020c940028017004600747ca802c8047005c000800d20623e5406380de802f0034009861502d609140068001006e06bc0118017205d008e0d78235020a0b7200ac00d092a00540b991090df500560068013002a13fc28d80b911ea034a00ec00d064a3cac00090310026049c0f6864f02e6037c27f80f102b9005e00689e1002e003409f815c802f0034009801509fe146c28a813f01e219042ae401593c20032009c0010b0a025401d4001802600ac05b80008027004c0248013000205d400640139b6e39dc1928013005e35b40038136802735b400880768003005c6db80170002239c6ff8e79002635b400880731a3d004e00b8dff00020c94024800d0a3601ac65b8075024e396400a80788003000400b8dfe8003005c6db801700260c94000819301d238cc57f84551cfa162c48c80891cb1004e00b8d6d002e00441be80110002005c009801d00f6013a00ec0111b7a00746784013889604c42ec8029049202fa000c017004e00e46db80471d9e004c07081cd004635b42c58325000238cc65b85311e5639641e18afe8073005c73b4027802e009c6dc8e81175e11540308d6e804f005c6db8e7d08d62eb200ac0390002146c0248014802f009c02b802700ba016400b8063174607341d282f880c700ac013864f0001009e01380550055009e00b8df1002e01640158065004e0a5c0988cac80bb01740058d8480bb388c02c805d00ca146c192806b00122f3c0938cd280bb005c724405980b2029c02e80090a3600441928dd91aa22e0409392ab191e370c2c980a11bbd017600b8da680b3005c6ea80590266019202cc059001602ea02ccda71aa2059c00f80b51825009e9008028804b03145b64017804e0c9400b8adf0326177200bc02700b2005c192802515da064c085402580b2009c1928025032606544f04025864a00240098a9717a601347958299177200945a440178022005c56b405980ca00ae005807f1ab9009e02c806500b2009c00d8e1d193a388c02e802b01f90176193893d01f2382a02cc00b004e3572020c4571ae5009e00d804100b217b402e8011004e31fa02ec0a7008e3b3c05e92a680b3010400d80590401010600d8065008201646478cd900d2162c1e18cc080b30164098805680b303a4004803d17a6115c74c404181d200f40208dc30012115c5c0404185321c94047822301a9009e0088d891aa201040088d51004e360402c90f107060e1c1248d730056018a013c0111aa20a646a8802f004e023a00dc083003601740058d890b1601a41e18d7281070174049858b01060a5c03480a28107024c03480830126162c02e80a38786382a041c08300b9024e02e801b01a218c40418e2680d3246402b405d8036377c00480131232024c6e1401b8922006a013c19f004242c4673401b80360ea47058d5d00124aac5ca401b8146006c22a8011005e35cc0208551015602b402e8069004d02b60088d8100b200241c1831b16d902ae28c806a808300446c2804108d62db200dc0a300ca002c00d8ce68147370c0518065254d028e0088d5100124aac5c0401d80963bb41288f07015a00742ec80ab181901ee06d8e8500f60392040c0db160d013e6708d2721d63492024c0490101006e14c804f1b0e006c392863b0012088c11380bd16da003c5518425214501fe02080e280ab193c032404180aa002c6b2800b064a01040538d510a36049c04f4055864a064c00581c11ae603a401e8ad9019641da020c1c1001604cc0328d7301e6011c76780f51b0e01fc04980a31a92089c0d38bff00aa010402d407f81e604cc032800b01ba04cc032800b01ea361c6b980cb00fd03d600d8691045204ec007800b0266019401040a38266019404980a281e704cc032800b11ce04746c3822900361a44010813a816f05d403240a58036014431d822301aa00d203cc0791cf9027e0358c7e80af00240094041864a029201dc03b02ea0c9401d8177002236240088d5100ae357201dc01101ea02640208591013e00ec00892d50a32)) (q (ReplayFast.packedGroup 4 0x4c0018019003602a4372401b80961c1c00d91271c49006e6508ca3010e001200cc0071c1238440238ecf006a067c3728e0f0eae001200ac013000600540008007010a3312009d02d02e6030c26f92c2801f00346f8801d000d0036006800b00223592006c00b001a001c0258eed008e3b3c00880c9001e004c00d80190089006e00881c518fd006628c8d8700320012009c0111ab90036005800f001a0044602806f00090036005800f0022004c00180cd013a014c6c384070019004e005800f0022006c6c38519000e0044009401b8016004402f8c7e801f00040088d788017000400d803319cd001e0008005002e002c0088007000a007c0078d7301d2002401e80ed16d9003e003801101dd001e0ba8021001e01340748023000e001421e87090dbe007c00483f916fe01c45bd4021800a001c00f8019001201b40378407004a00845924025803e001c002800900de00647ca8ddb02e63e0c7c58005000e007c00b8b25182a070413792b0804705cc7538ddc804300345e8401f8002005c00f8cf51b4a146c0088d4f1b2a03041118005231605cc028800904922df40ac81db0061007e6d38001002e007c28d801b01cd007e002801f0022008402a80e28043015400f80110382050c6b9808b18e9007e0008005002e002e00580e6802f) (ReplayFast.packedGroup 2 0x17000a002c0018055002200245b681430002002c0018055000e0324086800b000601540088c7e800300040058011000601546bc4007801600440018055019e157c001c00d0016003c0018099000e0004002801d041e01b470a4003800e00740018323009a1202001cf93000e05d400a902d037a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28335 : (runProg 6 (evenMask 217) (s28335,get4 s28335 0) p28335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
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
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h66 h68 h73 h75 h79 h85 h89 h99 h110 h115 h118 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have good : Claims4 f s28335 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z4258,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1221 32),Z6115,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2133 u73 73),Z7219,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u127 Z3145 127),(R (R Z7701 u89 89) u99 99),(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨(R Z379 u4 4),Z4518,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1451 96),(R (R Z6686 u54 54) u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2304,Z7419,Z2304,Z2304⟩,⟨Z3464,(R Z7793 u99 99),Z3464,Z3464⟩⟩,⟨⟨Z703,(R Z4924 u79 79),Z703,Z703⟩,⟨(R u32 Z1637 32),(R Z7005 u99 99),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u113 Z2509 113),(R Z7511 u85 85),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3697⟩,⟨⟨(R u68 Z1027 68),(R Z5230 u79 79),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1923,(R (R (R Z7113 u54 54) u85 85) u118 118),Z1923,Z1923⟩,⟨(R u113 Z2921 113),(R (R Z7618 u54 54) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4322,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6214 u54 54) u118 118),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2170,(R Z7240 u89 89),Z2170,Z2170⟩,⟨(R u127 Z3252 127),(R Z7722 u89 89),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4590,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1490,Z6903,Z1490,Z1490⟩,⟨Z2341,(R Z7441 u89 89),Z2341,Z2341⟩,⟨Z3521,Z7817,Z3521,Z3521⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5067 u79 79),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7033,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,(R Z7535 u99 99),Z2645,Z2645⟩,Z3761⟩,⟨⟨Z1096,(R Z5280 u79 79),Z1096,Z1096⟩,⟨Z1990,Z7129,Z1990,Z1990⟩,⟨Z2986,(R (R Z7643 u85 85) u99 99),Z2986,Z2986⟩,Z4066⟩⟩,⟨⟨⟨Z277,Z4382,Z277,Z277⟩,⟨(R Z1356 u89 89),(R (R Z6383 u54 54) u118 118),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2214 u11 11),(R Z7263 u99 99),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3335,Z7747,Z3335,Z3335⟩⟩,⟨⟨Z565,Z4664,Z565,Z565⟩,⟨(R u32 Z1532 32),(R Z6947 u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2401,(R (R Z7463 u54 54) u118 118),Z2401,Z2401⟩,Z3595⟩,⟨⟨Z927,Z5127,Z927,Z927⟩,⟨(R u3 Z1772 3),(R Z7073 u99 99),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2681,(R (R Z7559 u54 54) u118 118),Z2681,Z2681⟩,Z3830⟩,⟨⟨Z1151,Z5436,Z1151,Z1151⟩,⟨Z2027,(R (R Z7153 u54 54) u118 118),Z2027,Z2027⟩,⟨(R u127 Z3026 127),(R Z7660 u85 85),(R u127 Z3026 127),(R u127 Z3026 127)⟩,Z4148⟩⟩,⟨⟨⟨Z309,Z4442,Z309,Z309⟩,⟨(R Z1408 u89 89),Z6541,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2259 48),(R Z7399 u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3434,(R Z7775 u99 99),Z3434,Z3434⟩⟩,⟨⟨Z653,(R Z4769 u79 79),Z653,Z653⟩,⟨(R u32 Z1574 32),(R Z6978 u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2462 48),(R Z7492 u99 99),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3654⟩,⟨⟨Z989,Z5184,Z989,Z989⟩,⟨(R u68 Z1864 68),(R Z7096 u89 89),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u127 Z2822 127),(R Z7588 u99 99),(R u127 Z2822 127),(R u127 Z2822 127)⟩,Z3864⟩,⟨⟨Z1194,Z5745,Z1194,Z1194⟩,⟨(R u112 Z2065 112),(R Z7191 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3088,(R Z7682 u85 85),Z3088,Z3088⟩,(R Z4200 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4274,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1236 96),(R Z6134 u99 99),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2138,(R (R Z7227 u85 85) u89 89),Z2138,Z2138⟩,⟨Z3165,(R Z7706 u89 89),Z3165,Z3165⟩⟩,⟨⟨(R u68 Z386 68),Z4530,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1458 96),Z6888,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2312,(R (R Z7425 u85 85) u99 99),Z2312,Z2312⟩,⟨Z3489,Z7799,Z3489,Z3489⟩⟩,⟨⟨(R Z719 u110 110),Z4953,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u32 Z1642 32),Z7009,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2517 113),(R Z7516 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3704⟩,⟨⟨(R u68 Z1031 68),(R Z5241 u79 79),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1942,(R Z7117 u85 85),Z1942,Z1942⟩,⟨(R u113 Z2933 113),(R (R Z7626 u54 54) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4338,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1316,Z6298,Z1316,Z1316⟩,⟨Z2178,(R Z7244 u89 89),Z2178,Z2178⟩,⟨(R (R u127 Z3259 127) u128 128),(R Z7729 u89 89),(R (R u127 Z3259 127) u128 128),(R (R u127 Z3259 127) u128 128)⟩⟩,⟨⟨Z504,Z4610,Z504,Z504⟩,⟨(R (R Z1514 u85 85) u89 89),Z6907,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R Z2345 u110 110),Z7445,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3533,(R (R Z7826 u54 54) u118 118),Z3533,Z3533⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5071 u79 79),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1723,(R Z7044 u99 99),Z1723,Z1723⟩,⟨(R (R Z2652 u50 50) u51 51),Z7539,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3765⟩,⟨⟨Z1103,(R Z5303 u79 79),Z1103,Z1103⟩,⟨Z2001,(R Z7137 u99 99),Z2001,Z2001⟩,⟨Z2991,(R Z7648 u85 85),Z2991,Z2991⟩,Z4080⟩⟩,⟨⟨⟨Z288,Z4394,Z288,Z288⟩,⟨Z1360,Z6418,Z1360,Z1360⟩,⟨(R u75 Z2228 75),Z7269,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3372,(R (R Z7759 u54 54) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z4686,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u96 Z1546 96),(R (R Z6954 u54 54) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2406 48),Z7471,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3615⟩,⟨⟨(R Z934 u66 66),Z5143,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1818,(R (R Z7077 u54 54) u118 118),Z1818,Z1818⟩,⟨(R u49 Z2698 49),(R Z7568 u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3847⟩,⟨⟨Z1161,Z5440,Z1161,Z1161⟩,⟨(R u48 Z2035 48),(R (R Z7158 u54 54) u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u127 Z3037 127),(R Z7665 u85 85),(R u127 Z3037 127),(R u127 Z3037 127)⟩,Z4162⟩⟩,⟨⟨⟨Z320,Z4452,Z320,Z320⟩,⟨(R u32 Z1419 32),(R Z6571 u99 99),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2273 112),Z7404,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3445,(R Z7779 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R (R Z667 u73 73) u79 79),(R Z4776 u79 79),(R (R Z667 u73 73) u79 79),(R (R Z667 u73 73) u79 79)⟩,⟨(R u32 Z1580 32),(R Z6984 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2469 48),Z7497,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3661⟩,⟨⟨(R Z1010 u4 4),(R Z5198 u79 79),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1874,Z7100,Z1874,Z1874⟩,⟨(R u127 Z2833 127),Z7594,(R u127 Z2833 127),(R u127 Z2833 127)⟩,Z3870⟩,⟨⟨(R Z1198 u85 85),Z5883,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2073 112),Z7199,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3103 u128 128),(R Z7687 u85 85),(R Z3103 u128 128),(R Z3103 u128 128)⟩,(R Z4212 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4288,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1244 96),Z6159,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2145,(R Z7231 u85 85),Z2145,Z2145⟩,⟨(R Z3184 u54 54),(R Z7710 u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u68 Z398 68),Z4542,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1476,Z6893,Z1476,Z1476⟩,⟨Z2318,(R Z7430 u85 85),Z2318,Z2318⟩,⟨Z3496,Z7807,Z3496,Z3496⟩⟩,⟨⟨Z738,(R Z5058 u79 79),Z738,Z738⟩,⟨(R u96 Z1646 96),(R (R Z7017 u54 54) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2550 113),Z7523,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3719⟩,⟨⟨Z1044,(R Z5259 u79 79),Z1044,Z1044⟩,⟨Z1954,(R Z7121 u89 89),Z1954,Z1954⟩,⟨Z2959,(R (R (R Z7634 u85 85) u89 89) u99 99),Z2959,Z2959⟩,Z4030⟩⟩,⟨⟨⟨Z261,Z4350,Z261,Z261⟩,⟨Z1348,(R (R Z6329 u54 54) u118 118),Z1348,Z1348⟩,⟨(R Z2185 u110 110),(R (R Z7252 u54 54) u118 118),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7734 u99 99),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4630,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z6912 u54 54) u118 118),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2351 48),(R Z7453 u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3553,(R (R Z7834 u54 54) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5091,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,Z7049,Z1749,Z1749⟩,⟨Z2671,Z7545,Z2671,Z2671⟩,Z3773⟩,⟨⟨(R Z1142 u85 85),Z5368,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2013,(R Z7143 u99 99),Z2013,Z2013⟩,⟨Z2996,(R (R Z7652 u85 85) u99 99),Z2996,Z2996⟩,(R Z4122 u79 79)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4406,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1375,Z6446,Z1375,Z1375⟩,⟨Z2242,Z7274,Z2242,Z2242⟩,⟨Z3394,Z7765,Z3394,Z3394⟩⟩,⟨⟨Z618,Z4710,Z618,Z618⟩,⟨(R u96 Z1556 96),(R Z6960 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2429 112),Z7478,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3619⟩,⟨⟨(R u3 Z944 3),Z5152,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R Z1843 u4 4),Z7082,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2719 113),(R (R (R Z7573 u54 54) u85 85) u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3855⟩,⟨⟨Z1173,Z5603,Z1173,Z1173⟩,⟨(R u48 Z2044 48),(R (R Z7164 u54 54) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3054,(R Z7670 u85 85),Z3054,Z3054⟩,Z4172⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u79 79),Z4470,(R (R Z347 u67 67) u79 79),(R (R Z347 u67 67) u79 79)⟩,⟨(R u32 Z1430 32),(R (R (R Z6583 u54 54) u99 99) u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2280 112),Z7408,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3452,(R Z7783 u99 99),Z3452,Z3452⟩⟩,⟨⟨Z676,Z4818,Z676,Z676⟩,⟨(R u96 Z1603 96),(R Z6989 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2476 112),(R (R Z7503 u85 85) u99 99),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3668⟩,⟨⟨Z1017,(R Z5209 u79 79),Z1017,Z1017⟩,⟨(R (R Z1897 u5 5) u33 33),Z7104,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2866 u54 54),Z7605,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3875⟩,⟨⟨(R u32 Z1206 32),Z6050,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2083,Z7205,Z2083,Z2083⟩,⟨(R (R Z3126 u57 57) u63 63),(R (R (R Z7692 u54 54) u89 89) u118 118),(R (R Z3126 u57 57) u63 63),(R (R Z3126 u57 57) u63 63)⟩,(R Z4226 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4306,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1255,(R Z6190 u89 89),Z1255,Z1255⟩,⟨Z2162,(R Z7236 u85 85),Z2162,Z2162⟩,⟨(R (R (R Z3210 u110 110) u118 118) u128 128),(R Z7715 u89 89),(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R (R Z3210 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z472,Z4570,Z472,Z472⟩,⟨Z1484,Z6897,Z1484,Z1484⟩,⟨Z2335,(R Z7437 u89 89),Z2335,Z2335⟩,⟨Z3512,(R (R Z7811 u54 54) u118 118),Z3512,Z3512⟩⟩,⟨⟨(R Z747 u11 11),(R Z5062 u79 79),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1652 96),(R (R Z7027 u54 54) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2557 113),(R Z7531 u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3756⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z5263 u79 79),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7125 u89 89),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7639 u85 85) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,(R Z4054 u79 79)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4362,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1352,(R Z6365 u99 99),Z1352,Z1352⟩,⟨Z2192,(R Z7259 u99 99),Z2192,Z2192⟩,⟨Z3322,(R Z7739 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R (R u75 (R (R Z560 u67 67) u73 73) 75) u79 79),Z4654,(R (R u75 (R (R Z560 u67 67) u73 73) 75) u79 79),(R (R u75 (R (R Z560 u67 67) u73 73) 75) u79 79)⟩,⟨(R u32 Z1522 32),(R Z6935 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2361 48),(R Z7457 u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3560,(R (R Z7845 u54 54) u118 118),Z3560,Z3560⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5107,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1761 u66 66),Z7069,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2675 u115 115),(R (R Z7552 u54 54) u118 118),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3823⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5432,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2023,(R (R Z7147 u54 54) u118 118),Z2023,Z2023⟩,⟨(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R Z7656 u85 85) u99 99),(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R (R Z3020 u51 51) u57 57) u63 63)⟩,Z4134⟩⟩,⟨⟨⟨Z300,Z4426,Z300,Z300⟩,⟨(R u75 Z1403 75),(R (R (R Z6473 u54 54) u85 85) u118 118),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2249 48),(R (R Z7284 u54 54) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3412,(R (R (R Z7771 u54 54) u99 99) u118 118),Z3412,Z3412⟩⟩,⟨⟨Z634,(R Z4751 u79 79),Z634,Z634⟩,⟨(R u96 Z1560 96),Z6967,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R (R Z7482 u54 54) u118 118),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3639⟩,⟨⟨(R Z984 u115 115),Z5167,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1858,Z7087,Z1858,Z1858⟩,⟨Z2803,(R Z7580 u89 89),Z2803,Z2803⟩,Z3860⟩,⟨⟨Z1184,Z5727,Z1184,Z1184⟩,⟨(R u48 Z2050 48),Z7171,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3080,(R (R (R Z7678 u54 54) u85 85) u118 118),Z3080,Z3080⟩,(R Z4190 u79 79)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u79 79),Z4488,(R (R Z352 u67 67) u79 79),(R (R Z352 u67 67) u79 79)⟩,⟨(R u96 Z1444 96),Z6613,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2287 112),(R Z7414 u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3458,(R (R (R Z7788 u54 54) u99 99) u118 118),Z3458,Z3458⟩⟩,⟨⟨Z694,Z4916,Z694,Z694⟩,⟨(R u32 Z1629 32),(R (R Z6996 u54 54) u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R u112 (R Z2487 u110 110) 112) u128 128),(R (R (R Z7507 u54 54) u85 85) u118 118),(R (R u112 (R Z2487 u110 110) 112) u128 128),(R (R u112 (R Z2487 u110 110) 112) u128 128)⟩,Z3680⟩,⟨⟨Z1022,(R Z5216 u79 79),Z1022,Z1022⟩,⟨Z1918,(R (R Z7109 u85 85) u99 99),Z1918,Z1918⟩,⟨(R (R Z2888 u118 118) u128 128),(R (R Z7613 u54 54) u118 118),(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩,Z3978⟩,⟨⟨(R u32 Z1215 32),(R Z6067 u99 99),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7210 u54 54) u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u127 Z3133 127),(R (R Z7697 u89 89) u99 99),(R u127 Z3133 127),(R u127 Z3133 127)⟩,(R Z4236 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4262,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1229 96),Z6118,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2134 u73 73),Z7220,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u127 Z3147 127),(R (R Z7702 u89 89) u99 99),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨(R u68 Z380 68),Z4522,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1452 96),Z6884,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2305,Z7422,Z2305,Z2305⟩,⟨Z3465,(R Z7795 u99 99),Z3465,Z3465⟩⟩,⟨⟨Z705,(R Z4926 u79 79),Z705,Z705⟩,⟨(R u32 Z1638 32),(R Z7006 u99 99),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2510 113),(R (R Z7513 u89 89) u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3699⟩,⟨⟨Z1028,(R Z5236 u79 79),Z1028,Z1028⟩,⟨Z1924,(R Z7114 u85 85),Z1924,Z1924⟩,⟨(R u113 Z2924 113),Z7619,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4326,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1307,Z6221,Z1307,Z1307⟩,⟨Z2171,(R Z7241 u89 89),Z2171,Z2171⟩,⟨(R u127 Z3254 127),(R (R (R Z7723 u54 54) u89 89) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z497,Z4594,Z497,Z497⟩,⟨Z1502,Z6904,Z1502,Z1502⟩,⟨(R Z2342 u110 110),(R Z7442 u89 89),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3522,(R (R Z7818 u54 54) u118 118),Z3522,Z3522⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5068 u79 79),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7035,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2646,(R Z7536 u99 99),Z2646,Z2646⟩,Z3762⟩,⟨⟨Z1098,(R Z5287 u79 79),Z1098,Z1098⟩,⟨Z1993,(R (R Z7132 u54 54) u118 118),Z1993,Z1993⟩,⟨Z2988,(R Z7644 u85 85),Z2988,Z2988⟩,Z4068⟩⟩,⟨⟨⟨Z281,Z4386,Z281,Z281⟩,⟨(R Z1357 u89 89),(R Z6402 u85 85),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2218,(R Z7264 u99 99),Z2218,Z2218⟩,⟨Z3337,(R (R Z7749 u54 54) u118 118),Z3337,Z3337⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4666,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1533 32),(R Z6948 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2402 48),Z7464,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3596⟩,⟨⟨(R Z930 u66 66),Z5140,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u3 Z1774 3),Z7074,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u49 Z2692 49),(R (R Z7560 u54 54) u118 118),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3831⟩,⟨⟨Z1152,Z5437,Z1152,Z1152⟩,⟨(R Z2029 u99 99),Z7154,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u127 Z3031 127),(R (R (R Z7662 u54 54) u85 85) u118 118),(R u127 Z3031 127),(R u127 Z3031 127)⟩,Z4150⟩⟩,⟨⟨⟨Z310,Z4444,Z310,Z310⟩,⟨Z1413,Z6557,Z1413,Z1413⟩,⟨(R u48 Z2260 48),(R Z7400 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3436,(R Z7776 u99 99),Z3436,Z3436⟩⟩,⟨⟨Z654,(R Z4770 u79 79),Z654,Z654⟩,⟨(R u32 Z1575 32),(R Z6979 u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2464 48),Z7493,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3656⟩,⟨⟨Z990,Z5185,Z990,Z990⟩,⟨(R Z1865 u99 99),Z7097,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u127 Z2827 127),Z7590,(R u127 Z2827 127),(R u127 Z2827 127)⟩,Z3866⟩,⟨⟨(R Z1195 u85 85),Z5800,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2067 112),(R Z7193 u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3093,(R Z7683 u85 85),Z3093,Z3093⟩,(R Z4202 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4278,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u96 Z1238 96),Z6138,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2139,(R Z7228 u85 85),Z2139,Z2139⟩,⟨(R Z3180 u54 54),(R (R (R Z7707 u54 54) u89 89) u118 118),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z389,Z4534,Z389,Z389⟩,⟨Z1463,(R Z6889 u85 85),Z1463,Z1463⟩,⟨Z2313,(R Z7426 u85 85),Z2313,Z2313⟩,⟨Z3491,Z7802,Z3491,Z3491⟩⟩,⟨⟨(R Z720 u110 110),Z4959,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u96 Z1643 96),(R (R Z7011 u54 54) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2518 113),(R (R (R Z7517 u54 54) u89 89) u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3706⟩,⟨⟨(R u68 Z1034 68),(R Z5242 u79 79),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1946,(R Z7118 u89 89),Z1946,Z1946⟩,⟨(R u113 Z2936 113),Z7627,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4342,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1317,Z6311,Z1317,Z1317⟩,⟨Z2182,(R Z7245 u89 89),Z2182,Z2182⟩,⟨(R (R u127 Z3260 127) u128 128),(R Z7731 u89 89),(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4614,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R Z1515 u89 89),(R Z6908 u99 99),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R Z2346 u110 110),Z7446,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3536,Z7829,Z3536,Z3536⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5077,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7045,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2665,(R (R Z7541 u54 54) u118 118),Z2665,Z2665⟩,Z3767⟩,⟨⟨(R Z1121 u54 54),(R Z5304 u79 79),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2002,(R Z7139 u99 99),Z2002,Z2002⟩,⟨Z2993,(R Z7649 u85 85),Z2993,Z2993⟩,Z4082⟩⟩,⟨⟨⟨Z289,Z4396,Z289,Z289⟩,⟨Z1362,Z6422,Z1362,Z1362⟩,⟨(R u75 Z2231 75),Z7270,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3380,(R (R Z7760 u54 54) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4694,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u96 Z1547 96),Z6956,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2408 48),Z7473,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3616⟩,⟨⟨Z936,Z5144,Z936,Z936⟩,⟨Z1821,Z7078,Z1821,Z1821⟩,⟨(R u49 Z2699 49),(R (R Z7569 u85 85) u99 99),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3849⟩,⟨⟨Z1163,Z5459,Z1163,Z1163⟩,⟨(R u48 Z2038 48),Z7159,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u127 Z3044 127),(R Z7666 u85 85),(R u127 Z3044 127),(R u127 Z3044 127)⟩,Z4164⟩⟩,⟨⟨⟨Z329,Z4454,Z329,Z329⟩,⟨(R u32 Z1420 32),(R Z6574 u99 99),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2274 112),Z7405,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3446,(R Z7780 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R Z669 u73 73),(R Z4779 u79 79),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1599 96),(R Z6985 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2471 48),Z7498,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3663⟩,⟨⟨(R Z1014 u4 4),(R Z5200 u79 79),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1879,Z7101,Z1879,Z1879⟩,⟨(R Z2836 u115 115),(R Z7597 u99 99),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3871⟩,⟨⟨(R Z1200 u85 85),Z5887,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2074 112),Z7201,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3104 u128 128),(R (R Z7688 u89 89) u99 99),(R Z3104 u128 128),(R Z3104 u128 128)⟩,(R Z4214 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4296,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1245 96),Z6174,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2146,(R (R (R Z7233 u54 54) u85 85) u118 118),Z2146,Z2146⟩,⟨Z3191,(R Z7711 u89 89),Z3191,Z3191⟩⟩,⟨⟨Z403,Z4546,Z403,Z403⟩,⟨Z1477,Z6894,Z1477,Z1477⟩,⟨Z2319,(R Z7433 u85 85),Z2319,Z2319⟩,⟨Z3500,(R (R Z7808 u54 54) u118 118),Z3500,Z3500⟩⟩,⟨⟨Z739,(R Z5059 u79 79),Z739,Z739⟩,⟨(R u96 Z1648 96),Z7018,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2551 113),Z7524,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3721⟩,⟨⟨Z1046,(R Z5260 u79 79),Z1046,Z1046⟩,⟨Z1957,(R Z7122 u89 89),Z1957,Z1957⟩,⟨Z2962,(R (R Z7635 u85 85) u89 89),Z2962,Z2962⟩,Z4034⟩⟩,⟨⟨⟨Z262,Z4352,Z262,Z262⟩,⟨Z1349,(R (R Z6330 u54 54) u118 118),Z1349,Z1349⟩,⟨(R Z2187 u110 110),Z7254,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7736 u54 54) u99 99) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4634,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1519,Z6913,Z1519,Z1519⟩,⟨(R u48 Z2352 48),(R Z7454 u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3555,(R (R Z7836 u54 54) u118 118),Z3555,Z3555⟩⟩,⟨⟨Z883,Z5097,Z883,Z883⟩,⟨Z1752,Z7050,Z1752,Z1752⟩,⟨Z2672,(R (R Z7547 u54 54) u118 118),Z2672,Z2672⟩,Z3774⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5390,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2017,(R Z7144 u99 99),Z2017,Z2017⟩,⟨Z2997,(R (R Z7653 u85 85) u99 99),Z2997,Z2997⟩,(R Z4124 u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4410,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u75 Z1394 75),(R (R Z6458 u85 85) u99 99),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2243 48),Z7277,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3395,Z7768,Z3395,Z3395⟩⟩,⟨⟨Z621,Z4714,Z621,Z621⟩,⟨(R u96 Z1557 96),Z6961,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R (R Z7479 u54 54) u118 118),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3620⟩,⟨⟨(R u3 Z953 3),Z5158,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R Z1844 u4 4),(R Z7083 u85 85),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2724 113),(R Z7577 u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3856⟩,⟨⟨Z1174,Z5658,Z1174,Z1174⟩,⟨(R u48 Z2045 48),(R (R Z7166 u54 54) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3075,(R Z7672 u85 85),Z3075,Z3075⟩,Z4174⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u79 79),Z4478,(R (R Z348 u67 67) u79 79),(R (R Z348 u67 67) u79 79)⟩,⟨(R u32 Z1431 32),(R Z6586 u99 99),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2281 112),Z7410,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3454,(R Z7784 u99 99),Z3454,Z3454⟩⟩,⟨⟨Z677,Z4854,Z677,Z677⟩,⟨(R u127 (R u96 Z1605 96) 127),(R Z6990 u89 89),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u112 Z2481 112),(R Z7504 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3670⟩,⟨⟨(R u68 Z1018 68),(R Z5211 u79 79),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1899,Z7106,Z1899,Z1899⟩,⟨Z2872,(R (R Z7607 u54 54) u118 118),Z2872,Z2872⟩,Z3878⟩,⟨⟨(R u32 Z1209 32),Z6063,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2084,(R Z7206 u99 99),Z2084,Z2084⟩,⟨(R Z3130 u57 57),(R Z7693 u89 89),(R Z3130 u57 57),(R Z3130 u57 57)⟩,(R Z4228 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4314,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R (R Z1275 u9 9) u17 17),Z6193,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2164,(R Z7237 u85 85),Z2164,Z2164⟩,⟨(R u127 Z3248 127),(R Z7717 u89 89),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z475,Z4574,Z475,Z475⟩,⟨Z1485,Z6898,Z1485,Z1485⟩,⟨Z2338,(R Z7438 u89 89),Z2338,Z2338⟩,⟨Z3514,Z7813,Z3514,Z3514⟩⟩,⟨⟨Z748,(R Z5063 u79 79),Z748,Z748⟩,⟨(R u96 Z1653 96),(R (R Z7028 u54 54) u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2558 113),(R Z7532 u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3758⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z5264 u79 79),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7126 u89 89),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2978,(R (R Z7640 u85 85) u89 89),Z2978,Z2978⟩,(R Z4056 u79 79)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4370,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1353,(R Z6367 u99 99),Z1353,Z1353⟩,⟨Z2201,(R (R (R Z7260 u54 54) u99 99) u118 118),Z2201,Z2201⟩,⟨Z3328,(R Z7740 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4656,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1523 32),(R Z6937 u99 99),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2362 48),(R Z7458 u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3561,(R (R Z7846 u54 54) u118 118),Z3561,Z3561⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5110,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1762 u66 66),(R Z7070 u85 85),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R Z2676 u115 115),Z7553,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3826⟩,⟨⟨(R Z1147 u118 118),Z5433,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2024 u99 99),Z7148,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R Z7657 u85 85) u99 99),(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R (R Z3021 u51 51) u57 57) u63 63)⟩,Z4138⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4430,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1404,(R (R (R Z6474 u54 54) u85 85) u118 118),Z1404,Z1404⟩,⟨(R u48 Z2253 48),Z7288,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3417,(R Z7772 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4757,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),(R (R Z6973 u85 85) u99 99),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2456 48),Z7485,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3641⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5173,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u68 Z1859 68),Z7089,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2813 u51 51) u63 63),(R Z7581 u89 89),(R (R Z2813 u51 51) u63 63),(R (R Z2813 u51 51) u63 63)⟩,Z3861⟩,⟨⟨Z1191,Z5733,Z1191,Z1191⟩,⟨(R u112 Z2058 112),Z7172,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3081,(R (R (R Z7679 u54 54) u85 85) u118 118),Z3081,Z3081⟩,(R Z4194 u79 79)⟩⟩,⟨⟨⟨Z353,Z4498,Z353,Z353⟩,⟨(R u96 Z1445 96),Z6614,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2295,Z7415,Z2295,Z2295⟩,⟨Z3460,(R (R (R Z7789 u54 54) u99 99) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z695,(R Z4921 u79 79),Z695,Z695⟩,⟨(R u32 Z1631 32),(R Z7001 u99 99),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7508 u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3683⟩,⟨⟨(R u68 Z1023 68),(R Z5217 u79 79),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1919,(R Z7110 u85 85),Z1919,Z1919⟩,⟨(R (R Z2890 u118 118) u128 128),Z7614,(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩,(R Z3982 u79 79)⟩,⟨⟨(R u32 Z1216 32),Z6102,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2110,Z7212,Z2110,Z2110⟩,⟨(R u127 Z3134 127),(R (R Z7698 u89 89) u99 99),(R u127 Z3134 127),(R u127 Z3134 127)⟩,(R Z4238 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4266,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u96 Z1232 96),(R Z6122 u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2135 u73 73),(R (R Z7222 u54 54) u118 118),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3156,(R (R Z7704 u89 89) u99 99),Z3156,Z3156⟩⟩,⟨⟨Z382,Z4526,Z382,Z382⟩,⟨(R u96 Z1456 96),Z6886,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2308,(R (R Z7423 u85 85) u89 89),Z2308,Z2308⟩,⟨Z3467,(R Z7796 u99 99),Z3467,Z3467⟩⟩,⟨⟨Z714,(R Z4932 u79 79),Z714,Z714⟩,⟨(R u32 Z1639 32),(R Z7007 u99 99),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2515 113),(R Z7514 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3701⟩,⟨⟨(R u68 Z1029 68),(R Z5237 u79 79),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1925,(R Z7115 u85 85),Z1925,Z1925⟩,⟨(R u113 Z2927 113),(R (R Z7623 u54 54) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4330,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1312,Z6222,Z1312,Z1312⟩,⟨Z2172,(R Z7242 u89 89),Z2172,Z2172⟩,⟨(R u127 Z3255 127),(R (R (R Z7724 u54 54) u89 89) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z498,Z4602,Z498,Z498⟩,⟨Z1508,(R Z6905 u85 85),Z1508,Z1508⟩,⟨(R Z2343 u110 110),(R Z7443 u89 89),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3524,(R (R Z7823 u54 54) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5069 u79 79),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7041 u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R Z7537 u99 99),Z2647,Z2647⟩,Z3763⟩,⟨⟨Z1100,(R Z5293 u79 79),Z1100,Z1100⟩,⟨Z1996,Z7133,Z1996,Z1996⟩,⟨Z2989,(R Z7645 u85 85),Z2989,Z2989⟩,Z4070⟩⟩,⟨⟨⟨Z282,Z4390,Z282,Z282⟩,⟨(R Z1358 u89 89),Z6410,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u75 Z2219 75),Z7265,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3339,Z7753,Z3339,Z3339⟩⟩,⟨⟨(R Z591 u4 4),Z4674,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1534 32),(R Z6950 u99 99),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2403 48),(R (R Z7469 u54 54) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3613⟩,⟨⟨(R Z932 u66 66),Z5141,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u3 Z1783 3),Z7075,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u49 Z2693 49),Z7566,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3832⟩,⟨⟨Z1154,Z5438,Z1154,Z1154⟩,⟨Z2030,Z7155,Z2030,Z2030⟩,⟨(R u127 Z3032 127),(R Z7663 u85 85),(R u127 Z3032 127),(R u127 Z3032 127)⟩,Z4154⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4446,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u32 Z1414 32),(R Z6569 u99 99),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2261 48),(R Z7402 u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3437,(R (R (R Z7777 u54 54) u99 99) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R (R Z665 u73 73) u79 79),(R Z4771 u79 79),(R (R Z665 u73 73) u79 79),(R (R Z665 u73 73) u79 79)⟩,⟨(R u32 Z1577 32),(R Z6981 u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2466 48),Z7494,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3658⟩,⟨⟨Z991,(R Z5194 u79 79),Z991,Z991⟩,⟨Z1871,(R Z7098 u99 99),Z1871,Z1871⟩,⟨(R u127 Z2828 127),(R (R Z7592 u54 54) u118 118),(R u127 Z2828 127),(R u127 Z2828 127)⟩,Z3868⟩,⟨⟨(R Z1196 u85 85),Z5817,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2070 112),Z7195,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3100 u128 128),(R Z7684 u85 85),(R Z3100 u128 128),(R Z3100 u128 128)⟩,(R Z4206 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u3 Z113 3) u4 4) u11 11),Z4282,(R (R (R u3 Z113 3) u4 4) u11 11),(R (R (R u3 Z113 3) u4 4) u11 11)⟩,⟨(R u96 Z1241 96),(R (R Z6150 u54 54) u118 118),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2142,(R (R Z7229 u85 85) u99 99),Z2142,Z2142⟩,⟨Z3181,(R Z7708 u89 89),Z3181,Z3181⟩⟩,⟨⟨(R u68 Z391 68),Z4536,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1466,(R Z6890 u89 89),Z1466,Z1466⟩,⟨Z2314,(R Z7427 u85 85),Z2314,Z2314⟩,⟨Z3493,(R (R Z7803 u54 54) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R Z721 u110 110),Z5007,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1644 96),Z7014,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2519 113),(R Z7520 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3708⟩,⟨⟨(R u68 Z1035 68),(R Z5253 u79 79),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R Z1950 u54 54),(R (R Z7119 u89 89) u99 99),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2946,Z7629,Z2946,Z2946⟩,Z4018⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4344,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1327,(R Z6313 u99 99),Z1327,Z1327⟩,⟨(R Z2183 u110 110),(R Z7247 u89 89),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R u127 Z3261 127) u128 128),(R Z7732 u89 89),(R (R u127 Z3261 127) u128 128),(R (R u127 Z3261 127) u128 128)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4622,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R Z1516 u85 85),Z6909,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2349 48),(R (R Z7448 u54 54) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3540,Z7831,Z3540,Z3540⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5083,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7046,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2667,Z7542,Z2667,Z2667⟩,Z3769⟩,⟨⟨Z1133,(R Z5305 u79 79),Z1133,Z1133⟩,⟨Z2006,(R (R (R Z7140 u54 54) u99 99) u118 118),Z2006,Z2006⟩,⟨Z2994,(R Z7650 u85 85),Z2994,Z2994⟩,Z4094⟩⟩,⟨⟨⟨Z293,Z4398,Z293,Z293⟩,⟨Z1364,Z6434,Z1364,Z1364⟩,⟨(R u75 Z2234 75),Z7271,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3392,(R (R Z7761 u54 54) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u68 Z605 68),Z4698,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1548 96),Z6957,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2410 48),(R (R Z7474 u54 54) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3617⟩,⟨⟨Z941,Z5145,Z941,Z941⟩,⟨Z1826,Z7079,Z1826,Z1826⟩,⟨(R u49 Z2700 49),(R Z7570 u85 85),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3852⟩,⟨⟨Z1164,Z5460,Z1164,Z1164⟩,⟨(R u48 Z2039 48),Z7160,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3049 u115 115),(R (R (R Z7668 u54 54) u85 85) u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4166⟩⟩,⟨⟨⟨Z330,Z4458,Z330,Z330⟩,⟨(R u32 Z1425 32),(R (R (R Z6581 u54 54) u99 99) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2275 112),(R (R Z7406 u54 54) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3447,(R Z7781 u99 99),Z3447,Z3447⟩⟩,⟨⟨(R (R Z670 u73 73) u79 79),(R Z4782 u79 79),(R (R Z670 u73 73) u79 79),(R (R Z670 u73 73) u79 79)⟩,⟨(R u96 Z1600 96),(R (R (R Z6987 u54 54) u89 89) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2473 112),(R (R Z7501 u85 85) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3665⟩,⟨⟨(R Z1015 u4 4),(R Z5202 u79 79),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7102 u54 54) u118 118),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2864 u54 54),(R (R (R Z7600 u54 54) u99 99) u118 118),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3873⟩,⟨⟨Z1201,Z5951,Z1201,Z1201⟩,⟨(R u112 Z2076 112),Z7202,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3105,(R Z7689 u89 89),Z3105,Z3105⟩,(R Z4218 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4298,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1247 96),Z6182,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2156,(R Z7234 u85 85),Z2156,Z2156⟩,⟨(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R (R Z7713 u54 54) u89 89) u118 118),(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R (R Z3205 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z459,Z4558,Z459,Z459⟩,⟨Z1482,Z6895,Z1482,Z1482⟩,⟨Z2332,(R Z7434 u89 89),Z2332,Z2332⟩,⟨Z3509,(R (R Z7809 u54 54) u118 118),Z3509,Z3509⟩⟩,⟨⟨Z740,(R Z5060 u79 79),Z740,Z740⟩,⟨(R u96 Z1649 96),Z7021,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2552 113),(R (R Z7526 u54 54) u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3733⟩,⟨⟨Z1051,(R Z5261 u79 79),Z1051,Z1051⟩,⟨Z1963,(R (R (R Z7123 u54 54) u89 89) u118 118),Z1963,Z1963⟩,⟨Z2965,(R (R Z7636 u85 85) u89 89),Z2965,Z2965⟩,Z4038⟩⟩,⟨⟨⟨Z263,Z4354,Z263,Z263⟩,⟨Z1350,Z6350,Z1350,Z1350⟩,⟨(R Z2188 u110 110),(R Z7257 u99 99),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7737 u99 99),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u75 Z548 75),Z4638,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1520 32),Z6914,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2359 48),(R Z7455 u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3557,Z7837,Z3557,Z3557⟩⟩,⟨⟨Z894,Z5100,Z894,Z894⟩,⟨Z1755,Z7052,Z1755,Z1755⟩,⟨Z2673,Z7549,Z2673,Z2673⟩,Z3794⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5418,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2018,Z7145,Z2018,Z2018⟩,⟨Z2998,(R (R Z7654 u85 85) u99 99),Z2998,Z2998⟩,Z4126⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4414,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1395,(R Z6462 u85 85),Z1395,Z1395⟩,⟨(R u48 Z2247 48),Z7282,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3397,(R Z7769 u99 99),Z3397,Z3397⟩⟩,⟨⟨Z622,Z4722,Z622,Z622⟩,⟨(R u96 Z1558 96),(R Z6962 u99 99),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2432 112),(R (R Z7480 u54 54) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3632⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5160,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1856,(R Z7084 u89 89),Z1856,Z1856⟩,⟨Z2787,(R Z7578 u89 89),Z2787,Z2787⟩,Z3858⟩,⟨⟨Z1180,Z5712,Z1180,Z1180⟩,⟨(R u48 Z2047 48),Z7167,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3077,(R (R (R Z7673 u54 54) u85 85) u118 118),Z3077,Z3077⟩,Z4178⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4482,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1432 32),(R Z6595 u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2285 112),(R Z7411 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3455,(R Z7786 u99 99),Z3455,Z3455⟩⟩,⟨⟨Z678,(R Z4904 u79 79),Z678,Z678⟩,⟨(R u127 (R u96 Z1607 96) 127),(R Z6991 u89 89),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u112 Z2483 112),(R Z7505 u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3677⟩,⟨⟨Z1019,(R Z5212 u79 79),Z1019,Z1019⟩,⟨Z1906,(R (R Z7107 u85 85) u89 89),Z1906,Z1906⟩,⟨Z2873,Z7608,Z2873,Z2873⟩,Z3879⟩,⟨⟨(R u32 Z1210 32),(R Z6065 u99 99),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7207,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3131 u57 57) u63 63),(R Z7695 u89 89),(R (R Z3131 u57 57) u63 63),(R (R Z3131 u57 57) u63 63)⟩,(R Z4230 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4318,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6202,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2165,(R Z7238 u89 89),Z2165,Z2165⟩,⟨(R u127 Z3249 127),(R (R (R Z7718 u54 54) u89 89) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z478,Z4578,Z478,Z478⟩,⟨Z1486,Z6899,Z1486,Z1486⟩,⟨Z2339,(R (R (R Z7439 u54 54) u89 89) u118 118),Z2339,Z2339⟩,⟨Z3515,Z7814,Z3515,Z3515⟩⟩,⟨⟨(R Z749 u11 11),(R Z5065 u79 79),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1655 96),(R (R Z7029 u54 54) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2574 u118 118),(R Z7533 u99 99),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3759⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z5265 u79 79),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1977,(R Z7127 u89 89),Z1977,Z1977⟩,⟨Z2984,(R (R Z7641 u85 85) u89 89),Z2984,Z2984⟩,Z4062⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4374,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1354 u89 89),(R (R Z6381 u54 54) u118 118),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2203,(R Z7261 u99 99),Z2203,Z2203⟩,⟨Z3331,Z7741,Z3331,Z3331⟩⟩,⟨⟨(R (R u75 (R Z563 u67 67) 75) u79 79),Z4658,(R (R u75 (R Z563 u67 67) 75) u79 79),(R (R u75 (R Z563 u67 67) 75) u79 79)⟩,⟨(R u32 Z1530 32),Z6939,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2363 48),(R Z7459 u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3589,(R (R Z7847 u54 54) u118 118),Z3589,Z3589⟩⟩,⟨⟨Z920,Z5116,Z920,Z920⟩,⟨(R Z1763 u66 66),(R Z7071 u89 89),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2677 u115 115),(R (R Z7557 u54 54) u118 118),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3828⟩,⟨⟨Z1148,Z5434,Z1148,Z1148⟩,⟨(R Z2025 u99 99),Z7149,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7658 u85 85) u99 99),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4142⟩⟩,⟨⟨⟨(R u3 Z306 3),Z4434,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R u75 Z1405 75),(R (R Z6497 u89 89) u99 99),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2254 48),Z7289,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3418,(R Z7773 u99 99),Z3418,Z3418⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4763,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1570,(R Z6975 u85 85),Z1570,Z1570⟩,⟨(R u48 Z2460 48),Z7488,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3644⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5176,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u68 Z1860 68),(R (R Z7090 u54 54) u118 118),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u127 Z2815 127),(R (R (R Z7583 u54 54) u89 89) u118 118),(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z3862⟩,⟨⟨Z1192,Z5743,Z1192,Z1192⟩,⟨(R u112 Z2061 112),Z7188,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3086,(R (R (R Z7680 u54 54) u85 85) u118 118),Z3086,Z3086⟩,(R Z4196 u79 79)⟩⟩,⟨⟨⟨Z377,Z4502,Z377,Z377⟩,⟨(R u96 Z1446 96),Z6641,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2302,Z7416,Z2302,Z2302⟩,⟨Z3462,(R (R (R Z7790 u54 54) u99 99) u118 118),Z3462,Z3462⟩⟩,⟨⟨Z697,(R Z4922 u79 79),Z697,Z697⟩,⟨(R u32 Z1634 32),(R Z7002 u99 99),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2507 113),(R Z7509 u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3684⟩,⟨⟨Z1024,(R Z5222 u79 79),Z1024,Z1024⟩,⟨Z1920,(R Z7111 u85 85),Z1920,Z1920⟩,⟨(R Z2891 u128 128),Z7615,(R Z2891 u128 128),(R Z2891 u128 128)⟩,(R Z3984 u79 79)⟩,⟨⟨(R u32 Z1218 32),Z6111,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2121,(R Z7216 u89 89),Z2121,Z2121⟩,⟨(R u127 Z3135 127),(R (R Z7699 u89 89) u99 99),(R u127 Z3135 127),(R u127 Z3135 127)⟩,(R Z4242 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4270,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1235 96),(R Z6127 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,Z7224,Z2136,Z2136⟩,⟨Z3158,(R Z7705 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z385 68),Z4528,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1457 96),Z6887,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2311,(R Z7424 u85 85),Z2311,Z2311⟩,⟨Z3488,(R (R Z7798 u54 54) u118 118),Z3488,Z3488⟩⟩,⟨⟨Z718,(R Z4933 u79 79),Z718,Z718⟩,⟨(R u32 Z1640 32),(R Z7008 u99 99),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u113 Z2516 113),(R Z7515 u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3703⟩,⟨⟨Z1030,(R Z5239 u79 79),Z1030,Z1030⟩,⟨Z1931,(R Z7116 u85 85),Z1931,Z1931⟩,⟨(R u113 Z2930 113),(R (R Z7624 u54 54) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4334,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1315,Z6293,Z1315,Z1315⟩,⟨Z2177,(R (R (R Z7243 u54 54) u89 89) u118 118),Z2177,Z2177⟩,⟨(R (R u127 Z3258 127) u128 128),(R (R (R Z7726 u54 54) u89 89) u118 118),(R (R u127 Z3258 127) u128 128),(R (R u127 Z3258 127) u128 128)⟩⟩,⟨⟨Z501,Z4606,Z501,Z501⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6906 u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2344 u110 110),(R Z7444 u99 99),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3525,(R (R Z7824 u54 54) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5070 u79 79),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1712,(R Z7042 u89 89),Z1712,Z1712⟩,⟨Z2648,(R Z7538 u99 99),Z2648,Z2648⟩,Z3764⟩,⟨⟨Z1101,(R Z5298 u79 79),Z1101,Z1101⟩,⟨Z1998,Z7136,Z1998,Z1998⟩,⟨Z2990,(R (R (R Z7647 u54 54) u85 85) u118 118),Z2990,Z2990⟩,Z4078⟩⟩,⟨⟨⟨Z287,Z4392,Z287,Z287⟩,⟨Z1359,(R Z6414 u99 99),Z1359,Z1359⟩,⟨(R u75 Z2225 75),(R (R Z7267 u54 54) u118 118),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3340,(R (R Z7754 u54 54) u118 118),Z3340,Z3340⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z4682,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u32 Z1535 32),Z6952,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2405 48),Z7470,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3614⟩,⟨⟨(R Z933 u66 66),Z5142,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R (R Z1786 u33 33) u51 51),Z7076,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u49 Z2694 49),(R (R Z7567 u85 85) u89 89),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3842⟩,⟨⟨Z1160,Z5439,Z1160,Z1160⟩,⟨(R u48 Z2032 48),Z7157,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3035,(R Z7664 u85 85),Z3035,Z3035⟩,Z4158⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4450,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u32 Z1418 32),(R Z6570 u99 99),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2269 112),Z7403,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3439,(R Z7778 u99 99),Z3439,Z3439⟩⟩,⟨⟨(R (R Z666 u73 73) u79 79),(R Z4773 u79 79),(R (R Z666 u73 73) u79 79),(R (R Z666 u73 73) u79 79)⟩,⟨(R u32 Z1578 32),(R (R Z6983 u89 89) u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2467 48),(R (R Z7496 u54 54) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3660⟩,⟨⟨Z993,(R Z5197 u79 79),Z993,Z993⟩,⟨Z1873,Z7099,Z1873,Z1873⟩,⟨Z2829,Z7593,Z2829,Z2829⟩,Z3869⟩,⟨⟨(R Z1197 u85 85),Z5869,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2071 112),(R (R Z7197 u54 54) u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3101 u128 128),(R Z7686 u85 85),(R Z3101 u128 128),(R Z3101 u128 128)⟩,(R Z4210 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z4286,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u96 Z1242 96),Z6154,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2144,(R Z7230 u85 85),Z2144,Z2144⟩,⟨(R Z3182 u54 54),(R Z7709 u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u68 Z392 68),Z4538,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1471,(R Z6892 u99 99),Z1471,Z1471⟩,⟨Z2315,(R (R (R Z7429 u54 54) u85 85) u118 118),Z2315,Z2315⟩,⟨Z3495,Z7804,Z3495,Z3495⟩⟩,⟨⟨(R Z723 u110 110),(R Z5057 u79 79),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u96 Z1645 96),Z7015,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z7521 u89 89),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,Z3716⟩,⟨⟨Z1037,(R Z5258 u79 79),Z1037,Z1037⟩,⟨Z1951,(R Z7120 u89 89),Z1951,Z1951⟩,⟨Z2958,(R (R Z7633 u85 85) u89 89),Z2958,Z2958⟩,Z4026⟩⟩,⟨⟨⟨Z247,Z4346,Z247,Z247⟩,⟨Z1347,(R Z6315 u99 99),Z1347,Z1347⟩,⟨(R Z2184 u110 110),(R Z7248 u99 99),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R (R u127 Z3262 127) u128 128),(R Z7733 u99 99),(R (R u127 Z3262 127) u128 128),(R (R u127 Z3262 127) u128 128)⟩⟩,⟨⟨(R Z508 u73 73),Z4624,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R (R Z1517 u85 85) u89 89),Z6910,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2350 48),Z7452,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3542,(R (R Z7833 u54 54) u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5089,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7048 u54 54) u118 118),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2669,Z7544,Z2669,Z2669⟩,Z3771⟩,⟨⟨Z1138,Z5314,Z1138,Z1138⟩,⟨Z2007,(R Z7141 u99 99),Z2007,Z2007⟩,⟨Z2995,(R Z7651 u85 85),Z2995,Z2995⟩,Z4096⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4402,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1371,Z6438,Z1371,Z1371⟩,⟨(R Z2236 u99 99),(R (R Z7273 u54 54) u118 118),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3393,(R (R Z7762 u54 54) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u68 Z606 68),Z4702,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1549 96),(R Z6959 u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2428 112),Z7475,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3618⟩,⟨⟨(R u3 Z942 3),Z5146,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R Z1840 u4 4),Z7081,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2718 113),(R Z7571 u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3854⟩,⟨⟨Z1167,Z5537,Z1167,Z1167⟩,⟨(R u48 Z2041 48),(R (R Z7163 u54 54) u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3052,(R Z7669 u85 85),Z3052,Z3052⟩,Z4170⟩⟩,⟨⟨⟨Z336,Z4462,Z336,Z336⟩,⟨(R u32 Z1426 32),(R (R (R Z6582 u54 54) u99 99) u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2279 112),Z7407,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3451,(R (R (R Z7782 u54 54) u99 99) u118 118),Z3451,Z3451⟩⟩,⟨⟨Z671,Z4800,Z671,Z671⟩,⟨(R u127 (R u96 Z1602 96) 127),(R Z6988 u89 89),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u112 Z2474 112),(R Z7502 u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3666⟩,⟨⟨Z1016,(R Z5203 u79 79),Z1016,Z1016⟩,⟨(R (R Z1896 u5 5) u33 33),Z7103,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2865,(R Z7601 u99 99),Z2865,Z2865⟩,Z3874⟩,⟨⟨(R u32 Z1203 32),Z6029,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2079,(R Z7203 u85 85),Z2079,Z2079⟩,⟨Z3115,(R Z7690 u89 89),Z3115,Z3115⟩,(R Z4222 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4302,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1250,(R Z6186 u85 85),Z1250,Z1250⟩,⟨Z2159,(R Z7235 u85 85),Z2159,Z2159⟩,⟨(R (R (R Z3208 u110 110) u118 118) u128 128),(R Z7714 u89 89),(R (R (R Z3208 u110 110) u118 118) u128 128),(R (R (R Z3208 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z471,Z4562,Z471,Z471⟩,⟨Z1483,(R (R Z6896 u54 54) u118 118),Z1483,Z1483⟩,⟨Z2333,(R (R Z7435 u89 89) u99 99),Z2333,Z2333⟩,⟨Z3510,(R (R Z7810 u54 54) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R Z745 u11 11),(R Z5061 u79 79),(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1650 96),(R (R Z7022 u54 54) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2556 113),Z7528,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3735⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z5262 u79 79),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7124 u89 89),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4050⟩⟩,⟨⟨⟨Z267,Z4358,Z267,Z267⟩,⟨Z1351,(R Z6357 u89 89),Z1351,Z1351⟩,⟨Z2189,(R Z7258 u99 99),Z2189,Z2189⟩,⟨Z3318,(R Z7738 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R (R u75 (R (R Z559 u67 67) u73 73) 75) u79 79),Z4642,(R (R u75 (R (R Z559 u67 67) u73 73) 75) u79 79),(R (R u75 (R (R Z559 u67 67) u73 73) 75) u79 79)⟩,⟨(R u32 Z1521 32),Z6932,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2360 48),(R (R (R Z7456 u54 54) u99 99) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3559,(R (R Z7844 u54 54) u118 118),Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5104,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1760 u66 66),Z7068,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2674,Z7551,Z2674,Z2674⟩,Z3821⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5431,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2019,Z7146,Z2019,Z2019⟩,⟨Z2999,(R (R (R (R Z7655 u54 54) u85 85) u99 99) u118 118),Z2999,Z2999⟩,Z4130⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4422,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u75 Z1396 75),(R Z6463 u85 85),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u48 Z2248 48),(R (R Z7283 u54 54) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3399,(R Z7770 u99 99),Z3399,Z3399⟩⟩,⟨⟨Z628,(R Z4734 u79 79),Z628,Z628⟩,⟨(R u96 Z1559 96),(R (R Z6966 u54 54) u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R (R Z7481 u54 54) u118 118),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3635⟩,⟨⟨Z967,Z5163,Z967,Z967⟩,⟨(R u68 Z1857 68),(R Z7086 u99 99),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2797,(R (R Z7579 u89 89) u99 99),Z2797,Z2797⟩,Z3859⟩,⟨⟨Z1181,Z5720,Z1181,Z1181⟩,⟨(R u48 Z2048 48),Z7169,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3078,(R Z7674 u85 85),Z3078,Z3078⟩,Z4182⟩⟩,⟨⟨⟨(R (R Z351 u67 67) u79 79),Z4486,(R (R Z351 u67 67) u79 79),(R (R Z351 u67 67) u79 79)⟩,⟨(R u96 Z1440 96),(R Z6598 u99 99),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2286 112),(R Z7412 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3456,(R (R (R Z7787 u54 54) u99 99) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z679,Z4910,Z679,Z679⟩,⟨(R u32 Z1627 32),(R Z6992 u99 99),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2485 112),(R Z7506 u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3679⟩,⟨⟨(R u68 Z1021 68),(R Z5214 u79 79),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1912,(R Z7108 u85 85),Z1912,Z1912⟩,⟨Z2876,Z7611,Z2876,Z2876⟩,Z3881⟩,⟨⟨(R u32 Z1212 32),(R Z6066 u99 99),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7208,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u127 Z3132 127),(R Z7696 u89 89),(R u127 Z3132 127),(R u127 Z3132 127)⟩,(R Z4234 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z4320,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6205,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2166,(R (R Z7239 u89 89) u99 99),Z2166,Z2166⟩,⟨(R u127 Z3251 127),(R Z7719 u89 89),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4582,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1489,Z6900,Z1489,Z1489⟩,⟨Z2340,(R Z7440 u89 89),Z2340,Z2340⟩,⟨Z3517,Z7816,Z3517,Z3517⟩⟩,⟨⟨Z777,(R Z5066 u79 79),Z777,Z777⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z7030 u54 54) u118 118),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2628,(R (R (R Z7534 u54 54) u99 99) u118 118),Z2628,Z2628⟩,Z3760⟩,⟨⟨Z1095,(R Z5266 u79 79),Z1095,Z1095⟩,⟨Z1989,(R Z7128 u99 99),Z1989,Z1989⟩,⟨Z2985,(R (R Z7642 u85 85) u89 89),Z2985,Z2985⟩,Z4064⟩⟩,⟨⟨⟨Z275,Z4378,Z275,Z275⟩,⟨(R Z1355 u89 89),(R (R Z6382 u54 54) u118 118),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2212 u11 11),(R Z7262 u99 99),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3333,(R (R Z7743 u54 54) u118 118),Z3333,Z3333⟩⟩,⟨⟨(R (R u75 (R (R Z564 u67 67) u73 73) 75) u79 79),Z4662,(R (R u75 (R (R Z564 u67 67) u73 73) 75) u79 79),(R (R u75 (R (R Z564 u67 67) u73 73) 75) u79 79)⟩,⟨(R u32 Z1531 32),(R (R Z6941 u54 54) u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2364 48),(R Z7460 u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3591⟩,⟨⟨Z924,Z5122,Z924,Z924⟩,⟨Z1770,Z7072,Z1770,Z1770⟩,⟨(R Z2678 u115 115),(R (R Z7558 u54 54) u118 118),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3829⟩,⟨⟨Z1149,Z5435,Z1149,Z1149⟩,⟨(R Z2026 u99 99),Z7151,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R Z7659 u85 85) u99 99),(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩,Z4146⟩⟩,⟨⟨⟨Z308,Z4438,Z308,Z308⟩,⟨(R u75 Z1406 75),(R (R (R Z6514 u54 54) u89 89) u118 118),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2255 48),Z7291,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3433,(R Z7774 u99 99),Z3433,Z3433⟩⟩,⟨⟨Z652,(R Z4768 u79 79),Z652,Z652⟩,⟨(R u32 Z1573 32),(R (R (R Z6977 u54 54) u85 85) u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2461 48),(R Z7489 u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3649⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5183,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u68 Z1863 68),Z7091,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u127 Z2821 127),(R Z7584 u89 89),(R u127 Z2821 127),(R u127 Z2821 127)⟩,Z3863⟩,⟨⟨Z1193,Z5744,Z1193,Z1193⟩,⟨(R u112 Z2064 112),(R Z7190 u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3087,(R (R (R Z7681 u54 54) u85 85) u118 118),Z3087,Z3087⟩,(R Z4198 u79 79)⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4514,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1450 96),(R (R Z6682 u54 54) u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2303,(R (R Z7418 u54 54) u118 118),Z2303,Z2303⟩,⟨Z3463,(R Z7791 u99 99),Z3463,Z3463⟩⟩,⟨⟨Z702,(R Z4923 u79 79),Z702,Z702⟩,⟨(R u32 Z1636 32),(R (R (R Z7004 u54 54) u99 99) u118 118),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2508 113),(R Z7510 u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3688⟩,⟨⟨(R u68 Z1025 68),(R Z5224 u79 79),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1922,(R Z7112 u85 85),Z1922,Z1922⟩,⟨(R (R Z2892 u118 118) u128 128),Z7617,(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩,Z3986⟩,⟨⟨(R u32 Z1219 32),Z6114,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2131 u73 73),Z7217,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u127 Z3143 127),(R (R (R (R Z7700 u54 54) u89 89) u99 99) u118 118),(R u127 Z3143 127),(R u127 Z3143 127)⟩,(R Z4246 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28335 ok28335)
