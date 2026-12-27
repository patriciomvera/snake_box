import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s16936 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 9150548940839411433544) (lf 548875) (lf 548875)) (node (lf 3825655861) (lf 82472901722126) (lf 3825655861) (lf 3825655861)) (node (lf 6376054815) (lf 137447141605446) (lf 6376054815) (lf 6376054815)) (lf 3539321)) (node (node (lf 95668115996815) (lf 1318950) (lf 95668115996815) (lf 95668115996815)) (node (lf 1515697) (lf 107762474844186) (lf 1515697) (lf 1515697)) (lf 136355885252788) (lf 900822184887869498)) (node (node (lf 10404368998033204142090) (lf 141300398391364) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1695823) (lf 82466727821334) (lf 1695823) (lf 1695823)) (lf 3449251) (lf 8043537106642709839900)) (node (node (lf 12349415560) (lf 5534662810227242549260) (lf 12349415560) (lf 12349415560)) (node (lf 999917878962176150) (lf 107760058925092) (lf 999917878962176150) (lf 999917878962176150)) (lf 3178821) (lf 9150548923247225389096))) (node (node (node (lf 110511187435657) (lf 9372063014101892137072) (lf 110511187435657) (lf 110511187435657)) (node (lf 94905178124558541550665754) (lf 693632411296284686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1827025) (lf 3506559)) (node (node (lf 114908697059465) (lf 141297310908438) (lf 114908697059465) (lf 114908697059465)) (node (lf 117111747322053) (lf 409638) (lf 117111747322053) (lf 117111747322053)) (lf 69827377979483) (lf 1117005965339246659)) (node (node (lf 10478164998020239958028) (lf 141304022384744) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 5436416017) (lf 82471291338774) (lf 5436416017) (lf 5436416017)) (lf 3293463) (lf 8043681221830785957916)) (node (node (lf 3020201997) (lf 675616912469835788) (lf 3020201997) (lf 3020201997)) (node (lf 14564384921) (lf 945863679390810150) (lf 14564384921) (lf 14564384921)) (lf 3490127) (lf 8043618181331607306286))) (node (node (node (lf 42332338626571) (lf 725164211797442572) (lf 42332338626571) (lf 42332338626571)) (node (lf 16980091067) (lf 1125977980355788814) (lf 16980091067) (lf 16980091067)) (lf 62129453998121) (lf 774704902311346204)) (node (node (lf 87421443301523) (lf 1125988427864424474) (lf 87421443301523) (lf 87421443301523)) (node (lf 57729259987013) (lf 13153910852) (lf 57729259987013) (lf 57729259987013)) (lf 1153060609606975708) (lf 8043618164838932889616)) (node (node (lf 7010483411371519295630) (lf 7748272096877392019464) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 120410953375891) (lf 84669643391002) (lf 120410953375891) (lf 120410953375891)) (lf 3195173) (lf 7600896314765679738910)) (node (node (lf 3288702993) (lf 76970511859724) (lf 3288702993) (lf 3288702993)) (node (lf 16846135515) (lf 107759119401010) (lf 16846135515) (lf 16846135515)) (lf 3539291) (lf 8043618185729653817398))) (node (node (node (lf 918820095555379332) (lf 882794047180668942) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819292319) (lf 1125977980356362254) (lf 12819292319) (lf 12819292319)) (lf 17114456239) (lf 1116985074618228776)) (node (node (lf 119309428007063) (lf 141304022384678) (lf 119309428007063) (lf 119309428007063)) (node (lf 14698537165) (lf 16375513192) (lf 14698537165) (lf 14698537165)) (lf 2105597) (lf 8043618169236979400728)) (node (node (lf 160532187643941) (lf 74774038741000) (lf 160532187643941) (lf 160532187643941)) (node (lf 134704738771141) (lf 84669643669530) (lf 134704738771141) (lf 134704738771141)) (lf 3359023) (lf 9150368779262130241576)) (node (node (lf 1482805) (lf 76973062111244) (lf 1482805) (lf 1482805)) (node (lf 6241755165) (lf 107759387852868) (lf 6241755165) (lf 6241755165)) (lf 3211625) (lf 8855337977568157040698)))) (node (node (node (node (lf 9463472261) (lf 9298276015816687157320) (lf 9463472261) (lf 9463472261)) (node (lf 8120639541) (lf 107761669537806) (lf 8120639541) (lf 8120639541)) (node (lf 14967070927) (lf 115455969525842) (lf 14967070927) (lf 14967070927)) (lf 3277179)) (node (node (lf 113261375897743) (lf 13154656324) (lf 113261375897743) (lf 113261375897743)) (node (lf 2105521) (lf 10335649818) (lf 2105521) (lf 2105521)) (lf 66528440148023) (lf 1116994970222878778)) (node (node (lf 120409073901723) (lf 10805411910) (lf 120409073901723) (lf 120409073901723)) (node (lf 1504253957890424846) (lf 82470620135446) (lf 1504253957890424846) (lf 1504253957890424846)) (lf 3383707) (lf 6862999529118679597084)) (node (node (lf 7181033517) (lf 7748272099076415275020) (lf 7181033517) (lf 7181033517)) (node (lf 122060220809366) (lf 7919419428) (lf 122060220809366) (lf 122060220809366)) (lf 3211591) (lf 9372026945722454507560))) (node (node (node (lf 900803498022609028) (lf 10805641224) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1126004373065261210) (lf 693632414920163342) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 2105565) (lf 837748700024881168)) (node (node (lf 7674638256168252833928) (lf 141297579245594) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 116561924391109) (lf 852006) (lf 116561924391109) (lf 116561924391109)) (lf 13946297033705294348346) (lf 1144046255204073539)) (node (node (lf 1302559) (lf 141304022384758) (lf 1302559) (lf 1302559)) (node (lf 14027448465) (lf 9002893895968383074326) (lf 14027448465) (lf 14027448465)) (lf 3490073) (lf 8855419025868775440412)) (node (node (lf 103365905588364) (lf 9002686724887965515788) (lf 103365905588364) (lf 103365905588364)) (node (lf 16711885001) (lf 1126007667169984550) (lf 16711885001) (lf 16711885001)) (lf 3277139) (lf 8855337970971087274030))) (node (node (node (lf 42334217707533) (lf 882794047046451212) (lf 42334217707533) (lf 42334217707533)) (node (lf 16980091037) (lf 78072305303566) (lf 16980091037) (lf 16980091037)) (lf 893035) (lf 927827290380328988)) (node (node (lf 118209782161559) (lf 17247830052) (lf 118209782161559) (lf 118209782161559)) (node (lf 57729259986953) (lf 13154304068) (lf 57729259986953) (lf 57729259986953)) (lf 2089087) (lf 6862891440528599253016)) (node (node (lf 8191210140627843072142) (lf 9127116808) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119861130453138) (lf 84669643407386) (lf 119861130453138) (lf 119861130453138)) (lf 3162407) (lf 9297996769550045495326)) (node (node (lf 11879702697) (lf 1125976880844144652) (lf 11879702697) (lf 11879702697)) (node (lf 16846151899) (lf 115454224416818) (lf 16846151899) (lf 16846151899)) (lf 3440993) (lf 8855337975369133785142))) (node (node (node (lf 1171471) (lf 945844441963970574) (lf 1171471) (lf 1171471)) (node (lf 516145) (lf 10066739222) (lf 516145) (lf 516145)) (lf 13577380161131920359472) (lf 900814488306475052)) (node (node (lf 1269787) (lf 141301337702450) (lf 1269787) (lf 1269787)) (node (lf 1786060) (lf 966764) (lf 1786060) (lf 1786060)) (lf 3187075) (lf 9372026936926361485336)) (node (node (lf 161631833489447) (lf 74771488718856) (lf 161631833489447) (lf 161631833489447)) (node (lf 1098999269854716100) (lf 84670315069466) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3277107) (lf 8855256902879259574312)) (node (node (lf 16376070325) (lf 945832893065248780) (lf 16376070325) (lf 16376070325)) (node (lf 14832853149) (lf 945863680867319876) (lf 14832853149) (lf 14832853149)) (lf 3285391) (lf 9150548933142830039098)))) (node (node (node (node (lf 22541666230281) (lf 9372026966613175435342) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622839) (lf 675618011981463566) (lf 16711622839) (lf 16711622839)) (node (lf 14967038111) (lf 137447141720168) (lf 14967038111) (lf 14967038111)) (lf 3416479)) (node (node (lf 26939175854089) (lf 1319020) (lf 26939175854089) (lf 26939175854089)) (node (lf 581699) (lf 311332) (lf 581699) (lf 581699)) (lf 2039929) (lf 963880277192015939)) (node (node (lf 981886983952629915) (lf 141304022384710) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14966972559) (lf 882787994900414486) (lf 14966972559) (lf 14966972559)) (lf 3260687) (lf 7379535384781250838556)) (node (node (lf 7181033483) (lf 9395552268) (lf 7181033483) (lf 7181033483)) (node (lf 8120901717) (lf 115456640434212) (lf 8120901717) (lf 8120901717)) (lf 3375433) (lf 7527109346167288709164))) (node (node (node (lf 1006739467) (lf 1157532865501102088) (lf 1006739467) (lf 1006739467)) (node (lf 4094124077) (lf 78070023487502) (lf 4094124077) (lf 4094124077)) (lf 1777825) (lf 963849490866397200)) (node (node (lf 115459056910483) (lf 141297579343898) (lf 115459056910483) (lf 115459056910483)) (node (lf 47834058006599) (lf 16778215462) (lf 47834058006599) (lf 47834058006599)) (lf 139654890217658) (lf 8043483056850111528976)) (node (node (lf 34636696870927) (lf 630578721601978376) (lf 34636696870927) (lf 34636696870927)) (node (lf 14027399313) (lf 945838392368316438) (lf 14027399313) (lf 14027399313)) (lf 3375389) (lf 9372026939125384740892)) (node (node (lf 12617883788) (lf 693631313126834188) (lf 12617883788) (lf 12617883788)) (node (lf 51133398278171) (lf 115455969345574) (lf 51133398278171) (lf 51133398278171)) (lf 3424597) (lf 9371909855430677545006))) (node (node (node (lf 112709673787525) (lf 141296640294924) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228341791) (lf 882783599538503694) (lf 4228341791) (lf 4228341791)) (lf 62129722466349) (lf 900806791725080606)) (node (node (lf 963857191877664914) (lf 107756703236129) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 99135754527527676485877768) (lf 16375513158) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 14093889002893308837950) (lf 7379409281792660979736)) (node (node (lf 270361) (lf 5682272789415183171592) (lf 270361) (lf 270361)) (node (lf 64327135158341) (lf 84669375070234) (lf 64327135158341) (lf 64327135158341)) (lf 3309863) (lf 8043735266125826129950)) (node (node (lf 11879686289) (lf 945832893064986636) (lf 11879686289) (lf 11879686289)) (node (lf 16846119067) (lf 137447141326898) (lf 16846119067) (lf 16846119067)) (lf 3539297) (lf 9371900852629469298742))) (node (node (node (lf 43433863553039) (lf 88520216461326) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564857) (lf 10067181590) (lf 1564857) (lf 1564857)) (lf 68727597867061) (lf 981879282807103532)) (node (node (lf 32437539397643) (lf 17247944754) (lf 32437539397643) (lf 32437539397643)) (node (lf 59928551661581) (lf 16778215542) (lf 59928551661581) (lf 59928551661581)) (lf 3252619) (lf 7526983236581629083676)) (node (node (lf 22542605918217) (lf 945830694041993224) (lf 22542605918217) (lf 22542605918217)) (node (lf 65426781003799) (lf 4698030116) (lf 65426781003799) (lf 65426781003799)) (lf 3350935) (lf 8043618178033072422952)) (node (node (lf 65424767508503) (lf 945832894541742092) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832738461) (lf 1126007667170279492) (lf 14832738461) (lf 14832738461)) (lf 3539313) (lf 9150566947541339553850)))) (node (node (node (node (lf 92919001325701) (lf 9150666042126304673878) (lf 92919001325701) (lf 92919001325701)) (node (lf 3959840795) (lf 7748308128972945932302) (lf 3959840795) (lf 3959840795)) (lf 778329) (lf 3359103)) (node (node (lf 82209907429036952849055752) (lf 1319030) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11953868503918762827842) (lf 14093533220) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 140754200461528) (lf 1080976068271767619)) (node (node (lf 51129237069837) (lf 1126015366369067090) (lf 51129237069837) (lf 51129237069837)) (node (lf 5436465225) (lf 82468070113302) (lf 5436465225) (lf 5436465225)) (lf 3457297) (lf 9150422815860589019164)) (node (node (lf 1342130966160048138) (lf 9396125708) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 8120901657) (lf 137447141638180) (lf 8120901657) (lf 8120901657)) (lf 3391821) (lf 6863008546213539004462))) (node (node (node (lf 122891) (lf 725157614727577612) (lf 122891) (lf 122891)) (node (lf 4094009373) (lf 78070023503886) (lf 4094009373) (lf 4094009373)) (lf 876611) (lf 774702703288090648)) (node (node (lf 47832447000599) (lf 1157540563290570778) (lf 47832447000599) (lf 47832447000599)) (node (lf 1468220762757849154) (lf 852018) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 68727732019293) (lf 7895918111459421437968)) (node (node (lf 86441664369572614550798350) (lf 639585916293333000) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1522266157846519874) (lf 84665751076890) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 3359007) (lf 7895981169550786134046)) (node (node (lf 11142112670088899641358) (lf 9224065668171392303116) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12765696388745191374874) (lf 7919730726) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3473751) (lf 7896044232040197341236))) (node (node (node (lf 112710479093893) (lf 725164211931660302) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243487) (lf 78072573902862) (lf 4228243487) (lf 4228243487)) (lf 1974447) (lf 774711499381112872)) (node (node (lf 10330573028833030774806) (lf 17247830054) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 118761216090308) (lf 134154512400466) (lf 118761216090308) (lf 118761216090308)) (lf 1056893) (lf 6862999526919656341528)) (node (node (lf 1319065) (lf 693629116653715464) (lf 1319065) (lf 1319065)) (node (lf 134704738771155) (lf 882790196608270362) (lf 134704738771155) (lf 134704738771155)) (lf 3244331) (lf 9371927861033094037534)) (node (node (lf 32439284441139) (lf 882782497342373900) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241869853) (lf 7248609330) (lf 6241869853) (lf 6241869853)) (lf 3260771) (lf 9150666024534118629430))) (node (node (node (lf 9961593105864873598986) (lf 10805788698) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1548473) (lf 137449020801046) (lf 1548473) (lf 1548473)) (lf 139104933028021) (lf 1144008871808360492)) (node (node (lf 50029859659787) (lf 107760797139012) (lf 50029859659787) (lf 50029859659787)) (node (lf 14832738501) (lf 693636813235109910) (lf 14832738501) (lf 14832738501)) (lf 3318163) (lf 9150296715071022415900)) (node (node (lf 57727649128457) (lf 74774710386696) (lf 57727649128457) (lf 57727649128457)) (node (lf 103367511432038389123694614) (lf 137447141163044) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3473729) (lf 7896107275837910876200)) (node (node (lf 65424633159703) (lf 1098955282677858316) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523604059) (lf 115455969345606) (lf 8523604059) (lf 8523604059)) (lf 3408249) (lf 9372026955618059157562))))) (node (node (node (node (node (lf 17314627594) (lf 9150566955237920948296) (lf 17314627594) (lf 17314627594)) (node (lf 3825655833) (lf 9529753614) (lf 3825655833) (lf 3825655833)) (node (lf 6375989279) (lf 7919730758) (lf 6375989279) (lf 6375989279)) (lf 3187075)) (node (node (lf 113260302041231) (lf 2105382) (lf 113260302041231) (lf 113260302041231)) (node (lf 1515681) (lf 10335338522) (lf 1515681) (lf 1515681)) (lf 138554908508340) (lf 927843783054745658)) (node (node (lf 10404369013426501148682) (lf 1126007669787672644) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1504253957957607494) (lf 882787994900398102) (lf 1504253957957607494) (lf 1504253957957607494)) (lf 3482023) (lf 8043555121041219354652)) (node (node (lf 101166882300040) (lf 5682236762817187397644) (lf 101166882300040) (lf 101166882300040)) (node (lf 999917878962176150) (lf 1126007667169984548) (lf 999917878962176150) (lf 999917878962176150)) (lf 3293509) (lf 9150566937645734903848))) (node (node (node (lf 110512261177481) (lf 9372081028500401651824) (lf 110512261177481) (lf 110512261177481)) (node (lf 104466222637210) (lf 7231817309306648477710) (lf 104466222637210) (lf 104466222637210)) (lf 2105567) (lf 702640711203520528)) (node (node (lf 7674566190327676371080) (lf 882794047717539862) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 112713432342661) (lf 13153894438) (lf 112713432342661) (lf 112713432342661)) (lf 69827377979451) (lf 1080981565829988419)) (node (node (lf 990895282853224602) (lf 141303619682412) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 7583965201) (lf 882787995034877974) (lf 7583965201) (lf 7583965201)) (lf 3326231) (lf 8043699236229295472668)) (node (node (lf 7315234853) (lf 675616913275142156) (lf 7315234853) (lf 7315234853)) (node (lf 14564368585) (lf 107759119400998) (lf 14564368585) (lf 14564368585)) (lf 3539279) (lf 8855274920576303972398))) (node (node (node (lf 42333143932939) (lf 88520081571852) (lf 42333143932939) (lf 42333143932939)) (node (lf 12685058221) (lf 882783596854001678) (lf 12685058221) (lf 12685058221)) (lf 66527500509225) (lf 837755297094647836)) (node (node (lf 100615582834835) (lf 1157562553523453978) (lf 100615582834835) (lf 100615582834835)) (node (lf 40136939708425) (lf 115461874925636) (lf 40136939708425) (lf 40136939708425)) (lf 9445872513900345000124) (lf 7527172381168909221904)) (node (node (lf 8191075032088930599054) (lf 639585920856735752) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 119861130461395) (lf 84665751093274) (lf 119861130461395) (lf 119861130461395)) (lf 3227941) (lf 8043618172535514284062)) (node (node (lf 3288670225) (lf 945832893064970252) (lf 3288670225) (lf 3288670225)) (node (lf 14967070931) (lf 107759387836466) (lf 14967070931) (lf 14967070931)) (lf 3318163) (lf 8855274924974350483510))) (node (node (node (lf 918828891648401540) (lf 1157532865903755278) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819226783) (lf 84672461881366) (lf 12819226783) (lf 12819226783)) (lf 139654084542638) (lf 783720897659125804)) (node (node (lf 972878685320454294) (lf 107762944606258) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 14631420108) (lf 966760) (lf 14631420108) (lf 14631420108)) (lf 2105593) (lf 7822320290746845429784)) (node (node (lf 160532187676709) (lf 945830694041731080) (lf 160532187676709) (lf 160532187676709)) (node (lf 134705007206597) (lf 1125984577425817626) (lf 134705007206597) (lf 134705007206597)) (lf 3506479) (lf 6863008542915004121128)) (node (node (lf 64324987412517) (lf 882782497476739084) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369885) (lf 1098986069003124804) (lf 8389369885) (lf 8389369885)) (lf 3309929) (lf 9150485882748046737466)))) (node (node (node (node (lf 13221568645) (lf 9372062992111659581512) (lf 13221568645) (lf 13221568645)) (node (lf 8120639529) (lf 115458251046926) (lf 8120639529) (lf 8120639529)) (node (lf 14967070879) (lf 115456640614482) (lf 14967070879) (lf 14967070879)) (lf 3342715)) (node (node (lf 1187857) (lf 1318982) (lf 1187857) (lf 1187857)) (node (lf 2105505) (lf 134150754304026) (lf 2105505) (lf 2105505)) (lf 69826975031351) (lf 1135009369000796218)) (node (node (lf 120409073868947) (lf 10805493830) (lf 120409073868947) (lf 120409073868947)) (node (lf 1712335) (lf 1098960780235407382) (lf 1712335) (lf 1712335)) (lf 3244301) (lf 8043591149838238384156)) (node (node (lf 7181017099) (lf 82472767504396) (lf 7181017099) (lf 7181017099)) (node (lf 1777753) (lf 137447141326884) (lf 1777753) (lf 1777753)) (lf 3260743) (lf 9298275998224501112872))) (node (node (node (lf 900812294115631236) (lf 17248092168) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 137451571470490) (lf 693632415188598798) (lf 137451571470490) (lf 137451571470490)) (lf 1810593) (lf 900799095143686160)) (node (node (lf 10403111059) (lf 84665751052314) (lf 10403111059) (lf 10403111059)) (node (lf 112163609419908) (lf 884774) (lf 112163609419908) (lf 112163609419908)) (lf 13946306040904549089338) (lf 5829873768000938803216)) (node (node (lf 17044242358287) (lf 630578717038575624) (lf 17044242358287) (lf 17044242358287)) (node (lf 14027432137) (lf 9224254824853300346902) (lf 14027432137) (lf 14027432137)) (lf 3522841) (lf 9150566931048665137180)) (node (node (lf 12617908397) (lf 9224047653772882788364) (lf 12617908397) (lf 12617908397)) (node (lf 14564270233) (lf 115454224416806) (lf 14564270233) (lf 14564270233)) (lf 3293523) (lf 9150485876150976970798))) (node (node (node (lf 42334217805837) (lf 88520081850380) (lf 42334217805837) (lf 42334217805837)) (node (lf 9298010295745849426076) (lf 78072573739022) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1007723) (lf 981870486714081308)) (node (node (lf 100615985488019) (lf 17247862820) (lf 100615985488019) (lf 100615985488019)) (node (lf 57729259970569) (lf 14093533254) (lf 57729259970569) (lf 57729259970569)) (lf 14093889002893577470046) (lf 7379400274593406222360)) (node (node (lf 1318945) (lf 9127215112) (lf 1318945) (lf 1318945)) (node (lf 1744981) (lf 882790193923768346) (lf 1744981) (lf 1744981)) (lf 3211559) (lf 9371783745845017919518)) (node (node (lf 11879702673) (lf 76969169698828) (lf 11879702673) (lf 11879702673)) (node (lf 16846119123) (lf 6979895346) (lf 16846119123) (lf 16846119123)) (lf 3473761) (lf 9150485880549023481910))) (node (node (node (lf 17043571204107) (lf 88520216346638) (lf 17043571204107) (lf 17043571204107)) (node (lf 1056831) (lf 107762206408726) (lf 1056831) (lf 1056831)) (lf 140753663295664) (lf 918828887084392492)) (node (node (lf 17044376608779) (lf 17247830066) (lf 17044376608779) (lf 17044376608779)) (node (lf 1786062) (lf 16778215532) (lf 1786062) (lf 1786062)) (lf 3195139) (lf 6346391615862070296604)) (node (node (lf 161631833538599) (lf 74774038855688) (lf 161631833538599) (lf 161631833538599)) (node (lf 1761367) (lf 1125984577426128922) (lf 1761367) (lf 1761367)) (lf 3309875) (lf 9150404808059149271080)) (node (node (lf 16376103093) (lf 76972793839628) (lf 16376103093) (lf 16376103093)) (node (lf 14832804045) (lf 945863681135755332) (lf 14832804045) (lf 14832804045)) (lf 3457393) (lf 9298122885732774887482)))) (node (node (node (node (lf 40133852274697) (lf 9372026969911710318676) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416524441) (lf 675618012786769934) (lf 12416524441) (lf 12416524441)) (node (lf 17114587343) (lf 1126034055449444460) (lf 17114587343) (lf 17114587343)) (lf 3441021)) (node (node (lf 44531361898505) (lf 2105452) (lf 44531361898505) (lf 44531361898505)) (node (lf 680003) (lf 409636) (lf 680003) (lf 680003)) (lf 66528440393833) (lf 1080973869248479299)) (node (node (lf 981886983818403986) (lf 141301337882706) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1695887) (lf 82468070014998) (lf 1695887) (lf 1695887)) (lf 3293455) (lf 7822257242551085383708)) (node (node (lf 7181131787) (lf 9395650572) (lf 7181131787) (lf 7181131787)) (node (lf 5973385241) (lf 1126015363751493668) (lf 5973385241) (lf 5973385241)) (lf 3424585) (lf 8043618180232095678508))) (node (node (node (lf 1812045835) (lf 1157540562082611208) (lf 1812045835) (lf 1812045835)) (node (lf 4094124061) (lf 945833992576598030) (lf 4094124061) (lf 4094124061)) (lf 2105553) (lf 1080943082922860560)) (node (node (lf 1237015) (lf 882794047985975322) (lf 1237015) (lf 1237015)) (node (lf 12027664488512367419458) (lf 13153894450) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 139654822838458) (lf 6346391609265000529936)) (node (node (lf 52228882915343) (lf 9224002615577585745928) (lf 52228882915343) (lf 52228882915343)) (node (lf 1728595) (lf 9002956946363166375958) (lf 1728595) (lf 1728595)) (lf 3391773) (lf 7379454321087469649950)) (node (node (lf 103365905588364) (lf 7748326142271943819276) (lf 103365905588364) (lf 103365905588364)) (node (lf 67626206978075) (lf 7248609318) (lf 67626206978075) (lf 67626206978075)) (lf 3539285) (lf 9150666020136072118318))) (node (node (node (lf 95118293082253) (lf 88520082243596) (lf 95118293082253) (lf 95118293082253)) (node (lf 8523341883) (lf 882783600209592334) (lf 8523341883) (lf 8523341883)) (lf 68726792233005) (lf 927828389891956766)) (node (node (lf 963870386017198226) (lf 107760797122598) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 99135754527527676485861384) (lf 966726) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1153061709118423230) (lf 7895918115857467949080)) (node (node (lf 270353) (lf 9224047651573859532808) (lf 270353) (lf 270353)) (node (lf 12544200349672429731908) (lf 84669643505690) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3326247) (lf 8855419026968287068190)) (node (node (lf 16174686381) (lf 76973062012940) (lf 16174686381) (lf 16174686381)) (node (lf 9224371956933029675162) (lf 115455700910130) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162467) (lf 8855401025763917086774))) (node (node (node (lf 43432789794827) (lf 141296774594574) (lf 43432789794827) (lf 43432789794827)) (node (lf 1564849) (lf 10067214358) (lf 1564849) (lf 1564849)) (lf 66528305913909) (lf 1080958476085649452)) (node (node (lf 50029725442059) (lf 137449758998578) (lf 50029725442059) (lf 50029725442059)) (node (lf 12249124504285802504204) (lf 693636809342795798) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 3260675) (lf 7600770212876601507868)) (node (node (lf 57727112241189) (lf 74773770584072) (lf 57727112241189) (lf 57727112241189)) (node (lf 65426780905495) (lf 115454224252964) (lf 65426780905495) (lf 65426780905495)) (lf 3375425) (lf 8855274917277769089064)) (node (node (lf 30239992635415) (lf 945832894810177548) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353181) (lf 1126007667170312260) (lf 16980353181) (lf 16980353181)) (lf 3211639) (lf 9298140900131284402234)))) (node (node (node (node (lf 110511187370117) (lf 9372026971011221946454) (lf 110511187370117) (lf 110511187370117)) (node (lf 8254873651) (lf 675618016410648590) (lf 8254873651) (lf 8254873651)) (lf 106390194915959185433296928) (lf 3383707)) (node (node (lf 79724190736521) (lf 16778535034) (lf 79724190736521) (lf 79724190736521)) (node (lf 1459208065542299714) (lf 852004) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 1153058410180837560) (lf 1135019264605519939)) (node (node (lf 10478164982626875817996) (lf 1157562557281550418) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 7583965263) (lf 945838390623223830) (lf 7583965263) (lf 7583965263)) (lf 3490065) (lf 9297996768450533867548)) (node (node (lf 1342130966965354506) (lf 134149814779916) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 14564384981) (lf 137447141720100) (lf 14564384981) (lf 14564384981)) (lf 3359055) (lf 7896026214343152943150))) (node (node (node (lf 221195) (lf 10805673996) (lf 221195) (lf 221195)) (node (lf 8389107757) (lf 945833992576614414) (lf 8389107757) (lf 8389107757)) (lf 23757406274) (lf 837753098071392280)) (node (node (lf 47832447049751) (lf 88521021685786) (lf 47832447049751) (lf 47832447049751)) (node (lf 1646665) (lf 884786) (lf 1646665) (lf 1646665)) (lf 114852675792889672658419772) (lf 8043492064049366286352)) (node (node (lf 86441664369572614550765582) (lf 639585917232857096) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 120410953392339) (lf 882790193923653658) (lf 120410953392339) (lf 120410953392339)) (lf 3408159) (lf 6862999530218191224862)) (node (node (lf 11879702671) (lf 76968364376076) (lf 11879702671) (lf 11879702671)) (node (lf 14832853203) (lf 137447141720102) (lf 14832853203) (lf 14832853203)) (lf 3359067) (lf 9372026952319524274228))) (node (node (node (lf 112711552835717) (lf 88520215805966) (lf 112711552835717) (lf 112711552835717)) (node (lf 8523341871) (lf 945833994053369870) (lf 8523341871) (lf 8523341871)) (lf 16174932143) (lf 837761894164414504)) (node (node (lf 84628054252200188107210760) (lf 17247862822) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 972891882211803272) (lf 14093828178) (lf 972891882211803272) (lf 972891882211803272)) (lf 1056889) (lf 7379508360984463310872)) (node (node (lf 1319057) (lf 9224065665972369047560) (lf 1319057) (lf 1319057)) (node (lf 121510330785989) (lf 9224254827052323602458) (lf 121510330785989) (lf 121510330785989)) (lf 3260715) (lf 9372026940224896368670)) (node (node (lf 168228903354419) (lf 76970511974412) (lf 168228903354419) (lf 168228903354419)) (node (lf 8389369941) (lf 137447141638194) (lf 8389369941) (lf 8389369941)) (lf 3309923) (lf 9372026953419035902006))) (node (node (node (lf 96217938927759) (lf 17248239642) (lf 96217938927759) (lf 96217938927759)) (node (lf 1548465) (lf 10335059994) (lf 1548465) (lf 1548465)) (lf 136905641074869) (lf 837765192699297838)) (node (node (lf 50031738740763) (lf 945863684692525124) (lf 50031738740763) (lf 50031738740763)) (node (lf 13758931085) (lf 9002704744784033169430) (lf 13758931085) (lf 13758931085)) (lf 3326211) (lf 9297870667660967264284)) (node (node (lf 101166882300040) (lf 74774710419464) (lf 101166882300040) (lf 101166882300040)) (node (lf 119311441748119) (lf 107756837699620) (lf 119311441748119) (lf 119311441748119)) (lf 3506497) (lf 8043681228427855724584)) (node (node (lf 104465954168982) (lf 76973733675020) (lf 104465954168982) (lf 104465954168982)) (node (lf 6376087583) (lf 1098993765584617542) (lf 6376087583) (lf 6376087583)) (lf 3424633) (lf 9372062984415078187066))))) (node (node (node (node (node (lf 1204357) (lf 9298239987019668127816) (lf 1204357) (lf 1204357)) (node (lf 8120639543) (lf 9529769998) (lf 8120639543) (lf 8120639543)) (node (lf 8523603999) (lf 137447141638214) (lf 8523603999) (lf 8523603999)) (lf 3219847)) (node (node (lf 113261375783055) (lf 1318962) (lf 113261375783055) (lf 113261375783055)) (node (lf 2105529) (lf 115459056353306) (lf 2105529) (lf 2105529)) (lf 69827109511255) (lf 963872580610580538)) (node (node (lf 102814874558611) (lf 115459526115398) (lf 102814874558611) (lf 102814874558611)) (node (lf 1504246261309030414) (lf 82468069998614) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 3514795) (lf 6862972507520915324956)) (node (node (lf 101166882300040) (lf 639588115316588556) (lf 101166882300040) (lf 101166882300040)) (node (lf 118761685926038) (lf 115454224416804) (lf 118761685926038) (lf 118761685926038)) (lf 3342661) (lf 9150666016837537234984))) (node (node (node (lf 110512261243017) (lf 1319041) (lf 110512261243017) (lf 110512261243017)) (node (lf 137451705696443) (lf 693632412638461966) (lf 137451705696443) (lf 137451705696443)) (lf 1826977) (lf 711647910458277904)) (node (node (lf 7674638256168252850316) (lf 1157559254720086038) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 117111478853765) (lf 573478) (lf 117111478853765) (lf 117111478853765)) (lf 68727731871803) (lf 1117024657037197379)) (node (node (lf 8117414157133615939724) (lf 10805493868) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14027448525) (lf 7748515298953851863062) (lf 14027448525) (lf 14027448525)) (lf 3408153) (lf 8043708243428550230044)) (node (node (lf 7315234829) (lf 7748308127873434304524) (lf 7315234829) (lf 7315234829)) (node (lf 16711885013) (lf 107759387836454) (lf 16711885013) (lf 16711885013)) (lf 3162451) (lf 9297996778346138517550))) (node (node (node (lf 24740957921293) (lf 141296639705100) (lf 24740957921293) (lf 24740957921293)) (node (lf 16980091061) (lf 78070023602190) (lf 16980091061) (lf 16980091061)) (lf 1621361843598065704) (lf 900805692213452828)) (node (node (lf 118207768879251) (lf 17247387684) (lf 118207768879251) (lf 118207768879251)) (node (lf 57729796874311) (lf 13154189380) (lf 57729796874311) (lf 57729796874311)) (lf 1153060609606779068) (lf 9372026932528314974224)) (node (node (lf 8191210140627843104918) (lf 84671522357256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117661972979858) (lf 84667093270554) (lf 117661972979858) (lf 117661972979858)) (lf 3309861) (lf 8855274911780210950174)) (node (node (lf 7583703081) (lf 76973061996556) (lf 7583703081) (lf 7583703081)) (node (lf 138003676356819) (lf 107760058925106) (lf 138003676356819) (lf 138003676356819)) (lf 3375457) (lf 9150422830154240180278))) (node (node (node (lf 918828892453732493) (lf 88520216068110) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 17114325151) (lf 10066624534) (lf 17114325151) (lf 17114325151)) (lf 1974385) (lf 810742495423397932)) (node (node (lf 7969822190145161576584) (lf 17247551538) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 14631420108) (lf 16778215528) (lf 14631420108) (lf 14631420108)) (lf 2105585) (lf 8043681219631762702360)) (node (node (lf 30239724216359) (lf 1125974681820905480) (lf 30239724216359) (lf 30239724216359)) (node (lf 990910679573217476) (lf 945840591391571994) (lf 990910679573217476) (lf 990910679573217476)) (lf 3162419) (lf 7379517376979811090472)) (node (node (lf 12617973941) (lf 7748515293456293724172) (lf 12617973941) (lf 12617973941)) (node (lf 14832853205) (lf 107760058941508) (lf 14832853205) (lf 14832853205)) (lf 3178861) (lf 8043699252721969889338)))) (node (node (node (node (lf 13221601413) (lf 9372026965513663807564) (lf 13221601413) (lf 13221601413)) (node (lf 8120639513) (lf 137448483930126) (lf 8120639513) (lf 8120639513)) (node (lf 14967038159) (lf 1126015363751673938) (lf 14967038159) (lf 14967038159)) (lf 3375485)) (node (node (lf 9346855575561) (lf 14094180434) (lf 9346855575561) (lf 9346855575561)) (node (lf 9445588753034933305504) (lf 10335731738) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1684412239320891446) (lf 1144016568389754938)) (node (node (lf 837756402579759250) (lf 17247944774) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 14027448463) (lf 82471291224086) (lf 14027448463) (lf 14027448463)) (lf 3211535) (lf 6863008536317934354460)) (node (node (lf 3959808011) (lf 84671790792716) (lf 3959808011) (lf 3959808011)) (node (lf 5973401673) (lf 115455700910116) (lf 5973401673) (lf 5973401673)) (lf 3293511) (lf 9372062974519473537064))) (node (node (node (lf 900812294652502148) (lf 725162012505718792) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 137451705688218) (lf 78068681310222) (lf 137451705688218) (lf 137451705688218)) (lf 1777873) (lf 918813493921603600)) (node (node (lf 14161207443) (lf 88521021210650) (lf 14161207443) (lf 14161207443)) (node (lf 116561655931012) (lf 16375513126) (lf 116561655931012) (lf 116561655931012)) (lf 139105067032763) (lf 6862891436130552741904)) (node (node (lf 34636696870935) (lf 630578717172793352) (lf 34636696870935) (lf 34636696870935)) (node (lf 16174948557) (lf 82470620413974) (lf 16174948557) (lf 16174948557)) (lf 3277083) (lf 9298140883638609985564)) (node (node (lf 11812577420) (lf 693631310845132812) (lf 11812577420) (lf 11812577420)) (node (lf 16711884953) (lf 137447141326886) (lf 16711884953) (lf 16711884953)) (lf 3342675) (lf 8855401021365870575662))) (node (node (node (lf 9887797121271134789642) (lf 945844441829752844) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1564735) (lf 882783596988366862) (lf 1564735) (lf 1564735)) (lf 68727060930637) (lf 774706001822973982)) (node (node (lf 118208171532435) (lf 17247944740) (lf 118208171532435) (lf 118208171532435)) (node (lf 99135754527527676485877828) (lf 852038) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 115457138711704186634616894) (lf 8043483061248158040088)) (node (node (lf 270367) (lf 9127657480) (lf 270367) (lf 270367)) (node (lf 48933972369477) (lf 84667093368858) (lf 48933972369477) (lf 48933972369477)) (lf 3227943) (lf 8043681222930297585694)) (node (node (lf 16174686383) (lf 882782497342275596) (lf 16174686383) (lf 16174686383)) (node (lf 14698569883) (lf 7248330802) (lf 14698569883) (lf 14698569883)) (lf 3490145) (lf 9371846809433940754486))) (node (node (node (lf 25840603766799) (lf 141296774479886) (lf 25840603766799) (lf 25840603766799)) (node (lf 96718788214909369626001440) (lf 10066903062) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 2007157) (lf 927836086473351212)) (node (node (lf 32437673631771) (lf 17247862834) (lf 32437673631771) (lf 32437673631771)) (node (lf 1679437) (lf 16375529588) (lf 1679437) (lf 1679437)) (lf 3219847) (lf 6420178592157042720796)) (node (node (lf 1384489) (lf 882780298453483528) (lf 1384489) (lf 1384489)) (node (lf 65426781003847) (lf 7248068644) (lf 65426781003847) (lf 65426781003847)) (lf 3326259) (lf 9371765736944066543656)) (node (node (lf 134153036562613) (lf 76973062275084) (lf 134153036562613) (lf 134153036562613)) (node (lf 14832803997) (lf 9224317900536851087428) (lf 14832803997) (lf 14832803997)) (lf 3482023) (lf 9371909862027747311674)))) (node (node (node (node (lf 40134926016521) (lf 9298140915524447191126) (lf 40134926016521) (lf 40134926016521)) (node (lf 1531963) (lf 7231799294908138962958) (lf 1531963) (lf 1531963)) (lf 14966972575) (lf 3506557)) (node (node (lf 82209907429036952849072140) (lf 16375881844) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1613893) (lf 13153894436) (lf 1613893) (lf 1613893)) (lf 113643749955258445950812216) (lf 1117002666804314179)) (node (node (lf 981886983952621714) (lf 115459526328402) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14966972559) (lf 82471291240470) (lf 14966972559) (lf 14966972559)) (lf 3408145) (lf 8043618171436002656284)) (node (node (lf 1342104577880981514) (lf 115458116829196) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 8120901705) (lf 7919697956) (lf 8120901705) (lf 8120901705)) (lf 3457353) (lf 9371864818334892130348))) (node (node (node (lf 106507) (lf 141296371826696) (lf 106507) (lf 106507)) (node (lf 8389107771) (lf 78072573624334) (lf 8389107771) (lf 8389107771)) (lf 1712289) (lf 1116971880478695440)) (node (node (lf 30238650343447) (lf 88521021374490) (lf 30238650343447) (lf 30238650343447)) (node (lf 1468216364308684866) (lf 573490) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 2072701) (lf 6862900443329807499280)) (node (node (lf 52231030431771) (lf 5534662808028219293704) (lf 52231030431771) (lf 52231030431771)) (node (lf 1522263958689046594) (lf 82470620692502) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 3440925) (lf 6862963501421172195358)) (node (node (lf 1433647) (lf 693631315676971020) (lf 1433647) (lf 1433647)) (node (lf 12765696389844770185298) (lf 7919697958) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3359063) (lf 9372062977818008420398))) (node (node (node (lf 112710479126669) (lf 1125988426924900364) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228309023) (lf 945833992576876558) (lf 4228309023) (lf 4228309023)) (lf 13429734148749316948012) (lf 963857187447791646)) (node (node (lf 963870386419859607) (lf 17247551526) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 114912455598217) (lf 16778215494) (lf 114912455598217) (lf 114912455598217)) (lf 2105473) (lf 8043492068447412797464)) (node (node (lf 1319071) (lf 693629114103578632) (lf 1319071) (lf 1319071)) (node (lf 12544308438262711230532) (lf 882790194058133530) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3162411) (lf 9150566932148176764958)) (node (node (lf 11879653521) (lf 76973733101580) (lf 11879653521) (lf 11879653521)) (node (lf 6241869909) (lf 115455969345586) (lf 6241869909) (lf 6241869909)) (lf 3195235) (lf 9150548930943806783542))) (node (node (node (lf 43433863667727) (lf 1157562552718147598) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564833) (lf 134150485868566) (lf 1564833) (lf 1564833)) (lf 68727329169461) (lf 1116987273641484332)) (node (node (lf 50031738724379) (lf 141304022384690) (lf 50031738724379) (lf 50031738724379)) (node (lf 14027432133) (lf 7231817313704694988822) (lf 14027432133) (lf 14027432133)) (lf 3285391) (lf 8043492070646436053020)) (node (node (lf 57727112241161) (lf 74774039019528) (lf 57727112241161) (lf 57727112241161)) (node (lf 103366625961301253300994070) (lf 7248166948) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3408193) (lf 9150422822457658785832)) (node (node (lf 65424633258023) (lf 945832895481266188) (lf 65424633258023) (lf 65424633258023)) (node (lf 6376087639) (lf 1126007667170394180) (lf 6376087639) (lf 6376087639)) (lf 3252619) (lf 9371927876426256826426)))) (node (node (node (node (lf 110512261111941) (lf 9372026973210245202010) (lf 110512261111941) (lf 110512261111941)) (node (lf 67623924949019) (lf 9224047654872394416142) (lf 67623924949019) (lf 67623924949019)) (lf 1827037) (lf 3408255)) (node (node (lf 97316511015053) (lf 725164212468531222) (lf 97316511015053) (lf 97316511015053)) (node (lf 1459212463588810818) (lf 966692) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 140754200232120) (lf 963883575726948419)) (node (node (lf 10478164998020239958042) (lf 17247862888) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 5436465169) (lf 82470620250134) (lf 5436465169) (lf 5436465169)) (lf 3522833) (lf 9371783744745506291740)) (node (node (lf 1342130966965370890) (lf 137448349712396) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 14564384969) (lf 107756703334438) (lf 14564384969) (lf 14564384969)) (lf 3440975) (lf 9150404811357684154414))) (node (node (node (lf 1155085) (lf 725162012774154252) (lf 1155085) (lf 1155085)) (node (lf 8389107741) (lf 78072305205262) (lf 8389107741) (lf 8389107741)) (lf 66528037642313) (lf 927825091357073432)) (node (node (lf 1252047977422454807) (lf 88521021767706) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 44535120453701) (lf 966706) (lf 44535120453701) (lf 44535120453701)) (lf 114852675792889672658288700) (lf 7379454313390888255504)) (node (node (lf 87421577519247) (lf 7231763262812585050120) (lf 87421577519247) (lf 87421577519247)) (node (lf 118211795902611) (lf 84667093254170) (lf 118211795902611) (lf 118211795902611)) (lf 3522847) (lf 9371765731446508404766)) (node (node (lf 12819226767) (lf 76969169682444) (lf 12819226767) (lf 12819226767)) (node (lf 138003542139091) (lf 107756837699634) (lf 138003542139091) (lf 138003542139091)) (lf 3391835) (lf 9372080995515052818484))) (node (node (node (lf 112711552966797) (lf 141296773939214) (lf 112711552966797) (lf 112711552966797)) (node (lf 8523341855) (lf 78072574181390) (lf 8523341855) (lf 8523341855)) (lf 2089167) (lf 900812289283219496)) (node (node (lf 10330573028833030774792) (lf 141303619682342) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 118761216090248) (lf 137453047332946) (lf 118761216090248) (lf 118761216090248)) (lf 1056881) (lf 9371765728147973521432)) (node (node (lf 1315079681447624741) (lf 74770146426888) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 134705007206611) (lf 945840589646643226) (lf 134705007206611) (lf 134705007206611)) (lf 3309867) (lf 7379481348182792060968)) (node (node (lf 168229171789875) (lf 945832893065084940) (lf 168229171789875) (lf 168229171789875)) (node (lf 6241820701) (lf 945863679390826564) (lf 6241820701) (lf 6241820701)) (lf 3342691) (lf 9372062982216054931510))) (node (node (node (lf 113811198713999) (lf 1318948) (lf 113811198713999) (lf 113811198713999)) (node (lf 1548449) (lf 10335076378) (lf 1548449) (lf 1548449)) (lf 138555110105300) (lf 837769590745808950)) (node (node (lf 50031738707979) (lf 141300398358596) (lf 50031738707979) (lf 50031738707979)) (node (lf 14832738445) (lf 9224065673668950442006) (lf 14832738445) (lf 14832738445)) (lf 3350935) (lf 9371657643955939688476)) (node (node (lf 12349472937) (lf 1125974681821478920) (lf 12349472937) (lf 12349472937)) (node (lf 122609976631447) (lf 945863679390810148) (lf 122609976631447) (lf 122609976631447)) (lf 3522881) (lf 9371846801737359360040)) (node (node (lf 12752191671) (lf 1125976880844734476) (lf 12752191671) (lf 12752191671)) (node (lf 6376054863) (lf 1126015363751493702) (lf 6376054863) (lf 6376054863)) (lf 3449251) (lf 8855365006862502707272))))) (node (node (node (node (node (lf 1196164) (lf 9372026963314640552008) (lf 1196164) (lf 1196164)) (node (lf 3825639449) (lf 9529868302) (lf 3825639449) (lf 3825639449)) (node (lf 14967070935) (lf 137447141720134) (lf 14967070935) (lf 14967070935)) (lf 3244411)) (node (node (lf 927837191354318991) (lf 2105394) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1450145) (lf 10335617050) (lf 1450145) (lf 1450145)) (lf 69827109511223) (lf 981886979388497978)) (node (node (lf 120407194820755) (lf 17247830086) (lf 120407194820755) (lf 120407194820755)) (node (lf 1504253957957607438) (lf 82470351699990) (lf 1504253957957607438) (lf 1504253957957607438)) (lf 3547567) (lf 8043564128240474112028)) (node (node (lf 3154485259) (lf 639588117598289932) (lf 3154485259) (lf 3154485259)) (node (lf 122060287959190) (lf 7248330788) (lf 122060287959190) (lf 122060287959190)) (lf 3162439) (lf 9298239969427482083368))) (node (node (node (lf 756688309946753156) (lf 1157502079175065608) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1126004373065261210) (lf 7748326143371455447054) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1810649) (lf 774698305241579536)) (node (node (lf 7674638256168252850312) (lf 141297311465494) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 117111747289221) (lf 14093533222) (lf 117111747289221) (lf 117111747289221)) (lf 69827243499579) (lf 1135039055815114819)) (node (node (lf 990895282853224588) (lf 17247944812) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14027448521) (lf 882787997585014806) (lf 14027448521) (lf 14027448521)) (lf 3424537) (lf 8043735265026314502172)) (node (node (lf 59926403915789) (lf 675616916899020812) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564368537) (lf 107760058925094) (lf 14564368537) (lf 14564368537)) (lf 3195219) (lf 9371783754641110941742))) (node (node (node (lf 42333143965709) (lf 88520081686540) (lf 42333143965709) (lf 42333143965709)) (node (lf 12684992669) (lf 945833992576712718) (lf 12684992669) (lf 12684992669)) (lf 8255283307) (lf 918820090991370268)) (node (node (lf 118208171548823) (lf 10805100580) (lf 118208171548823) (lf 118208171548823)) (node (lf 57730333745223) (lf 134153572876356) (lf 57730333745223) (lf 57730333745223)) (lf 1153060609204125884) (lf 5829873772398985314328)) (node (node (lf 8191210140627843104910) (lf 9127100424) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 119860996235410) (lf 84669374971930) (lf 119860996235410) (lf 119860996235410)) (lf 3326245) (lf 9150422816960100646942)) (node (node (lf 7583703057) (lf 76973733085196) (lf 7583703057) (lf 7583703057)) (node (lf 122610245066907) (lf 1126007667169984562) (lf 122610245066907) (lf 122610245066907)) (lf 3408225) (lf 9371783759039157452854))) (node (node (node (lf 918828892453707908) (lf 141296774201358) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 516157) (lf 10066640918) (lf 516157) (lf 516157)) (lf 13577380161132188794928) (lf 837764093187670060)) (node (node (lf 972878685320454280) (lf 115459526115378) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1687756) (lf 16375513196) (lf 1687756) (lf 1687756)) (lf 3162371) (lf 9298059816646293913624)) (node (node (lf 161631296618535) (lf 882780298319118344) (lf 161631296618535) (lf 161631296618535)) (node (lf 1098999269854716114) (lf 9002956948562189631514) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3195187) (lf 7896026211044618059816)) (node (node (lf 134153036562613) (lf 9224254819355742208012) (lf 134153036562613) (lf 134153036562613)) (node (lf 14832853197) (lf 1126007667170000964) (lf 14832853197) (lf 14832853197)) (lf 3244397) (lf 8043744288718243676218)))) (node (node (node (node (lf 1122313) (lf 9372081008709192351820) (lf 1122313) (lf 1122313)) (node (lf 12416639145) (lf 675618011847245838) (lf 12416639145) (lf 12416639145)) (node (lf 17114587351) (lf 1126015363751706706) (lf 17114587351) (lf 17114587351)) (lf 3391869)) (node (node (lf 26939175854093) (lf 2105448) (lf 26939175854093) (lf 26939175854093)) (node (lf 565315) (lf 137449289236506) (lf 565315) (lf 565315)) (lf 1684415537855774774) (lf 927851479636181059)) (node (node (lf 981871590655615122) (lf 137449758998598) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1827023) (lf 82466727837718) (lf 1827023) (lf 1827023)) (lf 3244303) (lf 9371765730346996776988)) (node (node (lf 7181131823) (lf 9395535884) (lf 7181131823) (lf 7181131823)) (node (lf 8120901719) (lf 115455969345572) (lf 8120901719) (lf 8120901719)) (lf 3342663) (lf 9371765739143089799212))) (node (node (node (lf 900812294652559497) (lf 141296371286024) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 4094124085) (lf 882783596853886990) (lf 4094124085) (lf 4094124085)) (lf 2105561) (lf 927820693310562320)) (node (node (lf 14161240211) (lf 84671052791834) (lf 14161240211) (lf 14161240211)) (node (lf 116561924366468) (lf 966694) (lf 116561924366468) (lf 116561924366468)) (lf 139654890217690) (lf 7379400270195359711248)) (node (node (lf 52228882915351) (lf 630578717978099720) (lf 52228882915351) (lf 52228882915351)) (node (lf 14027432081) (lf 82471291502614) (lf 14027432081) (lf 14027432081)) (lf 3293467) (lf 9371927859933582409756)) (node (node (lf 103365905588364) (lf 693631311784656908) (lf 103365905588364) (lf 103365905588364)) (node (lf 1794139) (lf 115455700910118) (lf 1794139) (lf 1794139)) (lf 3391829) (lf 9150548926545760272430))) (node (node (node (lf 86321394720901) (lf 1157540562351046668) (lf 86321394720901) (lf 86321394720901)) (node (lf 4228341815) (lf 7748515294555805351950) (lf 4228341815) (lf 4228341815)) (lf 68727060930605) (lf 837756396606275614)) (node (node (lf 819742003801809042) (lf 17247387686) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 99135164195684672269221896) (lf 884806) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 14093889002893577273406) (lf 6862900447727854010392)) (node (node (lf 270365) (lf 134149546344456) (lf 270365) (lf 270365)) (node (lf 51132995625029) (lf 945840589646479386) (lf 51132995625029) (lf 51132995625029)) (lf 3260711) (lf 8043699237328807100446)) (node (node (lf 11879686313) (lf 76970511876108) (lf 11879686313) (lf 11879686313)) (node (lf 138003407855771) (lf 134148203790386) (lf 138003407855771) (lf 138003407855771)) (lf 3514795) (lf 9371864823832450269238))) (node (node (node (lf 43432789811215) (lf 88520216379406) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564861) (lf 115458787917846) (lf 1564861) (lf 1564861)) (lf 68727597867093) (lf 954857684640227372)) (node (node (lf 50029859676187) (lf 141303619682354) (lf 50029859676187) (lf 50029859676187)) (node (lf 44535388872717) (lf 137455329034356) (lf 44535388872717) (lf 44535388872717)) (lf 3227907) (lf 6862900449926877265948)) (node (node (lf 26940786663461) (lf 882780301003620360) (lf 26940786663461) (lf 26940786663461)) (node (lf 47834326425623) (lf 107756703334436) (lf 47834326425623) (lf 47834326425623)) (lf 3391803) (lf 7379535391378320605224)) (node (node (lf 1499191) (lf 1125976880844423180) (lf 1499191) (lf 1499191)) (node (lf 16980353229) (lf 107760059220036) (lf 16980353229) (lf 16980353229)) (lf 3506545) (lf 8855419042361449857082)))) (node (node (node (node (lf 40134926082057) (lf 9371927891819419615318) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228341787) (lf 675618014128947214) (lf 4228341787) (lf 4228341787)) (lf 17114587295) (lf 3539325)) (node (node (lf 82209907429036952849072136) (lf 17248977012) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 46734412161093) (lf 573476) (lf 46734412161093) (lf 46734412161093)) (lf 113643749955257345633878072) (lf 1135017065582231619)) (node (node (lf 1286173) (lf 115459526410322) (lf 1286173) (lf 1286173)) (node (lf 1712209) (lf 882787994900512790) (lf 1712209) (lf 1712209)) (lf 3440913) (lf 8855274910680699322396)) (node (node (lf 1342130966965370924) (lf 9396092940) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5973286937) (lf 7919730724) (lf 5973286937) (lf 5973286937)) (lf 3539273) (lf 9372026947921477763116))) (node (node (node (lf 1812062219) (lf 1125988426656464904) (lf 1812062219) (lf 1812062219)) (node (lf 8389107765) (lf 78068681326606) (lf 8389107765) (lf 8389107765)) (lf 9445732885817342951584) (lf 711652308504789016)) (node (node (lf 47830836387863) (lf 945844442769276954) (lf 47830836387863) (lf 47830836387863)) (node (lf 1468220762355195970) (lf 14093533234) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 68727732084845) (lf 7526983229984559317008)) (node (node (lf 52231030431767) (lf 5682236760618164142088) (lf 52231030431767) (lf 52231030431767)) (node (lf 1522266157712302146) (lf 1125982378402840598) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 3490077) (lf 7527046288075924013086)) (node (node (lf 3154436111) (lf 9002704739286475030540) (lf 3154436111) (lf 3154436111)) (node (lf 12765696389844770185242) (lf 137447141605414) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3424599) (lf 9371765743541136310324))) (node (node (node (lf 112711552868493) (lf 10805690382) (lf 112711552868493) (lf 112711552868493)) (node (lf 8523341879) (lf 78072305467406) (lf 8523341879) (lf 8523341879)) (lf 13429788191944845393964) (lf 981871586225709086)) (node (node (lf 963870386419851410) (lf 141301337702438) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 119310502109321) (lf 14093713490) (lf 119310502109321) (lf 119310502109321)) (lf 1056895) (lf 6862963498122637312024)) (node (node (lf 1319069) (lf 693629116385280008) (lf 1319069) (lf 1319069)) (node (lf 119311307530437) (lf 7748515301152875118618) (lf 119311307530437) (lf 119311307530437)) (lf 3195179) (lf 9298140884738121613342)) (node (node (lf 16174686377) (lf 1125976880844161036) (lf 16174686377) (lf 16174686377)) (node (lf 8389369947) (lf 1126015363751493682) (lf 8389369947) (lf 8389369947)) (lf 3228003) (lf 9298122883533751631926))) (node (node (node (lf 9961593105863934074890) (lf 10805755926) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 2105535) (lf 10067296278) (lf 2105535) (lf 2105535)) (lf 139104933028053) (lf 1135001672419401772)) (node (node (lf 32437673615371) (lf 107756837699617) (lf 32437673615371) (lf 32437673615371)) (node (lf 14027432077) (lf 693636810684973078) (lf 14027432077) (lf 14027432077)) (lf 3293443) (lf 8855148809891132719132)) (node (node (lf 57727112224777) (lf 945830695518486536) (lf 57727112224777) (lf 57727112224777)) (node (lf 103367511432038939215151126) (lf 7919255588) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3440961) (lf 9371783751342576058408)) (node (node (lf 65424633258007) (lf 76973733642252) (lf 65424633258007) (lf 65424633258007)) (node (lf 6376087631) (lf 115455700910150) (lf 6376087631) (lf 6376087631)) (lf 3277175) (lf 9150666026733141884986)))) (node (node (node (node (lf 92919001391241) (lf 9298276037806919712880) (lf 92919001391241) (lf 92919001391241)) (node (lf 8254873627) (lf 693632410356760590) (lf 8254873627) (lf 8254873627)) (lf 1827033) (lf 3441023)) (node (node (lf 114908697059469) (lf 141297310810134) (lf 114908697059469) (lf 114908697059469)) (node (lf 1459212463857246274) (lf 16778215460) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 2056315) (lf 1080977167783411779)) (node (node (lf 85837127663781805736280076) (lf 17247944808) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7583965257) (lf 1098960780235522070) (lf 7583965257) (lf 7583965257)) (lf 3277079) (lf 7527172387765978988572)) (node (node (lf 1417261) (lf 5682272791614206427148) (lf 1417261) (lf 1417261)) (node (lf 16711885015) (lf 107756837699622) (lf 16711885015) (lf 16711885015)) (lf 3457359) (lf 7527109347266800336942))) (node (node (node (lf 15944059559947) (lf 1157507577001721868) (lf 15944059559947) (lf 15944059559947)) (node (lf 12685107357) (lf 78073244729358) (lf 12685107357) (lf 12685107357)) (lf 66528037642281) (lf 711654507528044572)) (node (node (lf 1252047979033116695) (lf 141297579900954) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 48933166964805) (lf 16778215474) (lf 48933166964805) (lf 48933166964805)) (lf 114852675792886373586534460) (lf 9371765723749927010320)) (node (node (lf 122606218043535) (lf 639585918575034376) (lf 122606218043535) (lf 122606218043535)) (node (lf 120410819158163) (lf 945840589646364698) (lf 120410819158163) (lf 120410819158163)) (lf 3178789) (lf 7379535385880762466334)) (node (node (lf 104465417232526) (lf 882782497342259212) (lf 104465417232526) (lf 104465417232526)) (node (lf 121510733439131) (lf 945863679390810162) (lf 121510733439131) (lf 121510733439131)) (lf 3490139) (lf 7896044233139708969014))) (node (node (node (lf 774704907479523460) (lf 141296774037518) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12819325087) (lf 78073245270030) (lf 12819325087) (lf 12819325087)) (lf 2089135) (lf 1080956277062393896)) (node (node (lf 119307280507017) (lf 17247944742) (lf 119307280507017) (lf 119307280507017)) (node (lf 972891882211803272) (lf 884840) (lf 972891882211803272) (lf 972891882211803272)) (lf 2105599) (lf 7379535382582227583000)) (node (node (lf 160531650773029) (lf 945830694041714696) (lf 160531650773029) (lf 160531650773029)) (node (lf 134704470319301) (lf 84669375234074) (lf 134704470319301) (lf 134704470319301)) (lf 3326251) (lf 8855220874082240544808)) (node (node (lf 168229171806259) (lf 76972793675788) (lf 168229171806259) (lf 168229171806259)) (node (lf 8389369933) (lf 107759119417412) (lf 8389369933) (lf 8389369933)) (lf 3178857) (lf 9372080996614564446262))) (node (node (node (lf 113811198828687) (lf 2105380) (lf 113811198828687) (lf 113811198828687)) (node (lf 2105533) (lf 10335174682) (lf 2105533) (lf 2105533)) (lf 138555110105268) (lf 1144014369366499382)) (node (node (lf 10404224882845128286218) (lf 107762944933956) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 990906280989720716) (lf 82465922514966) (lf 990906280989720716) (lf 990906280989720716)) (lf 3416479) (lf 7379454319987958022172)) (node (node (lf 11812544648) (lf 78074720927756) (lf 11812544648) (lf 11812544648)) (node (lf 122060287959250) (lf 107759387836452) (lf 122060287959250) (lf 122060287959250)) (lf 3547567) (lf 8855401018067335692328)) (node (node (lf 104465954168982) (lf 9224470992137856385036) (lf 104465954168982) (lf 104465954168982)) (node (lf 8523604055) (lf 7919697990) (lf 8523604055) (lf 8523604055)) (lf 3473785) (lf 8855401035659521736776))))))
set_option maxRecDepth 524288 in
private def p16936 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x113435f80570f9d0176236823b0696137c27287db09c61f7400e87cd087a0e5427087df0cfe10cc214891d089e11343c787cf03520bfc01e805700ba1afc38781c5041608240ae41a989be13943ed84e10fbe138c3ee801d0f9a10f448e844d0f9e0bec26f84e50fb6138c3ee801d0f9a10f427087df123a113c0d4878e8477137c27287db09c61f7400e87cd087a13843ef823b055a1dcc3c7844f123908ee26f87d1085210cc26f84e10fbe13943ed801d0f9a0a5c3e782ff007a138c3ee843d050a09fc48e844f0f1e015c02e86bf0e1e08ec10481e50f6d0a5e2268297120114562388c80803b137c27287db09c21f7c00e87cf089a224a09bc2a105bd007626f84e50fb604dc3b6801d001e13843ef842f05160a1428a844f11fa1e3a28ac4df09c61f7427287db026e1db421f891c87bf02ac00342f385420da20e2c4e109be1f7c11e83e309ca1f6c19181c702a6138c3ee84d50516071211dc4e109be1f7c11e83e309ca1f6c19181c702a6138c3ee84d5051611bc1c881c5892e17e42fd84ff0a0214cc28b85c9023e025420d80e9026601a464c873c826f0074007810585120a140c2401d89be138c3ee84e50fb60a2414288c9087e1db40c284df09ca1f6c27187dd119210fc3b684e10fbe071401280230dba1afc0a88323003a1f3c1ef844d020a00f404c851509fe1664179410589be13943ed84e10fbe113442880470475007626f84e50fb6138c3ee88c9087e1db401186bf004a1b7400e8cb3038a041409b81a90f1e011411dcc9f0e1d06a6144827f036504de27084df0fbe13943ed828904fe214422781a90f1d041626f84e50fb60c8c27187dd0732054427087df09aa10a4145827f007a026428a85170a3213fc28085030a66183c29385790b96036c09b870f00ba048c3c78007015e0414227823b0ab223b43e3821b097504de05984e109be1f7c26a8423051609dc1f1823d0836047c136813701d2051439e48c989be13943ed84e10fbe10cc214891d089e11343c787cf119232dc65882ff007a015c02e86bf0e1e054c0e383e3047a32bc28a84ff0a660482464c4df09c61f74217828b050a083465988c8996f137c27187dd0fa20e4427087df08de13943ed891d089a1f3c227878f09aa0a2413f84970bf6140428b8cb90a8e1afc0e38cb69973137c27187dd0fa20e4427087df08de135424b85fb0a02145c27287db123a11343e7844f0f1e0a2413f81c5196f06cc657c03d00ae1afc0a98cae996b30cc2c34cb3841608343b680250db907160e281c70eda008c35f4cb189be13943ed84e10fbe0a843e7844d123932be1918098995b08dc25f455989be138c3ee84e10fbe10bc214846d08de1562655c23d07c6125c25f85f91953184430748fd8a8e1afc00888c981ce1b722a3c43305160a2402b80a882bb232447e854702b9329e2a285838b86160a640c1ed0f6d151e2a38c81053d3296283852a99470a6c650c43b0b02180c2e948cb90a206844654c9f88520a2c13f81268b5309fc13b8c59044d13ce19c80030b5217a42794c9d827a043a64dc433085e003400482de8b13152c0b545538aa6162415b441389be104c21b4c9984ee108c0a34c9782ae048a204c3270812325c21b82e107460aba235c4e508d5325e1f283e7055d325643f887d051921162ba826c9087141c2e845cd8a0a173420d46198c361862121c84510860a320e7c1cf048606a2441c15901ca10bc146414182aa0502440c88111060a32649c5e90ab503960ac80e484bf055412f8140992317d428744d189ae0ffc2684c8f89ae1342646c6110a6517ae26e846904da17ac2f685788b6b186c2da459b8c36166a2f2c6030bc915562aa84e90bca115a645c54b02cd17562ea843a9913153c28fc5e90a3d1dd62148423051609dc08383d3015a05123b9c28904fe00340d9476f89ca138c3ba876f087a1dca2c6c5c30b1913f62a9833909fa16b2643c039036e0672642cc430a91206627284e31031320e27e855e990313f42c24c7f89ee157263ec4fd0aa531ee2a982b90b1313f42c744ed89da0a442c482b898e30a4c638450d8c0a1432627cc4f02d531e61488c2298ef059c2c685c30aa113d62b484f518eb13cc0014c738016001a3ecc4e509c6110422187d890331104221881898b3138426f827f04ee3162638c2b9067231be2c486050b4d31b614f8c6b8b0213a4273c4e7000515661b387d089e315640af84f10a8531a627e854698cf003417d82ae98cb0a4c19b4c6398661692630c28504fe079a614c0031852058a62fc1f518af0db462b4c5d8b8616aa2ecc43b0bb2316e2f485a88a9710ec2a586050ba9316611184b098af0a4c19c81df18ab16ac2e1856a98a707d461ec43b187a077a628c00d000d313e2a584ed0ace077a626cc150acd312e0ed8c498ace13b42a58168914f07cc4534c4783ea077a622c5d9087515962b28c438c0614fa620cc3f187a10ea61fc1e303b930f62ec8c3b8bd215a2277c5f509dd30e60cf8c37982e066a3dac48b0f6930d627780029867180c2c04c3181360212617c16b184330842a544f98876176c27bc4f909ee000a616c1611857000c614c53f0c06139a613c03b0339309615c8c238b12308627684eb89d6000a60fc5d5183b18142c44c1b8bea156260cc5d70875305e21d85590bea175a60ac6050a95) (ReplayFast.packedGroup 6 0x3a404785090b760ee424f83af015e045c089827f0449023e27084df09ca208c11e83e3029e14c408e402389c2137c272882300461fe4252808e8047008c13f82770449023e01080e909c2137c2728823047a0f8c271882109aa0a1413f83b70b76142430684bd08da11c40f387ba80470ebc27084df095d008600c80b309ca138426f8423051609dc0a2875b004220740778023095e230a011c4e109be1394411827f04ee127c25280cc804321ec26f84e504ee108c00c80b3051605143ad827f025e03b43fc80231026008424f82288047137c272801901660a2c21782850046009607186e88047137c272827708460064059828b028a1d6c21780b710360cec1c1402189c2137c2728823047a0f8c0a780cb09c6208426a843305160a242378391097a183c309861509fe140428285250b8e16c429b841b06aa166417782d305c2204418e83190d8a201c05480230042003c3c486e90416037200fc4e509be002c151801f100d006606584e509be0a24142827f04ee06cc3cb8019004a068c12140258032137c27280cb04fe0a240d980248033137c272801909fe183c2708823047a0f8c271882109aa15e425f817d0f7500960d28796803f137c272843305120a2c06580a90d8a10bc14280e71056004c374401b89be139421982890516032c05486c50b5e14cc270882307c6053c2718821085211bc1c8859906aa011c14a82ff05a5006626f84e5029e032c271882108660a2c144852500321ba41cc820d01b6003c05486c5002204143c44019885e0a2c14280e30196137c27184e5104210cc145828900321b1400f80a88033137c27184e51042024440d801b041600643c4401b89be139404787bb0122206c26f84e509aa17e42718821071e10bc145828504fe039c012801b03da11b424b4025850a137c27184e510420e3c26a827f000e030c0f3846d092900661458285085e039c26f84e309ca20841c785c709c2208c1f1814f09aa009400c88070642106c200875b0182001a048c4df09ca15d42708823047a053c271882109aa031c064875b003a081412a826d09be139404787bb09c62084217828b050a039c04886c5003f007c44740918196139426f81c303821e240e78796811f15d429d852509c2137c2728823047a053c06584e310421354219828b051208240bc86e9018a10641c783951036201c2f980c701921d6c00e825504da04ec03480a50d8a024427284df085e0a1413481c3011e1e2409d80250eb6031c072409189be13942718821018a0e54403838f1036106429281790dd208242ba853b09c2208c11e814f0196135441f80c701921d6c00e825504da04ec0e180910f12009441340c589be139427188210a4a05e4374820909c2208c23885f909aa10bc1458285092a125c07380e30036030c003401f803e00842ac40c389be138c2728821018a030c40d84890039006e00d80190ab105e6104814f07320362091c5fd0a4d047e2bb826c819b089c3fc40cb89ca137c27188210a8e08ec00380ab023e1d6c06580cd003a206c24488bf11e231642d48929043a1fe208fc4e109be1394411827f0476151c00380ab08520a2c0918731047a17ec374836708da02cc2718821041a0e640a884d505120a1413b811f09fe14942ba85f901b6125c007818303fa1e2400e81790b91047e27084df09ca208c13f823b0a8e001c05584290516048c398823d07c617ec374836708da02b40a8803d09aa108c299860f023e12f4077849f07a620721b3c4e109be139441184e310420a1413f85188477137c27284e11046138c41085150f7611c41b385150475151e2fd8289050a00240bd8c9b0a8d14660f685190f751afe3ad81fb816a07ec00e467f82a2037404c85ff8a4e17f428b45fb8be617fc27284df09c6208406085fb018a030c055875b0e62206c00e8489117e03b42d487f88bff001c217828b050a002407345fb88520a2c13f85f30156048a2f9c28b050a10bc07145298b9e14a22e4c25504d9166611e81208af311c4656436791de23741428277114a07ec1b3455989ca137c2ac843d0af1156627284df0ab2201a29cc61b0a71165624785670c0a17ca2bcc4430f11156621f877c8a8f139427184df10421ba43c488070886005c41a451d91e2229c46f451988e2225a28ac28504fe0792281c29f06d3329c0b0436783e6007218fc5070a390b4e14484df09c2203c272880d04fe06cc3ca844f11950a5e60f843a8477138c270847e804710cc1458289004602a20e2c5d3087506a629986110a4905f6142827f08da07b20aec5ed0b290176004800680a70a24142817c803b137c27287db09c61f7427087df003a1e3c227805d124611c463087b6803b137c02e84e30fba13843ef828504fe145426f84e30fba057436e820d00ba13943ed801d0f9a10f41ca831f09c21f7c26a84330852248c24b844d0bfe1f3c281859503520b4c029829505fd06a626f815d0dba00743e6800f0026151c35f415d80ba057411d842f08520a2c142836906ce038c3b980ad000d057602e84df09ca1f6c27187dd09c21f7c142827f0f1e113c28a892280a700f426f84e50fb6138c3ee801d0f9a10f41ca831f09aa083424b85fb0a0205740a885170e1e014c35f81c70131057601e84df09ca1f6c27187dd003a1f3421e839509c21f7c26a8cab038a)) (q (ReplayFast.packedGroup 6 0x6dc494821b0411006613f8277050a07f4144801d00d206fc0608423094a035c011802507c20f341748115022608ec063828b0032042c0278355005e10bc24388d5105e0b242384023803a01a406b84a504fe09dc14281fd051206fc27180230476042c027876f085e121c12184410fc509fe13b828503fa030427284e309c2137c13f80ad015e0e4411184b1004a0b7a238c4e309c220242508802885f06dc470442986ea167c2f685b8876b0f34175435589ca138c270804f02ca07d4243878b0f0a11c425088f485df17a42fb42d1895206ce2f486088217138c17740c184ee0a140fe842f08460dfc00e806909c2137c14481bf0366129425880c105a20ed40db81790412086c47840c189be138400e8069094a12c41448277037e0a140fe842f08460dfc23f846f0182014c13b828503fa042c1aa8391015608ea1aac4e509c60d52060c4e309be10a4211802507a61fb43f487bf0182121c49444a589c2137c13f8277044a088c1e884ae85a324441688928876b0ed446f447f89ca137c0bc8463121a237c48f830108fd11a660b8c8685df0bbc2348761087a1d7223fc29109ca138c3d687af057210fc63b44718f0610f43bd43b591aa0db446b410b89c6042c1da446f836e2362219cc1d0aad0a2e14584330512015405242d186da246a085c4e30216206416843f585220ad21dac10b100210fc3bc42d3876a13342df85cf0c410a9614882d28183138426f82a501821fb425087ea8677180c29f815e854b138426f82a50fcd0bbe27284e307e9042e272833a82130dbc1c0401d803a035e26f84e1095e0ebc2588215085e108c142827f04ee07f4111810902160f3c11d805306fe0bbc02780d707230e4444f851d03ee233a177c8eb120e247c00d8c571225006600c82ee8487006427284e30486128c3b787f708861f82121c4e509c61384121433b8efe20643ff401989c6137c00c8559067611044054469887e11043d543f58f661d7c22187a887c30f341a443b986e60e021cac2910b110e3e2af84ab0ae2182a1c0c2911849082613b828503fa139427084df0f4e1e943d1879909421e84170879f089a082200ec01d07010e0e148836d0bb20ce2027c4e509c60e0c3ec87c9087e1f2a00ec31305d60ebc13f8277044a0e3c1e68395009e0ee444f88e111be235446781f700390ee61d7839504ee0a140fe839107720f84488821b11c90f861d7839509ca137c23181b507c20076217842306fe09dc14281fd09c200741dc821b094623c4474836d0fad0f86148892911ea246c0fa836d09fa05aa1cac921123e241c00d88eb1226086c62b438f84ee0a140fe827f044a139426f8463036a10a421183d3004a0e3c1dc839511c222a446a844b184e0a4460b43b989ca138c3e187c5087e014c3b14395872202b4029823b0ede05cc46681f511890e4628e81f503f222821c7c8d90036313c475438190da0e04433438389ca138c3b4876b087a1d921c0c29110ba21cc43a84e509c60a1413f8277044a217c0fe81f504361f0c3e2801d087e10f424280ca86cf152c0b443558fa61d9c21f87d48677138c26f85590f19013e09e8083015610a413f8007021a013c082417989c6137c0bc833b090e12143cd433b89be138c0bc801d09121ec219bc13d01110bbe142827703fa006c00e42df8f861f1421f876285a731ec0b542d1887a1e02152c8150946205a151c5dd087509a624584aa8487207c3c38443100908ee219842f05b231cc16e420991b6249c0fa88ec8183129c25280c0840b003415541fb83360a4c60b41cf8876307c15a41c1825601e400184ef0a1d06ce27284df051209dc0df8462818b037416880c50a5506a600981c1008a19fa0bec1d1014905e63ce87b50f5d052612484c4824f0cac1f38436823b137423440c782b2031c0a4410582ae049a073c39d081a0c9c21b40e382a6011c1f08120819b078c55a40cb8aa605a2064c2fb00c103162bf85968183030427084df050a09fc44b81ed10fe1ef40f188868187173c28d4095838e0c8c04a40c189c2137c06085150f79030627184e103c211fa048c5cf0a6d0086010872f0e3a03ec37e402180421d2c07787f4804b009410f821911e9023e283853c804b230c10d88b08047006427184df0ff610fc3bb402181ea03b43ac401f843e066a00dc8d9123e07d4475401989ca137c214828b04fe032c00c81270e61006600c80b309c2137c2728823047a0f8c2718821085e0a2c142802101d2006c007801f102600941c8814f041a03740d4811c803f006c01084e509be008c40e83cd003210bc214801f18e60d9200fc3d10166139426f842f05160a1413b877501c61d6c0fd86e88037008427284df004620741e8801901660a24142827f04ee220c374801b0eea1afa00dc4e509be0084074801b003e204a00dc4df09c61394410828904ee09fc14280190166220c374820d073210cc14580cb01521b142708823047a0f8c0a7842f08de006c08e84ff0a6a149428080dd0b62004c1aa8807052a0b7a00fc0070696137c272828904ee09fc14280190166220c37484330516032c05486c50042008c40e83cd0d52023c4038013104e20cc023833705a6169400f84e91062160414f408f885e10a415283648047139426f802307ea206c00c80b3085e108c13b83810666138441183e30042) (ReplayFast.packedGroup 6 0xf740a741ed91120a3c2f4414f8086222408d815902aa1b440ab86cb01de03b436f86e503da08a425683e10dce1854048814e845305640ab86cb02aa1b4408d80e901da1b7c13e8275045107b6141827d08560564236835103da223436d83cb08ea09fc373411b82ae00140aa8879021e0f3408d43e1893e12b4373823d0979046e0ac81570d96010c41d843108560d9437183dd023632344468889069a00140aa8879021a085408783af0da22094004882902960f4444d844b0bfe01b40358093071e10141f045ff82aa056c42b83898626020a1c2c19f00c90cc627a81de86530c040414043801a20ea020c15b02ae010402186ae80fb0ca403e41b1851e13da0d6c1ad04f606c2013c02d004e0e741988278841f071c191811c81b708341cc80db0bfe025a0e4c389083e0e1209dc06d04b204ea0c1c20f0392060a24ac20d0929182617d82048c0f160c2f1460586260b9a301c36f066917f61328417028d15f6161857c80fb072c03e80a4839b073423545fb961e02ac5a14127880e049a082c3f1020917de1e58348824f0e74093429f8bee0a7a2fcc039000517de6318c648beb0dbc63845f3844a0432291c17102ce148c2a444c3817e0ae4261858e8b6f0e6c2c4c40d04f1122622585b6886f305460e8153091205a206bc09b0012035c0308247848e325a100c24f04022112204c4490b110f161e582e883a30f9c1f5834680cf019c03081d1014d006600c83c4824f006409340e78032039a146c019081109e600c8436845b0064146422b8436087c53f41eb845609bc11641e983d609e40f445dd8012037c2ee45ed86da0aca2f4cc6b0539179e176830105cd173e2e787568bcb03bc38d4031806213da1b4c3690539178614784f88bbf1c8c3a780ed0fc90f3e05783cf021d177604d80288bb7087c0ce45d98346057a0edc1f303b5175e15d83f48ba7320c0cd45d1985614522e7c7f301da1cb22d2c0370b49035e00480d68b970d4414e45c9988a30ec0ed45318a620a722e3c03900ed171614884f88b8706ac03245bf879a0ba2011c02300f116f617d82e68b7706ac02f45b7843630f2292c52508ad16c60fa82a48b5f05cc0b345ab98fe16222d4c17302be32140b341cf8582073a2d2c12b00f10e3e1c7819c8b4300dc27b459f99420a72278c4f10335166610d803504d1164e61081688b1300d40cc423b834208ea2c0c2c10af915fe65a83f48afb0fd428d858687db0b04651412587da08fc092457b84c6051a2bcc86110c610da2bbc3cf015e0d1a2bac089010615ce0e580a88ae307d40b4456f83f205a22b6c36b06960d122b4c36b06960d0a2b3c301057115960fb81de820331d424381008ac30514044455f909e21341464559917222dc1464553892611122a5c1f503b5151e1bf80d08a7f288c16189368a7b0db40a9417d865e05f229bcc2b02bd14d625984af04820d52299c29b0a63329c0af44e9868e0d0c002836b09d114be10c8c468a5b0b0414d452b836a05aa293c1f71879147628e8346878b0ef41e28436813b027404245258bca0712291cc430a2914861af83450a3b0014157451b98660a6a28ccc6b0535008e011855c8a2b05c40af4513860204a404444cd85de1332287c1b702d5142e25884228a130a5c0a94507875e0ce2282c1e302c514060f181da89ff0aec1a582ac89fb06dc0cc402b813600aa26ac4d5085d13ee0a984ef98de0cd2124c3f304920412274c2ad0576054a272c2c302a5138e0bb815e89c315940b144df843209a226acc5d0669134e2758c1d02a5133e14984f8899b123c19c84c9075e12ca062c397018906a619081a8829f053c2cc429f851e0a7a24bc4db092d046e0a7811a8243053c09044cb89ae133a25dc4d709950a661478298853b0a3c14e429b851e0a6a24ac4db09290ade26c84ba85670a44159415385220ada04cc153013103760a880dc81b3054406c40db82a2036a25ec4d90979119e26e8466898f173c2d040038ae2000a262c5710ad9130e2b885228983170c29744bf8b861482258c5ed0b3d12ae2fe85b6894b17f42c9449d8c2216f224dc6110add126630d85ba890f17a4296447f8bea179a238c5f50a1511be30285e08877180c2ef442f8bb610ea20dc5d10835108e2e5841a87c3171c20d43918b8a106a136c57b04d9000e27d800285a713641fc84a107ae0b4a19ac29306690ce614983388273053409c409782a6025a15cc291057104ee0a6813a829313840a4417d82b605f2064c00d019102560a980948153056c05440a382b6028a053c15b014d02960ad80a4824b055c092414582aa05121aac4e1098d0b7e271849c856b138c24d428b89c612620a1c1550285051e0aa81468513137c269428589c2131213fc4e1098509de27084c084d3077c0bc819a848709b420d88430af908ee21d833b0ba508262b9826c838309b42bf857c837f077c0ce8179992615a2085c13d0105035e04d8062819710ec61e85db0bae170c2fa85ab0c0e09a419c40c78522032a060c61b0ac1014e60e8540809f00241ef402f983a159a012cc230569008e2e18512803b0dcc15c401980a6006200dc0370381006600c828904ee007403481bf09ca137c1428463004623642378907003607f418082a506d605e200cc01900470a2413b801d00d206fc27284df08c6237c47884a501ae))) (q (q (ReplayFast.packedGroup 6 0x56c35a8431086a03c439f82dd194a037204ac01102aa01ac1fb845d0e8101b60aa806b086a0a1c26e806c81230c8c036c46b0e8901ae0ad8157002203bc35685c30e2e0c8c0aa806d0042135c03583fb07c608f42188283029609f421584cb0c4212cc142840507ae17341cc84a3056a11b430e8ca90c42052c0ab83d7097a173411b83930e1211ec389406d82ae00440778435050e01b4235871680db01ac00884310506117c03682df094501b60ad815701de1ab4382806d0646071c26e864301f20fec1f1814b073202442e683910ac617bc29c81b9023a04ec21f80b50b2502460ab843102b6055413e843508560f5c1ea83b10e361c4c1aa845d010e21ac434843d06be0b64388406b82ae0044077825501821c32008c06b086a0a1c2f2815900d61b8414487f10732083404881570e2a056c36081550e86052c13e8287038e0c8c0088095047206ac3c9401182b21b840ad86c102aa1d0c098812d04b2095406d87a10f82003c00881830ee102560718323038e090c1368119018614a404a812b01b1038e0e38135025e03aa048c06b086a0a1c26e85e480d7055412e806b01da02441cc80e28123055403580ed04ba024410680e385121d52048c21701210306141827503f9024603580ed02b6055435d8091038e0302048c14b00d603b40718233023e048c12e809101b903c600980dc81c7055426e80c18b861d4a048c15500d603b421a8287012213742358752812301ac0aa80ed0cae09740ad86bb01e2000c2d680130e9a003c11984310296055c21a81c1023e09b42d981230122036407185df018204dc3a840c1886a10ac1ee8121007a0bfc14a835311160dbc19c406b84ba0a0c0ad81550296055c13e842b050e1bd43588251056e1cb41aa80c108f211dc3858727045e081c1c9882500d61c042e18729038e047c09180dd001e0612035c011038601ac06e40c1885609f40ab82b70e5a0d540aa86f501ee094412e8435050e1cac235872907b6030411885a70e0503060ab815b0d620c8c0e38399041a136c236814b0382082413686010be214e406080c3092e125421e843f0e42119c230815702b61ac40aa86f5086210d4099809705bb003c16e44618892055c32582a30892055c0ad86b1038e055437a8c7d19061364383819908c20694392806f0129136609d806d0ade06e21edc157056e1cb4215827d09660a1215bc15502ae1bd4128825d046a0a24395820d09b2055c0ad86b1029610d4143846b0e52071c19181c104da14a42f58617047a0f6c15b849312490f6e0ab8287086a11ac394843d0e42056c35883230732083426c81550dea052c22685df07b6106c09780d887b710c40ab843507b61c9c15082d8851310c414182de847b109413a849f051208f2251c15502ae1d1c0778718880b05540ab85b687c705540ab81590d9203bc367425d82aa055c0ac86d501da1b3211ec42b04fa127c142815b02aa055c21a82870042128c2dd86c1047a071c2f2423d82ae1c54215827d093e0a143f983e3047a05543a1840504ba135c21a82870bae173c2f2c46b0fdd173e0a581590dc2056c360843105060c8c12183990b9d175e0ac86e108620a0c10685cf85be1fc22e1c435050e11aa251c15502ae129c25185ce8b7705540ab84a10b6f17943a445a784fa0a1c0d5457985f600342de82e9051a0aaa1f4c3af05d5091e1f482468a1306840af44fd807213f20a6c151029a0dbc05e436385220b04284436186c20d8c13c45478346053a237c03b00050d96174832505d50b96237854083a3001464e417b85f60b92021c32503a20d242db834680830014030403f82f60ccc218842b075e010418082e1008600fc1a5854718ca169c60e83650bae0aaa276c4ed0b4d00fe02082e1007e0abc2a3c00502f60ccc218842502aa05642a3803502b6055c01f80c900860104180817b075e17d441e403f875e05ec02082e1008600d4180815b02ae31c41b5836f007e018441d403f8862055421a8159000a034441e88a300120b6c41682c3007d010e021804105c212b60ad815704fa0a1c2e14043806a212a020c15b02aa020c01c82e705da056c0ab81ed01920104435886f089200040e28c3305360b04432403f807e010a1f0c15b02ae09f414385ba870b111c217427f82ae05541e8810d821a08a613e8275044907b601a8039107101062188425086a10ac01c8578807f056c0ab80410d8600fc38f417b807205ec01d803503da0a0c13e828704ea157c1e6884083db09f414381ab02b605540ab806505c2020a0bdc869079a00ec42c414f89c2077208dc2c3008503ce25b852481d70364035c123023d010e141883b04fa09d41438c95001220a4021806b02e22202035c15b05060a1c0bd86bc8087001441d8009023607b4414801104fa0a0c1438275192a010c444815502ae03ac035810f0e9a21e4079814e81d7001441d8009023607b441480110086222413e8283050e09d464a815502ae01ac087814f01d621e20f6c82900220a0c0ab828702f61bfa035c83b001220a408d801105060a1c021815500d605ec399406b911209f4141828704ea32540ad815502ae053c0358857010607b4299819f05c201920f6c15b02ae09f414382ed0b85053e147815b02ae139c28c8c4305da0e140af411b808605540ab81590d961b4408d80eb03da) (ReplayFast.packedGroup 6 0x85c55c407380e60a041b7828f042e0d4c1cc856b15c6064c2b2407385020dbc06580c7093e0a3c0908c45085e13e41a7834d0a3e316c2c6814d067209b412883f706320b0c1db85c1093232940478391017a09ac0398138871f07cc2ea84f9187a30540c6c18d02d50a0654b8aa502a22b32109c28f0425032e14780cb06de084e01d835281970a3c14040c78906032c28c80cb157e032c54f80cb1562084c1b780cb03e62b941608173018d084e56a80cb88960a3c2418213072e10bc2c6838f043615fc1b6856701950e5e109836f08960a3c1cb842e8acf0ebc2b382ea8b430aec12842138906112c55a821b0b422ad41098ad28b432a0c0558a6c8907168455f84830b422a7a19ac36d066912a62248aea89071684147823315d506ce61d81b303ba120c254401f8076007a2d0c03b089617822cfc1930322313a2c4c28f02d1149e262852e8a33162453c4469843207d428c4213851e149a072c21301c90f660f083d90901089e225821b08d104d613a842b04fa089c09a42398472057a2cac03b0bb5164e01b812b0ac631d226fc449034600ec26f458981562a3a2c2c1e30291146e01b812b0a3631d22bfca8d015629da2b1c51f017d15261f782fe890712d40f0848281fb306c07e454783e630ba2a1c1730bb1090e1478242866307cc1984539948e02bc510401b836e006a08fc2cb023d14de0d181988a0f1124283452d87a20ba2294c28f18d9146e24381028a3306dc627450b8a160c0a283c1a306d1141658b80ad177d140e5a880af17a513f60b9853689df2c5c0558b4a8947128c05780ad15e5135626a8ab689db02bc0558b2482f311240bc446788ce299a265c4cb015a2bea26ecb57015a2bd20bcc1a304320da40bc8c3e86d300ec1b444db852230da25ec4bd015e02b457c449789b6125c0568a6289b703a4057849687db0a441f644d9834a102226bc29100060f7226ac0ad14d1132e59980ab16cd12f659880ab16c912ee01a81a11851128e58d80ab169d125e53780ab150912564ca80ad1315124e4d780af13b911fe0b9850888f700d42e241d383a611aa23cc1a1029d119e0558a7c88c3078c573445f8892266222bc1a70a0905a601984f68297052c626816888ab068c5f544458ad6077221bc3cb0121106e22483db852210bc160858d0b060f6a204c44903351016148803909ed0fe61e882ea87e711242258b9887c700e427c43dd8582163c2c283db87ea179c29642b587960bb415a4079992201e21ecc49108890f5e14885a0876305cc0b042338892068c11943a596b608645e3416982e605a21ccc36f072f163462e81a904d90e4e180826c871f29a40558a7e86d308640cd435594ca080e0558a7a82d307cc0b4418394ea02ac545412385220d4a06ec123030502f605e80bf040603721a9c0030357163c2d681aa85b30b6459c42fd951202ac53942df94e202ac54342dd88922c2216cc0ab1601048e1808122856f0b2c0bb8532847308e422a41f783ee165215ac2eb06021602159cc6f06710a7e10e844718810a7601d8a2285170a5c1364289807608c2140c243159d09b61b782b884cf0dbc276860284c700ec08f409b813630c412a808284bb0ebc048425584c6051210bc36f0582094410b858705da146a129c3130b7909461b781528487112423782a280bf055c0ad805e847b058c22b823988fe150a11bc28f0b3d014e02983f4846b152c62a8334846700ec10c8c3684630b0c08f421785d20b9c1d78301067231bc159413785ee04da107c2eb06ca162205bc7b90e7602dc36c420d8816050a104c387080e103417542078396029a100c36d0241076e1f283eb05d1070e1d2828a83830c2c17b82e683730dec1a241ab857206a6180850705d50616160829d196a14f20c1c57f0539038e16080e283030f2c1e2817f80860baa0a8c173051e05440bf8189032214da0bfc2a309f231a40c3815e82a305cc2d78c8b0aa2152427b8c430316057a0a5c1e303b5052610d8546827705cc1608368826f0bf413c413587a60042098c03b144d04be1e583c505fa14d2096c44b09f1048e17382eb05da0ebc14f41218526135208fc28f0a310476225838e818b05440624111845e080207ec28f186903e61cb81a881ef0a3c28140db864a036a07ac29100050076148801c81e70604140817e81e3069420440eb87e60522071c3510a7a0db427740db864e0aaa06cc35f068a030e00282ac81830c9c17340959832306c27e409186260baa038c44701e501b61b685b080d711741754021836a0202008c15702aa00440888878802310c4141815b02aa052c0ab827d0856056411e801100d603ec07a86c70d56170c37b84dd064601b403880210966094c14284cb0df6187430c83d7046a32a41c884bd073211b415a86f880e3055c008806b01f6055407a85c30dee03f40ab815b02aa1aac31f84310506117c22e82df0dda021c37986f900e221c4432886b10b610f421f843709d501b60ab801100d603d407d815507ee1bcc1fc845d004101ae0ad8155086a0a1c03586b50122170c00883e30512128c1cc814b02aa055c03586ef07b201b404a802107f217342f786150c42056c35a823d04fa10ac3a2820f0966132c25d828504ce124c25e8404812b01b400883e30512128c1cc815502ae01ac37783d90296025420d8ca5041a)) (q (ReplayFast.packedGroup 6 0x7460e883de812f0c8c04b41c7838e2e1c0d289c0838f068c0d089ec83670a4414b853c836307dc2b24175952205d454d41af92ce0b044b4419f82e625220cec2c905962ef20c0c17109d905fe0d085aa826f04dc4d6415b819e05661e082e882af2b840f18ab882ab118455d4137807a06945a081358342068c4da4097838e025a096c16b191202fa08ec21f0239049e4a581e3129d046e1608298801300241c7410d80120d3a080c009041d03fe004817e81fb00241aa40f980120d32073c0090301033e0048136819300241b040b5801215e2013c009004d021e004812680870024021401980120062032c00901cd017e004828c8083002413c4011845a0026004815702b603244458041079e019410a8011075e0f4402f808704362462032c041079e222c032829109ee157441d80cf1116159c03282910006163c020836f016a0e4c1fc40cf80ca136448a40b580ca127411440878ace0dbc032824280bf01942b388e706de017a032c1570012056c064838903d9017e12188e68083222c02f829100760194020889a80cb13dc1c2889080bf00240ab815b0192210401a88b505220194020c041116a1464148800902ae056c06480b5026a0d4c45b40418012055c0ad80c9016a159c0208135019e245c485836f00be157428f800902ae056c064885302aa021c0da80f11249033e02081350ace00240ab815b019202d40aa80cf09ba0ca41c040cf826a00240ab815b019202d42b3890506e22414004815702b60324425805f048615741d78011042a136448440418862033c21283870012055c0ad80c9016a03f444c888b0ace04ac004815702b6032414883730082134c2c981f102aa056c35c81590da609f414380f9035e1ce207ec5670012055c0ad80c9016a2194438829106e6000c1c08301016e06ac43440b787960baa05ac03b0169017e27b839705222412010c005054d002601088890b4e10d421582ff007a002402f888b023620a205ac035108101062b38c75090e0102010c56704fa0a1c05b803d01fa008409581af01690086010852d10f103f605b80210a5a159c141827d050e09d407e82e9006a0f1445a83af007e156207ec021078a03f4302886881fb159c07e836f0c0a219207ec2e9075e02dc0198242816f12b441d40b5816e02d2020c12b01fe0edc02040b782b605540ab80b70de2011435b40b782b605540ab804b00921aaa05ac15b02aa055c39b86eb008e1aca040c2c30049019609688c0808304ac080403f86de090a010c06504fe008413e8275044a0044141803f015e0d040f388850ace05540ac84f3016e22540f1887c807f2224039888c804309f413a822505060a1c010810d008203f401f855f00e6212201fc011007e02040cf80b500e62464482821b0896136a05ac90311f6086c22581fa810302d4481821b010102d60398919043602d448a40fd8732238a010c02104fe019613e8275044a067407e8011007e056c0ab84f30362210445988c100ca0a3c2258c38836322240ad8157036221540048061106e046c48741b18ace00440ad81570366067c03281b10ad6159442941b1807e06c20d9c28f002200fc20940fd84fa09d41128011007e056c0ab88e311e6211c4568065033e03f20cec27d04ea0894442888909e600f413e8287035e224405ac2f1034a1e42040c567002200fc0aa815911fe240c22381a504d21cd405a86d6804309f413a822500220cfc0578041007e0ebc067815b02aa0f8404088471082215410c844b0366120c2ad883900420672040c3e104fa09d4112888500220cfc057803f075e159c0ad815509e6226c22581b30ab6066c0ce81a5036a0204437851b11750f861478888801300241f0427f82aa055c13f810e8acf033c43b451f86020e0228cc0cf113a0dcc45e44f582e20582276c29109bf30840b3439980e6239a08dc431086a046a067c0cf1109046e16d811a826b09f413a83cb09d9033e1cc8135015a05540ac80cf03de0f3c45a890909be231a276c011079e088a269c29109a50e662768135015a055413e827502b2033c0f784f50ad614641cc42a7854e0d1a28cc291007e13da27ac1df042a00441e584f39136087443c44ed879e04d20fec171185904d6141815504ea056409a81fd01a904d6218842506fd043609a815502ae043209ac425026913761b78373122d12761d78242879f05540ab827d04ea02bc1e785f28083056c0ab8040893306dc2d4405b80b6001a07ec0fd003d120e423883d1082086428d4467836e059a114c2290021104e63f801e8713056c0aa838887cb11240cc43b7875e08540084399844600421aec49d076d09661ae83468273096409c4397852613da08fc035023d0e3e0ed838e84f709ec64b417f82fe0ba21c7c39b041d0d561f2839b080e09e21a7c36508260baa1a6c12705f2039c175433185f60aaa140c1a30b5109ae147814d83e605342cf838e84a30a4427b4243852613ca012c2910049085e2258598842713b426e401f8896007a0c7c44b0b2900ae004802a82a3085408a414d89f20cc40c78546819711245c340c785da0c04171408f83ea143a039c08f00e60d54047807308ce023c039815105bd023e121808f157502f601d84f50a5d023e04780bd153a023c05e828f04662ba205ec36d0425023e54b828f04662b3a039c0730502) (ReplayFast.packedGroup 6 0xc1408cc0690af603f2075c28f05220ff40ea8303097204642ce84a5022a1a5c075864482fb0a3c14982910d3a1a3c34f862f071a0b3c2c885970b6a0c7c04b80690af6194c099812b06e9045618c823c81370f9c1e182ff00ba02b404d410180c60d4a07fc357054d03f6318869d00de1952079cacf15aa12dc56840ef88ea2b42062c2450509018e01080fb016e0ed417d806303d60a440d68667017f08ac56a406385f6018a043c2a705d5018e14881c6805f0d7c1a14021861e0a44010828f15810086023800905c203ec1ab8342802f18cc315843d0c69002611782f501f20bec00b83eb07360104208840f01fa0024031801701fa0fac1cd80410822103c1768021001202fc0e481c3005e02ac0824063844a045413b802f852206b40e386710c9a19dc33c802f09422d8a00bc0ef010e0bac153839f05620bec01080630522071c148866d0cb219a433a86390632082c2218017018903be17c82fb05da03bc08040bf85260a4405f40ef80420a4c148839f017f2fe40778b84810f0a4c1488087170a1034023839f017e0bec176802101df0a4c148843913d22fdc0d380ef08ca074c11c8669088619d205fc29305222fe2043c0c305c203fa031c29103a603bc5664021817e05f4043840d01e6018c12782f905c20194010424f817e05f4043840d01e6018c127839d04e70a9c17440638736018a127c2a9017d03ce1858087817e093c1cd82eb010e002c079424f817e0b9c17a828305d50826226867283af075c4f981a1171d075e0d2824e82fb0a441498b8505220a4c5fc800917fa05b4149829102fa086c5e4417d800210e419140bf851e0a441498bdd017e2c8c1bd837d00122f9c5f0816d173e05f40b381d70a9a2d5460d85bf01e2033c4f1417d851e0a441498bdd06f606d40db8a4d0c0a0244189817d0109075e1398166836307ac32740bf851e0a445f28009051e0a445f380b3041202fc0eb842d08d502fe147829106d602fc2648bbd043606c205fc291051e02cc0e4816d06d60a041898a4d173e15bc0fc8551097e02fc0958b55053302bc1a74281851e0a441da846316aa06d45cf856f04e7153460d818e83ab0a44285412d836e0a02077c0ef0d4a1a54220866081df03bc32e843d0cbd03be221843f0d25002607780fb00120ef425783ef0789002607780090a6a0f2c07d4087855e021c156412585aa0102077c0ef01f70a441498aca81df103c0738005015a02bc19e8387073a0ab4139402f81f603bc33381250c81002614c83d1001215dc29681d5081e0a3c149829117ba00bc023812d13d10a660ea840f05260a4414c8353005e27a4096837e86a70a3c149829117b90a660ea83cb03da0024139c4c9051e0a441b581cb015a2d545f28bbd164608640d841d583aa0f2c0f6822f851e0a4456041ed853203e411241d585260a4421c81ed17f227a40968bab06fe101c0ea84b3095e02441768215096a29540d28555190d07b6147829305222f74017c00d005d04b6147829105262f745fc8439073a0e7c1cd82a908fa120417684b503c207b45c240a984aa02a42b982730ac101260fc812c808f0be4117404580920114023866a8093191c0248640818303041544121824213fc0d9434f879a03fa19dcc8b038a061c19d434d8892112c60742a787860a9a1a0c3a5043e086c5a5429d80720a72098c03902610cc652181b717390ca61f281a5034626fa193c403060504fe302809106260f9c19b8089027e0f4a096c12b036e04b2191c1a309e10c864ef808f080a15420d5c36d03550c560d085d085630e84141417d865e0a0a02bc05702f907de1fe82b1071a07da186c039036e137a179c03509f1007610a801c85e300ec01a89b085970a4c27e42c9861e01020c9c4cb015602bc599414f8326062c0a742b583ea312428042a787760102150c989034228ca11ec2b1071a0b3a08dc2c1023615b40a9417f806a05fa0d7c3ff0479047601d811c833b06740d7429b87460bca132c3fd04c909d62248274822b02bc08a429986be147214bc39f008109c60d3851482030a0c08041d5881a0b9a0cfc083014b0c540cf402780820e8405280a303aa009a066c271179e03345b8428d86260fe2145c2791325093e0d189c28223093c088428786ba14ea138ca9703c62b42111c03b099d0796111827103c9067e186804082ef0c84191831d0ff905d60cf817702e90a0e1f38407008108f6245823d047d09fe2708c3e84fb0f2c17142799336078c4c74275807214da134c2b5078909560418255010905de0b88177155108fe245823e84cb0ac418c8302833f25340cf894684af24ac49881731259070e23b81c2848f2a6456c81e3156d08fe12b84d0847b07c41bb422f85ea0102017c5bd0662319c193802e845b0a4c1454229852210ba031c35b00810186030824700c508961af80218552008415640df815a0dec06f80d284430fac020420f858214f203fc40b03f60f4c03f83e705cd07ee205857a822308bc0ec8111093608820fbc391019316d41ba402f81920a841e482e8803b00740178564822b0f3417d82f505f20d5c0208105082a0ed2082c115021e08fc08240538592014c27141f18956187a0f6c1a70479079e2c6858307ea179c14d41cb87960d1a0a2c2650289051e0e580a4826f102c0a34135826a04da0a2c4170289)))) (q (q (q (ReplayFast.packedGroup 6 0x265c4c989910296266a02fc1a10931015e203829680970ebc10d8c5e808b068410b4019834606844f04015802a086c10c8b6a802b2f6c10f8b52801713e4000c001009606b2000c01905220a4c02589e900ae0054124801905220a4c005800117f2011422d82e6802b000400a40578002002c025807d05cd002e00c829105262fe400c82910526012c4f4800b170a069c0d68662809700041748019051e0a441498bdd001a16f402f8019051e0a441498bdd00020812010c96312ee05cc4af4019800216fc00c800105cd0066000801900c6005c025805680330c04010800b00020a3c1488be716aa063c2ab850d00322c8c2d28605149900661858063015a00640dc82a680c7018c11780ff06be0d6c01081c104ee0a440d681c701e619da031c22f06b60d5c000805585c60c2c164404b86be148403282a8808b0004022804b089e114c34c404b80021a6c22886a6808b000433b82090cd50056022862d0c46012c313400b845e000400a800b0552030417480fb0a420e74153400b8016005402a80578002005c157800d00420a4413b81c7035a19bc33b80ef03d2199202ac01500021814173830b18ce0a441498bf9170a068c4b88a5513d206b4051808d0c4d00561498291002a0d7c565401580020a4c14880150a5a00845ae8bf917f62f24149829102f22e1200ac00105260a4402a801517f50156000801505260a445fc8bc917fa16145c2401586ae0052010c0010789006600082e880170004005829305220aac15783a305aa09cc3028bab036e295200bc3bb05d1005617382e906160a9a009c1f5042d003e00c834280131204062847c800300040108101016e0ed4031828f001e00241a081eb051e0a44327867b0d0601d45264009801e00840048101016e0ed4031828f002607ac1a080ad016617f400a867d04c204dc1a4401585260a4434686830d0a122c1fe823f03e20de2009c00f0012008408083b50bfa02dc031828f052608340a1814104be1074126826f04c20d0433e868d0d0e1a1424582d3050a1a2a007c001004202140008021065e022403480010042002408080b7076a018c00780b3010e0e2c0f5828f05260a441a086830d0a0ff41ba85b909620c22007c28f052205140f583410cf61a34341868504b60ff418484c70c42323c11f84850cfa1a24130821103fd00060108009020202dc1da8063051e0a440078b5517ce004c000832f0ae601ec0288bbd043a005402b86850c9e02ec00380ad1645000600980630042040405b828f05222f9c1da8b55036a00045de821d010604a40c7855d09820fa40814015816e0ed40f5401380c600840048101051e0a441da8b55001e2934045801306560b6c17583ab03f60054312812b164602b4068401580120084007808b00c60a3c1488a4d02020ed400982eb03f603f45aa80b717ce2ef410e832b05b60eac0498057051e0a440f780b901aa2c8a009c00f0116018c148828f12da00840048101016e2f9c1da8b5511f223dc1498017083e0f0c05f81eb0d061a1c34286810c520c741d98015002607dc32d863b0166039200bc00f0116018c1478291149a25b4004802102020ed42bd80fd002e033c4f18077011a0e343154017802e008408083b50af6003c0458063051e0a44526896d075a015404980130d1e01bc32840938c6e01bc31e408b865e081a00bc02102020ed42bd8063051e0a44526800f002e081c00480210202018c1478291149a0ed42bd8017010e0e2c007896d016e2f9c5aa80fd00aa024c0458bbd043a06c2045c28f05260a44099806f02560dd434786a10b720574166843d039a1a7a02ac28f00c60a44010838b0012293407e8101076a2d54149805480ef00240108063051e0a4452680fd001e25b408083b516aa0a4c4f1808d00ab18ac317862507fa04ac1ba85b90962099200bc00f00c60a44147896d0012008408083b516aa0a4c18b832d065e0bdc07e89e3011a18ac3178625002e0e3416683fd025603242c8400f801e0cac0108101016e0ed4031828f05222d545f3805500ee107c1d582eb177a087402b809b03de29342bd80df164604ac05c863680ef0084043810080ab0a3c14880630042002408080b717ce0ed45aa8bbd043a07ac342400f801e00240108101076a0a3c14880eb00ee021c1c580550d3a1a4418c82cf0b22166c182832700d215ec32a405588b2015202bc1b5000210e40df405580420a3c148806301d601dc08080b717ce0ed45aa805700a901de080802107860baa02bc28f052206d41498091075e0a9c5cf838b031e04742ab8c1502d62f940fc81ae80ab00240108101076a003c031828f05222d5404b8115011603ac05b8be7036a000421c8a4d028e015c067805517c20bac1c583af02321a7c32980770cda1924288844f01da0b4208cc28f02320ff414982910d26194418d8327025610a208ac07b0af5025e1478291039205dc0be83fd060616742d184a5063e0454349809700d215ec0e141c9851e18ac31781198632046413241c3851e0a440bb817d07fa01bc181865102331674252823c81d70a3c14880630012008408080b717ce0ed45aa88f911ee003c18b8421065a0cbc0e089e317c205f407584190606168c18f8119071a1a4c315809700d201bc2bd865082331a8c3188119012d03ae147829101d61a4416785910b36) (ReplayFast.packedGroup 6 0x295a06bc0ab18e500c601a81a1006206dc2a8855d02d606540ec811480d7071c03540c5806a00c40db80790aba04a40a8819480f300e40db807901dd019e0d2817e806f0ccc010c021001e00ec05e80c3172d00ce019803713090086007802101ae2dcc062806704a62dba033c00f00e60174033895c818b003c5b980d7004226f40198091075e03145bb40d7801e2a5a010c00f145a035c010800f16e603d405a8b6e81eb003c01b8073014e01744ae40d7801e2dc2010c00f0042003c51689bd036e00dc007839701ad036e00584491469025622481a50129008651989c3036e04ac007802081af15740788b748197003c031c0cb1462071c04a402f86522dfa013ca33138606dc01880218aba03c45c7400f804210dc0318021004e00bc007825301b6035c033803b02e9035e21380e900ba035c05882ed0bba0aec13140db97d200ec0b980b90a8a11540af40a7858608c42f3802480cf019c18082e705da0a22033c2c300760092013c02705ce0bac1e480ce804f0c440ad80a4804300840178063001e019c1e282fb004e050c5044027806e067405e802680cf04c450580b90aba051428381731811014e0d18052804300bc031800f01ea008403383cb078a02b417582fb14862c5c180801a80cf008401780e909aa02cc0584021805e018c073800f01ea008450581310172154400d81b7060216bc2de8be88043018c073800f005e03d407480211432019c5274021826206dc0c0814500ba0082033c00d05f616f406d80a705d20564033806081eb050c14a813101ea0f74097413181d204c20bac4d712ed026604c83770956145a0a1c03b0339029e02e80ad148e0f5c0db855d04ea2f52017c00f00c6050c0178253014e040c56483dd15c5029e29381aa805f018c074802f001a0bec2de80db05d2056403083c900ce01de03b860880cf019c13d80a6805f050c031802f001e040c05e817515c605141ee8a08805f02f4017802681ef03dc0e68b2681ef2c9c07b8a14804f2fbc0138a528287003c55e8103035504be5e9819d1781018e0a181db025e26541e580e70052018c24a41db8286003c01d8103072e06ac2a289f70a8627ea0a1c12f001e00cc0a181db026731e40994143801e00cc1cb854508fe03d40d58ae2825f04bc0a181dd03ca10dc4f241e582860774007803b033a277405e89f483bb050c22f8222828704bc00781dd0285077e161851503ce15120a1c033017215142ae856b03be06840f281430a11079621b8bbe83bf00cc05c856b0aba15140ce81a10a122adc0a1c219028506761e583c5033a0baa0eec033072e15742a2847f1572141c56f41db806602e42a2847f15ad07561e5802883a7163462e81d282670f2c1e2806f09d104be099897f007602e42a2847f025d04ce01d800f0266009c0ea4133836e017c0d0803102661574224819504322f620eac32113ed074e19a84ff0a79073e49d8271149501be17a83eb079601ba0e6c44902f1072e07a81aa835b0a840a38940833b0bb418081698a5215a41c0404986e601220a5c5f703960dac1a583810a520c04176827c8287077c0b28194825f292405e8a5e81f315442b840f7836e09d2066ca4d17be04b45f040bb819a0772035cbcd038a2912007c06b001e071c05d82cb1599030e224800a817703a41784075889205a2035c00f00d6094c03a8121017a300a03acbcb177a05cc3028073179a0bb402e81a3033a14ca035c069007601ac0908a5880d70e5c2b580270a5e2ffa034cbcb004e2912017c07300b900b65e989dd00be291a007c00f17f22fdc01d81ac804f05cc0a2400f8796003c014802705d20bac074845d061e12cc25780cf04820d641a1839f03ca1202014c1ed005d009e1e582eb08ba01a2007c3cb001e01ac097400f8796039c1e28365001e0be403780c301f20d0a007c0e7078a03341e5836505d602b4002814b01220c3c016800f0686109c1ce83a1004e00a401d810d0176095c0a1406980ea12ba016c2ed0696076c14d8069074e03dc0b6817302e200b44b9414b97be2ef45f1814b1645003e0348387001d072622481a30129071622480948387068c15b41bf825615720d8cc5b099906be05c855c8107078c041411183b222bc4558110835b068c08c41a798d203aa0c7c1a302ff03ac641840882fb02e4222417782ee256a0bccc8301d505de02e89b882d3037c62185d88003000419d41618002073a0aec0010475053600082f2828f00042e8414580020c320a1c001185905060008314826f000414f4133800205fa095c00102d100c60008030817b000405e41258002151a04ac001012904860008232823b00041134119800213f200dc001003504560008c28821b000425d4103800211ba038c00100e10406000852481fb00042fc40fb800213aa079c00109cd03be0008c3481db000463a40eb80020a8a072c0011889037e00081c481ab000421740d180021752001c001000503260008c52818b0db412140bb800207f205cc00109ed02de0008c408147255402e89b0810f05cc043409b86da048204bc0010546071411b8c6908760d2c1ec8160812700041f1408d80020532045c5cb0c0e154a043c00106cd020e00085c880fb154c172816080f70004244407785ae049203ac2e906ca1522037c2ff06be0d5c086853480d30c941104063931e)) (q (ReplayFast.packedGroup 6 0xba417d80e7015a003c00d8023145e2c0c0248b808037008407383cb05d60c04056800f1462006c582402780420f2c04880270042003c01780af005a00c659d8023167900be0738020804f032c0078033004204cc01380cb001e02f40108023170100b61e58005078a0bac03782f9068601941564027804200b4013800f006604ca016c00f0066009c0168a2f036e02e42ae802e805b00840078022804f003c5b8402384d22a6a010c00f006e008c01080308047009c0078037171a008c59f83f90a5a0c0417d8b8f16fa11240b08b848047003c01b8a33004611a45c84027804e00dc007802d00630a3459f402d806e003c01189c3006a08645c781d7037e1022013c00f006e009a011c00f006e2dca007c023051a008c21b800e804b00d44cf400f801e00dc5424023801e008c01283cb01ce0f1417580af05da0bec180802d144a288c2c08a28805b00dc0118025005a039c00783cb015e0f1417d82eb06020bb405681b7007200c40928212806305a40928af6805b008c01283c505f6039c057800f16962d341348b50804b008c00780370062009451383f90a5a0c0417682fb149e29542be8941009e0152012c037001e008c016852d05f62b0c01b800f004600b41fc8301006200f40268043007206dc092814500f202e40778025070205bc2a88c91057e0af4200808f0132171a026c1c917f1010e161817103ce15442334031948e07245ea402d807206dc0778c1b04ea2d92011c037004601341fc852d07a2010c0168031149e014c06b8055811a2862029c989006a06b2018c037009a0f441fc852d008606dc01889f304ea155c60a85af132d00c601b804d006200b61e883f90a5a010c016404d8046003c01b804d00c600dc0078023009a0314035404d80a60f2c026853914460d241a3835b00de0e6c02a404d81ea124c0734023806e008c02683f90a5a0f4418082ed0086017c036858114b60fe429683d1008606dc01c812500622692036c037009a017c29683d107f2010c52a83f90a5a0f44021803113d1017e29683d107f22adc021c0af00850136011800f006e013402f8063818a260a02fc1b700720494018899e809b0134029805f0a72260c01a814a80bf00e407a84930295014e4d980f5144d01360268a25006226c2026cb5d144a26c402f850301cd008e01b8023009a0fe429683d101560c0417680430b022b5a026c00f006e013402980ad01cd014e0298a26809b02cc0078037094604d40738a27038a2d92011c295006e01341fc852d07a202ac18083250086075c17f83f10226043c10a812914aa06dc01c80230329014e01889b2809b003c541403780a60a340318037009a014c29682fb07f20c0403b8a2f16de06dc0368b8080ef00dc03b808104d6283c16e8092810300dc029807700c60fe41808a2d160200e40844077809a014c03180370a5a0bb41fc8301009e01dc224857d01d603f449c4077946a258401c808080c700dc02680530a5a0bec1e8806300d22dec5b8826b1609018e01b8b87089203ac07e8a30806f0134029803700c60a3429682fb05da0fe4180849f00ee025405180f706de07cc2fa8267022e130c1fd83d5036e0a1c09c40a394862c5c1988bc304da10cc13a40958b0202541358a1b0072030c59a4095812a284c52584490459025601c810903922c7203bc52d05f6013c03b809502e2051452884490002030a04ac93d039225ba03bc52d05da0fe4180857d0b0201dc4a181b7007201b4061897a80ef15f449d81c912d5018e029828d00c501a61ef805903a1018e02680530a5a0bec0318ac100d209ac50b81c91659018e02680530a5a0bec066804f0a5a0bb40318171028a29640e18a5680c724fc4ba80390185014e01b8a7b009a018c129804d00c60bec17483c902b201dc01b8a830b7a0c0404a8171028a28ac0298a28812b24dc4ac812d12ad018e01b804d00c62a04039805d128a05c40ef80a703160002031c03716aa0134031803d006e01cc0518b61034604445af4063806e018c14e8a23017206dc2ae827516b1018e01b804d00c601cc04a805d0a7e24dc0f3817103be029c2a8818702cd0256039803901fa029c1ee805d12ad018e5a68a25007206dc07d80b9182a1574047827516d10136031828d006e01344d68035001611245a0406380c6013401b8095130a26b40db83f9060226f403689c6812b013401a80db01e60fe41808063009a06dc01a809500da09442ae80f1172d025604a8b7481e700dc0268a1f036e00d403182510aba03c45a0406380c60a340794063809a018a079c04d006e2cf2026c04d051a03ca097c44901d503ce01b898d006a03cc621847f150d044630282ed056e2d52026c04d022200e44bf411783e60dbc152411181862662035c039036e02e42ae82751369013608883f9009a01ac01a830101720e042a2836d006211fc52f4111809a00dc062c035006202e42a2847f14510136035811107f20f44180804d006a02e41c0854506da0dbc59081a10156035c06281ce809b044403583f906020f440d0803507020dbc0268a13162e01cc062404d834200d429682ed01de11c40268117017215741e880ab022608542048aba822300dc51080f5806a02e42ae85510342127c0db81450a1e06540b78111021901ae03580f513da071c0e2898681eb071c01a80310232) (ReplayFast.packedGroup 6 0x2e440278b928047008c007834d002d008e00d80b515b6003c0fa8023181a01144f8402395b607d4007834d010d006e016801b007a008c5be800f005e2fb2016c023003600f4021804d006e0db40168033024500b601e801b004600b4021404d807a006c0118043005a00f4017802280872e04007802f17e900de0078be6805b006c0298b7a8047006c01e8bef001e00b45f8401b807a006c0078023181a302c016c44b009a00fa011c02d007a006c011800f006e00bc5fe403782e60b0404b800f0699008e01e800f00362e345c280371725006e021801b007a008c5ca800f173600de22583da8047010c00d8073007a00b400780551822112c0a68023006d015616080dd0696079c2a285e300ad010e00d803d17122ffc007802f180d006e01e805500ca003c037844b008605cc019801b17a10196032806f81ca034400b8c3b182a07d4623818d00150196225800f1715015601e802d06da0154160820f09f6161c2c5834b188610ec61d82ef00ae01940f0854b152501962408491091a07d45494057876205cc1ec405580aa00f4007844b15c9015601e80d1182a005c0fa84cf031a0322029c03d00922df400780911526012c5c14043801e300201ec03d154a010c5d3836d174623444698055058e0b1402980e501aa03ac1008c5b0b1a0ce415c83f707aa108c25880fd060d015601e8043174e2a940d9805388922e92021caa5007a010c2258aaf06da08a42c68c5d06720ebc0638aa8808700f4552804300a62ed420d8bb880a7014c02a812f1765015608180fd168e0a3451e405386da0d8c023c4491555010e5db82c117760db4269804300720ebc0488a4080870db4159820e807b2e845d58baf007a28ec30282ed07da11245d8403d81fa04bc5d8402f80660152016c02f007a00b201fc44b002d00f601e8ae115a22bb456c82c1001e06cc2258aee807b00f456b8a9915b62b2c0b982c1048e01f201ec351007a2a5c0408a9a807b0d4401e8ae3159a0db455c8157046900f61a8803d15a604ec0f18abc807b05cc15a808b05822ad2017c02d152a2b145648ac702e60ad4559402d95462a945568aa71552038c557402b824229f200fc1bb0139005e55a80031526005c0498a06802f1784000816d002e035400f802b0576079a00fc023129500660b882c30a2a14c42a0834b183a00b200bc14d1325000e04980031496012403a81731491003601a81ca80070034017803d00a6000c5de8019007613bc01a89d90046005c4b34019801e00641a080ca803303a412e803e80072ad4007800301d200ec0588253027e00640da801e8007000c02180ab00662d42021c2530085000e00180b90aba094c04883130032041c023819880a700f4007802f001a2efc5eb8bd50346014c5ea80c3006a094c249403f807e13ba023c1b5011100f6017800d16e62dbc5b8800f04a602445bc89bd075e2dd401a81a5007e03dc16c402f805e011c5de8023029a00f2023c04718e625a4018825313b5011e6398c51029a008c497404380f205344d1402f801a2dcc5b78b71001e31cc129809100de26f41d780b31601007e0bc8198802f0004068816d183a1684015400d866600340578017178a2ef42828b4b0076007a00bc005002e02b405780910626181419f83c305ea011a006c00d00862dbc0078009178200bc4ec4043801e00a2004c0910c0a07041e183bb019e0d641a28057001101060218095027a0f1c05180410142067a00fc1f904a20364032400d956631cc00f807f001a005a00fc00f16f2094c04889bd079a2dd400f8b3880ff03ac634807f03421454077407f925e0a2c27a406184362cda023c0470151005e633835701da005c17d80a502f603fc04f806080df01bc0488605027e0f9c03f80a68203112c2544047855e0ab416b804681f729d41ef8a8a80df0c4c302806f065e042a07cc3cd012103d601c803513010256055809480d302ac03440d98aa214aa024ca031522003c07a402986be00a40248017054e00241d4805701b1031e16083ed018e17b207bc21f00c503d61f9809281e703f40d540f183c604540b1814f034d036e22580da8007000c0978b5281df049c0b1406b889601aa076c2fb0b7d036e10d818e81af141c53940cd83460402065c18f1785031610d844b0181009e01d802680d7086c03540c1806a0302032c3730772144c032406b806a01aa060c1a100c502f603d8adc816700d401f40a787a61084188857480df01bc19b40998586034460e81530ada08da034c0690131028e1ac81b880db0b0c0364099879a025609e81050b7d01a61e680690b7d023e10d8067889200d4033401f825606942ae801e8103061454e407981aa31741b781a9045901de06a858d0b06046a038c2ed00e101be2b9810a80db079c06a406b8342066a032c56301d9014e02980ea80c7174c075405f8436086457e40558896002a029cc83003d013e0fa807a809b086c064404985ea030200bc2f9002d010e05783bf04b100f64ec805d12cd00de4bc805d13ed00ce0b98001031606442d4402f82e60572011c02f004500c601a8140805f05c400081910316148a016c34506d61392011c0230015009e0d783688047051c0c481808043078c13f401b817203e2007c00f00420f2c01380e705d202bc17d8023003600c2011c4370041006e01083cb004e))) (q (q (ReplayFast.packedGroup 5 0x299c00e800f006a2cac0168a14803b010c0298091079a00740818024807310dc02e40138026287201ac03500722802040c03d142901fe10d89fc809f16240274009955a2aac53e8aa1026e2a42002c005001100660028018808300140204065800a019202ac00500a901f6002817680b7001402d4079800a31ca03bc00501cd01ce00280d280bb017401989d680bb2eb402e8ba900a601b44b2405d84a600fa029c00500b9011604680168077003c506402d823a005a003c007000b001419980028057086c03a8990804f00cc4e54005804e005c013808d0009009e01380af14fa00ec00e8aa4804f2a9c00b8aa7000a07cc00780bc800b00140558027005a01142fd802b1691011601680271556009c0908aa0805b2a44013c01b000a02ac101800f151e00bc16f400594e600b40398005004e2c8458c8b1f0052014c58d4027805a01cc0138aad0052000a013ca7700e601140148a6d004e01cc00281d314dd0116039802d016a2c2c03c8076805b11b403f807d005a310c03980b5010207d40228a648103268422b8afe80fb2c540078b0d00f201f203fcb19009e01cc05a89a316322c8400281d30256128a03ec0b101d2010c2628a79000a086c61f80fa80f301cc0078333005202bc0218c8301ae064c25e858515f901de0218c69016203a417e818308ae262a039ca6b003601cc24b4063807600e45a280f9147100a60ea8028801b00340314075801a0302036c00d00d901be00680cc80cb003403b4057801a11ea02ac00d01310006006800080a7003404d404f801a08a2026c00d016d012e0068196808f00340644045801a020a021c00d01d500fe502803d8072002a01bc00d072900d600685e0806700d4005402d801a037a013c00d01a9005e0068016804700340d18027002d007600685c4803700ec0054013801e039c0568a11146e0f2c17583010796003c51c845d147e0074259400b80160036023800f0201000e00d800d052a003c00981010005004e00d80b5001a003c0168023006e004c571802f15e1004e019817315ca004c4cb4037801a003c016802300922a7454f804b012100ce0fa836d0ae2312c2a8854f03c2317461d82ef066a0ce4623848d091e0d2c10a849108e6129c0d8848115dd00b600d800d001e02d40168b8915262e2c4e081f5038e085a016c01b001a02d4007802d17fe30044f580138342004c01f402d8036003405a81c700660462006caa50046003401b802d003602d44ea80350186003201bcaaf004603cc502400d803602d40118bb9001a274a016c091075e11241c140238036008c0168035016a2742016c0c31761008e011800f1526) (ReplayFast.packedGroup 4 0x26d2008c011000e005c005800f000a00c400a8bf312fa301402780410059005606280168027005c00789f9018a304a008c007002e003c002802902aa02441e6801508f201344fc4009802e003c010810d00fd001e5558005001226ec0d2800700522ab401c80710c0900260038029155a00e430284b705da01ba003c005004e001400e89cd139e26ec0128038800b02440e082a707860c4c1e68605000e014412a837b010a06f40da8059003e016c03b8005077609dc0f581e904960044070807303de002400b80370025002604883cd00ee00140048038805b2d240078b6a8057273c4f7802f13d5009602a8043190601ac4c880531291004e05f8043098a02ea006c069136d002e006800b002601244dd8b6d003b023c01c4013805600e401f400b80a6252400580b500da2a8a005c063001500360228025003a00b4006803d00da24d2006c02d010200b401480b501ea004c10d800d02fa01240d081e31351004e016803d002500b6012801d005a10dc18983b5006a017c0238b29009a2c0a023c09107860c4c1da8605003a094c17a80a8806b01b4021810312a100b6014801d086e181400282ed005a00d44a98b2b023e26aa01ac02500520194588802f14c900b64d3806100ea2c1a00ec01d004b2cbc5898299001e02fc023401d80f2)) (q (ReplayFast.packedGroup 3 0x240058007000a000401e803a80170014004800f000e00f4530802f14b90026002803e800f0124002c007000a004400780330056004c01980090022068c003800f002e002c002800d0002279c00c80231266010403e40018346005c10d80db00f604bc0008c8302ca012a006c033001200440d18007001e005c0058005002a1614090800c802b03c44ff40138066001c008800f002e0024002802904f205244ce4011802600440038017001600140218069020626b2009c007000a00cc00789c88023001c00b821b00ce00260028009138a015c5c34009800e001400b80150342004400981e300110056002801b01f2) (ReplayFast.packedGroup 0 0x6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16936 : (runProg 6 (evenMask 217) (s16936,get4 s16936 0) p16936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h21 h50 h51 h57 h67 h69 h74 h82 h85 h89 h101 h115 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u99 := (R u119 (R u115 (R u113 Z2613 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s16936 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z5776,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1414 32),(R (R Z7037 u10 10) u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2408 48),(R (R Z7786 u99 99) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3864⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R (R Z6182 u10 10) u74 74) u83 83),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1652 96),(R (R Z7192 u10 10) u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2996 u114 114) u121 121),Z4515⟩,⟨⟨(R Z640 u9 9),(R Z6552 u118 118),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1977,(R (R Z7309 u82 82) u89 89),Z1977,Z1977⟩,Z3333,Z5083⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z6885,(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R Z2237 u99 99),(R (R Z7529 u82 82) u123 123),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3632,Z5405⟩⟩,⟨⟨⟨Z185,Z5870,Z185,Z185⟩,⟨Z1489,(R Z7071 u89 89),Z1489,Z1489⟩,(R u112 Z2474 112),Z3885⟩,⟨⟨Z386,(R Z6252 u89 89),Z386,Z386⟩,⟨Z1749,(R (R (R (R Z7216 u10 10) u74 74) u83 83) u89 89),Z1749,Z1749⟩,Z3108,Z4639⟩,⟨⟨(R Z697 u10 10),(R Z6672 u116 116),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u48 Z2048 48),(R (R Z7351 u89 89) u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3428,Z5152⟩,⟨⟨(R u21 Z1101 21),(R Z6919 u83 83),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u112 Z2275 112),(R Z7590 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3686,Z5537⟩⟩,⟨⟨⟨Z251,Z6042,Z251,Z251⟩,⟨(R u96 Z1549 96),(R Z7106 u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2647,Z4131⟩,⟨⟨Z539,Z6346,Z539,Z539⟩,⟨Z1821,(R (R (R Z7248 u10 10) u74 74) u99 99),Z1821,Z1821⟩,(R Z3205 u118 118),Z4854⟩,⟨⟨Z771,Z6741,Z771,Z771⟩,⟨Z2122,(R (R Z7406 u82 82) u118 118),Z2122,Z2122⟩,Z3489,Z5260⟩,⟨⟨(R u32 Z1215 32),(R (R Z6950 u82 82) u99 99),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u101 Z2329 101),(R (R Z7691 u89 89) u116 116),(R u101 Z2329 101),(R u101 Z2329 101)⟩,Z3741,Z5658⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6130,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1604 96),(R Z7166 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u119 Z2833 119),Z4303⟩,⟨⟨Z601,(R Z6448 u83 83),Z601,Z601⟩,⟨(R u101 Z1899 101),(R (R (R Z7280 u10 10) u74 74) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u112 (R u96 Z3306 96) 112),Z5007⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z6801 u82 82) u118 118),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2176,(R (R Z7456 u99 99) u118 118),Z2176,Z2176⟩,Z3536,Z5337⟩,⟨⟨Z1307,(R (R Z6987 u89 89) u118 118),Z1307,Z1307⟩,⟨(R u48 Z2363 48),(R (R Z7736 u99 99) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3794,Z5713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5786,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1426 32),(R (R Z7043 u10 10) u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2429 112),(R (R Z7818 u116 116) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3870⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z6194 u10 10) u74 74),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1656 96),(R (R (R Z7197 u10 10) u74 74) u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z3009,Z4543⟩,⟨⟨Z660,(R (R Z6582 u99 99) u118 118),Z660,Z660⟩,⟨(R (R Z2003 u37 37) u55 55),(R (R Z7315 u82 82) u118 118),(R (R Z2003 u37 37) u55 55),(R (R Z2003 u37 37) u55 55)⟩,Z3341,Z5116⟩,⟨⟨(R u21 Z1046 21),Z6894,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z2241 u99 99) u123 123),(R (R (R Z7537 u82 82) u99 99) u123 123),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,Z3644,Z5414⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z5962 u10 10) u74 74),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1516 u85 85),(R Z7076 u116 116),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u112 Z2479 112),Z4007⟩,⟨⟨Z405,(R Z6300 u83 83),Z405,Z405⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R (R (R Z7221 u10 10) u74 74) u83 83) u116 116),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R Z3130 u57 57),Z4719⟩,⟨⟨Z724,(R Z6712 u123 123),Z724,Z724⟩,⟨(R u112 Z2065 112),Z7359,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3437,Z5183⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z6929,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u112 Z2285 112),(R Z7596 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3703,Z5547⟩⟩,⟨⟨⟨Z263,Z6062,Z263,Z263⟩,⟨(R u96 Z1561 96),(R (R Z7122 u89 89) u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u49 (R u21 Z2688 21) 49),Z4159⟩,⟨⟨Z548,(R (R Z6380 u82 82) u116 116),Z548,Z548⟩,⟨Z1828,(R (R (R Z7255 u10 10) u74 74) u123 123),Z1828,Z1828⟩,Z3211,Z4910⟩,⟨⟨Z775,(R (R (R Z6751 u10 10) u74 74) u83 83),Z775,Z775⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7418 u83 83) u118 118),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3498,Z5266⟩,⟨⟨(R u96 Z1232 96),(R Z6958 u82 82),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u101 Z2335 101),(R (R Z7698 u89 89) u99 99),(R u101 Z2335 101),(R u101 Z2335 101)⟩,Z3760,Z5668⟩⟩,⟨⟨⟨Z300,Z6142,Z300,Z300⟩,⟨(R u32 Z1629 32),(R (R (R Z7177 u10 10) u74 74) u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z2865 u55 55),Z4331⟩,⟨⟨Z618,(R Z6508 u89 89),Z618,Z618⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R (R (R Z7285 u10 10) u74 74) u118 118) u123 123),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,Z3318,Z5053⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6830 u89 89) u99 99),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z2188 u74 74),(R (R Z7481 u118 118) u123 123),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3559,Z5359⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z7002 u99 99),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2378 112),(R Z7748 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3823,Z5740⟩⟩⟩,⟨⟨⟨⟨Z158,Z5834,Z158,Z158⟩,⟨(R u96 Z1446 96),(R Z7055 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2434 112),(R (R Z7842 u116 116) u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3875⟩,⟨⟨Z359,(R (R (R Z6214 u10 10) u74 74) u118 118),Z359,Z359⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z7202 u10 10) u74 74) u82 82) u83 83),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3052,Z4567⟩,⟨⟨(R Z668 u69 69),(R Z6600 u99 99),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u101 Z2018 101),(R Z7322 u83 83),(R u101 Z2018 101),(R u101 Z2018 101)⟩,Z3386,Z5138⟩,⟨⟨(R u21 Z1058 21),(R (R (R Z6904 u10 10) u74 74) u83 83),(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u48 Z2254 48),(R (R Z7550 u82 82) u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3652,Z5455⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5992,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1521 32),(R (R Z7086 u82 82) u99 99),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2483 112),Z4027⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z6308 u89 89),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1770,(R (R (R Z7226 u10 10) u74 74) u83 83),Z1770,Z1770⟩,(R (R Z3153 u117 117) u121 121),Z4763⟩,⟨⟨Z738,(R Z6725 u116 116),Z738,Z738⟩,⟨(R u112 Z2074 112),(R Z7378 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3451,Z5189⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z6937 u99 99),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2302,(R (R Z7613 u83 83) u118 118),Z2302,Z2302⟩,Z3710,Z5576⟩⟩,⟨⟨⟨Z286,(R Z6084 u118 118),Z286,Z286⟩,⟨(R u32 Z1575 32),(R Z7132 u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2750,Z4215⟩,⟨⟨(R Z560 u67 67),(R Z6409 u83 83),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1843,(R (R (R Z7262 u10 10) u74 74) u99 99),Z1843,Z1843⟩,(R Z3236 u55 55),Z4927⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6764,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2144,(R (R Z7438 u89 89) u116 116),Z2144,Z2144⟩,Z3505,Z5293⟩,⟨⟨(R u96 Z1241 96),(R Z6964 u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u101 Z2341 101),(R (R Z7704 u89 89) u99 99),(R u101 Z2341 101),(R u101 Z2341 101)⟩,Z3764,Z5692⟩⟩,⟨⟨⟨Z310,(R Z6162 u123 123),Z310,Z310⟩,⟨(R u96 Z1644 96),(R (R (R Z7182 u10 10) u74 74) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2959,Z4351⟩,⟨⟨Z626,(R (R Z6528 u89 89) u123 123),Z626,Z626⟩,⟨Z1943,(R (R (R Z7292 u10 10) u74 74) u123 123),Z1943,Z1943⟩,Z3322,Z5064⟩,⟨⟨Z992,(R Z6849 u99 99),Z992,Z992⟩,⟨Z2205,(R (R (R Z7513 u82 82) u89 89) u99 99),Z2205,Z2205⟩,Z3613,Z5368⟩,⟨⟨Z1370,(R Z7016 u116 116),Z1370,Z1370⟩,⟨(R u112 Z2389 112),(R Z7758 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3832,Z5744⟩⟩⟩,⟨⟨⟨⟨Z181,Z5857,Z181,Z181⟩,⟨(R u21 Z1483 21),Z7061,(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u48 Z2457 48),Z3880⟩,⟨⟨Z379,(R (R (R Z6226 u10 10) u74 74) u123 123),Z379,Z379⟩,⟨(R Z1734 u2 2),(R (R (R Z7208 u10 10) u74 74) u82 82),(R Z1734 u2 2),(R Z1734 u2 2)⟩,(R (R Z3099 u116 116) u123 123),Z4607⟩,⟨⟨Z680,Z6650,Z680,Z680⟩,⟨(R u48 Z2035 48),(R (R Z7344 u89 89) u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3395,Z5145⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),(R (R (R Z6912 u10 10) u74 74) u118 118),(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u48 Z2261 48),(R (R Z7560 u82 82) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3672,Z5521⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z6030,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1533 32),(R (R Z7098 u83 83) u99 99),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u49 Z2500 49),Z4063⟩,⟨⟨Z522,Z6324,Z522,Z522⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R (R (R Z7242 u10 10) u74 74) u89 89) u116 116),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,Z3166,Z4778⟩,⟨⟨Z748,(R Z6734 u82 82),Z748,Z748⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7400 u82 82) u89 89),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3460,Z5216⟩,⟨⟨(R Z1173 u55 55),Z6945,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z2320 u37 37),(R (R (R Z7625 u83 83) u118 118) u123 123),(R Z2320 u37 37),(R Z2320 u37 37)⟩,Z3721,Z5602⟩⟩,⟨⟨⟨Z291,Z6110,Z291,Z291⟩,⟨(R u32 Z1580 32),(R (R Z7140 u99 99) u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u119 (R u115 Z2820 115) 119),Z4255⟩,⟨⟨(R Z588 u10 10),(R (R Z6428 u83 83) u116 116),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R (R Z1865 u99 99) u116 116),(R (R Z7275 u10 10) u74 74),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,(R u48 (R u32 Z3280 32) 48),Z4980⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6788 u118 118),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2165,(R Z7448 u118 118),Z2165,Z2165⟩,Z3521,Z5306⟩,⟨⟨Z1255,(R Z6982 u89 89),Z1255,Z1255⟩,⟨(R u48 Z2352 48),(R (R (R Z7718 u89 89) u116 116) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3771,Z5702⟩⟩,⟨⟨⟨(R Z326 u3 3),(R (R Z6174 u10 10) u74 74),(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1648 96),(R (R Z7187 u10 10) u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2985,Z4367⟩,⟨⟨Z633,(R Z6535 u99 99),Z633,Z633⟩,⟨(R u101 Z1955 101),(R Z7302 u118 118),(R u101 Z1955 101),(R u101 Z1955 101)⟩,Z3326,Z5070⟩,⟨⟨Z1008,(R (R Z6872 u116 116) u123 123),Z1008,Z1008⟩,⟨Z2215,(R (R Z7521 u82 82) u89 89),Z2215,Z2215⟩,Z3617,Z5376⟩,⟨⟨Z1380,(R Z7028 u118 118),Z1380,Z1380⟩,⟨(R u48 Z2404 48),(R (R Z7777 u99 99) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3859,Z5749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z5780,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1419 32),(R (R (R Z7039 u10 10) u74 74) u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2410 48),(R (R (R Z7789 u99 99) u118 118) u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3866⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R (R Z6184 u10 10) u74 74) u83 83),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1653 96),(R (R (R Z7193 u10 10) u74 74) u99 99),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2997 u114 114) u121 121),Z4523⟩,⟨⟨(R Z644 u9 9),Z6566,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1998 u37 37) u55 55),(R Z7310 u82 82),(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,Z3335,Z5097⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z6886,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R Z2238 u123 123),(R Z7530 u82 82),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3639,Z5409⟩⟩,⟨⟨⟨Z186,Z5871,Z186,Z186⟩,⟨(R (R Z1513 u85 85) u89 89),Z7072,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u112 Z2475 112),Z3979⟩,⟨⟨Z401,Z6254,Z401,Z401⟩,⟨Z1751,(R (R (R Z7217 u10 10) u74 74) u83 83),Z1751,Z1751⟩,Z3109,Z4679⟩,⟨⟨(R Z720 u74 74),(R Z6680 u118 118),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u48 Z2050 48),(R Z7353 u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3430,Z5160⟩,⟨⟨(R u21 Z1102 21),(R Z6921 u89 89),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u112 Z2279 112),(R (R Z7591 u83 83) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3688,Z5538⟩⟩,⟨⟨⟨Z256,(R Z6046 u82 82),Z256,Z256⟩,⟨(R u96 Z1556 96),(R Z7118 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2648,Z4147⟩,⟨⟨Z541,Z6348,Z541,Z541⟩,⟨Z1822,(R (R Z7250 u10 10) u74 74),Z1822,Z1822⟩,Z3207,Z4859⟩,⟨⟨Z772,(R Z6742 u116 116),Z772,Z772⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7412 u83 83) u89 89),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3491,Z5263⟩,⟨⟨(R u32 Z1218 32),(R Z6952 u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u101 Z2332 101),(R (R Z7692 u89 89) u118 118),(R u101 Z2332 101),(R u101 Z2332 101)⟩,Z3756,Z5659⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6132,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1606 96),(R (R Z7173 u10 10) u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u119 (R Z2837 u117 117) 119),Z4315⟩,⟨⟨(R Z614 u74 74),(R Z6494 u89 89),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R (R (R Z7281 u10 10) u74 74) u116 116) u123 123),(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,(R u112 (R u96 Z3309 96) 112),Z5014⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6811 u83 83),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2179,(R Z7460 u99 99),Z2179,Z2179⟩,Z3542,Z5352⟩,⟨⟨Z1316,(R Z6992 u99 99),Z1316,Z1316⟩,⟨(R u48 Z2364 48),(R Z7738 u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3799,Z5714⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5787,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1431 32),(R (R Z7046 u10 10) u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2431 112),(R (R Z7821 u116 116) u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3872⟩,⟨⟨Z353,(R (R (R Z6198 u10 10) u74 74) u99 99),Z353,Z353⟩,⟨(R u96 Z1657 96),(R (R Z7199 u10 10) u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z3018,Z4547⟩,⟨⟨Z663,(R (R Z6594 u99 99) u123 123),Z663,Z663⟩,⟨(R u119 (R u101 Z2006 101) 119),(R Z7317 u82 82),(R u119 (R u101 Z2006 101) 119),(R u119 (R u101 Z2006 101) 119)⟩,Z3375,Z5122⟩,⟨⟨(R u21 Z1052 21),(R (R Z6901 u10 10) u74 74),(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z2242,(R (R Z7538 u82 82) u99 99),Z2242,Z2242⟩,Z3647,Z5415⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z5964 u10 10) u74 74),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7077 u118 118),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u112 Z2480 112),Z4011⟩,⟨⟨(R u65 Z443 65),(R Z6305 u89 89),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R (R (R Z7222 u10 10) u74 74) u83 83) u118 118),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,(R Z3131 u57 57),Z4751⟩,⟨⟨Z735,(R Z6717 u82 82),Z735,Z735⟩,⟨(R u112 Z2067 112),Z7361,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3439,Z5184⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z6931,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u112 Z2286 112),(R (R Z7598 u83 83) u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3704,Z5548⟩⟩,⟨⟨⟨Z267,(R Z6066 u99 99),Z267,Z267⟩,⟨Z1570,(R (R Z7123 u89 89) u118 118),Z1570,Z1570⟩,(R u49 (R u21 Z2699 21) 49),Z4171⟩,⟨⟨Z550,(R (R Z6384 u82 82) u118 118),Z550,Z550⟩,⟨Z1834,(R (R (R Z7258 u10 10) u74 74) u99 99),Z1834,Z1834⟩,(R Z3232 u55 55),Z4911⟩,⟨⟨Z777,(R (R (R Z6753 u10 10) u74 74) u89 89),Z777,Z777⟩,⟨Z2136,(R Z7434 u89 89),Z2136,Z2136⟩,Z3500,Z5267⟩,⟨⟨(R u96 Z1235 96),(R (R Z6960 u83 83) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u101 Z2338 101),(R (R (R Z7699 u89 89) u99 99) u116 116),(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3761,Z5669⟩⟩,⟨⟨⟨Z302,(R Z6146 u116 116),Z302,Z302⟩,⟨(R u32 Z1631 32),(R (R Z7178 u10 10) u74 74),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R (R Z2892 u116 116) u118 118),Z4335⟩,⟨⟨Z620,(R (R Z6512 u89 89) u116 116),Z620,Z620⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R (R Z7286 u10 10) u74 74) u118 118),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,Z3319,Z5058⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6834 u89 89) u118 118),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2189,(R Z7482 u118 118),Z2189,Z2189⟩,Z3560,Z5360⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R Z7003 u99 99) u116 116),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2385 112),(R Z7749 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3829,Z5741⟩⟩⟩,⟨⟨⟨⟨Z159,Z5849,Z159,Z159⟩,⟨(R u96 Z1456 96),(R Z7057 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2435 112),(R Z7847 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3876⟩,⟨⟨Z360,(R (R (R Z6216 u10 10) u74 74) u118 118),Z360,Z360⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R (R Z7204 u10 10) u74 74) u82 82) u89 89),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3054,Z4575⟩,⟨⟨(R Z669 u69 69),(R Z6632 u116 116),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u119 (R u101 Z2019 101) 119),(R (R Z7323 u83 83) u99 99),(R u119 (R u101 Z2019 101) 119),(R u119 (R u101 Z2019 101) 119)⟩,Z3388,Z5141⟩,⟨⟨(R u21 Z1062 21),(R (R (R Z6906 u10 10) u74 74) u89 89),(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R u48 Z2255 48),(R Z7551 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3654,Z5459⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6004,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1522 32),(R Z7088 u82 82),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2484 112),Z4035⟩,⟨⟨Z512,Z6310,Z512,Z512⟩,⟨(R Z1787 u3 3),(R (R (R Z7238 u10 10) u74 74) u89 89),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R (R Z3157 u117 117) u121 121),Z4769⟩,⟨⟨Z739,Z6730,Z739,Z739⟩,⟨Z2083,Z7380,Z2083,Z2083⟩,Z3452,Z5198⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z6939,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2305,(R (R (R Z7618 u83 83) u116 116) u118 118),Z2305,Z2305⟩,Z3715,Z5581⟩⟩,⟨⟨⟨Z287,(R Z6094 u123 123),Z287,Z287⟩,⟨(R u32 Z1576 32),(R Z7135 u123 123),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2754,Z4223⟩,⟨⟨(R Z562 u67 67),(R Z6411 u83 83),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1844,(R (R (R (R Z7263 u10 10) u74 74) u99 99) u123 123),Z1844,Z1844⟩,(R Z3260 u123 123),Z4931⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6778,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z2158 u10 10),(R (R Z7439 u89 89) u118 118),(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3506,Z5303⟩,⟨⟨(R u96 Z1242 96),(R (R Z6966 u83 83) u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2344,(R (R Z7712 u89 89) u116 116),Z2344,Z2344⟩,Z3765,Z5694⟩⟩,⟨⟨⟨Z315,(R Z6164 u123 123),Z315,Z315⟩,⟨(R u96 Z1645 96),(R (R (R Z7183 u10 10) u74 74) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2962,Z4355⟩,⟨⟨Z627,(R Z6530 u89 89),Z627,Z627⟩,⟨(R Z1948 u37 37),(R Z7296 u89 89),(R Z1948 u37 37),(R Z1948 u37 37)⟩,Z3323,Z5065⟩,⟨⟨Z993,(R (R Z6850 u99 99) u116 116),Z993,Z993⟩,⟨Z2209,(R (R Z7515 u82 82) u89 89),Z2209,Z2209⟩,Z3614,Z5369⟩,⟨⟨Z1374,(R Z7017 u118 118),Z1374,Z1374⟩,⟨(R u112 Z2390 112),(R Z7762 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3852,Z5745⟩⟩⟩,⟨⟨⟨⟨Z182,Z5859,Z182,Z182⟩,⟨(R u21 Z1484 21),(R Z7062 u116 116),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u48 Z2471 48),Z3881⟩,⟨⟨Z380,(R (R Z6230 u10 10) u74 74),Z380,Z380⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R (R (R Z7209 u10 10) u74 74) u82 82) u116 116),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,(R Z3101 u123 123),Z4615⟩,⟨⟨(R Z693 u10 10),Z6652,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u48 Z2038 48),(R Z7346 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3397,Z5146⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),(R (R Z6914 u10 10) u74 74),(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u112 Z2269 112),(R (R Z7566 u82 82) u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3680,Z5526⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R (R Z6034 u10 10) u74 74),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1534 32),(R Z7100 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z4079⟩,⟨⟨Z531,(R Z6330 u118 118),Z531,Z531⟩,⟨Z1818,(R (R (R (R Z7243 u10 10) u74 74) u89 89) u118 118),Z1818,Z1818⟩,Z3180,Z4779⟩,⟨⟨Z749,(R Z6737 u89 89),Z749,Z749⟩,⟨Z2110,(R Z7401 u82 82),Z2110,Z2110⟩,Z3462,Z5236⟩,⟨⟨(R u119 Z1184 119),(R (R Z6946 u82 82) u83 83),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u101 Z2326 101),(R (R Z7632 u83 83) u123 123),(R u101 Z2326 101),(R u101 Z2326 101)⟩,Z3733,Z5649⟩⟩,⟨⟨⟨Z292,(R Z6118 u83 83),Z292,Z292⟩,⟨(R u32 Z1581 32),(R Z7152 u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u119 Z2823 119),Z4271⟩,⟨⟨Z590,(R (R Z6432 u83 83) u118 118),Z590,Z590⟩,⟨(R Z1866 u99 99),(R (R (R Z7276 u10 10) u74 74) u123 123),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u48 (R u32 Z3283 32) 48),Z4981⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6792,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2167,Z7452,Z2167,Z2167⟩,Z3522,Z5309⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6983 u89 89) u99 99),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2360 48),(R (R Z7726 u89 89) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3773,Z5704⟩⟩,⟨⟨⟨Z334,(R (R Z6176 u10 10) u74 74),Z334,Z334⟩,⟨(R u96 Z1649 96),(R (R (R Z7188 u10 10) u74 74) u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2988,Z4379⟩,⟨⟨Z634,Z6542,Z634,Z634⟩,⟨(R u101 Z1957 101),Z7304,(R u101 Z1957 101),(R u101 Z1957 101)⟩,Z3327,Z5071⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R (R Z6876 u118 118) u123 123),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z2219,(R (R Z7522 u82 82) u99 99),Z2219,Z2219⟩,Z3618,Z5377⟩,⟨⟨(R (R Z1407 u83 83) u89 89),(R (R Z7029 u118 118) u123 123),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2405 48),(R Z7779 u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3860,Z5751⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1420 32),(R (R (R Z7040 u10 10) u74 74) u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2411 48),(R (R Z7790 u99 99) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3868⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R Z6190 u10 10) u74 74) u89 89),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1654 96),(R (R Z7195 u10 10) u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z3005,Z4531⟩,⟨⟨Z650,(R Z6574 u99 99),Z650,Z650⟩,⟨(R (R Z2000 u37 37) u55 55),(R (R Z7311 u82 82) u99 99),(R (R Z2000 u37 37) u55 55),(R (R Z2000 u37 37) u55 55)⟩,Z3337,Z5104⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z6887 u82 82),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R (R Z2239 u99 99) u123 123),(R (R Z7532 u82 82) u99 99),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,Z3641,Z5412⟩⟩,⟨⟨⟨Z187,(R (R Z5887 u10 10) u74 74),Z187,Z187⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7073 u99 99),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u112 Z2476 112),Z3983⟩,⟨⟨Z403,Z6284,Z403,Z403⟩,⟨Z1753,(R (R (R (R Z7218 u10 10) u74 74) u83 83) u99 99),Z1753,Z1753⟩,Z3115,Z4711⟩,⟨⟨Z721,(R (R Z6682 u118 118) u123 123),Z721,Z721⟩,⟨(R u112 Z2058 112),Z7355,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3433,Z5167⟩,⟨⟨(R u21 Z1105 21),Z6925,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u112 Z2280 112),(R (R Z7592 u83 83) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3697,Z5540⟩⟩,⟨⟨⟨Z261,(R Z6048 u82 82),Z261,Z261⟩,⟨(R u96 Z1558 96),(R (R Z7119 u89 89) u99 99),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z2652 u50 50) u51 51),Z4151⟩,⟨⟨Z542,(R (R Z6360 u82 82) u89 89),Z542,Z542⟩,⟨Z1824,(R (R (R Z7251 u10 10) u74 74) u116 116),Z1824,Z1824⟩,(R Z3208 u118 118),Z4900⟩,⟨⟨Z773,(R (R Z6749 u10 10) u74 74),Z773,Z773⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R Z7414 u83 83) u99 99),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3495,Z5264⟩,⟨⟨(R u32 Z1219 32),(R (R Z6954 u82 82) u118 118),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2333,(R (R Z7695 u89 89) u123 123),Z2333,Z2333⟩,Z3758,Z5660⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6134 u99 99),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1608 96),(R (R (R Z7174 u10 10) u74 74) u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2840,Z4319⟩,⟨⟨Z616,(R (R Z6500 u89 89) u99 99),Z616,Z616⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),(R (R (R Z7282 u10 10) u74 74) u116 116),(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,(R u112 (R u96 Z3310 96) 112),Z5016⟩,⟨⟨Z941,(R Z6817 u83 83),Z941,Z941⟩,⟨(R Z2184 u74 74),(R Z7469 u118 118),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3553,Z5353⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z6994,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2375 112),(R (R Z7739 u99 99) u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3810,Z5720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5813,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1432 32),(R (R Z7052 u10 10) u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2432 112),(R Z7822 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3873⟩,⟨⟨Z354,(R (R Z6206 u10 10) u74 74),Z354,Z354⟩,⟨(R u96 Z1658 96),(R (R (R Z7200 u10 10) u74 74) u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z3023 u51 51) u57 57),Z4551⟩,⟨⟨(R Z665 u69 69),(R (R Z6596 u99 99) u123 123),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u119 Z2013 119),(R (R Z7318 u82 82) u123 123),(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z3384,Z5127⟩,⟨⟨(R u21 Z1056 21),(R (R Z6902 u10 10) u74 74),(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u48 Z2247 48),(R (R Z7546 u82 82) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3649,Z5416⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5966,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7084 u82 82) u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u112 Z2481 112),Z4015⟩,⟨⟨(R u65 Z447 65),(R Z6306 u89 89),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R (R Z7224 u10 10) u74 74) u83 83),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,Z3141,Z4757⟩,⟨⟨Z736,(R Z6718 u83 83),Z736,Z736⟩,⟨(R u112 Z2070 112),(R (R Z7365 u99 99) u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3446,Z5185⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z6932 u82 82),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u112 Z2287 112),(R (R Z7604 u83 83) u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3706,Z5573⟩⟩,⟨⟨⟨(R Z272 u2 2),Z6074,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1572,(R Z7128 u99 99),Z1572,Z1572⟩,Z2748,Z4195⟩,⟨⟨Z551,(R (R Z6396 u82 82) u123 123),Z551,Z551⟩,⟨Z1839,(R (R (R (R Z7259 u10 10) u74 74) u99 99) u116 116),Z1839,Z1839⟩,Z3234,Z4916⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z6758 u10 10) u74 74) u116 116),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2138,(R (R Z7435 u89 89) u99 99),Z2138,Z2138⟩,Z3501,Z5272⟩,⟨⟨(R u96 Z1236 96),(R Z6961 u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u101 Z2339 101),(R (R (R Z7700 u89 89) u99 99) u118 118),(R u101 Z2339 101),(R u101 Z2339 101)⟩,Z3762,Z5671⟩⟩,⟨⟨⟨Z308,(R Z6148 u116 116),Z308,Z308⟩,⟨(R u32 Z1642 32),(R (R (R Z7179 u10 10) u74 74) u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2946,Z4339⟩,⟨⟨Z621,(R (R Z6516 u89 89) u118 118),Z621,Z621⟩,⟨Z1924,(R (R (R Z7290 u10 10) u74 74) u123 123),Z1924,Z1924⟩,Z3320,Z5059⟩,⟨⟨Z989,(R Z6839 u99 99),Z989,Z989⟩,⟨Z2203,(R (R (R Z7496 u82 82) u83 83) u118 118),Z2203,Z2203⟩,Z3561,Z5362⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R (R Z7004 u99 99) u118 118),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u112 Z2387 112),Z7753,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3830,Z5742⟩⟩⟩,⟨⟨⟨⟨Z160,Z5855,Z160,Z160⟩,⟨Z1466,Z7058,Z1466,Z1466⟩,(R u112 Z2436 112),Z3878⟩,⟨⟨Z377,(R (R Z6222 u10 10) u74 74),Z377,Z377⟩,⟨Z1712,(R (R (R Z7205 u10 10) u74 74) u82 82),Z1712,Z1712⟩,Z3075,Z4579⟩,⟨⟨(R Z670 u69 69),(R Z6634 u118 118),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u119 Z2023 119),(R (R Z7330 u83 83) u123 123),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3393,Z5143⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R (R Z6910 u10 10) u74 74),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u48 Z2259 48),(R (R (R Z7555 u82 82) u116 116) u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3656,Z5480⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z6008 u116 116),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1523 32),(R (R Z7090 u82 82) u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2485 112),Z4039⟩,⟨⟨Z518,(R Z6314 u99 99),Z518,Z518⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R (R (R Z7239 u10 10) u74 74) u89 89) u99 99),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z3158,Z4773⟩,⟨⟨Z740,Z6732,Z740,Z740⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7383 u116 116) u118 118),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3454,Z5211⟩,⟨⟨Z1148,(R Z6941 u118 118),Z1148,Z1148⟩,⟨(R Z2316 u37 37),(R (R (R Z7621 u83 83) u116 116) u123 123),(R Z2316 u37 37),(R Z2316 u37 37)⟩,Z3716,Z5585⟩⟩,⟨⟨⟨Z288,Z6098,Z288,Z288⟩,⟨(R u32 Z1578 32),(R Z7138 u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z2757 u50 50),Z4231⟩,⟨⟨(R Z563 u67 67),(R (R Z6416 u83 83) u99 99),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1857,(R (R (R Z7264 u10 10) u74 74) u99 99),Z1857,Z1857⟩,Z3264,Z4932⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6784 u99 99),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z2162 u10 10),(R Z7444 u99 99),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3517,Z5304⟩,⟨⟨(R u96 Z1244 96),(R (R Z6969 u83 83) u123 123),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2349 48),(R (R Z7713 u89 89) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3767,Z5695⟩⟩,⟨⟨⟨Z320,Z6168,Z320,Z320⟩,⟨(R u96 Z1646 96),(R (R Z7185 u10 10) u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2965,Z4359⟩,⟨⟨Z628,(R Z6532 u89 89),Z628,Z628⟩,⟨(R u101 Z1951 101),Z7297,(R u101 Z1951 101),(R u101 Z1951 101)⟩,Z3324,Z5068⟩,⟨⟨Z999,(R (R Z6851 u99 99) u118 118),Z999,Z999⟩,⟨Z2211,(R (R (R Z7517 u82 82) u89 89) u118 118),Z2211,Z2211⟩,Z3615,Z5370⟩,⟨⟨Z1375,(R Z7020 u123 123),Z1375,Z1375⟩,⟨(R u48 Z2402 48),(R Z7768 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3854,Z5746⟩⟩⟩,⟨⟨⟨⟨Z183,Z5865,Z183,Z183⟩,⟨Z1485,Z7067,Z1485,Z1485⟩,(R u112 Z2472 112),Z3882⟩,⟨⟨Z382,Z6234,Z382,Z382⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R (R (R Z7213 u10 10) u74 74) u82 82) u123 123),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,(R (R Z3103 u116 116) u123 123),Z4627⟩,⟨⟨(R Z694 u10 10),(R (R Z6656 u116 116) u118 118),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u48 Z2039 48),(R (R Z7348 u89 89) u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3399,Z5147⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),(R (R Z6916 u10 10) u74 74),(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u112 Z2273 112),(R (R Z7578 u83 83) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3683,Z5529⟩⟩,⟨⟨⟨Z247,Z6038,Z247,Z247⟩,⟨(R u32 Z1535 32),(R (R Z7101 u83 83) u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2645,Z4091⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z6342 u123 123),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1819,(R (R (R (R Z7246 u10 10) u74 74) u89 89) u123 123),Z1819,Z1819⟩,Z3181,Z4789⟩,⟨⟨Z761,Z6738,Z761,Z761⟩,⟨Z2113,(R (R Z7402 u82 82) u99 99),Z2113,Z2113⟩,Z3467,Z5257⟩,⟨⟨(R u119 Z1194 119),(R (R Z6948 u82 82) u89 89),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2327,(R (R Z7688 u89 89) u99 99),Z2327,Z2327⟩,Z3735,Z5652⟩⟩,⟨⟨⟨Z293,(R Z6120 u83 83),Z293,Z293⟩,⟨(R u32 Z1582 32),(R (R Z7158 u116 116) u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u119 (R u115 Z2830 115) 119),Z4275⟩,⟨⟨(R Z591 u10 10),(R Z6440 u83 83),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R Z1869 u99 99) u116 116),(R (R Z7277 u10 10) u74 74),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,(R u48 (R u32 Z3284 32) 48),Z5001⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R (R Z6795 u82 82) u89 89),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z2168,(R Z7454 u99 99),Z2168,Z2168⟩,Z3524,Z5330⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6985 u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2361 48),(R Z7734 u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3774,Z5706⟩⟩,⟨⟨⟨Z336,(R (R (R Z6178 u10 10) u74 74) u82 82),Z336,Z336⟩,⟨(R u96 Z1650 96),(R (R (R Z7189 u10 10) u74 74) u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2993 u114 114) u121 121),Z4471⟩,⟨⟨Z638,(R Z6548 u116 116),Z638,Z638⟩,⟨(R u101 Z1959 101),Z7306,(R u101 Z1959 101),(R u101 Z1959 101)⟩,Z3328,Z5072⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R Z6877 u118 118),(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨Z2228,(R Z7524 u82 82),Z2228,Z2228⟩,Z3619,Z5381⟩,⟨⟨(R (R (R Z1408 u83 83) u89 89) u123 123),(R Z7030 u118 118),(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨(R u48 Z2406 48),(R Z7781 u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3861,Z5764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z5785,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R u32 Z1425 32),(R (R (R Z7042 u10 10) u74 74) u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2428 112),(R (R Z7796 u99 99) u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3869⟩,⟨⟨(R Z351 u67 67),(R (R (R Z6192 u10 10) u74 74) u89 89),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1655 96),(R (R (R Z7196 u10 10) u74 74) u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z3006,Z4535⟩,⟨⟨Z657,(R (R Z6580 u99 99) u116 116),Z657,Z657⟩,⟨(R (R Z2001 u37 37) u55 55),(R (R Z7314 u82 82) u116 116),(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,Z3339,Z5110⟩,⟨⟨(R u21 Z1045 21),(R Z6892 u99 99),(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R (R Z2240 u99 99) u123 123),(R (R (R Z7534 u82 82) u99 99) u118 118),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,Z3642,Z5413⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5956,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z1515 u89 89),Z7075,(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u112 Z2477 112),Z3991⟩,⟨⟨Z404,(R Z6288 u123 123),Z404,Z404⟩,⟨Z1756,(R (R (R Z7220 u10 10) u74 74) u83 83),Z1756,Z1756⟩,Z3121,Z4715⟩,⟨⟨(R Z723 u74 74),(R (R Z6684 u118 118) u123 123),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u112 Z2061 112),(R Z7357 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3434,Z5173⟩,⟨⟨Z1114,(R Z6926 u116 116),Z1114,Z1114⟩,⟨(R u112 Z2281 112),(R (R Z7595 u83 83) u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3699,Z5541⟩⟩,⟨⟨⟨Z262,(R Z6058 u89 89),Z262,Z262⟩,⟨(R u96 Z1559 96),(R Z7121 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u49 Z2686 49),Z4155⟩,⟨⟨Z545,(R (R Z6366 u82 82) u99 99),Z545,Z545⟩,⟨Z1826,(R (R Z7254 u10 10) u74 74),Z1826,Z1826⟩,(R Z3210 u118 118),Z4904⟩,⟨⟨Z774,(R (R (R Z6750 u10 10) u74 74) u82 82),Z774,Z774⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z7417 u83 83) u116 116),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3496,Z5265⟩,⟨⟨(R u32 Z1221 32),(R (R Z6957 u82 82) u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2334,(R Z7696 u89 89),Z2334,Z2334⟩,Z3759,Z5662⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6136 u99 99),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1627 32),(R (R (R Z7175 u10 10) u74 74) u83 83),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R Z2864 u55 55),Z4327⟩,⟨⟨(R Z617 u74 74),(R Z6506 u89 89),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R (R Z7284 u10 10) u74 74) u118 118),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,Z3317,Z5019⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6829 u89 89),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z2185 u74 74),Z7471,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3555,Z5357⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z7000,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2376 112),(R Z7740 u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3813,Z5738⟩⟩⟩,⟨⟨⟨⟨Z141,Z5816,Z141,Z141⟩,⟨(R u96 Z1444 96),(R Z7054 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2433 112),(R Z7826 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3874⟩,⟨⟨Z356,(R (R (R Z6212 u10 10) u74 74) u116 116),Z356,Z356⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7201 u10 10) u74 74),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z3025 u51 51) u57 57),Z4559⟩,⟨⟨(R Z666 u69 69),(R Z6598 u99 99),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u119 (R u101 Z2017 101) 119),(R (R Z7321 u83 83) u89 89),(R u119 (R u101 Z2017 101) 119),(R u119 (R u101 Z2017 101) 119)⟩,Z3385,Z5137⟩,⟨⟨(R u21 Z1057 21),(R (R (R Z6903 u10 10) u74 74) u82 82),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u48 Z2248 48),(R (R Z7547 u82 82) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3651,Z5453⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z5980 u83 83),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1520 32),(R Z7085 u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2482 112),Z4019⟩,⟨⟨(R u65 Z450 65),(R Z6307 u89 89),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R (R (R Z7225 u10 10) u74 74) u83 83) u123 123),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,(R (R Z3152 u117 117) u121 121),Z4758⟩,⟨⟨Z737,(R Z6720 u89 89),Z737,Z737⟩,⟨(R u112 Z2071 112),(R (R Z7368 u99 99) u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3447,Z5186⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z6935 u89 89),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2295,(R (R Z7612 u83 83) u116 116),Z2295,Z2295⟩,Z3708,Z5574⟩⟩,⟨⟨⟨Z284,Z6076,Z284,Z284⟩,⟨(R u32 Z1573 32),Z7130,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2749,Z4211⟩,⟨⟨(R Z559 u67 67),(R (R Z6408 u83 83) u89 89),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1840,(R (R (R (R Z7260 u10 10) u74 74) u99 99) u118 118),Z1840,Z1840⟩,(R Z3235 u55 55),Z4926⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6761 u10 10) u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2141,(R Z7437 u89 89),Z2141,Z2141⟩,Z3503,Z5280⟩,⟨⟨(R u96 Z1238 96),(R (R Z6962 u83 83) u99 99),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2340,(R (R Z7702 u89 89) u99 99),Z2340,Z2340⟩,Z3763,Z5679⟩⟩,⟨⟨⟨Z309,(R Z6150 u118 118),Z309,Z309⟩,⟨(R u96 Z1643 96),(R (R Z7181 u10 10) u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2958,Z4343⟩,⟨⟨Z622,(R Z6524 u89 89),Z622,Z622⟩,⟨Z1937,(R (R Z7291 u10 10) u74 74),Z1937,Z1937⟩,Z3321,Z5062⟩,⟨⟨Z990,(R Z6843 u118 118),Z990,Z990⟩,⟨Z2204,(R (R Z7512 u82 82) u89 89),Z2204,Z2204⟩,Z3591,Z5363⟩,⟨⟨Z1360,(R Z7008 u99 99),Z1360,Z1360⟩,⟨(R u112 Z2388 112),(R (R Z7757 u116 116) u123 123),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3831,Z5743⟩⟩⟩,⟨⟨⟨⟨Z161,Z5856,Z161,Z161⟩,⟨(R u21 Z1480 21),(R Z7059 u99 99),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u112 Z2437 112),Z3879⟩,⟨⟨Z378,(R (R Z6224 u10 10) u74 74),Z378,Z378⟩,⟨Z1723,(R (R (R (R Z7206 u10 10) u74 74) u82 82) u99 99),Z1723,Z1723⟩,Z3078,Z4583⟩,⟨⟨Z671,(R Z6646 u123 123),Z671,Z671⟩,⟨Z2030,(R Z7343 u89 89),Z2030,Z2030⟩,Z3394,Z5144⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),(R (R (R Z6911 u10 10) u74 74) u116 116),(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u48 Z2260 48),(R (R (R Z7559 u82 82) u118 118) u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3660,Z5505⟩⟩,⟨⟨⟨(R u1 Z205 1),Z6026,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1532 32),(R (R Z7096 u83 83) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2487 112),Z4055⟩,⟨⟨Z519,Z6322,Z519,Z519⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R (R Z7241 u10 10) u74 74) u89 89),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,Z3163,Z4775⟩,⟨⟨Z743,Z6733,Z743,Z743⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z7387 u116 116),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3456,Z5213⟩,⟨⟨(R u21 Z1160 21),Z6943,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2319 u37 37),(R (R Z7622 u83 83) u116 116),(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3719,Z5597⟩⟩,⟨⟨⟨Z289,(R (R Z6102 u10 10) u74 74),Z289,Z289⟩,⟨(R u32 Z1579 32),(R (R Z7139 u99 99) u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R Z2759 u50 50),Z4235⟩,⟨⟨(R Z564 u67 67),(R Z6424 u83 83),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1859,(R (R (R Z7272 u10 10) u74 74) u116 116),Z1859,Z1859⟩,(R u48 (R u32 Z3274 32) 48),Z4955⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6787 u116 116),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2164,Z7446,Z2164,Z2164⟩,Z3519,Z5305⟩,⟨⟨(R u96 Z1245 96),(R Z6970 u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2351 48),(R Z7717 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3769,Z5696⟩⟩,⟨⟨⟨(R Z323 u3 3),(R (R Z6170 u10 10) u74 74),(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1647 96),(R (R (R Z7186 u10 10) u74 74) u123 123),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2984,Z4363⟩,⟨⟨Z632,(R Z6533 u99 99),Z632,Z632⟩,⟨(R u101 Z1954 101),(R Z7298 u99 99),(R u101 Z1954 101),(R u101 Z1954 101)⟩,Z3325,Z5069⟩,⟨⟨Z1005,(R Z6863 u116 116),Z1005,Z1005⟩,⟨Z2212,(R (R (R Z7520 u82 82) u89 89) u123 123),Z2212,Z2212⟩,Z3616,Z5372⟩,⟨⟨Z1376,(R (R Z7025 u116 116) u123 123),Z1376,Z1376⟩,⟨(R u48 Z2403 48),(R (R Z7776 u99 99) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3855,Z5747⟩⟩⟩,⟨⟨⟨⟨Z184,Z5869,Z184,Z184⟩,⟨(R u21 Z1486 21),(R Z7068 u82 82),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u112 Z2473 112),Z3883⟩,⟨⟨Z383,(R Z6244 u83 83),Z383,Z383⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R (R Z7214 u10 10) u74 74) u82 82),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,Z3105,Z4635⟩,⟨⟨Z695,(R (R Z6668 u116 116) u123 123),Z695,Z695⟩,⟨(R u48 Z2047 48),(R Z7350 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3427,Z5148⟩,⟨⟨Z1095,Z6917,Z1095,Z1095⟩,⟨(R u112 Z2274 112),(R (R Z7588 u83 83) u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3684,Z5533⟩⟩,⟨⟨⟨Z249,Z6040,Z249,Z249⟩,⟨(R u96 Z1548 96),(R (R Z7105 u83 83) u123 123),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2646,Z4123⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6344 u123 123),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1820,(R (R (R Z7247 u10 10) u74 74) u89 89),Z1820,Z1820⟩,Z3184,Z4848⟩,⟨⟨Z768,(R Z6739 u99 99),Z768,Z768⟩,⟨Z2116,(R Z7404 u82 82),Z2116,Z2116⟩,Z3488,Z5258⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z6949 u82 82),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2328,(R Z7690 u89 89),Z2328,Z2328⟩,Z3739,Z5657⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6128 u89 89),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1601 96),(R (R Z7161 u116 116) u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u119 (R u115 Z2831 115) 119),Z4299⟩,⟨⟨Z600,(R (R Z6444 u83 83) u123 123),Z600,Z600⟩,⟨(R Z1870 u116 116),(R (R (R (R Z7278 u10 10) u74 74) u116 116) u118 118),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u112 (R u96 Z3300 96) 112),Z5002⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6799 u82 82),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2170,(R (R Z7455 u99 99) u116 116),Z2170,Z2170⟩,Z3525,Z5336⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6986 u89 89) u116 116),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2362 48),(R (R Z7735 u99 99) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3793,Z5707⟩⟩,⟨⟨⟨Z346,(R (R (R Z6180 u10 10) u74 74) u82 82),Z346,Z346⟩,⟨(R u96 Z1651 96),(R (R (R Z7191 u10 10) u74 74) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z2994 u114 114) u121 121),Z4511⟩,⟨⟨(R Z639 u9 9),(R Z6550 u118 118),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R Z1976 u118 118),(R (R Z7307 u82 82) u83 83),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3331,Z5078⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R Z6884 u10 10) u74 74),(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨(R (R Z2236 u99 99) u123 123),(R (R Z7526 u82 82) u118 118),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,Z3620,Z5404⟩,⟨⟨(R (R Z1409 u89 89) u123 123),Z7035,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u48 Z2407 48),(R (R (R Z7785 u99 99) u116 116) u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3862,Z5775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16936 ok16936)
