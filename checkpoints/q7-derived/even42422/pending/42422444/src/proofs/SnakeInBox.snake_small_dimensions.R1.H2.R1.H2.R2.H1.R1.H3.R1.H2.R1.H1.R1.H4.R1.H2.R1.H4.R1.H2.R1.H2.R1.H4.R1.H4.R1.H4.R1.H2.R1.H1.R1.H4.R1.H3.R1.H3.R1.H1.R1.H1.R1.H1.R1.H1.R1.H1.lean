import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s46301 : Store4 := (node (node (node (node (node (node (lf 1589410) (lf 3416479) (lf 1126007667169984548) (lf 1589410)) (node (lf 104465417232526) (lf 1117002669690388552) (lf 104465417232526) (lf 104465417232526)) (node (lf 114912858267791) (lf 7600977394952135344186) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991998988336) (lf 1062926485121548300) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429036952849055752) (lf 981874339165716504) (lf 945863679390810154) (lf 82209907429036952849055752)) (node (lf 8120639541) (lf 7895891089861657165840) (lf 8120639541) (lf 8120639541)) (node (lf 48934106587207) (lf 10804936746) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204578791643) (lf 1062927584633110542) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 7969822190145161576584) (lf 783718705078321192) (lf 8781713137456840015942) (lf 7969822190145161576584)) (node (lf 4228309023) (lf 7600896313666168111132) (lf 4228309023) (lf 4228309023)) (node (lf 999920078253867162) (lf 5682272789415183171592) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293461) (lf 8781532965983954173972) (lf 3293461) (lf 3293461))) (node (node (lf 1319065) (lf 1080959579020197934) (lf 1319065) (lf 1319065)) (node (lf 57729259986953) (lf 9371900844932887904296) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777873) (lf 1044909887320571912) (lf 1777873) (lf 1777873)) (node (lf 3342661) (lf 84667361738778) (lf 3342661) (lf 3342661)))) (node (node (node (lf 109962438312073) (lf 734173610343907344) (lf 3355787302) (lf 109962438312073)) (node (lf 11879702697) (lf 1144026466477916236) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 74769206878216) (lf 5436465169) (lf 5436465169)) (node (lf 9445818464106941382832) (lf 8781695091172493295628) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1220629) (lf 837759151358033948) (lf 1126015363751493674) (lf 1220629)) (node (lf 33539064487979) (lf 8043618164838932889616) (lf 33539064487979) (lf 33539064487979)) (node (lf 14430134423) (lf 127550328553505) (lf 14430134423) (lf 14430134423)) (node (lf 16980598973) (lf 8781541969884674048014) (lf 16980598973) (lf 16980598973))) (node (node (lf 1286173) (lf 963862690173468712) (lf 1286173) (lf 1286173)) (node (lf 516145) (lf 6420223629252828135454) (lf 516145) (lf 516145)) (node (lf 14832853205) (lf 9224065665972369047560) (lf 14832853205) (lf 14832853205)) (node (lf 3359007) (lf 82466727821334) (lf 3359007) (lf 3359007))) (node (node (lf 57727112241161) (lf 963869287243235380) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 7527109346167288709164) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789159081) (lf 5682263784414951669772) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408207) (lf 8560172040397571784730) (lf 3408207) (lf 3408207)))) (node (node (node (lf 42334217707533) (lf 954852740864573456) (lf 107757106135078) (lf 42334217707533)) (node (lf 33538661834789) (lf 1080980471888609364) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948497) (lf 78073983025166) (lf 16174948497) (lf 16174948497)) (node (lf 16711868599) (lf 693632410490978318) (lf 16711868599) (lf 16711868599))) (node (node (lf 1237015) (lf 1135014318951071772) (lf 1062958370958917682) (lf 1237015)) (node (lf 104466222637210) (lf 9371702677753190219800) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901657) (lf 5682227753418909384712) (lf 8120901657) (lf 8120901657)) (node (lf 17114718431) (lf 693635709831168020) (lf 17114718431) (lf 17114718431))) (node (node (lf 8117288054694580748428) (lf 878304193461829676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1515697) (lf 7379517371482252951582) (lf 1515697) (lf 1515697)) (node (lf 6376054863) (lf 74771757056008) (lf 6376054863) (lf 6376054863)) (node (lf 3309863) (lf 1125982378402332694) (lf 3309863) (lf 3309863))) (node (node (lf 33538124898341) (lf 981884785264377910) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551710733) (lf 8043591159733843034158) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639378441399271468) (lf 7748326142271943819276) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3375457) (lf 8707908122574102265882) (lf 3375457) (lf 3375457)))) (node (node (node (lf 43433863667727) (lf 878294296514854936) (lf 1062977062656868390) (lf 43433863667727)) (node (lf 30239992635415) (lf 1135026963804553306) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544200348022960848916) (lf 2818867233) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712016057) (lf 1062927584633061390) (lf 16712016057) (lf 16712016057))) (node (node (lf 1253401) (lf 918823944785068062) (lf 8560235113882099269700) (lf 1253401)) (node (lf 12685107373) (lf 6862963500321660567580) (lf 12685107373) (lf 12685107373)) (node (lf 51133398212635) (lf 7305550239107557474312) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 1071938082556919828) (lf 3449251) (lf 3449251))) (node (node (lf 122608365592731) (lf 1144008874291871788) (lf 122608365592731) (lf 122608365592731)) (node (lf 1630279) (lf 9371729708147047514152) (lf 1630279) (lf 1630279)) (node (lf 9371950412022486253726) (lf 891787497708077064) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3391803) (lf 9224443976037650251798) (lf 3391803) (lf 3391803))) (node (node (lf 129754989961356) (lf 1080971125435793466) (lf 129754989961356) (lf 129754989961356)) (node (lf 990906280989720716) (lf 9371864822732938641460) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1648379043718479918) (lf 76970780311564) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3457393) (lf 115454224187428) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 40134926016521) (lf 3539325) (lf 127550328750116) (lf 40134926016521)) (node (lf 1450033) (lf 1144024269602144328) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 8043735281518988918842) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107217) (lf 7748515293456293724172) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 97316511015049) (lf 1144003925751349272) (lf 1126007667169984554) (lf 97316511015049)) (node (lf 12416639157) (lf 6862891436130552741904) (lf 12416639157) (lf 12416639157)) (node (lf 12617996333166656798742) (lf 108856349114401) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 1144052860663447738) (lf 891790796242960398) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 50029859676187) (lf 819747502097350696) (lf 1126015363751493706) (lf 50029859676187)) (node (lf 8523341855) (lf 7600977378459460927516) (lf 8523341855) (lf 8523341855)) (node (lf 1126021967331868826) (lf 675614714251886600) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326231) (lf 1062930883168256020) (lf 3326231) (lf 3326231))) (node (node (lf 160532187643941) (lf 1135014320159031342) (lf 160532187643941) (lf 160532187643941)) (node (lf 99135754527527676485861384) (lf 7379481350381815316524) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925283) (lf 8707809033486695284744) (lf 1925283) (lf 1925283)) (node (lf 3260743) (lf 1071941381091835930) (lf 3260743) (lf 3260743)))) (node (node (node (lf 614413) (lf 774708755769425936) (lf 115454224187430) (lf 614413)) (node (lf 11879686289) (lf 981897979403911246) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 891787501667663880) (lf 7583965257) (lf 7583965257)) (node (lf 679987) (lf 8781316789903305113614) (lf 679987) (lf 679987))) (node (node (lf 46732801187861) (lf 918841536836894748) (lf 1071986461069115434) (lf 46732801187861)) (node (lf 67624193450035) (lf 8043708236831480463376) (lf 67624193450035) (lf 67624193450035)) (node (lf 14430036119) (lf 891820483057057825) (lf 14430036119) (lf 14430036119)) (node (lf 16980353213) (lf 1071934784022331406) (lf 16980353213) (lf 16980353213))) (node (node (lf 85837127663781805736280084) (lf 1080956280485314600) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1056829) (lf 7379472335485979164702) (lf 1056829) (lf 1056829)) (node (lf 14832804045) (lf 882780298319003656) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 82466727837718) (lf 3490079) (lf 3490079))) (node (node (lf 89464347826477860678565896) (lf 1116991674574110772) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262138234951729288) (lf 8043618180232095678508) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131957033337000) (lf 666609714020384780) (lf 131957033337000) (lf 131957033337000)) (node (lf 3424597) (lf 891797393581326362) (lf 3424597) (lf 3424597)))) (node (node (node (lf 112711552868493) (lf 981874338628845584) (lf 1071964470836232230) (lf 112711552868493)) (node (lf 33538661720085) (lf 1144030864524427348) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107603027) (lf 81366679298068) (lf 6107603027) (lf 6107603027)) (node (lf 16644751542) (lf 7748326143371455447054) (lf 16644751542) (lf 16644751542))) (node (node (lf 47832447049751) (lf 878294296917508126) (lf 127550328750130) (lf 47832447049751)) (node (lf 1548349) (lf 7822320290746845429784) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 630578717978099720) (lf 14564384921) (lf 14564384921)) (node (lf 1056895) (lf 9224065672569438814228) (lf 1056895) (lf 1056895))) (node (node (lf 1302559) (lf 918841537910636588) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 9298086841542593069086) (lf 1630403) (lf 1630403)) (node (lf 6375989279) (lf 1071931485487153160) (lf 6375989279) (lf 6375989279)) (node (lf 3391789) (lf 1071939182068645910) (lf 3391789) (lf 3391789))) (node (node (lf 59926403964941) (lf 1116992774085738550) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947140) (lf 8043618181331607306286) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091565) (lf 76968632811532) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490145) (lf 9224443978236673507354) (lf 3490145) (lf 3490145)))) (node (node (node (lf 113811198828687) (lf 878297595049787416) (lf 1126029657402867750) (lf 113811198828687)) (node (lf 11437260579666835947542) (lf 1135039058432458864) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14295916741) (lf 108856349065249) (lf 14295916741) (lf 14295916741)) (node (lf 2056315) (lf 891790796242862094) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210760) (lf 954870333990141982) (lf 8781695121958818873412) (lf 84628054252200188107210760)) (node (lf 12685058205) (lf 9297933718055750565916) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694811) (lf 8707502788712033533960) (lf 67626072694811) (lf 67626072694811)) (node (lf 3178761) (lf 945837291111530516) (lf 3178761) (lf 3178761))) (node (node (lf 7010483411371519295630) (lf 837765199141748782) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 179226167328839) (lf 9371765736944066543656) (lf 179226167328839) (lf 179226167328839)) (node (lf 778273) (lf 1071931485487251464) (lf 778273) (lf 778273)) (node (lf 3375425) (lf 84667361689626) (lf 3375425) (lf 3375425))) (node (node (lf 26941189316623) (lf 918844286085726280) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 9371783759039157452854) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735727) (lf 1071933684510408716) (lf 140203907735727) (lf 140203907735727)) (node (lf 3252619) (lf 107756703334436) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1188989886728962057) (lf 3441023) (lf 1044950569250865188) (lf 1188989886728962057)) (node (lf 7583703087) (lf 963882481382768716) (lf 7583703087) (lf 7583703087)) (node (lf 1071971074416623758) (lf 9298113888429124780108) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507191877809) (lf 8707754992490189996044) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 114908697043081) (lf 878294296783290396) (lf 115454224449578) (lf 114908697043081)) (node (lf 12416622761) (lf 7895963147455695224848) (lf 12416622761) (lf 12416622761)) (node (lf 14564384967) (lf 115459526115370) (lf 14564384967) (lf 14564384967)) (node (lf 2072701) (lf 1071934784022134798) (lf 2072701) (lf 2072701))) (node (node (lf 102815008792731) (lf 900812295390167080) (lf 8781695129655400267858) (lf 102815008792731)) (node (lf 17114325179) (lf 9371864809538799108124) (lf 17114325179) (lf 17114325179)) (node (lf 8389369947) (lf 8559964864919107715080) (lf 8389369947) (lf 8389369947)) (node (lf 3473689) (lf 9224434967738883866644) (lf 3473689) (lf 3473689))) (node (node (lf 161631296618535) (lf 878304193998700596) (lf 161631296618535) (lf 161631296618535)) (node (lf 128107668906183) (lf 6862999537914772619308) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642313) (lf 9224416946743304585224) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457353) (lf 84667361804314) (lf 3457353) (lf 3457353)))) (node (node (node (lf 352283) (lf 819744752043212816) (lf 137447141097510) (lf 352283)) (node (lf 16174686353) (lf 1135020366734786638) (lf 16174686353) (lf 16174686353)) (node (lf 14027448521) (lf 76968632786956) (lf 14027448521) (lf 14027448521)) (node (lf 16980287669) (lf 675618012249899022) (lf 16980287669) (lf 16980287669))) (node (node (lf 99516339658901) (lf 954870333855924252) (lf 107757106135090) (lf 99516339658901)) (node (lf 67623924949035) (lf 6862900447727854010392) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401673) (lf 1071965570347876385) (lf 5973401673) (lf 5973401673)) (node (lf 14093889002893577404478) (lf 9224317870850037137422) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 103914386186389) (lf 1135014319756378152) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564861) (lf 8043555122140730982430) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 1044909887320260616) (lf 14832738461) (lf 14832738461)) (node (lf 3227941) (lf 1044917583901671446) (lf 3227941) (lf 3227941))) (node (node (lf 127555698294953) (lf 837769597188259894) (lf 127555698294953) (lf 127555698294953)) (node (lf 5302231115) (lf 7822347323339725979692) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 8707529812508821061644) (lf 16846282987) (lf 16846282987)) (node (lf 3473751) (lf 8781541976481743814682) (lf 3473751) (lf 3473751)))) (node (node (node (lf 112161729937549) (lf 1134996725959720976) (lf 1062958370958917670) (lf 112161729937549)) (node (lf 11363464596172608667668) (lf 1117010366271782998) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 119860996235458) (lf 84665214181402) (lf 119860996235458) (lf 119860996235458)) (node (lf 1693423836756508728) (lf 78067876003854) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 100615985504407) (lf 878297595452440606) (lf 1062964968028782642) (lf 100615985504407)) (node (lf 8389107771) (lf 7822131141761518780444) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 8707493781512778776584) (lf 16711885001) (lf 16711885001)) (node (lf 2105599) (lf 882786895388770324) (lf 2105599) (lf 2105599))) (node (node (lf 86441664369572614550798358) (lf 963864889196724268) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 178125984563269) (lf 6862963506918730334248) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587355) (lf 891787497708011528) (lf 17114587355) (lf 17114587355)) (node (lf 3277107) (lf 8560181045397803286550) (lf 3277107) (lf 3277107))) (node (node (lf 90673421238059478307651596) (lf 900827140340645946) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323589) (lf 7527109350565335220276) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135039063399415980) (lf 76970780295180) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3211625) (lf 115454224154660) (lf 3211625) (lf 3211625)))) (node (node (node (lf 927837191354318991) (lf 878304192119652376) (lf 4966465578) (lf 927837191354318991)) (node (lf 104465954168982) (lf 1144050655733727352) (lf 104465954168982) (lf 104465954168982)) (node (lf 119311307415701) (lf 137447141048353) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389615675) (lf 1071934784022036494) (lf 8389615675) (lf 8389615675))) (node (node (lf 119307280507029) (lf 981891931754414110) (lf 1044943972181033030) (lf 119307280507029)) (node (lf 16980091037) (lf 7527082315773431414812) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139091) (lf 666607514057605128) (lf 138003542139091) (lf 138003542139091)) (node (lf 3375377) (lf 1125981278890704916) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627843072142) (lf 927837191689322542) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117661167575234) (lf 7600959370658021179432) (lf 117661167575234) (lf 117661167575234)) (node (lf 729121) (lf 7748515291257270468616) (lf 729121) (lf 729121)) (node (lf 3506497) (lf 84665214222362) (lf 3506497) (lf 3506497))) (node (node (lf 61026049810471) (lf 954873083104755784) (lf 61026049810471) (lf 61026049810471)) (node (lf 43435743043599) (lf 9371873831031705026614) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144046262788374702) (lf 76970780344332) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3449251) (lf 127550328553508) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 110512261243017) (lf 734170311808974864) (lf 1071984262045827108) (lf 110512261243017)) (node (lf 3288670225) (lf 1080976071694614604) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 9298122900026426048596) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 1062926485121744908) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7674566190327676371080) (lf 878297595318222876) (lf 137447141359658) (lf 7674566190327676371080)) (node (lf 16711622825) (lf 8043591143241168617488) (lf 16711622825) (lf 16711622825)) (node (lf 14967038163) (lf 4966465569) (lf 14967038163) (lf 14967038163)) (node (lf 114852675792889672121417788) (lf 8781532962685419290638) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 102265185861787) (lf 927833893154439208) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819226783) (lf 8043735265026314502172) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 693629112224530440) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 693636810953408534) (lf 3391773) (lf 3391773))) (node (node (lf 26940786663461) (lf 918841538447507508) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 9371756731943835041836) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621357445551554600) (lf 639588115719241740) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3440973) (lf 1125984577425653786) (lf 3440973) (lf 3440973)))) (node (node (node (lf 5167620109) (lf 918823943845543952) (lf 115454224252966) (lf 5167620109)) (node (lf 3959873587) (lf 963886881576763476) (lf 3959873587) (lf 3959873587)) (node (lf 16174948557) (lf 1062926485121409036) (lf 16174948557) (lf 16174948557)) (node (lf 16644735156) (lf 7748308128972945932302) (lf 16644735156) (lf 16644735156))) (node (node (lf 98966516727957) (lf 981891931620196380) (lf 1126007667169984562) (lf 98966516727957)) (node (lf 94905178124558541550665754) (lf 7527028270378879615000) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901717) (lf 141301337702474) (lf 8120901717) (lf 8120901717)) (node (lf 17114816751) (lf 9224434964440348983310) (lf 17114816751) (lf 17114816751))) (node (node (lf 103914386137229) (lf 810742501865848876) (lf 103914386137229) (lf 103914386137229)) (node (lf 2105535) (lf 6862999530218191224862) (lf 2105535) (lf 2105535)) (node (lf 6376087639) (lf 74769609572360) (lf 6376087639) (lf 6376087639)) (node (lf 3162407) (lf 891795194289405974) (lf 3162407) (lf 3162407))) (node (node (lf 3154485291) (lf 927841589735833654) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921925) (lf 9371900847131911159852) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722466349) (lf 693631310845132812) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391835) (lf 1062934181703139354) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2080514063) (lf 878287699444989976) (lf 130849266286630) (lf 2080514063)) (node (lf 1499191) (lf 1144031966183538774) (lf 1499191) (lf 1499191)) (node (lf 51132995625029) (lf 88521021407258) (lf 51132995625029) (lf 51132995625029)) (node (lf 2040041) (lf 891790796242845710) (lf 2040041) (lf 2040041))) (node (node (lf 100066162573463) (lf 837759151492251678) (lf 9224263857341322543172) (lf 100066162573463)) (node (lf 4094009373) (lf 7527028272577902870556) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 639585916427550728) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 81367216209940) (lf 3187075) (lf 3187075))) (node (node (lf 105014032031895) (lf 1080958479508570156) (lf 105014032031895) (lf 105014032031895)) (node (lf 954875284611965122) (lf 8043555127638289121320) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967038111) (lf 1062924286098227208) (lf 14967038111) (lf 14967038111)) (node (lf 3424565) (lf 1125982378402594838) (lf 3424565) (lf 3424565))) (node (node (lf 103365905588364) (lf 963872585778118714) (lf 103365905588364) (lf 103365905588364)) (node (lf 121509793800333) (lf 7600959377255090946100) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574799) (lf 1071933684510392332) (lf 69826572574799) (lf 69826572574799)) (node (lf 3285391) (lf 3355787300) (lf 3285391) (lf 3285391)))) (node (node (node (lf 82208726765350394861289480) (lf 927831143637172248) (lf 130849266090026) (lf 82208726765350394861289480)) (node (lf 3825655833) (lf 6346364587667236257808) (lf 3825655833) (lf 3825655833)) (node (lf 14832803989) (lf 8657453094) (lf 14832803989) (lf 14832803989)) (node (lf 140204713140443) (lf 891790796242894862) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 119307280490633) (lf 1135014319085289502) (lf 8781596043866528170054) (lf 119307280490633)) (node (lf 4228341807) (lf 7822239228152575868956) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066907) (lf 7231790284410349322248) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490065) (lf 882786895791685652) (lf 3490065) (lf 3490065))) (node (node (lf 270361) (lf 963865988708352046) (lf 270361) (lf 270361)) (node (lf 57729259987013) (lf 9371864816135868874792) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827033) (lf 8560181037701221892104) (lf 1827033) (lf 1827033)) (node (lf 3195205) (lf 1125984577425555482) (lf 3195205) (lf 3195205))) (node (node (lf 91277957943850287122169870) (lf 981894680869027912) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100948774286038799349235726) (lf 9372080996614564446262) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974385) (lf 1125976880844193804) (lf 1974385) (lf 1974385)) (node (lf 3187075) (lf 107757106135076) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 1122313) (lf 3441021) (lf 1044943972181000228) (lf 1122313)) (node (lf 130854635831471) (lf 1135017068199903304) (lf 130854635831471) (lf 130854635831471)) (node (lf 131405666967695) (lf 7822338323837052616762) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225898279995991730552880) (lf 1071933684510507020) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 79724190736521) (lf 1080953530968047640) (lf 1044942872669356074) (lf 79724190736521)) (node (lf 3825541145) (lf 6198808649475800924176) (lf 3825541145) (lf 3825541145)) (node (lf 48934106587159) (lf 8657453098) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204578660539) (lf 1071934784022069262) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7969822190145161560200) (lf 878297596123529256) (lf 1044950569250865226) (lf 7969822190145161560200)) (node (lf 8523341879) (lf 8043618171436002656284) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029675162) (lf 675614713312362504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326229) (lf 9224254823753788719124) (lf 3326229) (lf 3326229))) (node (node (lf 1319057) (lf 1080971124630487086) (lf 1319057) (lf 1319057)) (node (lf 57729259970569) (lf 9371927866530652176424) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777825) (lf 1062924286098489352) (lf 1777825) (lf 1777825)) (node (lf 3162439) (lf 945840589646413850) (lf 3162439) (lf 3162439)))) (node (node (node (lf 122893) (lf 878288798419763216) (lf 107756703268902) (lf 122893)) (node (lf 11879702673) (lf 954876381639639118) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 74769341095944) (lf 5436448841) (lf 5436448841)) (node (lf 9445818463007429755056) (lf 8781713105571002810380) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 29139004497941) (lf 900809546141335580) (lf 1062977062656868394) (lf 29139004497941)) (node (lf 67624059232307) (lf 7822320286348798918672) (lf 67624059232307) (lf 67624059232307)) (node (lf 14967038151) (lf 130849266090017) (lf 14967038151) (lf 14967038151)) (node (lf 139105067180221) (lf 945833992576909326) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15944730714125) (lf 963877533915988008) (lf 15944730714125) (lf 15944730714125)) (node (lf 516129) (lf 7379454321087469649950) (lf 516129) (lf 516129)) (node (lf 14832853197) (lf 74769341120520) (lf 14832853197) (lf 14832853197)) (node (lf 3408159) (lf 891795194289356822) (lf 3408159) (lf 3408159))) (node (node (lf 57727112224777) (lf 981883685752750132) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769540) (lf 7600896322462261133356) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 666609713080860684) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457359) (lf 8707745992987516633114) (lf 3457359) (lf 3457359)))) (node (node (node (lf 42334217805837) (lf 954870333050617872) (lf 945863679390810150) (lf 42334217805837)) (node (lf 33538661834773) (lf 1117009266760155220) (lf 33538661834773) (lf 33538661834773)) (node (lf 8855378520966094717072) (lf 945833995731091470) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114521783) (lf 693632410759413774) (lf 17114521783) (lf 17114521783))) (node (node (lf 30238650343447) (lf 1144003926019784732) (lf 1071965570347876402) (lf 30238650343447)) (node (lf 137451705696443) (lf 7895981166252251250712) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384981) (lf 630578717038575624) (lf 14564384981) (lf 14564384981)) (node (lf 17114718399) (lf 693635711441780756) (lf 17114718399) (lf 17114718399))) (node (node (lf 8117414157133615939732) (lf 900814494413422636) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2105529) (lf 7600878300367170224158) (lf 2105529) (lf 2105529)) (node (lf 8523604055) (lf 945830694041731080) (lf 8523604055) (lf 8523604055)) (node (lf 3326247) (lf 891795194289471510) (lf 3326247) (lf 3326247))) (node (node (lf 24741897609229) (lf 981891933365026870) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 9371756733043346669614) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 8707556834106585333772) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408225) (lf 9224416956638909235226) (lf 3408225) (lf 3408225)))) (node (node (node (lf 96217938927759) (lf 774708756306296856) (lf 1071984262045827110) (lf 96217938927759)) (node (lf 34638307581975) (lf 1144034163059310682) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544200349672429617172) (lf 3355738145) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16712016089) (lf 1071934784022020110) (lf 16712016089) (lf 16712016089))) (node (node (lf 13745439023113) (lf 918841536971112478) (lf 8781596042767016542276) (lf 13745439023113)) (node (lf 12685107357) (lf 7527046286976412385308) (lf 12685107357) (lf 12685107357)) (node (lf 52232909905995) (lf 639585918843469832) (lf 52232909905995) (lf 52232909905995)) (node (lf 3482023) (lf 81367216242708) (lf 3482023) (lf 3482023))) (node (node (lf 105014031999119) (lf 1144021519279570988) (lf 105014031999119) (lf 105014031999119)) (node (lf 47834058006599) (lf 7896017203845363302440) (lf 47834058006599) (lf 47834058006599)) (node (lf 778333) (lf 74771757154312) (lf 778333) (lf 778333)) (node (lf 3506491) (lf 84665214205978) (lf 3506491) (lf 3506491))) (node (node (lf 1433647) (lf 1116994973108994106) (lf 1433647) (lf 1433647)) (node (lf 1062963875027648652) (lf 8043708256622689763380) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 140203907735787) (lf 945832893064986636) (lf 140203907735787) (lf 140203907735787)) (node (lf 3482023) (lf 127550328487972) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 40134926082057) (lf 3359103) (lf 129749620441124) (lf 40134926082057)) (node (lf 3288719405) (lf 927853684363739212) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491791) (lf 8855355999663247949896) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507192107185) (lf 8707745985290935238668) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 114908697059465) (lf 734173611149213724) (lf 945864778902454314) (lf 114908697059465)) (node (lf 12416639145) (lf 9371648630159615164432) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748167) (lf 4966400033) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144052860663316666) (lf 78070292037646) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 6107144219) (lf 878301994170105896) (lf 1071984262045827146) (lf 6107144219)) (node (lf 12819325111) (lf 7822338307344378200092) (lf 12819325111) (lf 12819325111)) (node (lf 1810525) (lf 7231799291609604079624) (lf 1810525) (lf 1810525)) (node (lf 3375385) (lf 1071938082557214740) (lf 3375385) (lf 3375385))) (node (node (lf 160532187676709) (lf 1144009973803499566) (lf 160532187676709) (lf 160532187676709)) (node (lf 114912455614661) (lf 7527055302971760164908) (lf 114912455614661) (lf 114912455614661)) (node (lf 1597603) (lf 8781596009781667708936) (lf 1597603) (lf 1597603)) (node (lf 3293511) (lf 1125984577425588250) (lf 3293511) (lf 3293511)))) (node (node (node (lf 221199) (lf 783715955024183312) (lf 127550328487974) (lf 221199)) (node (lf 16174686381) (lf 1080977171206242382) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 1044909887320236040) (lf 5436416017) (lf 5436416017)) (node (lf 16980582613) (lf 5682272792713718054926) (lf 16980582613) (lf 16980582613))) (node (node (lf 1243022086335823893) (lf 927831143905607708) (lf 1126029657402867754) (lf 1243022086335823893)) (node (lf 34638576050203) (lf 7379400274593406222360) (lf 34638576050203) (lf 34638576050203)) (node (lf 8191327264458147414166) (lf 891820487016497220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513899808129212) (lf 1125977980356083726) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663781805736280076) (lf 1080971124227833896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1056825) (lf 7527046288075924013086) (lf 1056825) (lf 1056825)) (node (lf 16980353237) (lf 891787497707962376) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 891795194289373206) (lf 3522847) (lf 3522847))) (node (node (lf 128104984289417) (lf 1135006073083625524) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443769480) (lf 7527172396562072010796) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136355079848104) (lf 7231790286609372577804) (lf 136355079848104) (lf 136355079848104)) (node (lf 3359063) (lf 7748524308352129875994) (lf 3359063) (lf 3359063)))) (node (node (node (lf 112711552966797) (lf 1080953530431176720) (lf 1126007667169984550) (lf 112711552966797)) (node (lf 93089501971846011145191444) (lf 981902377450422358) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 120410953392339) (lf 1044916484390002708) (lf 120410953392339) (lf 120410953392339)) (node (lf 17047404726) (lf 8559982882616152113166) (lf 17047404726) (lf 17047404726))) (node (node (lf 1252030385236410391) (lf 774708756708950046) (lf 129749620441138) (lf 1252030385236410391)) (node (lf 4094124085) (lf 7896134288639582126104) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 630578719588712456) (lf 14564368585) (lf 14564368585)) (node (lf 1056893) (lf 81366410887188) (lf 1056893) (lf 1056893))) (node (node (lf 17044242358287) (lf 927836092177694764) (lf 17044242358287) (lf 17044242358287)) (node (lf 1728707) (lf 7896161313535881281566) (lf 1728707) (lf 1728707)) (node (lf 8523603999) (lf 1125974681820905480) (lf 8523603999) (lf 8523603999)) (node (lf 3457325) (lf 7305793441184017317910) (lf 3457325) (lf 3457325))) (node (node (lf 26941055082509) (lf 1135007172595253302) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 9371864819434403758126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057627309) (lf 76969169682444) (lf 132507057627309) (lf 132507057627309)) (node (lf 3514795) (lf 2818883620) (lf 3514795) (lf 3514795)))) (node (node (node (lf 95668115996815) (lf 810737553325326360) (lf 1126030756914511910) (lf 95668115996815)) (node (lf 11437260579666835849238) (lf 1135039060579942512) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 117112149942421) (lf 115454224138273) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523849851) (lf 78070291939342) (lf 8523849851) (lf 8523849851))) (node (node (lf 84628054252200188107194376) (lf 963859941058854942) (lf 9224416979728653418564) (lf 84628054252200188107194376)) (node (lf 16980091061) (lf 9371720694350722990108) (lf 16980091061) (lf 16980091061)) (node (lf 67626072629275) (lf 8781289765007005958152) (lf 67626072629275) (lf 67626072629275)) (node (lf 3211529) (lf 1044916484390076436) (lf 3211529) (lf 3211529))) (node (node (lf 8191075032088930599054) (lf 900815593925050414) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 118211393167559) (lf 7527109343968265453608) (lf 118211393167559) (lf 118211393167559)) (node (lf 761945) (lf 1125974681821003784) (lf 761945) (lf 761945)) (node (lf 3408193) (lf 945840589646364698) (lf 3408193) (lf 3408193))) (node (node (lf 61026184060967) (lf 918844288233209928) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 9298059833138968330294) (lf 1695823) (lf 1695823)) (node (lf 132507191861423) (lf 76969169731596) (lf 132507191861423) (lf 132507191861423)) (node (lf 3375481) (lf 108856349179940) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 92919001391241) (lf 3473791) (lf 1062964968028782628) (lf 92919001391241)) (node (lf 3288703017) (lf 963882483530252364) (lf 3288703017) (lf 3288703017)) (node (lf 1071978771065200782) (lf 9371900864724097204300) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 132507057856721) (lf 8781541968785162420236) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114910844559501) (lf 774708756574732316) (lf 127550328750122) (lf 114910844559501)) (node (lf 12416622745) (lf 8043537100045640073232) (lf 12416622745) (lf 12416622745)) (node (lf 119311441649815) (lf 141301337702442) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020102025499227553884) (lf 7305793436785970806798) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 120407194837147) (lf 900827139132686376) (lf 8781713156148537688168) (lf 120407194837147)) (node (lf 12819292335) (lf 8043708243428550230044) (lf 12819292335) (lf 12819292335)) (node (lf 6241869853) (lf 8781325793804024987656) (lf 6241869853) (lf 6241869853)) (node (lf 3490073) (lf 693636808537489430) (lf 3490073) (lf 3490073))) (node (node (lf 161631833489447) (lf 900818892459933748) (lf 161631833489447) (lf 161631833489447)) (node (lf 119310502125705) (lf 7527082324569524437036) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642281) (lf 9224443968341068857352) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539273) (lf 945840589646479386) (lf 3539273) (lf 3539273)))) (node (node (node (lf 614427) (lf 837759150552727568) (lf 107756703334438) (lf 614427)) (node (lf 8855234388183685070992) (lf 1135020368882270286) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948559) (lf 882782497342234636) (lf 16174948559) (lf 16174948559)) (node (lf 16913465556) (lf 675618012786769934) (lf 16913465556) (lf 16913465556))) (node (node (lf 117108525703317) (lf 963859940924637212) (lf 1044942872669356082) (lf 117108525703317)) (node (lf 67623924949019) (lf 7600770210677578252312) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901719) (lf 115454224449569) (lf 8120901719) (lf 8120901719)) (node (lf 14093889002893577273406) (lf 8707908115977032499214) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 121506572230805) (lf 1144006675268616232) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564857) (lf 6641611579735509680158) (lf 1564857) (lf 1564857)) (node (lf 16980353181) (lf 1062924286098178056) (lf 16980353181) (lf 16980353181)) (node (lf 3260709) (lf 1071939182068547606) (lf 3260709) (lf 3260709))) (node (node (lf 127555161366664) (lf 900819991971561526) (lf 127555161366664) (lf 127555161366664)) (node (lf 6107537483) (lf 7896134299634698403884) (lf 6107537483) (lf 6107537483)) (node (lf 1941613) (lf 8781316788803793485836) (lf 1941613) (lf 1941613)) (node (lf 3490135) (lf 9224263834251578359834) (lf 3490135) (lf 3490135)))) (node (node (node (lf 918828892453732493) (lf 1135014318145765392) (lf 1071965570347876390) (lf 918828892453732493)) (node (lf 12416622741) (lf 1135024764781297750) (lf 12416622741) (lf 12416622741)) (node (lf 119861130453186) (lf 88521021145114) (lf 119861130453186) (lf 119861130453186)) (node (lf 1693423836756377656) (lf 78068144439310) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 118208171548823) (lf 810737553727979550) (lf 1126015363751493682) (lf 118208171548823)) (node (lf 4094074925) (lf 9297870667660967264284) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 8781280757807751200776) (lf 14564270233) (lf 14564270233)) (node (lf 2105597) (lf 1044916484390027284) (lf 2105597) (lf 2105597))) (node (node (lf 86441664369572614550798350) (lf 963877534184423468) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 178126521434181) (lf 7527046293573482151976) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070879) (lf 74771757088776) (lf 14967070879) (lf 14967070879)) (node (lf 3309875) (lf 9224263832052555104278) (lf 3309875) (lf 3309875))) (node (node (lf 90673421238059478307602444) (lf 918836589504331834) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724033677) (lf 7600896326860307644468) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994218401956012) (lf 945832893064970252) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3309929) (lf 127550328455204) (lf 3309929) (lf 3309929)))) (node (node (node (lf 113261375897743) (lf 900809545872900120) (lf 115454224252970) (lf 113261375897743)) (node (lf 1515577) (lf 1144052854756982908) (lf 1515577) (lf 1515577)) (node (lf 14564368533) (lf 2818883617) (lf 14564368533) (lf 14564368533)) (node (lf 68727731871803) (lf 1125977980355788814) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 101715094462601) (lf 1080953531370700830) (lf 1062958370958950470) (lf 101715094462601)) (node (lf 9298010295745849426076) (lf 7600869292068403839004) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 121510733439131) (lf 666607514191822856) (lf 121510733439131) (lf 121510733439131)) (node (lf 3408145) (lf 882786895388885012) (lf 3408145) (lf 3408145))) (node (node (lf 1318945) (lf 927848737299611694) (lf 1318945) (lf 1318945)) (node (lf 117661570228418) (lf 7600977385056530694184) (lf 117661570228418) (lf 117661570228418)) (node (lf 663585) (lf 8560172030501967134728) (lf 663585) (lf 663585)) (node (lf 3522881) (lf 84667361706010) (lf 3522881) (lf 3522881))) (node (node (lf 61027123585067) (lf 954873085252239432) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028197556239) (lf 9298113876334496874550) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080995317913600174) (lf 945832893065019404) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3473785) (lf 129749620244516) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 92369178460297) (lf 878285499884830736) (lf 1126027458379579428) (lf 92369178460297)) (node (lf 7583703081) (lf 1117004868713644108) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 9371909876321398472788) (lf 5436465229) (lf 5436465229)) (node (lf 9445818464107210014928) (lf 8560235083095773691916) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7674638256168252850316) (lf 810737553593761820) (lf 1044950569250865194) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 9297978747454954586128) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631447) (lf 10805133362) (lf 122609976631447) (lf 122609976631447)) (node (lf 14020102025498287898684) (lf 7748524301755060109326) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 119857371906203) (lf 927848736896958504) (lf 119857371906203) (lf 119857371906203)) (node (lf 17114325167) (lf 9298113862040845713436) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 7305604282303086018568) (lf 8389369933) (lf 8389369933)) (node (lf 3440925) (lf 9224065673668950442006) (lf 3440925) (lf 3440925))) (node (node (lf 31338833174565) (lf 927840490224205876) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906181) (lf 6863008545114027376684) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361843598065704) (lf 7305550241306580729868) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3457357) (lf 7305793443383040573466) (lf 3457357) (lf 3457357)))) (node (node (node (lf 5167751181) (lf 918841536031588368) (lf 127550328553510) (lf 5167751181)) (node (lf 1378133375436881971) (lf 981901277938794580) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027432081) (lf 693632416597884942) (lf 14027432081) (lf 14027432081)) (node (lf 16913170612) (lf 8559964868217642598414) (lf 16913170612) (lf 16913170612))) (node (node (lf 116558702772373) (lf 1080953531236483100) (lf 108856617779250) (lf 116558702772373)) (node (lf 94905178124558541550600218) (lf 7600815246673852039192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385241) (lf 130849266286625) (lf 5973385241) (lf 5973385241)) (node (lf 17114816735) (lf 9224443971639603740686) (lf 17114816735) (lf 17114816735))) (node (node (lf 121506572181645) (lf 878300894926897196) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548473) (lf 7379508364282998194206) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 74770146443272) (lf 6376087631) (lf 6376087631)) (node (lf 3211559) (lf 82468338483222) (lf 3211559) (lf 3211559))) (node (node (lf 3959791659) (lf 927848737836482614) (lf 3959791659) (lf 3959791659)) (node (lf 51132458688581) (lf 9371909854331165917228) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792233005) (lf 693631311247785996) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440987) (lf 1071941381092098074) (lf 3440987) (lf 3440987)))) (node (node (node (lf 25840603766799) (lf 734173610880778264) (lf 137447141359654) (lf 25840603766799)) (node (lf 31339772796967) (lf 1080983768276009050) (lf 31339772796967) (lf 31339772796967)) (node (lf 46734814781461) (lf 1125984577425514522) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040025) (lf 78070291922958) (lf 2040025) (lf 2040025))) (node (node (lf 117658348617879) (lf 878304192522305566) (lf 945863679390859332) (lf 117658348617879)) (node (lf 8389107757) (lf 7600815248872875294748) (lf 8389107757) (lf 8389107757)) (node (lf 67626206978131) (lf 639585916695986184) (lf 67626206978131) (lf 67626206978131)) (node (lf 3285391) (lf 882786895388786708) (lf 3285391) (lf 3285391))) (node (node (lf 122606218076311) (lf 1116987276527599660) (lf 122606218076311) (lf 122606218076311)) (node (lf 112163609419970) (lf 9371720700947792756776) (lf 112163609419970) (lf 112163609419970)) (node (lf 17114587343) (lf 1071931485487185928) (lf 17114587343) (lf 17114587343)) (node (lf 3359031) (lf 9224317875248083648534) (lf 3359031) (lf 3359031))) (node (node (lf 129754989985965) (lf 981886984287633466) (lf 129754989985965) (lf 129754989985965)) (node (lf 130305886822541) (lf 7896107282434980642868) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 1125976880844144652) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375473) (lf 107756703268900) (lf 3375473) (lf 3375473)))) (node (node (node (lf 82209907356971112272592904) (lf 954852741401444376) (lf 137447141163050) (lf 82209907356971112272592904)) (node (lf 8120639543) (lf 6420151563962208682000) (lf 8120639543) (lf 8120639543)) (node (lf 14295802005) (lf 127550328455201) (lf 14295802005) (lf 14295802005)) (node (lf 140204713140411) (lf 78070291972110) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 6789122479188201341064) (lf 1144003926154002462) (lf 9224317901636362715206) (lf 6789122479188201341064)) (node (lf 4228341791) (lf 8043600157037493141532) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356763) (lf 7305577260705321746440) (lf 138003676356763) (lf 138003676356763)) (node (lf 3522833) (lf 7748515297854340235284) (lf 3522833) (lf 3522833))) (node (node (lf 270353) (lf 963877534318641198) (lf 270353) (lf 270353)) (node (lf 40136939708425) (lf 8043708250025619996712) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827025) (lf 8707754990291166740488) (lf 1827025) (lf 1827025)) (node (lf 3227973) (lf 84665751126042) (lf 3227973) (lf 3227973))) (node (node (lf 91277957943850287122137102) (lf 981894683016511560) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465358) (lf 7600959380553625829434) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946281) (lf 882782497342373900) (lf 62129856946281) (lf 62129856946281)) (node (lf 3219847) (lf 945863679390810148) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 22541666230281) (lf 3473789) (lf 1062958370958917668) (lf 22541666230281)) (node (lf 130853696299150) (lf 1135017070347386952) (lf 130853696299150) (lf 130853696299150)) (node (lf 131406606491847) (lf 9371864826031473524794) (lf 131406606491847) (lf 131406606491847)) (node (lf 111225898279994892218925104) (lf 1125976880844259340) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 97316511015053) (lf 1116982327987077144) (lf 1062957271447273514) (lf 97316511015053)) (node (lf 8120639529) (lf 6346382602065745772560) (lf 8120639529) (lf 8120639529)) (node (lf 47834326425623) (lf 17247387690) (lf 47834326425623) (lf 47834326425623)) (node (lf 138004481663163) (lf 1125977980355821582) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1269787) (lf 810740302842593320) (lf 1062964968028782666) (lf 1269787)) (node (lf 4228243487) (lf 9297996768450533867548) (lf 4228243487) (lf 4228243487)) (node (lf 1126021967399051418) (lf 675614713446580232) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3211543) (lf 8781541973183208931348) (lf 3211543) (lf 3211543))) (node (node (lf 29140078370853) (lf 1116988376039227438) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135164195684672269221896) (lf 9372062974519473537064) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9445732885817342951584) (lf 1071931485487448072) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211591) (lf 1044919782924959770) (lf 3211591) (lf 3211591)))) (node (node (node (lf 221197) (lf 756694357259911184) (lf 108856349114406) (lf 221197)) (node (lf 16174686383) (lf 954876383787122766) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 74769609531400) (lf 7583965261) (lf 7583965261)) (node (lf 1007699) (lf 9224434963340837355532) (lf 1007699) (lf 1007699))) (node (node (lf 46731190542357) (lf 900827138327379996) (lf 1071984262045827114) (lf 46731190542357)) (node (lf 67624059232299) (lf 8043699229632225706000) (lf 67624059232299) (lf 67624059232299)) (node (lf 122609976533143) (lf 130850541649970) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980484317) (lf 1044913185855455246) (lf 16980484317) (lf 16980484317))) (node (node (lf 85835946946058649289785356) (lf 981877088682983464) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1056831) (lf 7600815249972386922526) (lf 1056831) (lf 1056831)) (node (lf 16980353243) (lf 74769609555976) (lf 16980353243) (lf 16980353243)) (node (lf 3440927) (lf 1044917583901655062) (lf 3440927) (lf 3440927))) (node (node (lf 89462576903014139050622984) (lf 981891933230809140) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 7969930299079227113608) (lf 7822257251347178405932) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136355549880520) (lf 666609713215078412) (lf 136355549880520) (lf 136355549880520)) (node (lf 3539279) (lf 8781532969282489057306) (lf 3539279) (lf 3539279)))) (node (node (node (lf 95118293082253) (lf 963859940119330832) (lf 1044942872669356070) (lf 95118293082253)) (node (lf 29140480991253) (lf 1135023665269669972) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 1071934784021995534) (lf 1728595) (lf 1728595)) (node (lf 17047683286) (lf 7305604285601620901902) (lf 17047683286) (lf 17047683286))) (node (node (lf 47830836387863) (lf 1144021518205829148) (lf 1126008766681628722) (lf 47830836387863)) (node (lf 137451571470490) (lf 7600842268271616311320) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564384969) (lf 630578717172793352) (lf 14564384969) (lf 14564384969)) (node (lf 17114587327) (lf 8707556838504631844884) (lf 17114587327) (lf 17114587327))) (node (node (lf 8117414157133615939724) (lf 900827139401121836) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445588753034933305504) (lf 9297978755151535980574) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 1044909887320277000) (lf 6376054815) (lf 6376054815)) (node (lf 3424553) (lf 82468338548758) (lf 3424553) (lf 3424553))) (node (node (lf 59926403964965) (lf 1080963977066709046) (lf 59926403964965) (lf 59926403964965)) (node (lf 59929625468997) (lf 9297978763947629002798) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127639757) (lf 9224065668171392303116) (lf 139104127639757) (lf 139104127639757)) (node (lf 3440993) (lf 8781713113267584204826) (lf 3440993) (lf 3440993)))) (node (node (node (lf 113810124972175) (lf 878296495538143256) (lf 1126027458379579430) (lf 113810124972175)) (node (lf 93694038668630720082395158) (lf 1144034165206794330) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564368595) (lf 8657453092) (lf 14564368595) (lf 14564368595)) (node (lf 16712016057) (lf 78068681326606) (lf 16712016057) (lf 16712016057))) (node (node (lf 84628054144109948558278664) (lf 927831144039825438) (lf 9224317900536851087428) (lf 84628054144109948558278664)) (node (lf 16980091067) (lf 8043555121041219354652) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694859) (lf 7748272096877392019464) (lf 67626072694859) (lf 67626072694859)) (node (lf 3514795) (lf 882786895388819476) (lf 3514795) (lf 3514795))) (node (node (lf 122606218043535) (lf 810743601377476654) (lf 122606218043535) (lf 122606218043535)) (node (lf 179225630408775) (lf 9371756729744811786280) (lf 179225630408775) (lf 179225630408775)) (node (lf 778329) (lf 1044909887320375304) (lf 778329) (lf 778329)) (node (lf 3522875) (lf 84665751076890) (lf 3522875) (lf 3522875))) (node (node (lf 26941189349415) (lf 1135009371618508858) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472298815628) (lf 9371873829932193398836) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 132507192090831) (lf 1044912086343532556) (lf 132507192090831) (lf 132507192090831)) (node (lf 3506545) (lf 130849266024484) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1188989885655154697) (lf 3383707) (lf 130849266286628) (lf 1188989885655154697)) (node (lf 3288719401) (lf 954875282128011340) (lf 3288719401) (lf 3288719401)) (node (lf 1071978771065200838) (lf 9298077857433082495048) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 132507192074449) (lf 8781532961585907662860) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114910844559503) (lf 878288799225069596) (lf 1062958370958917674) (lf 114910844559503)) (node (lf 12416639129) (lf 6198817656675055681552) (lf 12416639129) (lf 12416639129)) (node (lf 14564384979) (lf 10805133354) (lf 14564384979) (lf 14564384979)) (node (lf 1135045110511911098) (lf 1044913185855258638) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 50031738724379) (lf 837761900606865448) (lf 1071986461069115466) (lf 50031738724379)) (node (lf 12819325103) (lf 8043699236229295472668) (lf 12819325103) (lf 12819325103)) (node (lf 6241869909) (lf 7305586267904576503816) (lf 6241869909) (lf 6241869909)) (node (lf 3408153) (lf 1125981278890967060) (lf 3408153) (lf 3408153))) (node (node (lf 30239724216359) (lf 819754099167117364) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035271) (lf 7600842279266732589100) (lf 128107132035271) (lf 128107132035271)) (node (lf 15705063586) (lf 8707908112678497615880) (lf 15705063586) (lf 15705063586)) (node (lf 3342663) (lf 882790193923768346) (lf 3342663) (lf 3342663)))) (node (node (node (lf 352271) (lf 878297594512916496) (lf 129749620178982) (lf 352271)) (node (lf 11879653521) (lf 1080977173353726030) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 666609719321985036) (lf 7583965201) (lf 7583965201)) (node (lf 16980582581) (lf 675618011847245838) (lf 16980582581) (lf 16980582581))) (node (node (lf 1243039680132481045) (lf 927848736091652124) (lf 1126030756914511914) (lf 1243039680132481045)) (node (lf 67624193450027) (lf 6346391613663047041048) (lf 67624193450027) (lf 67624193450027)) (node (lf 1777753) (lf 945863679390810145) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 8707809036785230168078) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663781805736230924) (lf 1116985077504344104) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 401441) (lf 7822194193255813709854) (lf 401441) (lf 401441)) (node (lf 14832803997) (lf 74771757039624) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 82468338450454) (lf 3178789) (lf 3178789))) (node (node (lf 128105521160329) (lf 1144013272338382900) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443753096) (lf 7600977387255553949740) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 666609715630997516) (lf 16040960235) (lf 16040960235)) (node (lf 3408215) (lf 8560181047596826542106) (lf 3408215) (lf 3408215)))) (node (node (node (lf 94568470151309) (lf 1080971122617221136) (lf 108856617779238) (lf 94568470151309)) (node (lf 11363464596172608782372) (lf 1080981569252753494) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 981902380739748034) (lf 82466190925846) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 2039929) (lf 8781343811501069385742) (lf 2039929) (lf 2039929))) (node (node (lf 1252047977422454807) (lf 878296495940796446) (lf 130849266286642) (lf 1252047977422454807)) (node (lf 4094124077) (lf 9372062965723380514840) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 7748263089678137262088) (lf 16711885013) (lf 16711885013)) (node (lf 1056889) (lf 81366679322644) (lf 1056889) (lf 1056889))) (node (node (lf 86440483642843358226989070) (lf 954857689941966892) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1613893) (lf 9298113863140357341214) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 74770146476040) (lf 14967070935) (lf 14967070935)) (node (lf 3359023) (lf 8560172038198548529174) (lf 3359023) (lf 3359023))) (node (node (lf 59926672416805) (lf 1144014371850010678) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947084) (lf 9371900848231422787630) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 882782497342259212) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539297) (lf 3355754532) (lf 3539297) (lf 3539297)))) (node (node (node (lf 113260302041231) (lf 819744752580083736) (lf 107756703334442) (lf 113260302041231)) (node (lf 12416639127) (lf 1144046257687216240) (lf 12416639127) (lf 12416639127)) (node (lf 14295916693) (lf 127550328438817) (lf 14295916693) (lf 14295916693)) (node (lf 69827377979483) (lf 1044913185855160334) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84122774184073) (lf 963877533244899358) (lf 9224434994127162933316) (lf 84122774184073)) (node (lf 12684992669) (lf 9297942725255005323292) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961242) (lf 9224011622776840503304) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293449) (lf 1062930883167993876) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140627843104918) (lf 900827139535339566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 963883583378350274) (lf 7600896320263237877800) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 729169) (lf 7305793433487435923464) (lf 729169) (lf 729169)) (node (lf 3440961) (lf 1062934181702828058) (lf 3440961) (lf 3440961))) (node (node (lf 34637770743847) (lf 927851485340483656) (lf 34637770743847) (lf 34637770743847)) (node (lf 52232104534087) (lf 9371864823832450269238) (lf 52232104534087) (lf 52232104534087)) (node (lf 140203773255855) (lf 882782497342308364) (lf 140203773255855) (lf 140203773255855)) (node (lf 3408249) (lf 4966465572) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 110511187435657) (lf 3506559) (lf 1126015363751493668) (lf 110511187435657)) (node (lf 3288702993) (lf 981896879892283468) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125265038) (lf 8043735292514105196622) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057856689) (lf 945832893065281548) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 114910844559497) (lf 878296495806578716) (lf 129749620441130) (lf 114910844559497)) (node (lf 16711622837) (lf 6862963493724590800912) (lf 16711622837) (lf 16711622837)) (node (lf 14564384919) (lf 137447141097505) (lf 14564384919) (lf 14564384919)) (node (lf 14020102025499227553852) (lf 882783597256802318) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 120409073885339) (lf 918826693899681832) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292319) (lf 9298086840443081441308) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 9224047651573859532808) (lf 6241820749) (lf 6241820749)) (node (lf 3522841) (lf 693636808805924886) (lf 3522841) (lf 3522841))) (node (node (lf 161631833538599) (lf 900827139937992756) (lf 161631833538599) (lf 161631833538599)) (node (lf 128106595147913) (lf 7600869300864496861228) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 639588115316588556) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375437) (lf 1044919782925025306) (lf 3375437) (lf 3375437)))) (node (node (node (lf 614443) (lf 900809545336029200) (lf 108856349179942) (lf 614443)) (node (lf 32439284441139) (lf 1144027565989544014) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448465) (lf 882782501436162060) (lf 14027448465) (lf 14027448465)) (node (lf 16913465524) (lf 7305586271203111387150) (lf 16913465524) (lf 16913465524))) (node (node (lf 117110136316053) (lf 963877533110681628) (lf 1062957271447273522) (lf 117110136316053)) (node (lf 67623924883483) (lf 7895918115857467949080) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973401625) (lf 115459526115402) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711704186097745982) (lf 8781695092272004923406) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 103914386186381) (lf 1144021519011135528) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564849) (lf 6862972508620426952734) (lf 1564849) (lf 1564849)) (node (lf 9298154428528259072156) (lf 1071931485487136776) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3309861) (lf 1125982378402299926) (lf 3309861) (lf 3309861))) (node (node (lf 127555698237576) (lf 900827140072210486) (lf 127555698237576) (lf 127555698237576)) (node (lf 6107553867) (lf 8043708252224643252268) (lf 6107553867) (lf 6107553867)) (node (lf 68727060930637) (lf 9224038646573628030988) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539287) (lf 945840589646675994) (lf 3539287) (lf 3539287)))) (node (node (node (lf 112161730035853) (lf 1144003925214478352) (lf 1126008766681628710) (lf 112161730035853)) (node (lf 12685058197) (lf 1135024766928781398) (lf 12685058197) (lf 12685058197)) (node (lf 1744981) (lf 84671052791834) (lf 1744981) (lf 1744981)) (node (lf 13872528070709319761976) (lf 78068681310222) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 118209782161559) (lf 878300893987373086) (lf 1126029657402867762) (lf 118209782161559)) (node (lf 4094074909) (lf 9371657643955939688476) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 5534662808028219293704) (lf 16711884953) (lf 16711884953)) (node (lf 2105593) (lf 1062930883167944724) (lf 2105593) (lf 2105593))) (node (node (lf 86441664369572614550765582) (lf 981879287706239020) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 178126521466949) (lf 7600833269868454576168) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967038159) (lf 945830694041763848) (lf 14967038159) (lf 14967038159)) (node (lf 3375413) (lf 945838390623420438) (lf 3375413) (lf 3375413))) (node (node (lf 130304007577741) (lf 927843788759089210) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 8043618184630142189620) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930401964) (lf 1044912086343516172) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3244397) (lf 130849265991716) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1187857) (lf 900827138058944536) (lf 127550328553514) (lf 1187857)) (node (lf 3825655861) (lf 1144052856904466556) (lf 3825655861) (lf 3825655861)) (node (lf 14832804037) (lf 10804871206) (lf 14832804037) (lf 14832804037)) (node (lf 69827243499579) (lf 78068681359374) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 119307280507017) (lf 1116982328389730334) (lf 1126008766681661510) (lf 119307280507017)) (node (lf 1564735) (lf 8043591149838238384156) (lf 1564735) (lf 1564735)) (node (lf 138003542139035) (lf 666607514460258312) (lf 138003542139035) (lf 138003542139035)) (node (lf 3440913) (lf 81368826920980) (lf 3440913) (lf 3440913))) (node (node (lf 270367) (lf 954858789453594670) (lf 270367) (lf 270367)) (node (lf 1646665) (lf 7822338313941447966760) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 8707745983091911983112) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3547567) (lf 945840589646381082) (lf 3547567) (lf 3547567))) (node (node (lf 61026049810447) (lf 963880282359513160) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197523471) (lf 9371927874227233570870) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144046262788145326) (lf 1062926485121482764) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3506553) (lf 137447141163044) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 109961364504713) (lf 734172510832263184) (lf 1071986461069115428) (lf 109961364504713)) (node (lf 7583703057) (lf 1135019267223158860) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 9371927890719907987540) (lf 5436465225) (lf 5436465225)) (node (lf 9445818464107210014896) (lf 8707809035685718540300) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7674638256168252850312) (lf 878300893853155356) (lf 1062964968028782634) (lf 7674638256168252850312)) (node (lf 9150418326558640242840) (lf 7527109330774125920272) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14430134471) (lf 8657649714) (lf 14430134471) (lf 14430134471)) (node (lf 16980599021) (lf 8560181040999756775438) (lf 16980599021) (lf 16980599021))) (node (node (lf 119859250954395) (lf 954855490918711336) (lf 119859250954395) (lf 119859250954395)) (node (lf 17114325151) (lf 9371927859933582409756) (lf 17114325151) (lf 17114325151)) (node (lf 6241755165) (lf 693629114372014088) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 82465922514966) (lf 3473693) (lf 3473693))) (node (node (lf 22542605918217) (lf 954862087988478004) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 7600878308063751618604) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 8707502790911056789516) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490125) (lf 882790194326568986) (lf 3490125) (lf 3490125)))) (node (node (node (lf 24740957921293) (lf 927831143100301328) (lf 129749620244518) (lf 24740957921293)) (node (lf 1482805) (lf 981901280086278228) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 78073982910478) (lf 16174948553) (lf 16174948553)) (node (lf 17114800343) (lf 8781325797102559870990) (lf 17114800343) (lf 17114800343))) (node (node (lf 116560313385109) (lf 1116982328255512604) (lf 945864778902454322) (lf 116560313385109)) (node (lf 138001394393243) (lf 7822176175558769311768) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901705) (lf 5239505895649074839560) (lf 8120901705) (lf 8120901705)) (node (lf 17114816703) (lf 693635708891643924) (lf 17114816703) (lf 17114816703))) (node (node (lf 121508719730837) (lf 819749701120606252) (lf 121508719730837) (lf 121508719730837)) (node (lf 1548465) (lf 7600869293167915466782) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 882780298319020040) (lf 8523604059) (lf 8523604059)) (node (lf 3227943) (lf 945838390623158294) (lf 3227943) (lf 3227943))) (node (node (lf 1417261) (lf 954863187500105782) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 9371927868729675431980) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639378441600868428) (lf 693631311784656908) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3539291) (lf 1125984577425850394) (lf 3539291) (lf 3539291)))) (node (node (node (lf 43432789811215) (lf 878288798956634136) (lf 1062964968028782630) (lf 43432789811215)) (node (lf 31339772698647) (lf 1080983770423492698) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972254741) (lf 1125984577896005658) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039993) (lf 945833992576598030) (lf 2039993) (lf 2039993))) (node (node (lf 117659959230615) (lf 900809546275553310) (lf 1062957271447322692) (lf 117659959230615)) (node (lf 8389107741) (lf 8043537106642709839900) (lf 8389107741) (lf 8389107741)) (node (lf 51133398278171) (lf 639585917232857096) (lf 51133398278171) (lf 51133398278171)) (node (lf 3350935) (lf 945837291111497748) (lf 3350935) (lf 3350935))) (node (node (lf 105014032031887) (lf 1135001675037114412) (lf 105014032031887) (lf 105014032031887)) (node (lf 116561655931074) (lf 6715398561528040243240) (lf 116561655931074) (lf 116561655931074)) (node (lf 14966972575) (lf 1125974681820938248) (lf 14966972575) (lf 14966972575)) (node (lf 3424567) (lf 8781695096670051434518) (lf 3424567) (lf 3424567))) (node (node (lf 129754184654988) (lf 981891933633462330) (lf 129754184654988) (lf 129754184654988)) (node (lf 130306960629901) (lf 7600977391653600460852) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856700463) (lf 76968632827916) (lf 62129856700463) (lf 62129856700463)) (node (lf 3408241) (lf 108856349114404) (lf 3408241) (lf 3408241)))) (node (node (node (lf 82209907429036952849072140) (lf 954870333587488792) (lf 891820483057057834) (lf 82209907429036952849072140)) (node (lf 3825639465) (lf 6862873421732043227152) (lf 3825639465) (lf 3825639465)) (node (lf 8117540287063797563540) (lf 130849265991713) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139105067163867) (lf 945833992576647182) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 7969714099905612644488) (lf 774711505823563816) (lf 8707908146763358076998) (lf 7969714099905612644488)) (node (lf 8523341883) (lf 9297978754052024352796) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855771) (lf 8559955857719852957704) (lf 138003407855771) (lf 138003407855771)) (node (lf 3195157) (lf 8560172037099036901396) (lf 3195157) (lf 3195157))) (node (node (lf 1319071) (lf 981880387217866798) (lf 1319071) (lf 1319071)) (node (lf 57730333745223) (lf 9371873823335123632168) (lf 57730333745223) (lf 57730333745223)) (node (lf 1810649) (lf 8781541966586139164680) (lf 1810649) (lf 1810649)) (node (lf 3260741) (lf 882790193923702810) (lf 3260741) (lf 3260741))) (node (node (lf 131403519221903) (lf 1080973872671359048) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929432590) (lf 8855337977568157040698) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991999184976) (lf 76970780409868) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3375485) (lf 1044942872669356068) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 40133852274697) (lf 3506557) (lf 115454224449572) (lf 40133852274697)) (node (lf 130854635823246) (lf 1144024267454660680) (lf 130854635823246) (lf 130854635823246)) (node (lf 122609439662223) (lf 7822347331036307374138) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192107241) (lf 882782497745174540) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114908697059469) (lf 1134996726496591896) (lf 1071964470836232234) (lf 114908697059469)) (node (lf 8120639513) (lf 6641530507245635469328) (lf 8120639513) (lf 8120639513)) (node (lf 12617996333166656897046) (lf 107756703268897) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1144052860663447770) (lf 882783596854001678) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 32437673631771) (lf 878300894658461736) (lf 1071972167417741386) (lf 32437673631771)) (node (lf 8523341871) (lf 7822320292945868685340) (lf 8523341871) (lf 8523341871)) (node (lf 1126020867820241050) (lf 675614713715015688) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3277079) (lf 945837291111792660) (lf 3277079) (lf 3277079))) (node (node (lf 160531650773029) (lf 1135002774548742190) (lf 160531650773029) (lf 160531650773029)) (node (lf 99135754527527676485877768) (lf 6862972516317008347180) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925315) (lf 8560235080896750436360) (lf 1925315) (lf 1925315)) (node (lf 3227975) (lf 1062934181702877210) (lf 3227975) (lf 3227975)))) (node (node (node (lf 352269) (lf 878294295977984016) (lf 4966400038) (lf 352269)) (node (lf 11879686313) (lf 963883580894396494) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 74775448141832) (lf 5436448785) (lf 5436448785)) (node (lf 1007667) (lf 7305577264003856629774) (lf 1007667) (lf 1007667))) (node (node (lf 46732801155093) (lf 918823944650850332) (lf 1126027458379579434) (lf 46732801155093)) (node (lf 34638576115755) (lf 9371864802941729341456) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967038103) (lf 137447141163041) (lf 14967038103) (lf 14967038103)) (node (lf 16980484285) (lf 1062927584633372686) (lf 16980484285) (lf 16980484285))) (node (node (lf 85837127537679366701088780) (lf 981891932425502760) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 499769) (lf 7895963155152276619294) (lf 499769) (lf 499769)) (node (lf 14832853149) (lf 74770146426888) (lf 14832853149) (lf 14832853149)) (node (lf 3473695) (lf 1071939182068531222) (lf 3473695) (lf 3473695))) (node (node (lf 89464347826477860678582280) (lf 1080962877555081268) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560226109437932765320) (lf 7896044227642150830124) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136355549880488) (lf 666609713483513868) (lf 136355549880488) (lf 136355549880488)) (node (lf 3391829) (lf 9224254827052323602458) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112710479126669) (lf 963877532305375248) (lf 1062957271447273510) (lf 112710479126669)) (node (lf 31339638464533) (lf 1135023667417153620) (lf 31339638464533) (lf 31339638464533)) (node (lf 50033618231379) (lf 1071934785297694734) (lf 50033618231379) (lf 50033618231379)) (node (lf 17047683254) (lf 693632412906897422) (lf 17047683254) (lf 17047683254))) (node (node (lf 47832447000599) (lf 756694358199435294) (lf 115454224449586) (lf 47832447000599)) (node (lf 137451705688218) (lf 7896026202248525037592) (lf 137451705688218) (lf 137451705688218)) (node (lf 16711885015) (lf 630578717441228808) (lf 16711885015) (lf 16711885015)) (node (lf 9445881521099197104318) (lf 8781343814799604269076) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8117414157133615890572) (lf 918828892922937388) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1614019) (lf 9298059819944828796958) (lf 1614019) (lf 1614019)) (node (lf 8523604047) (lf 1062924286098194440) (lf 8523604047) (lf 8523604047)) (node (lf 3522857) (lf 1044917583901769750) (lf 3522857) (lf 3522857))) (node (node (lf 59927477723179) (lf 1080971125167358006) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551661581) (lf 9371765740242601426990) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091597) (lf 76968364376076) (lf 139104396091597) (lf 139104396091597)) (node (lf 3473761) (lf 9224434971037418749978) (lf 3473761) (lf 3473761)))) (node (node (node (lf 113811198713999) (lf 783715955561054232) (lf 1071986461069115430) (lf 113811198713999)) (node (lf 11437260579666835947558) (lf 1117024659922944112) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14832804051) (lf 107756703219745) (lf 14832804051) (lf 14832804051)) (node (lf 16711884985) (lf 882783596853903374) (lf 16711884985) (lf 16711884985))) (node (node (lf 84628054252200188107210772) (lf 954852741804097566) (lf 8707908145663846449220) (lf 84628054252200188107210772)) (node (lf 12685058221) (lf 8855211860285916020764) (lf 12685058221) (lf 12685058221)) (node (lf 50033349713947) (lf 8559928836122088685576) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 81368826855444) (lf 3547567) (lf 3547567))) (node (node (lf 122608365592719) (lf 819750800632234030) (lf 122608365592719) (lf 122608365592719)) (node (lf 179226167279687) (lf 9297978760649094119464) (lf 179226167279687) (lf 179226167279687)) (node (lf 778321) (lf 1062924286098292744) (lf 778321) (lf 778321)) (node (lf 3350935) (lf 882790193923653658) (lf 3350935) (lf 3350935))) (node (node (lf 26941189349391) (lf 1144016570873266234) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062970472097415308) (lf 9371927873127721943092) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735759) (lf 1062926485121449996) (lf 140203907735759) (lf 140203907735759)) (node (lf 3539313) (lf 137447141097508) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1188989886728896521) (lf 3408255) (lf 137447141359652) (lf 1188989886728896521)) (node (lf 3288719377) (lf 954875284275494988) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378695822) (lf 8043735291414593568844) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 132507192074417) (lf 9224254819355742208012) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 97316510998665) (lf 756694358065217564) (lf 1126008766681628714) (lf 97316510998665)) (node (lf 16711622839) (lf 9297870661063897497616) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748119) (lf 115454224187425) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144052309766652090) (lf 1062927584633176078) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 50031738740763) (lf 878304193193394216) (lf 1126029657402867786) (lf 50031738740763)) (node (lf 12819325087) (lf 9298077833243826683932) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 675614715862499336) (lf 6241869901) (lf 6241869901)) (node (lf 3424537) (lf 8781713109969049321492) (lf 3424537) (lf 3424537))) (node (node (lf 1324087980348211239) (lf 837768497676632116) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 114912455614601) (lf 9371729710346070769708) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 8781695088973470040072) (lf 1908841) (lf 1908841)) (node (lf 3424585) (lf 891797393312727066) (lf 3424585) (lf 3424585)))) (node (node (node (lf 614415) (lf 810737552788455440) (lf 130849266024486) (lf 614415)) (node (lf 16174686377) (lf 1117005968225271886) (lf 16174686377) (lf 16174686377)) (node (lf 14027448525) (lf 76968230133772) (lf 14027448525) (lf 14027448525)) (node (lf 16711852213) (lf 675618011981463566) (lf 16711852213) (lf 16711852213))) (node (node (lf 1243039680132513813) (lf 954852741669879836) (lf 891820483057057842) (lf 1243039680132513813)) (node (lf 32439015923739) (lf 6420178589958019465240) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973401685) (lf 1062957271447273505) (lf 5973401685) (lf 5973401685)) (node (lf 14093889002893577404510) (lf 8781596013080202592270) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 86322065875085) (lf 1134999476013858856) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788214909369626001440) (lf 7895981169550786134046) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353229) (lf 945830694041714696) (lf 16980353229) (lf 16980353229)) (node (lf 3195173) (lf 945838390623125526) (lf 3195173) (lf 3195173))) (node (node (lf 101166882300040) (lf 1144021519816441908) (lf 101166882300040) (lf 101166882300040)) (node (lf 50033081294923) (lf 9371864818334892130348) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846266603) (lf 8559955859918876213260) (lf 16846266603) (lf 16846266603)) (node (lf 3424599) (lf 8707755000186771390490) (lf 3424599) (lf 3424599)))) (node (node (node (lf 112160656195725) (lf 1116982327450206224) (lf 1044943972181000230) (lf 112160656195725)) (node (lf 11363464596172608782356) (lf 1080981571400237142) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 117661972979906) (lf 84664811528218) (lf 117661972979906) (lf 117661972979906)) (node (lf 1693423836756508760) (lf 9224065669270903930894) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 1252047979033116695) (lf 783715955963707422) (lf 137447141359666) (lf 1252047979033116695)) (node (lf 4094124061) (lf 6715326497336932417564) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 8559919828922833928200) (lf 14564368537) (lf 14564368537)) (node (lf 1056881) (lf 81367216193556) (lf 1056881) (lf 1056881))) (node (node (lf 86441664234464075638292494) (lf 954870334929666092) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 46734412161093) (lf 9372080983420424912926) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 882780298319052808) (lf 14967070927) (lf 14967070927)) (node (lf 3457327) (lf 891795194558070806) (lf 3457327) (lf 3457327))) (node (node (lf 59926403915789) (lf 900822190994817082) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 9371765743541136310324) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135039063399416012) (lf 891789696731217932) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3178857) (lf 107756703236132) (lf 3178857) (lf 3178857)))) (node (node (node (lf 113261375783055) (lf 837759151089598488) (lf 108856349179946) (lf 113261375783055)) (node (lf 12819292311) (lf 1135043456478969976) (lf 12819292311) (lf 12819292311)) (node (lf 14564368581) (lf 129749620129825) (lf 14564368581) (lf 14564368581)) (node (lf 69827377979451) (lf 1062927584633077774) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 101715094462613) (lf 981874339568369694) (lf 945864778902487110) (lf 101715094462613)) (node (lf 16980091053) (lf 9371729701549977747484) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 5682263782215928414216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326217) (lf 1071938082556952596) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627843104910) (lf 918829992434565166) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 113263121064130) (lf 9371783751342576058408) (lf 113263121064130) (lf 113263121064130)) (node (lf 1056857) (lf 882780298721918984) (lf 1056857) (lf 1056857)) (node (lf 3473729) (lf 1125984577425539098) (lf 3473729) (lf 3473729))) (node (node (lf 25841409253391) (lf 927851487487967304) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556295) (lf 9298086854736732602422) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144046262788374734) (lf 891789696731267084) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3424633) (lf 115454224252964) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 110512261177481) (lf 3539327) (lf 1062977062656868388) (lf 110512261177481)) (node (lf 7583703085) (lf 981896882039767116) (lf 7583703085) (lf 7583703085)) (node (lf 1071978770998018190) (lf 9371900865823608832078) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507057660081) (lf 1044912086343827468) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6493974569610265067656) (lf 783715955829489692) (lf 130849266286634) (lf 6493974569610265067656)) (node (lf 12416524441) (lf 9371720687753653223440) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631495) (lf 107762944606258) (lf 122609976631495) (lf 122609976631495)) (node (lf 14020102025499227422780) (lf 8707745986390446866446) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 120409073901723) (lf 918841537642201128) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325175) (lf 9371873816738053865500) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 693629111956094984) (lf 8389369941) (lf 8389369941)) (node (lf 3375389) (lf 7305604289999667413014) (lf 3375389) (lf 3375389))) (node (node (lf 1384489) (lf 918833290969448500) (lf 1384489) (lf 1384489)) (node (lf 128107132035269) (lf 8043591158634331406380) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 639588115450806284) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391821) (lf 1062934181702942746) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1155085) (lf 900827137522073616) (lf 4966465574) (lf 1155085)) (node (lf 3959857203) (lf 963886879429279828) (lf 3959857203) (lf 3959857203)) (node (lf 14027432137) (lf 891789696731193356) (lf 14027432137) (lf 14027432137)) (node (lf 138555109834932) (lf 675618014397382670) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 117110136348821) (lf 981874339434151964) (lf 1071964470836232242) (lf 117110136348821)) (node (lf 94905178124558541550665770) (lf 6346436649659320827928) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385289) (lf 115457378631754) (lf 5973385289) (lf 5973385289)) (node (lf 14093889002892771967038) (lf 8781713106670514438158) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 121508719730843) (lf 783720904101576748) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564833) (lf 9297942726354516951070) (lf 1564833) (lf 1564833)) (node (lf 1826911) (lf 1125974681820889096) (lf 1826911) (lf 1826911)) (node (lf 3326245) (lf 82466727870486) (lf 3326245) (lf 3326245))) (node (node (lf 32438747504683) (lf 918834390481076278) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 9371873825534146887724) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 8781325796003048243212) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359067) (lf 1044919782925221914) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1171471) (lf 734172511369134104) (lf 115454224449574) (lf 1171471)) (node (lf 103366442524820) (lf 1144031964036055126) (lf 103366442524820) (lf 103366442524820)) (node (lf 48933972369477) (lf 891797397272313882) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872528070709319761976) (lf 882783596853886990) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 118209782210711) (lf 819744752982736926) (lf 8707755023276515573828) (lf 118209782210711)) (node (lf 8389107765) (lf 6346436651858344083484) (lf 8389107765) (lf 8389107765)) (node (lf 9150562459341049888920) (lf 639585916293333000) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105585) (lf 81366679339028) (lf 2105585) (lf 2105585))) (node (node (lf 87421577519247) (lf 981891932693938220) (lf 87421577519247) (lf 87421577519247)) (node (lf 117111747322053) (lf 7895981175048344272936) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 1044909887320309768) (lf 17114587351) (lf 17114587351)) (node (lf 3391797) (lf 1071939182068842518) (lf 3391797) (lf 3391797))) (node (node (lf 130304812884109) (lf 954865386523361338) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629957) (lf 9371783757939645825076) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 1062926485121433612) (lf 1957999) (lf 1957999)) (node (lf 3244399) (lf 137447141064740) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9346855575561) (lf 918823944382414872) (lf 129749620244522) (lf 9346855575561)) (node (lf 3825655849) (lf 5829855753602429288464) (lf 3825655849) (lf 3825655849)) (node (lf 121510330671253) (lf 3355754529) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204713140459) (lf 882783596853936142) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 101715094446217) (lf 1134996726899245086) (lf 8707809067571555745862) (lf 101715094446217)) (node (lf 4228341815) (lf 7527091322972686172188) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356819) (lf 666607514997129224) (lf 138003676356819) (lf 138003676356819)) (node (lf 3457297) (lf 7305793440084505690132) (lf 3457297) (lf 3457297))) (node (node (lf 270365) (lf 954870335063883822) (lf 270365) (lf 270365)) (node (lf 48933166964805) (lf 8043699242826365239336) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827037) (lf 8781532959386884407304) (lf 1827037) (lf 1827037)) (node (lf 3178821) (lf 1071941381091803162) (lf 3178821) (lf 3178821))) (node (node (lf 61026049777679) (lf 963880284506996808) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465414) (lf 9298239977124063477814) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144045712696787118) (lf 1071933684510441484) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3539321) (lf 891820483057057828) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 109962438246537) (lf 878287698908119056) (lf 1126029657402867748) (lf 109962438246537)) (node (lf 11879702701) (lf 1135019269370642508) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 630578723279699976) (lf 7583965263) (lf 7583965263)) (node (lf 9445818464107209818288) (lf 8707908114877520871436) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7674638256168252833928) (lf 819744752848519196) (lf 1071972167417741354) (lf 7674638256168252833928)) (node (lf 1531963) (lf 7600896307069098344464) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 17247584306) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599005) (lf 8707754993589701623822) (lf 16980599005) (lf 16980599005))) (node (node (lf 119859250970779) (lf 954870334661230632) (lf 119859250970779) (lf 119859250970779)) (node (lf 516153) (lf 9372080982320913285148) (lf 516153) (lf 516153)) (node (lf 8389369885) (lf 8559982879317617229832) (lf 8389369885) (lf 8389369885)) (node (lf 3490077) (lf 82466190950422) (lf 3490077) (lf 3490077))) (node (node (lf 57727112241189) (lf 954870335466537012) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 9371765739143089799212) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803241) (lf 8781289767206029213708) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359055) (lf 7748515301152875118618) (lf 3359055) (lf 3359055)))) (node (node (node (lf 42333143965709) (lf 927848735286345744) (lf 130849266090022) (lf 42333143965709)) (node (lf 31339638579237) (lf 1080980469741125716) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027399313) (lf 78068144414734) (lf 14027399313) (lf 14027399313)) (node (lf 17114800311) (lf 9224047654872394416142) (lf 17114800311) (lf 17114800311))) (node (node (lf 116560313417877) (lf 1134996726765027356) (lf 1044943972181000242) (lf 116560313417877)) (node (lf 138001528610971) (lf 7895963151853741735960) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973286937) (lf 5460866824533992112136) (lf 5973286937) (lf 5973286937)) (node (lf 140204578824383) (lf 693635709294297108) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 6936696433977169445004) (lf 837764099630121004) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548449) (lf 7896017198347805163550) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 891787497707978760) (lf 6376087583) (lf 6376087583)) (node (lf 3260711) (lf 1071939182068580374) (lf 3260711) (lf 3260711))) (node (node (lf 59926672416811) (lf 963870386754863158) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 7379508373079091216430) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639371844329504812) (lf 693631313395269644) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3318163) (lf 9224317877447106904090) (lf 3318163) (lf 3318163)))) (node (node (node (lf 43433863553039) (lf 756694357796782104) (lf 1126015363751493670) (lf 43433863553039)) (node (lf 34638307680295) (lf 1117012565295038554) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544200349672429731860) (lf 2550431777) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712016089) (lf 1044913185855143950) (lf 16712016089) (lf 16712016089))) (node (node (lf 117659959279767) (lf 900827138461597726) (lf 1126007667170033732) (lf 117659959279767)) (node (lf 12685107381) (lf 6641602571436743295004) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978123) (lf 7231763262812585050120) (lf 67626206978123) (lf 67626206978123)) (node (lf 3416479) (lf 1044916484390043668) (lf 3416479) (lf 3416479))) (node (node (lf 122606218076303) (lf 1135014320024813612) (lf 122606218076303) (lf 122606218076303)) (node (lf 116561924366530) (lf 8043564134837543878696) (lf 116561924366530) (lf 116561924366530)) (node (lf 17114587295) (lf 882780298319118344) (lf 17114587295) (lf 17114587295)) (node (lf 3359035) (lf 8781713111068560949270) (lf 3359035) (lf 3359035))) (node (node (lf 1062952877965025420) (lf 1080966176089964602) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1062970472298815684) (lf 8043699249423435006004) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 69826438094895) (lf 76969169698828) (lf 69826438094895) (lf 69826438094895)) (node (lf 3441009) (lf 4966400036) (lf 3441009) (lf 3441009)))) (node (node (node (lf 82209907429036952849072136) (lf 963859940656201752) (lf 107757106135082) (lf 82209907429036952849072136)) (node (lf 3825639449) (lf 7600743184681767469072) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 3355787297) (lf 1761367) (lf 1761367)) (node (lf 139105067032763) (lf 1044913185855193102) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 7969822190145161576596) (lf 878296496611885096) (lf 8781695123058330501190) (lf 7969822190145161576596)) (node (lf 4228309039) (lf 7527109337371195686940) (lf 4228309039) (lf 4228309039)) (node (lf 1126021967399051474) (lf 8781316786604770230280) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3277077) (lf 8707745989688981749780) (lf 3277077) (lf 3277077))) (node (node (lf 1319069) (lf 981891932828155950) (lf 1319069) (lf 1319069)) (node (lf 48933166964745) (lf 8043735271623384268840) (lf 48933166964745) (lf 48933166964745)) (node (lf 1810641) (lf 945830694042025992) (lf 1810641) (lf 1810641)) (node (lf 3293509) (lf 891797393312661530) (lf 3293509) (lf 3293509))) (node (node (lf 131404458745999) (lf 1080973874818842696) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967751) (lf 9371846811632964010042) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991999184944) (lf 1044912086343630860) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3391869) (lf 1062957271447273508) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p46301 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5c60be817082db05f40b646218dae188230fc6d70c3d187636b861c8c371b5c30d444f8696113a226c34b08991b46367911486b30d1c1ac437186920dc21b7c34906dd11461a5845088a70d2c22941038302040a07ec18101f903fe0c080fe82d705f40b5416f82fa05ba363c6d10d8d1aae36986aa8753060c1d451b9868e46e28b5c1812401458e17691628e8b1fc43a24773865e15d48b587728ed31da4197522f865e1dd43b9522d82ae01b2915c40906e5105e0418050882307dc0fa9024840f105c2bd8410840b081419a82068e9b20343a652298f0a1cba8d5d1ab06c9489e12c847f242d1ec63d187e30f6148960d081928f0f0da42f087d70f0d488e36a81948faf1fa43eb522188fa18ca90fc15701bd48760ab811ea437005c036521982ae01ca90bd1210329303623f836898170de41a84bab981a2eac2db8c0aa3cb05dc052828301d51c568f28714a42b001c10a803d23ad160e367821b0b2a18120a3c5830afa0ba40a352138452026a1d4c441046202721d3c3a70b020ea2908c2f10d55483e21b85230b09180e3678602a41b06040698170a41710fc04d520984221802903c17f028d481616e8698a4071c84385520181aa0a348f651ff8aee15ec1f251fd898a15542188584a3f716b42fb51f98b3a167c00f51f7869e108c1e751f582ea106c03086f78aea1bdc0aa4385896e0d3c1c247bd82ee0b3c08681288e57054427687bd0e5547ce25a80c501cd47c60bb82d9007a04b28f7c6cb0a2e1a6a89fc34b227d47b626480fea3d7004c03551e983da44ba8f3c737032546d68da835283530a140d446fb8df647963ba87928e5b029428c872ca3c71f9437cc7cb0df1478610e842d00f90f2e28783caa3bf06f402a51dd8a3e47248ec869a8caf05e414384c101ce473c32b51db8a3e0b7434d812923b3201c38fc7cb0e3d44661a491188dcf1b9c39551598b260a14896d12d0c092a2e8ac8a8b00862a5a8acc03f00822baa38cc4b902ee0a1c05280eb0e3204a23ffc2dd0a3e1a5c8ac87fe8e5b05e4396470f8fe21c3a3b6c76d065d475e0bc80eb0102475638787f10de91d6e406875aa3a72da409551d1850e194c07591cf8fea1c4e3e58712a39b084430251cb81aa450a8e4c2dd0259471e2ba807d0dc61f1a37bc7210f811b8e37186f68f7b1b9c3de51c58fb61c864068720a33346643d4435f868e0d7a396c0eb0e3204b236cc6d90e5a061a8e1c0ed01b947062d281b0a37f02dc31951bd8aea195c8b487c4a37745341a851b9873a0d6a8cdc355229b466c0c4512b8dce1bea3a4c2170b6e0b6c0e9860522561d223f7c17722991b86197876d0dc21fbc32951b786a246d68cd8186a36702dc12b47198e32200438647e18dc61f828d8c7f30f231f8c3c851af8f1e1fc43ef47478dce1d1a8d6c36723570d4c8d4c7770f05469e10e842d0c09469616b869aa3470b7428f86570d3646863f6919f90021ffa1a1c3550f020d0c0c5519da246064a8cdc7350eff1efc3bf51998fe2200a8cbc6e70e29465689887eca327003c3a1c7390dd31fe437447378e861cdc1b35191893e0dca8c7c6d10ab616128c6c227035d2c1658282d1059a2ba2582cae105b62c128c5c32f0caa45a43b6437386920dca8bac43722e946265b4812c8f9315d43e48462a2e715d48b986b2a30f15d489a917390161f023abc17f0a4e45ca36fc6df0eae09428c2d15b226d460e0bf82e306160d128c0c31304e145fe2278500a2fb0d048bdc333040145e602f805d155d45de10f81dea2eb0d5c1d251738a9e16128b8c3570a520f82311c6d70c452b16290852306bd2ace559805b15891dae3b5832ea2df128c1d5435d868e0d728add15b065d45b61a48000959b1b243668acca2d71b9c3e64b858d921b345c251698dc21fba5b4c5750e3220043e14b5d96d20c1c5ae51678e0e04928b2c8010e91092e17b824aa2c705fc298804b02891f263e187a790021e9a372c6e50f9215d28b0c579081d1e763e5879ca2bf0cbc89a915b8ed2202e406880a8e0b1fec3825015a02a139c807424b859609d411a832f22b6092a8aec8010ead456e3ab88010ed5456636f87ed0ca5455e1598deaa2ab0c2c1888646a2a70acc83651518b5e17528a7c22705ce07628a6c12d04a21c6c3acc7f10eb1452e1738227068903ee0c080fa82d305f40b447898b5e1632383c71f065e1b943b846db990a32041a240cd819a1c1c36d878906cd452618582c0a28b02e48a280bea28f0d2c2348450a28b133c8a141018302134c0805143830204028a0c3471c0d44ce16e91328d6f1b242a186b6a27f11b4228513d8d72192a89dc6b90bed1d7e406875ea27316c42c643cb875e0f2a1b6c34906d944de36485470d6d44d636486b6a2671b2c28f832f025a1dac898c8010e3144be3678603225b0cbc3f087e30edd1cfe130873ea25720043ee473f81961c1c36d873f03251eae40687aaa2531f6c3cfc80d0f3d449e39f87d90e0d1b5636a83648f171efc3c5512583220624891d11d0e711b7636e8742a2431d0c1b487378dba1e3236ac78b0f7e1d021a1c6dd0e6d0ce636a86d106860ce43228647094209c288fc123015d44763fc872c8ea31f643a847778ff21dda88dc3bd06a91e163fd8784a233127c229473b8ff61cea88bc3ef06d14456214821b0b2a180a1b5c36b0745) (q (ReplayFast.packedGroup 6 0x15542295327898a47f2992c3e10ba54c8e18a80d7264315640b8531f8aba157c2fb531d844e0b841a2531b85860462928c19d0322494439c4c818c52320298cd317086618842068207046215740355317886617ac11286208fa70de42cc83650f161f4a98ac43d0c354c4e2ac816a8e13033c1b487090f194c4635c8644a61f0c3c2a9811702d94c361768142a61717bc03385f0a6131284227530785ee09d43b553058a3e010c2dd93038256476434c530181a203fa97fc2810ca54bf610b8600824f00fc09352fb85de173435552f989aa0a6c08152f78462027a97ac4c509a60372979c4d501fd4bc61ed835aa4eb181c93a92ef863617ba93ac6070be54976291852908a10ce619c9274992f0ce464b525386724972908c3392421483e19c9252a4170ce490551fd8672483a8c1c33923f91d5e19c87568f670ce43d94ec18672460a2c2c3390b090d1619c8344858f0ac415a8ec0858b0b1419882c6a5db03d496d514da29a0d4a975c4a906e54ba649789290b6e23f28b9c54b061245ca973c3090d694b962a583090ee54b8e40586b4a5c313f408d52df8896140296ec5890d0e045c34452db81060072573c5b515cd4b4e9698128a5b304ac8d392d78dc61c7296ac2dd0a3e04ac969c71f100e1a5a968c28709824b3e32a92cd8c064b2e3f087f2a59311fc12c91e6a58f096432346fb8df60e1a962d1690f854b0e0978054a58308f495fc12f017d2ffe3e785be97fb06748f34bfb97fa2fec2ec8bfea57b001c8eb52bb88fe0d9a95cc4a906e14ade18486b2a3a70b7401f91d2a56b05dc16c804323a54ace0a886e70ae932e63718726993f067c0c84c938362007a642c44b09fd0ce619c8c85192618a401a8c9e99274acc65c4c85992618a464252b3806a324a958c19f03254abe0fb8190a55b24a449985db12014aae4c585d913014aa68cf87c0a54f45d48f191a6a54b202c89a46ef8dde1e32951c7e110254a863cb83cea53f0de494ec35123520d9294dc5ad0bdd4a66403869aa52f05040a282e901794a5629682e302894a4e2908504a523089430f528f863205ba946c019052e040a945c4fd08a14a26039806d250f088c04f52858ab61032941d19f0ed54a0618782c0a4ff1154227527d89fa114a93dc2c10d1d49e616f82c0a4ef0d2c000527585ce087c1a24e8787fa44a43014c979d0e325c0ff8344a4e718c434652718872188a6fdc3c1077a37ea937c4cf01fd49b6115861ea4d717e42cc526986f6347a933c43306dd49968ad86b4a4c717cc930c23100dd497e1ce835ca4bb127c8c8837108620dc4229839124a5495e92b804ea4b70ffc92cc38d06dd495e17681daa4ab11a41ae472b8a7e1caa929c4f109ee1612928d11d2479493e042804ca49b094c31c524b8872187a924c4330c3d491e3c58366a48b17ec2cc524385e21a32920c223040548fe1c5836ea47b06740c3523b8e520cba91cd169102148de3d187c4a46b1d843b55233a33e1f72918c0ed004147368e686b4a42b0e0c68d5211a4164842909c15700d5482e15e920aa42316c4347868d0d7e1a841a2520d88760272905c2bf0689482626a80bca40b14cc1789206a3ef1fb48cf869687b30f641af51f5838a47928f9c37b06cd47960d18186a3bb1a7c34651db8ef61f3c2e051d1860a47d28e6c6e5102916f634885f90b794726097811ca34b18048d1c7e10f89462623d835e8e5705d43955159843645628c0c1772311459e0bb9166a2f310ac90a47ff8d961ffa8a5c17723b91fbe16a87eea2671b2c8d14ab38d9a4742406c28b23011cb625d872c8e33146438c480182ee476a3a4c6cb0e911fee8bc8ab28ff305dc89947f1897647923f4c6cf2411195e3668656870b108c1c247e382f247ca3ecc51523ed1f5636592048fa31b348d247cb8d9e47323dfc17723911ece148914a8eeb0a2c13846558d9a1952328c6cd0ca1193e366864e825705dc095412982ee04a2092c1770249049e0bb8126825b05dc09646b38d921aca35ac6c90d691abe36486ae8d631b24358407982f601e203dc17b00f5194e36686528d2b1b2c34a408182f6020203ec17b00f917fe36785fe8bfb1b3c2fe46058d9e1812075c17901d503960bc80e481cf05e407340e982f203a234bc6cb0d2d1a6e365869a8d271b2c34946998d961a62300c6cf0c011d963ba87648ecf1f2c3d947298f961ca2384c7670e111c0e3b387028ddf1d9c37747018f7e1c02376c7bf0dd91e8e3f187a28f371f8c3cd474f8fc61d3a3a5c7e30e951ebe3f887ae8f531fc43d4478f8fe21e3a3aec7f10eb91ee640087b88f2f20043cb476190021d823dbc80d0f6d1bfe3ec86fe8f9f1fa43ea47cd8ff61f42375c7fb0dd51f1e3fc87ce8aeb1f342ba47c58f8e15d23e1c7c50ae91f063e185748ee31f042ba432f8ee20cba3b7c76f065d48061a38000829f05d40a7415182ea05420a9c17502a505360ba814c80ff05ec03f415582ea05522c1c4290b0547be2ac920c8da71b4c90841838306484a8f6c183241506060c091eca2ef0b848bb51e185ae47ba8d3c17b23c11ef628987bca2eb1b3c8d34ac5868e2b128b8c4cb22e94456148918c8daf10dc8b8409f8306027a04cc1830131025e0c18096813b060c04e414382fe050a1adc34706b5026e0c1809a828305fc0a0413f82fe04fa0a2c17f0289) (ReplayFast.packedGroup 6 0x41c2a3cc035210151de01a906ca8eb00d47c154739e8244f479f438987121e3c3cc54718c524202a37c62921b551b62a09388a8d705dc0bc80aaa8d34e44a33d1cf01d151968b49390a8c71ea422f54618c52401aa2fc6291dd151763148fe09d7b3af40128da2a8b715740b64c0d87d63032a2cd2b1033e1ce488e9448a6ff067c9bf4337833e0cdc64f544fa89e1a62a2bc01b23da0082a2ac22b0c45465e8cb8808a8a71b443f3c1a70e8e1f9aa28d02d039e3772a27c7fd0f6e13baa26c4cb099e4b6aa25c627203551261228188a88f196c3225445a33a0622a21c6910b8151061228eeca17300ac7c6478787ea1e1a844d0891f4e0abc85c543f85121922958c261256150f6041804c9f2b00ac7ca543b892a4c42a1cc379286f18a46b2529d86f64a72a1ac3791a6150ce3138d4aa8633594a17c6271b2150b632d84d6a8573fc40d08fcc9a6f189c69b54298cf219129ffc01b06ea065c8db45bfa7fe16faa13c45b048a466a62ccc590159509622d9418a8470dec1b24bffa82a006a3bdcbff0ef550861bd91aaa78317849e08c9ea83f088c1a2541d8cba191a763cec700623bbaa0dc31902d950661a991a9282f12141b351ad88b612141bc91aca82b03ec07f84d3003d504e261847ca82315dc2be84aaa81f0134028853102850f761ee8584a527153c949540d806a00cc721540b825e02eaa04c3bd19d1501e115823100a14836026920d00a9501617381daa8070a4c2649142a7f30ba417393f9067a0ba4173809d009950063768734a5cb05d497245c1831617049ffc7cf0e614ff608a93f2a7f70c6c32353f980aa10ec02653f786160d129fac38f00394fce1718142a63705c498d53f1863217da9f7c55302d54fb67238e4d07de39129f5ce331c620abc71553e9809e0bb402853e787de3a9a9f2c31902e14f8e111809ca7c30b8402953df86361b1a9eec6e70fed4f6e0eb81d506894f662648020a7af1ae432353d583e2327a9e9c39109260dc29e8c37906cd4f3e0708010a79b067c1bc914ca797096432453c98cbe19129e3c37b033a45329dcc22504014b9636492e4a70705e49c153a989764ea28d1c6cf234544b60bd912ca34b05ec8d2518b82f2462a9c7c17b271d45ce0ba9172a56b147495a51598d9a45629dbc2f7277146f60bc91bca6eb10749ba535582f64d52983c2cb260d45e625f9178a2970b748a54ab382f22aca284c21d0a114e7e10893b6824f1474093530585b64c12400c6cb10010f2e20d83caa6cb10b49cf53018a3e4d920dac47b06b906ce0da83410365314e2d88c52a4eb0a3498045ad8b5a49d23eac51f0fa91efe28f87bea6ef0c549bb53598ab64d629a7c31d269d4bde22092f6a5e70a6c97952fb8a5e4bea946c4d325191b4e29986d2a78b181c2d353c3866a0d041384509885a01f48f1939e8a0f14242bb8506a7831f5c39e53bf897a164432a53bd843e08029ddc2110c054ee616582750edd4ede2ee86029d4b3a7475a83ef1d494ed611093b3862608029d8c341067a095a9d7c5510d8d4eb61438654a757467c9d153a9814a4e9e07584630f4e1c329d2d19f0d2944b610e842d22594e8e2888692a34710b48d191748ecb1d9440453a1893a114a9cfc21d0c014e768ec812aa73716b42c651a5843a10b48d253938d724e4a96bd2d701014e66288867309dd4e3e141938ea72f19642d253958cb2169a8c5c2870982462a9c9c5b10d1d4e4614384c10ca94b9e2a592e6a3ef47dc32a538f800a08649b480eaa71b48bc3fb938b89824d429c4c7c3270f1ebc24351bd8d9a0a1c26091bca70b1b8c3b75383818609e491d8154a703148c8ee530d8a4e4c329bfc1c3030d430e9b790c2a6fb15342554c7b852602d4615c4cf0205308e63d8c2b033e308a63dc19d034631ea9bdc52b05e202cc90353798a4e05129bbc0d70ab205b29bac4b10a8215d29b9c02101394dc6114809e88df11bc23a8584a6df0dc42188372a5c30b9c12b45f5830610d422085f4a2470bbc10f81d8a23f16bc34e868c996b148c1f24c9b8f9a1cba648c4330c4132360ee89469903070c88f818b18b31bfc399417d82fa320401a86291935314e35c85ee867f065c2d54337a246061a0bfc37b033a46da0bec17d02fe0cfc19b8c53191a00d462c8c90991b05f40bf833f066e32d462cd2e12635314e6298c8d00623162629c033006a314a9b6c6590c694dae09481510e421c5a9b4c70f0ed94d9e2a5830902a54d9616e8696a6c745a437a47778eee44741a980a703114cfe21a933ea5bf14842a692dea6c3055c90e8119072b149c90341e1872a0dba0eec1dd067a07829afc0210036131421f8584a6bb088411285a6a6b708742168602a6b30d242f384330819475614384c101d2475403f535780b60c140aa5355884e14543e1535387720eec3e15351850e194a9a7c55f02e14d3626584c306e14d2e99a92670c414d2699a8621268f110400f5345887e0272861c3ad06e13a2674490c307e60fd485d50c3a19a0fc48615343863a157c0b753418a4a1aaa744ce911d120fbc745533f8446019c04d533d8bde17dc99dc2250c454c9e2a69326a673156494753378a62481a99ac43d0c4142fe85f837b21654cce2948584a66312a406e43e7885e104a1f1c3e70afe0f8a997cdfb1bf94cb62ad86c6a657038c00853298a9e))) (q (ReplayFast.packedGroup 6 0x1dfc008835301c2115405e4743a44a06843a1932aa58f02e405e852d0289449626491caa1cb0e5c2d4505f8a4215442c2505b833a449280ac0b501fd401e7248ea309d63ac27cfcf9f1f4f3e9c27384e921bd3e9e87284eb21b53e7e7d38f9f09ca3e727b5d0071ede3dac2728f68a00f405427584e9200d415e24c84529eef41ac7bb84eb20b13dd682d905f1eea13ac82b505ba0b613a42728f72a0b7416c7bc52458b9649b288bc54f07cd40c6035945b00dd40a61659028a05f1104310502d8a660512815c531028940a613e8768a04b02c40a150238aba01940b550218462026a76bc6e9033a1ddc0084703862608941a2423b88d2113a057d021295e1c0c81380af09fa08ea63ac703015e31d481084f7295d31d60578ed70a4231d4810858508ca552a7b8c521098615342c24ed7a04218a4313902920624a2c9228f709bbb10d41b74d398c660bac12b4781aa8a0d723a9ca1d191a16dc50c4751a41218e2381d539205108ee0198f70815f4084aa7955b0e0640847e58589048a3b5c81880af0e021d4c3a8868f053e4b1c11d4751815e1bfc3998ed720623f2c81082451a72553c2c48781204e31d43a8829f24e6447c4cb902d075e0ef44cd818b2046156c2dc835b08de10f44d34751815e1bfc3be87331dae40c47e59021048a553c22a85890f02409caa1867b0c52062c81481bd08d21754811911b205902be76b90311f964084122954f08aa1c0c81380af2056377439787330f0a1d4411d862904b240a4229849d0c8e11fc81286b9222e40ba6eed54f1f96408412281210f023774318818b1f9616240de80550baa51426eeced720623f2c81082450e061e048138635132e1a7481683c11bb9550e2c49273131d40ae0908d39053e04348154ed78c4e408269cd021295e553c7e590212a9a3b5c12289a30c621e0450a8589204e31d4939868705be18a412b90290526550c148846708d21194440855726be249481185851a720ef4005902d13f2556621e85ceaa9b553caac90208e074084381954caaaf04ec29a47038f0240847e5862f0e06265c122955a8e0718bc38190212aae556e76b955988da552aaabd02718ea40847e5824513460ebc4cd954b08a6119c8c147038b121e048138c7520423f2c1ad90232aae131ca9c902908a244fc38184670c5618bc76b83bd048a40b44d185cf075e266c2aa84330b09555eaab90208f0340843c0955788a6552aaaac5ab0b4a08bc0d751b38c6a18cc32482e9051246caaa9c289051e18d2aa8c2c505860c3c08d502b823a3dc23c0d0210f024974aa54781876e4084aa8954b0e0740847e58451227e11542348ed7204609141aa919b0f02065c38180ad01c2008469c81a3001640ac4c9862f0b55554663a9021086e13142c28629093240a2aa7d0212a9b1144aa5c62920515526097811aaa8f155c347554586be4c9c228554385120a5432455418aa2114a8efc28b035d37760c591df1bb954fe14882950b5554f64c9899b06c62682999c35d06b6130c999553b8232154c08e55398c524082843d08703ee408aa9bc981126e16dc4c355358c4a3712a99c1ef03ee41e2a98c2b11a412ff61bd8bfca7070c049c151d18a9247429d4c5192751468e0bd91a2a34b1b3c8d2512d8d9e44b28b9c6c922e5452e365914aa81b00bca06539f883e4e7aa97c083003d54b60978118aa570ac482a41df844e0bbc0ef552985c20b02a93c69d0d0d53860cf919c87730ee4a7051518d3a4542a92c6070b49548e1d092ecaa430a4431c551f8d3a1742a4cd4992175547635e8688aa3718943148445219e533e01a94ceaa330de40cf91e6aa2f130c3245515a72e16ac21c9513845e187aa88c6590c65543e32f85aaaa1b139c84c50f589d243d2a85c69d0b9d54260199098aa0f00c4a82c0351f79540e3208638aa0308b404e54ff80420074a7ec22d036153ee34e863aa9f311f431d54f789822acaa7ac2b3215553ce3d58488a0b7139c82d519da33a061aa78c2890c6953be1149404a99f533c83945bf8b7e061a62ccc59031153b60ce94d9a33a5122a53d4a729b240daa53c629294d5296a5290c6a9d7155c36354e98cb2533431a852b08f9539e01780351ce9539633185a4a90f521c3225443847a510aa71c659272e16ac1179248a9c3116422b8772a9bf196432354dd805a393aa6dc03520e9536601a9020a9af44d4a6ac15529a71b9c40b54d18c52533e312907aa99b196431c54cb88f218ea884d1090c4e00d48635109806a4422a64d0a10c4e41caa63c6390c6a1a7c23e54ab806652aaa62c6271d75530e32c8644a98300d47c254bf85623de2a42c6490c8a52141b954bd855e0acc7f3548f8066523aa5dc02d1c8d52e601a8f62a96f12741b954b5895248aaa59c31b0bda4cb2a58c655236346c41c343dd87aa0f72995c38326555276019949ca48b00cc8134c9b99364912a57c627206152b620384010b0952ae0189090a9533dcc01a8f70a94f415c01a9028a94b00d483954a3866a076aa50c033006a3e1aa4fc4a3080a0dcaa4ec0312129526e31490baa93300d48375497804e36faa4ac02d20e1524e75085fb1d395246314948f806a3deaa46c083009d522e3638646a9130acc84754878c92521618b932ca9070e442488370a90306840c8547f846208bc00f547d861e05b2a3dcf910062) (q (ReplayFast.packedGroup 6 0x43ee138913ca1eb07bc49b4ac981462b2280ad20302992ba60ce919303251cde39b81948d0b1a142c64ae795ce2ba27d5c1ef066d3d9608d82c088ef11cc05d447188e211dc2c24cad8a66481a650c297030131c6266920898df313c07f4c69899a113a633d3410fa61aaa627c4c9099e113a61cc46d017d30de2679014985f0d7c1d1436b898a0daa5d0c22d013d2cfe7358e7107de39a259ec6212736188a59dc2b516730ac47b24b35898614ac2c24b3386660cc412b4b31862a03740b54b2f8a8e1b2410e85d922bd2cb616c82cf17412c9e06e816c964b0a4c05880fe849f09d411a824e94fb0d6c23e4a798166060237dc4bd0012165c37d807e91a323447d490f521dd234646890fb09d63eaa468c4e709ca3eca466c3af0a1e1f0442cc7b909dd15ce0fd874f102644d21c3c363070d0cb61b183fc864715cc19683230ad217643018705a5461ad20b9c28d04e100ae0158173164e05d40bb888d111600020ddc315164905ce0bb81790056215c42c8000827f1a7431a4137867609c2015c137062a04fc174817305120d140dd88c9045200aca2d8b2d14f106ee015813728b60c54174817305120d14596817902f6449400d8221166104fe5968705026e0c540dd88cd11a204fc0ab827091a32334596817902f60b8c4688b2f165a04dc53e802a919b2cbc596802b02f22ccc19e82e311992cce09b81bb165e2cb43828315005605e40b98b33068a21c443282230442006a0ddcb2f165a1c1409b802b06820cec1459457166606ea09fd2c7027d2cce088954a837706ec53ec06314f305e443441bb82f205ec53c81bb14f92cc653d8a79036e29f2597cb2d0e0a04dc18a817305da44941a081d8965b04dc593c315164d069e0d387478e8e1fda595c587068e17442ea853108720f82594cb3518de070c61c4705826e0c543828b27851a2c9606882708e0b05e40bd87050106234640d881900011c1609b870528b60114047802b02f223369d9886990e22196432800110c606dc433486590ca06dc434487190de21c40004705826e0c54015817902e605ec650801b14f24ed453d81b728b629f209bc17502f204dc382485d844e076209bd1a1026e02cc42e8133025e313c00a802b185e06d455848c98626507a09bc8d1240a2344464813702ea14b446641379192468400a88d110ba0d740ba8137119b23349034ab188760f8209bd16b0a62149c09b844d15622c8611481d8956305d45978b2916562cc46568b2c91930a34a3591a1002a004c468916b005605d459082e311922cec59f8b39036e2ccc99f8b3d06da2ac2590d1a111a200ac90393370a5a30ba464c2e302ea55841718b35036e2324590818518de31c42d78635164718fc3444b2182ea2c8c5908b27267e0db45928ab186c630dc0e18c68919305d41588c63030a231c464800091b7111c27648d182f605d4558885d051a319caae8135005605cc0ba808f1d820d14189945111b606dc468545182ea00ac0009561036e233a633c17b02ea0114558485d90ba313a466c2ed1199313e0ba88cd23422abe1768229008a0762556c2ed03b12176556885d0106468242ecaad005621746278141016646840458015155e30ba627c5310a5a2174015817b02ea2ac4617c175002a0d646178c33189e0d3c47088e30001313e47488e7000130ce46e88df000121760ba81790e0b21743824c2f9866070c6334b35838a0724617425190061d641284aaf8a6205041f080b306b92ab65578aad2342004c59a80b1005605d44668c4f1192514446a4c4f82ea2abc55691a1166a233400980b101da0a34015800111a6231c9e181851d82313c63182af2ac12cd6557802b2abe2cd2ab0c8d911b60002aafc1b92abb05d44664b35955e05d459a88cd919623340004b35a3425574556808f2abe0cc41468ec1005605d410081bb1669557e146817302ea0d1418988d1119e0002aaec13f02820cf42bf809aa8a306140188c4e955f2abc8d0c17b02ea2ac6411882100012ab60bc817b02ea29dc5568aaf85da0114aa6857f02892ab60bd817502f229dc0158aad28a22ac40db91a1155d556e1118200aa9f0b8c160554d808a060aaa5c13f252a02f2815c0472055468611193b29943006c145912498db0d8ca584c4b98da312c1228ca08fa31f448d08654aa8b10ec023853107c9550e369863aaa731b1c322502188824082656c34f088e32b2a81c2eb0c6552be299863aa8d70ba412b512585da0d141139124a8b70444a28c2e322914496114801a805700ac64780cb8c5231fa015cc7f0056032c8928c4908da540c2275125848a3182065c25918fe032c6248627192a11b49459450819705e40ba80ca805731fc0bc817504b208f40158c4901974494626946b01961bf2892d12528a331448e5c033191544963138c95094249f2015c46d18fe00ac9458627192900ae1a5817702f6314489280b1004a00ac0008c31187e020c40e5125a24a11b405d5125869602dc8929377089d44960bc81750e0b216c00040cb8e0a032a3f4c2e9240d1f4e23384508f1b0a3489246dd851a472a2cdc19f06f24a7c3e9945106ca46ac21287830f1a44743e386dd0312166c0c9819105a609ec25c803b0e961fcc329474b842e1d2c3f081d103e21fa2a28d29f0b721f4a9fbc30502a54cae14493f6a44b07c40c840118dda) (ReplayFast.packedGroup 6 0x22ec1ba80090b2a007c2d48d450dba063444f47998456172ca0243ad958a0eb42988523116d0eb617380390c660a5412b80a10e02142c2c4835f1ffe04ec707804f017622bc45385b30b9e0eb43cc88a2958b0b9c01c8633052a095c05087010a16162409080bb2aca29845228523158a28747ff8e0f009e16cc2e783ad14061e6625b834f0fb2118c3d48798875b15fc2be80150b3a0eb27ffc5891ffe0772ab2c1210e020b9c2bb914b0f7e16cc38e871f03ba501437188071c1e0cd4114821f04564c04291884912fa296c33491a70586015c02d811d02de23ba380c2e70aee142c2c48037229e077459081d90b660cd410493b1043e08ac05086a50b9e14c429183d7015a1c0452d8a61109225f416e8801085a1a6c082880505821f849c086010bae176c3638a628e030b9c01b914f164207742d981d9066a082410f822b0d4a16242e785310a460f5c056817700724ec405d925d0c660284285810b100224bc5228851130e29a421686cf0e02272c0c69565023a0b0c34394632adb18f452954638a72111c25794630f85559692e858905824e047ba4701930e21449e180d501a2294c035811b11ee111c02d8e48815b15fc2be8577116e22fc447881d112e22ec86e842d2746201437187e10c02160c3e585d70bba228c2c788ab075a104c001805700fd00e62c485290a561c0401c8037015a07741738fff8b9e08ac0ec4039807214843e9852d0a5614a42c48fff0baa173c23c862f25c20b9c115833304e60a44149828903b2013cab288b7117e215c45e90dd2ada4e8aabec00301d155962bf85770a1616240bb957b2afa28745308a6f0d9a1304abf82c10586041408d86692aca1a1aabfc9cb125e29840bb850b0b12477408e89e502163dac7ba82cf05ee04ac0cc8706aafb142c16e869b1006201c8b4871f0256042c9c58a5eaaf7220444382dd0d36201c38f812b020a04341608870807314b429485b3007255e670781dcaacb4cfc9a88a30a9df19a43398f6b1eea0674486535180ca179c209533f8a76106c46650dd8cd219cc16188a0a08f17ac1014fff8a5a14a46408e0f809e53bc02a4c818a421f4cab447018afe15dc23740ad990214b44498529128e00fc41480390a4225542c4852b0baa015405683bf075e411c842894b267e24dc0f78e9700ca232c08d81091f4502b62c4852b0a52175401c8c81128e3ffc22a823d21ba062c39a87010efe0d4c2c4852b0a52175401c852d1902224c4ae82dd08aa08f428584790c5e1a6c784895b100602b425e916926a100e62968c81112614ac4ae8529128e16242ea80550a4215fc2da895908f24ec4317956508ce187c01c957712ba16d44ac89550b120ef41d78e09129613942f386871c1d55de70a86291bf955d60e481cf1fc33f843148fd8aae718a46f555719ffe070c8cad095077e42127ffcfff077e402a6dfc669058532062c4852b0a52175429680550a42115411e847908ce36fc8ca82df23ba04746409571143a29844f28043021a370aab8d569008628544e9956f9ed619cc855c1c32155320608e88b7117e22847b586731e2242ac7128c811f8d46566df862f08f214ac296850b04ae0a4c8ca88bf117a215c16d869b2adb200c8b4938aa32b11e412b82911b7e4ec4233862f0b1214ac29485d50a5a0154290857f0a160b648ca95690086285450d956d122a163c2c986231431465650e80432ad136fe23c93b10c5e55942c4852b0a52175429680550afe142cab582d92ade287453780430b7229a4311858f1b7e0b7c12b833304e60a4c1608887020a130409591950ca936fe290852b14c214a450e84670a5a16248ee811d13ca3e7c08683bd1b7d55be294852b0a5a55ac16c84792762119c31785890baa0154290857f0a1616ec2db8a1514362864311858f2ada0b7c8ee811d13a63dac339810d039e3712ab6c257066609cc1498877098247dc33486730586274aab5c8bf0b76229aab4ce1d2acf18a470055658afe15dc237835f0a5e18caab1c7bd025224fc0829279861e49e2aafc0e90e261fd49c54c5f84e20c5c3224c218b1e00ac6118c5f03423082aaec2850b261952235c21d00fd03ee14980fa82fb11ac0be554b8c8617da9e9c15701b5449e08d82e30585127e8c89119093e494c9e9854f25264dbc2798584819f09840ca9127019d52b607680daa8b714cc1788142a8af15541ad842f26654a4e227929308a54e6e352863aa3870d2c3c450238aba019421a902302de0cd418a809d2736470aa28cfbf05623e4a9cdc435013a026c9cd8435081d2196432941f90e2195c4f14865a83221940db865712b54e6e076939b027611e405d541990ce195c4c253db937226ec000539b81da124c2c28ddd871e37749fa537186f650620bec17d089d4d7e890819093d710c421e8c528f0327a44f5858c82fb05f43c048c982fa2322999c17d266511c60be8470966b05f459a470382fa1c0a82fc17d20bd3dc60be8f70a65705f4995512582fa44921eec17d07b94c9e0be94aca63b05f49ed446f82fa11ba963c17d26bd4a8e0be9326a51305f498e433982fa0ce2929c17d24a548460be9210a41f05f4907520b82fa482a8fec17d23f9460e0be9182a31f05f48c747b382fa1eca2c2c17d0b090d160be8344a41308ac99a520380924dc28d0c15f2511457e06d828d0205)))) (q (q (ReplayFast.packedGroup 6 0x28405680550afe142c16c81290e2e1c84abc958114e623dc4c3936700ae016c04d8850ab0316ec4005579944223844b7936700ae016c04d8838aaef0b7c6d082c3066a0eb401c8133058a0414319829504ae02842c480ad0baa15fc4a3895d112620042da89592adf19643114da185be162405683ad0baa00e409985350afe19a434184f505820cd4187830d1b4225744498961119624dc98087fd10164b9c2eb85db0c3e25626d0c2df075a00e4099853509ea0b04186833505ea452427886690c660a5412b80bb0b1202b42ea805506be15fc6d095752ae2229c50e89b712de05dc16c87d507b21b2c1058809107248bc04f8277002624526d0c2df075a00e4099853509ea0b04187833505ea1a0c27886690c660a5412b80a10b1202b42ea80550afe142cab4956b05b204b438b871f1016201c6d09301143936862dc85bb14d229cc47b861f0a96175c35a4133875a00e43198295015a142c2c482e90a62149c12b80a1026604ec0588da105820b1418886869b4316242ea835f0d1a36844ed893f13a655e466695711c3213ac7124da188a216242ea835f1b422574ac195769b4316242ea845106be3684abb95812ae255bc50a4da185a22554431894d0ce612ec34b88030f523682ac1ca1d14c255c40e78f6aaaef37046ed9583143a29847cf83bd2aed560e2dd8673142956060e785bb1ed62852abfc177014215fc2bb850b013e03b4009827102da24944e088ef04260bdc13b8107065e1c7c094557993ca16ec4e9556d838a0ac46e54ded9bda0ef46f842a9855a0aa46f54ddb9bb607146fc50df928e0f1c1e0867121bd43b68769085056242d26e0ce251c020ac46fa4ccd9b6a3db2660d4511f052b167e38f6f038a3e2a1d6c5250a5e00e4228853305d602b411e857f0a1618b4352869f075a095c05080bb158a3334660811b061e0472660c33500aa0d7c1628f6b1eea3e7c6e08db519822284a9a810f1146222c596831506324376447889f031a225a660c2d9021a274c4f189d7008612e41a78cc1025937064a38893129a256c49f834f1b8133362858039015a0bac292852f0a6618b434f857f0d4a0eb412b80a101762b1402a835f08a20d14161811d1ed63dd47cf90dd2a6a3334aabc947069e2532a9ac8af069e229a86ec0390a4a1144297835f0d3e142c05682eb0a6618b42bf86a5075a095c05080bb158a0b0c08e8f9f1eea3dac1a28055047a15dc86e8893114236d4087888b02da453606880d30c914376666894d12b624fc6e0c4b90f7a3306660871a999b33340868db59b6a073c0e18f869b6b370c0e28dba99831ea48b48cc1229a3686224845e999b0b644e989e313ae010c25c812d0e361c748b48cc1121a08b411782211066277c4b484270b721d2a660c285033e1952562c95514be28ec50a88b705b212e40218177025a1c6c38e871f22d21ea43f08463069e27e456286cd05ea0cd4596892504260a141974b2d803206ba562c3450ca60a14492822d003208bc11088490366296c4be84270b1e16e43e543ad80aa0d7c2288333068209cc14882930512094c161811d075a25544408a3b142a22dc05280431b5a36c4396c3bd1b550eb602a8f6b1eea0eb444988bd111e215c44f88a10d9a084c0cf82f7059a462a1d6c35f1f3e1cb404f8003075a1e645628a1b10ee2cb44e9810d0e312b1602183bf078e218c0528f088f3325340218a0c875b0eb43cc89d7021a54d46e04799814a116c438810d1b811cb67ba8f6b00361e6441488391082206441282d900860674396479986be3e7c7ba8f6b07b20eb43cc89d710f62474086800519811e66052845b10be06746664701941a029443b43d9807a00fc4a343ad9b5a36d42758da0815b02b429785330d4a55e2056c2e7007218cc14a8257075a136405695571ffd02b6173857d0aee02b4a02836b87ba0762056c0ad02ee1e6401c82e70c660a5412b853101760edc1d680a10e0206f411e857f0afa15dc2858589066a0824114821f044e2b141ee90dd07b20dac00f9143257256045228a692afe1b3c216840d28c655b42f855818f7e1c7438f86e3100e4c043348673058624344ef89cf085a002404043d990a21efc38f8807260219a433982c310650dae01c870105ce18cc14a825701420eb43cc80ad0452087c1138ac50aee15f41ee90dd04120cd40bb8531076e136422881bd06d61efc38e871f0dc6201c98086690ce60b0c4ef811d085a53bc040436b80720f6411e857f0a16291453486cf085a518c529836b2aff261c53485890be628c4037805f0bba170473150dd87b205dc2858589229629145348851130e1b3c216946314a6559486e85f3146201bc02f85dd1d6d5596497885114d2280c00f85a9001216546c64ac5844e087c11481770a1607742d983d7229629145348851125e1b3c216946314a62b1486e8a03003e16a40048595199d43762bf836ba72a0daa562c98710a229a42c485f3146201bc02f85dd1b3d02b63cc8531075a1364173857d0aee2b142d983dd07ae453c59081d9066a082410f80ac958b14c43cc88bb117e1b2c01c88af05ce18cc14a825701760eb426c80a10afa142c0ee940507b2012419a821f044e207486e8897111e05ec216946311661b744519395112e20742bf858906d6190431e88ab00de227c343805f031a39ca36ec88f103a) (q (ReplayFast.packedGroup 6 0x1124072810b0396376c08e925d075a00e4319857713b6228401e88331b9237b2702cccd1b6a07247b14ded9ed6070c1544dc993b600dc2c484eb09d2048c084956126860c7403180650c7a18fc0b686c70be62c9c78380ed25ed1c3609981cd0a460ee422480e5023a497429a8dc9077204cc0e6852308920474072853524ba1c3483d86292141376e08e88c314c6279c08686730a69072e0858133039a148c22481cb0cde19b44ed41cb8772042c16d86cb01ca04cc0e685230892047492e83ad007218cc14a80ad0a161a5c3fe8809101614d40e58dc993b61fc40e18f6a839700dc319858905fa1c340578c951fce072c0e78dc9245e407c45b819b0ba200f449288490b3e53f26e4c2fd0a7a1aca386c1c3055e3fd2085c0e5026607342918449023a0ee41d688bf13ca2984086810b14e619d429acf8b03863dba085c3ad007229140e6852314c204cc224811d24ba279445f810d1982111c529863d0c65039609981cd0a46112408e925d075a00e431980e5117e29144f28a61021a330408584470cea294c31e8a7281cb04cc0e68523089200e429a80e513ae28ec0868673021514d609981cd0a46112408e83b924ba15f42bb88a1116e19cc085853507ba3dac38687f1aa1a4282386c2af038a4352085c133039a148c224811d077215f42bb8ac507ba3712072c3b905b6073429183ad007218cc285810b01ca1c34339866f11de298c17d8107025618f431f871714962704390854501920542386c3ad007218cc08580e507720b6c09981cd0a46112428589db11b219b429f810913ce04ac38b863d0c7e1eac4ec89b1088e0324257848685533e042728f8281cb042c09981cd0a46112408e83b9075a00e431982950afe15dc07280a104aa452c2d985b70e1a19cc3378a5b0552298a386c133039a148c224811d075a00e431982950afe15dc4ed89df0cda279c154d343063a54441a286c7267608c42f3806e81cb042c1dc82db026607342918449023a49741d680390c660a5405685770a164ec412b833102de05b40608dc901ca50f40d782a90e1a44c4095812d0fe2376a154c2a90ce6220470289248fe3043415982b51102029477142a993b621c448694ef0fe1039616d8ded0e361c7c072870f100e000c34d81af0b660aa43a68871121a381605284bb0506039a6f6c12b025a1d346edc0a510e1039616d871b0e3e1c3c403869b0b660aa43a68871014a12ec0724dc98aee04cc0e68523089204741d680390c660a5412b833102de0ee416d80ad0afa142c081943d1b9204ac154871f0b664a626e4c10b026607342918449023a49743a689db09d613a470a474d83f2455a085c3b905b604cc0e68523089204741d680390c660a54056857d0aee142c98088070e3e04ac09680a1014a095c198810b13b62204083810311de05bca1e85358ce237e21dcc1cd0a46497409983ad015a00e44ae894d077202b41d6895d0266224c16e81cd0a46255401c8633052a142c2c4866927021a1c98082df0622201c12b82c10e3e0284ab1811a87730ee449f844985be55421dcc95511260a7c0868673023a11247df41cd82660eb405680390b120d7c29a85d5077207344a3895d127e1d346e490df1b9243b41df909521960ac48874dc989ea37246e69195055e3e8c1df8fb89b9b42d41df90ca9b930f1c1e0907f21620abc7ce474d815a0eb40e6895d0266224c16e83b9127e00e44a689470b12175402a835f0c660a542bf857d0a161d3433486892602200c403878f0e3e04ac09681072af2028405288cb0b6a4ec443189590c46187c979810301a616742f3800312a2250c4a58dbd86c60e123a6c2dd0a1637046f68671020a04ac38f88070d2e0ac4997467183f238141578dc483f30ad41588dbc839b0ee42c480ad075a17540998055007214d41af81cd117e28744f2804303f219ae27881c51bd913c66e683bd1ba10aa66da8db883f33704abc84f5199907361dc8589015a0eb42ea813300aa55a44e981f9039a19c480f41cd83f20ee4ab48133114e142c01c83ad015a01542c485d50cd60b6c36586330afe16dc50c81cd07b220e4118956e839b274c6ed956d13a6376c15488a702ee02bc6e48deb039a0acc095871f065e18fc12d89b683f30ee4ab489d30266229c2858039075a02b402a85890baa14d433582db0c6615fc2be866909e213d498087fd100e1d3438f95870b6e2864aba812b025a041c050870111c24ec493a93430c46187c4db80570b3e175c2f482f7122a25bc10981b703f1561e666810711c24d0cabc83d91072018c4b781b72b0b4274ac1c62920ed55e670082af1be955a62c480ad075a17540998055007214d41af85bb2af213c4ab89568aaf316ec01c83ad026602b402a85890baa0ee41af8e252af2228402186271c0155e6ab88dc08cd7162434490ab0b76389433588c313ce010c6e04e25a03e389402188a0a157274c510866f203e376c0e781c91fcd407e6e090ab203d55de09582bb0392070c80f4da19c0213ce3138e248773162405683ad0baa04cc02a80390a6a0d7c16f8da1058a0b0c279811705ea0c44185830d2aee55e445f88af114e230c44f888b112e55ac36582db0a9605d410595711c1638046f38e191c3a096c1dc5579aaee0b7c6d082c3061a0c4419a83ad007204cc29a82c5022e0414319829504ae) (ReplayFast.packedGroup 6 0x15fc28588bf114e22dc34c87fd10061e7c8b487070c42175c2f485e7112e22ac3dec1ef18b91c1e3308651117904ce2c485cf0afe142c09988bf114e22dc36582d70d32467c38386070406225c0f881ed19461daa383c6212192179c1d788aa826716242e7817705aa04ac38f9131100e1f5450e8a610266181c2f390c9075e28c2099c203130e07c40f68ca50ed502b62c4892f111e0b5c09980ad075a0b84aa886690d0e1a64188880705821c7c082812a875b16242ea80551c0102b601b81c3015a23f20c1c2470a42042c01c85890d1a04740c18905125e223c4868925021a19cc7cc8133848a04ca0c1c521023a16243468529007206640cd81830baa01541d6818512ba224c49f895518aa043433982451f310eb64c78939038637020c1c19b0332148401c850b075a060c4d5889b131e0b743de82a70e0d060e1d685290a4206640cd8c5513ca22844ed89d305ae05dc365857f0a161a6c8a58801101200dc01f8109245e20ccab081ed0306018c4b44c558a4204742c4868d0a160b2c38382af056211e47644707823a162434682ab0e0e1b2c3de8c5b116d1ef636581770ed6467c89887d5056a04a2383c8bf14c205dc08687bd18aa1c1a1d6c5290a4206640cd83ad023a1624346803918ee26ac45f89e514c209140868f911f3213942338f9298ef066c0cc8521023a14a401c850b0d960ee40bb82dd18ee263c4d1810d0ce61f547cc8809054e48ba63bc6cb033e066c0cc82450d361ff440288090f3e1f8491781ed0556276c4e9896904ca4ef410f85d700ae17fc4ef904713aa317629d82ad88360ebc1fd42ab85560ab47cc43b98a42047401c889b114222dc1228673219e3e64273846721a50eb62c4868d0072142c17a83311ffe00dc1d683b90d96317444d88a1116e0b5c1228c5b8ce6329c62d4c5d8d96142c0bb82dd18b71dac3fcd19f0d350ee608e80390a1626ac45f89e514c20b541228177021a3154383812a875b04742c4868d00720eb44d588bf13ca298416a810d22ce31741588c54875b047401c850b0d961fe444d88a1116e0b5c3398699101248bc65382af18b5099610f8202826724bc4478ddb2296041415780370386243447e82e105820cd40ec410b807218ec01c810b120a24bc16b888f0afe15dc28585290a422454492869b100e1c7c0998245206e11bc233903320720efc273812a839b00e44cb89ab05ba142c33482bd260a1f5449c88071ffe1c7c01b812a8217042c0e682470a5214841328245006a40da132c0390a1616244d5889b13460b7434d88070e3e04ac01b81c312723ffc170868d131e04743398f78848f00e431d41cd821600e408281cd048a0abc44d898f024618ec16285890a521484343831105820b8402a85d51bcd073605080390a16162463c903d18ee18ec31a84670a52148481c90370baa173c273822b116e29844d182d50246091c051869b1bbe22043fe8809009e4bcc97c829b0eb60304041931d05ea48bc132820d1382072e9d9897c826704cc23c8ed8826711e4099410b8072042c76c863b0267119c3148edc821700e4072c479017d02b61708ffe807315f42bb8589007202b41d68633052a04cc0e6925d0a460ee407293810d0e0b7c188825705820d1405081050216072c6e481c51b1217441ee8615045e376c6f68de30c52377a6f6c19f1c3618a46ff4d8983960ee46e481c5021604cc0e685230b1203949c082df075a1a1c18880390c660a541a2925d015a3624ab380ad0266073492e858901ca4e0416f83ad007218cc14a85230d0e0c441a2810b039637241dc81c51b120b04082825701420134116808f1bb637b4314903c9bdb067401a8d829bb724bc400888e9b13417470e804d010a088c116808f1d5a36240f7819d120137260e5810b039a1624072938105be0eb401c8633052a148c3438311068a0ee492e8133015a15f42bb80af1bb637cc1ee804d213a08c4116808f1b9206746aa4ddb8b120eb40568ddb1bda1744ac14ded821607342c480e527020b7c1d680390c660a54291868706220d1409980ad04620134ab94ddb821655cc05781cb007204cc1d68633052a07342c480e527020b7c291868706220d141dc80ad009a08c4116808f1b9206743148d4c9b9324bc2db89288397073492e8fe1021607342c480e527020b7c1d680390c660a54291868706220d1492e8133015a15f42bb81cb1bb6374c1ee804d010a404c11882231b9239726edc6290396042c0e6858901ca4e0416f83ad007218cc14a85230d0e0c441a28133015a15f42bb8dcb07ba01340428ff30462088c72a8dc983de54da0e5c1cd24ba3722085c03902660eb43198295039a1624072938105be095c291868706220d1416083b924ba02b40e581c90386042c6e4cfd10c523f32085c1050142042c7f9870d8c52404a0e5c0a10c663f840578105039e5614085c5890d0e17441188225045e18fc86e803d10022142072c3b9039a148c09983ad007218cc14a85770b12112408e80e5006e042c36582db0396376c3868dc90ce622dc01e88491bda0acc15a8123020e3f6477188ef039e02ec9a1831d00ca018c83b86c72afe182c2f94ded839a148c01c810b0e1a37243398a3b026622dc0728449023a0ee492e8cc11bda16cc1eb880108b63df40e18f669bdb00dc7024dc98e1a04cc0e685230772))) (q (ReplayFast.packedGroup 6 0x47423c84671d860b1c7864c67815a16cc396813d048d1cb605681c50cca09142d9803903ba3234396895d0b6a2564652863b0b663234653834d18cd329e2d981dd0a5a224c646857f194e0f64414823125ee188c8dc8c6788f2319a653ce0708f636b2652c0ad0b6607740e28c8d0cca0914396895d0b6a256412080390a1631e431d85210a5a255444983af025a252c38f8807260219a4158866d127e25841888c778bce4cb2396c0ad007214ac299835f017e319c63c872c98cf36b41e38ef88ccb02b42d9803918ee319c332852f0a5614cc09e80bf03ba41c477a81c50e95319e6338c77015a16cc01c8ca5027a077483881c51271329601c8997015a16cc4d585b50b76269c49c822b03b60bb41708c811947148431d4c81931e226c4d5858913460474346810d0ce63e6263bc0ad0b66319c63b8c791bd607146468dfb08ea0d7a63cc5b3039e0f046464c7798ce02b42d98589027a091c290852d00aa013c11481db05c21a3423394ce98ab13ac62a413d8a66015402782ef0279319e01c8c5b8a5e0ee23a5c94d0152224a332c039077202b42d980390b1219943a5804f00aa08a40ed82e10c76119c29090c720e21a3408e90cf1f2213a462ac2b513b51d2e01c852d0c75199605685b3007215fc2bb863b08de41c48588dfd038a0f1c6464183809e04f611481da815b04f423c813d015a04ec0c1824508ce517a0c1c589027a14ac29480ad0276060c2ea85211dc6119c839862520f61a341708589027a148429580ad0276119c83980390c4a41ec3468687062218d429485d50b9e08ac29680af068a0a6414d86650e9641d40cf888e827b02b409d813d03061f2e01c939a8307510483b413d807252bc05f413b807216240c187cb017e04ec09e85310a663ffc4cb835f0baa46546fa47cb8072060c4ce863b0d4a1a7c29786a91dda319c1af909d08b642120c1c0390b1214a4295852d0a42265c44d80e5026624e42ea80550217010c6fa40e59346226c4d58589131e1a3408e810d0ce63e2a056c039015a14b4a5740ad807202b4072810b0c7502b605680e5021600e40c185290a421f2c099893900aa070c64047cb934626ac2c4898f0d1a047408686731f8d02b6072810b015a00e42c487cb0a52173c11786350532167c0d841338b120b84aa88687062204ca3e5c0e50216091a3dec4bb050e44ca34dc227039b0b840ec418381ca042c01c8589039a1a6c01c87cb0172039408580ad0afe15dc2c4863b0a52148431a846f05321ef402a804f044e076c0d782e10106477408e8183048a00b474747bd8f7a091462a47cb839a039408580ad007215fc2bb85890f9618ec23c846f0a52173c3fc8c559dfe3c246d881c3077e32323fcc29700aa013c11387d1802606ba3e5c0ad052e07342be80a1048a040c00980e5021600e42bf85770b1218ec23785290b9e013c3dece010386373464647a58b9607723a5c50b0b12028c054887b0a5214842ea957b006e3ffa0e6c0ad045e039408580390e9602b4072810b0072167c31a40e5815a00e4285889b01ca073445f87a50b1e167c2d088bd114612f438347a5815a03940e68039045e1d2e0d882990c691c5e05380ea8e0f0a043e840e5807216240e680e50d37173c1dcc5290c75039601c889b039a22fc16b88bb015a142c31d8529114e03942128331067a0cec0d8858f0e0e17f43e585d70406225a072c03901ca22ec45384250072226c0e688bf05ae02b428585890c7618d434d8521053220141dc868d0d0e0c44944834500aa224c11081c3112e1d2c6f343b98a42554408e83b90305073601c889b0a4a14ac2978451116e02fc457835f0d3e1a943549551023a3e7c0c1824508b64342056c039015a149429584510216226c44788b70d3e061413e889305de554408e88a11eea0b2c0cf81cd0cc222ec896881d04521a940ed466185de1724155c22b03b5073615382aa8217042c292869f039a0b94aa841cd807214ac05f869f0a4a047429585250d4a0732163c2c713b613ac2748f06839b060c12280a921aa3e5c15a89d683073b147848f1109d60b1c4ed410b8a5614bc1af8039017e1494228899d1346042c08e898f021a1a7c7cf945108b61a94762410b8a4a0b9434f9550815b00e428585890216091c2948521030602b44d5889b120a265c4d182dd02ee06640cd819d033e073433082c52aa2041408d82e10baa015449c81c31c3204ac1d7871d005a266c37180791b3a01944174661807226ac365850b0b1219a434386990622201440487e1245e07b44b282030bae17a42ff89a6839b00e444d8335067a5544099c2c1020a0732056c183048e148429485890216142c05681990336067c0c281330baa2574449894712aa1b2c16b81770e2e0c44330833d2aa20b0433481050d32201c404871f245e04ac0f6803f126e088c414471792aa25742c489610d0e19b416290d5020a0914400466185ae1b2c2bf850b062219842eb871712b217a42f38937129607bc0f6853b08360ebc91787a507f51c5e2eb82d70bfe1c1e3fc87dc8cc3187c1018959126e10940f891e8826715fc285858905c23ffcaa88037009e19a434382290622076c1a282c10b9e0414099824504821c1c095914b0e2e1c6c50e8a610f3e45a43de86210cc2194453747bd8bae17a42f389870f7a28c2383c5890b9e) (q (ReplayFast.packedGroup 6 0x5d48ad55698b121b042f755678436084c4ac556392e228ac2ed8a34aaa33a2411a813aaa1b28a48678e88aa0f03642ac80dca9fb26e40c68970a9df3c3443654cf8b120d04199806f00da080c2af85eea997128c1b954af9eea06747b5545f902a1ca49b3545d8bd2080aa28d1c502a9513e00d843f0041510630685a8a87b002c809896b088217744fe543590f2002c4f6542b90ce0014415539ba0c6068c7ea539980be2cfa9a8c86d1f32001421f8830a65f3c340c6800b000a25ac21f882aa60727149538830a5ef162430685f2a5a7162430685eea533209400d891910be242406c88c700da030c02e8cd4a4bb0b041618683020a19a499f8924a3d3246401c858506e6192c49083ab0d7615442af8911058624942298363023e23427a6c37b07023d328eec435086247664129195800e24428abc915125220942c4805111fa174c02085b919a144ce1228d309a073444681819f1a093cc60d18f30a21f112c31d50ed93da10fc41e50dfa85606740d1903aa1bb00244394ed39d96068476950d3876e16240de8185008216ec02885d51bad43464dc899b046a2752855c94721562872867c9c1134608d44ed4d2d833e34b285fc3af273142d60038824a10b357c1bc8d60a0f7067c69e83791a7d41d60cf8cf2a0bb34aca1a8d28a0733f34693503785660abc6ae5033923224441b18920a027001400588349a0334546878d0718aa34027fcc5570d0d3f467e88fdb1f993fd6165824e9fe712ec25f89f09fe302bc1588d4a9fd73f6c6af8d6106f235927edd0bf07020e0c8574fd19a4e3fac1c08ff09f9b34ec0cf8d649f7f125c2c24fb99202061449b4f999212002c4d94f9392960d8c4a84f839f0626fc06188ea9e9703641b7835b10da21cc43b887b10fe21e442d834f06c603247a54f83818a031c46b4f6f9e963d441c18d0c9ecf228c459836311553c4605380a3115d3c3642f818d10cd3c2649b8045112d3bfe449889b111e22dc0c28c5a9dbb0b3c16c82d517213b660c287ee9dab08bc01c84c9052e161430681b09d8b0544a6986b29d5b1b3c10d87689cbb15142a58a569cab02c412b4e25858a0c348934e1ba77217ba703c46d089d381601c837109264c9a700d3b11666080a6ffc4c3091e4a2c0b64dfb88ca113a6f6c9bf06c626ca6f1c2210401372e26584c5089d372601c837106de15541ff85849b83113c2a68450892f125c1b9854f08a536b62d181b29b4716840d94699884e146c03e8699233e1bca6c4c1ef03e2142269cc0390b16013c059812f22fd33360d9803900260a5c07a81b10b0a089c2178050994f06cc4824ca38152029c42b4c81886a013a3a5c74b12712cc61498d388fa7276c08495608f9710dc21c85a48e9b3b2c7688cf11da60e0c0d089108e1b0e9c295870d1a5234ac1bc86a88e1b14ac0d08fcf07061aa6500859313f914ae494892d0b22244223ac01d110a21cc42f85971a62002440c43b98772445431a43b98b5621445378a03125e00242cb8d30858f50140ed824785de18d209eca2f06c62802099cb3102dd03960af811b00e6046427d830d015b0b941614039827a1624072852b0a5204cc01c85d5015a11d41638fd9048e3fca163c0e508ce02b4a2e80e5027a11d423385890a5614a409980390baa02b43868247826600e40728529015a07244a383c707823fe209ec0e50a5204cc01c852d00aa02b46e584670c52374a09dc9e70bbe25a2099c0e50a421f4c09940398b120394296852b0a52148401c857f0aee142c0c182e12aa216cc2e78fff0cd21a1c01b804f06220b04082811b02764d4409e88ab117e229c1d7853b05ae513a09ec13b01ca14ac29480390a160b54095871d0e3e1e6c40387d5143a28c41d7841b079904ee072852d0a56148401c850b14c222dc16b930282671624072852d0a561484056811d0d1a0b1c4ed872d0cca3f641598f6281cb091c29284510a5e0d7c29980ad0d3e1f2c354813d2aa2077408e8f6b116e28544aa89db008619ac666874d1c4900e6056803919020ee409d80e50a6214b44cb835f1fb60ef47ef40e5990200e431d8c81077200e4290813301c9320605680390a4a14ac29989a308a21a7c3548c5b9ed6554408e43b980720ee431d4b3b9daa07246d1472d967619967fa94bd1edd0ee605680390b1214842968133131e320408e868d055e0ac47b74133807214b444d85290a4226ac2c483b90b6604cc2ea43b9807214b444d8529132e02b40c1893900aa16ec0218dd6830707741708182858f162408e868d1ed502b601c8589015a16cc33282c70e5a0ee40e2893903ba316c29085290a5a013c11481db05c2263c08e868d18cf0ac4a834c5b807218ec396c2c7015a16cc01c852f0a5604f44cb835f03ba24e40e7866a87730b1c01c872d0772265a396c039058e26ac05685b30b6a16ec4d389390456076c17682e119460392163c03918ce18ec23c8c670e5a316c1638665048a090405680390a1618ec23a84670a5a3b9477483bd0c4a00cc50e92d3114d32968ec812898cf316c1638665048a02b42d980390a5e14ac299813d017e31e46d34c5b858e1994122803918b614ac29980bf1dcd316e1638665048a00e4a658ee68e5b00e41dc42c78072316c01a80ad0b661cb409e8665048a162463385210a5a0154027822903b60b84346852d0a42) (ReplayFast.packedGroup 6 0x2fb45fa8b9f17e22f1c0db8a8b16df0ebc6f84aef80a62bbc5bc8b5b16de2d845458235036e37aa577c05316322bbc6028baf179608d40db81851fb12bbe13a8a8b15de06346ef8dc7179e08d40c28ba895df2e3c5778bcd030a02a43f74bcf9bc2371c1d78185176d2d960298b6517c22f9c5e78bc317ca2a2c0c683af1bc12dfe36482fd25c640a25bacb750a1e14545bf4b7596ee14345ba4c3f830a092a618c6c9215d171629785c50d55309633f934095f71314263952495ef15ec2c084aa903f302c8d493d08efb10e42c247339aa20d3469280af1aae06cc1d3819f0dff0de448846fd833e5112296c54f0aa601ca294c5af2a4d14863138d5c893f163c0578d250366067c48843b58c92191c18894ea876704bc05c4393842a4b5a1b4c04f261a01421b3c67f221d0d569d8932a831712ec9d340cd86660cec16140ab886210fc036403b8156032c647844f007632240658c8f019a062c055934d093e430a0c5c0ab007632240c5835506d9062e01580ab0196323c0c5803b1912582406f838f2232113c2a985210b090d5601d8c89015600ac0658c8f0316037c1a5855d2c0e00020c5cc4d18e6062cb008c3e831700ec64480ab06e600ec644835507264c9c6459603007632241aa8393071e02ac01580cb191e062c63f8627089a483c64a4355807632240558370831705dc29085290a5a2bdc1d98afa819b02ac065823b191d02ae01d8c8901961274647403b819a321c01d8c25001a11fc1b3400d82f200ec612817b019a321c1bd800d0dd61de493f403b8076322c8e58c510156032c647834b02f600a401783b5186230fc0418849000102ae0658c8f069605dc0bd8175191600a40178c31187e020c00088210226207201dc03b103e322a01dcc4918fe580461f80cd190e032c647817902ee318412280ab0dfa1bfc3c287330efa0d941b4960503160dd423f8197089e54bc22a8c3100760d5293fc0cb24fe323ab04c48f01ea037282bc0ed01b10d9e1bd8366819b032c647846901991bbe27c9056819b032c64780cd261231321b3c17902f60d9c377800c819b05e40ba835d06ea03340658c8f08fe113ab03c03906e24dbc97a8584a7c710d49f15605a89231fab01c26118fd207e0bb817b005e00cc0148c3f18a230c4041812f103e20740005601805e322a3a3c5b118a617dc11293b28353165c25e90d90e8e06a2affc48b0b0957f69898452abf715342824ce599ca18a466e55f98876174aafbd219181a487aafac4e909d64242a4bc0350062525a8b0c58122c157ce24e8453089e0dcc9b7854f0a424d342c255f1859608d49838761057157be10982d3065d32e603e8cb92b2557b634b919908bd57ae10a851f25ad4d1600a9344a6570b7c99551d38d96106c8e955e98a9e10bc2c24251a3c202a412855e78aaa4ccaa8bc4cd2a2d57961ed91b8a49b0cc419e82008ccf199c239924cabc712342c255e1823e046c1719336a7c7019c9f1517b844245ec0d755df845a025aa00d401001d57763d78810abb719741368648a4d30d6c1ae842f08e13eb67d6921586f249a27d6d2151f5957661cf801cabaf008400d843f074557561e381cf0b81574e08d9585023949fe93f8352a3770dec0ce91baaba312742508f4eab9f11b494555cda52e02eaae5c4c901755726045806cab8f0dcc9b7918eab8b153c207857f09fd4d161119344a6d706dc7f1468b863a4daa293d45b0286149c34555c38a861acaae0c7e305f61514062870b0e420542adfc0d102e156f6117828b068956be29e86c902ee0b3cad752d7a3e200f496b55bb845e167c59e55b98d7216c42f855b7a33e4c02135c277031a09aaadac42b2b2156ce20e832cab6301949a755af8cea49920d3c593034e55723f3c583001216543f355ad8a9601842ef94d6a8a30a5c0d75129a73e018418294509d0f107c74343fd883e17749cf912907f948e629e83030d6648e432a412b8a3e0b740954dc5860215240aa4dbb800e09e425f80e883f336ec0fc8dc4ab57173c89185d2a38b4d9c8e2935aab530c2c9444b3996723d8aad3c34b0aa213faad2c6cf0d9629aaad1c42b097e001c13f80a323ad568601f80a3197d567e9ad91e308d50cae37a86e30e1e1f1419580e8ab3b0a641a252a982ee147c95487d4ab3708bc2d093348f9312dc1a787c8ab330bc481551b18b2246c49df50d985021952857c543230d41f685790d9056241f2acbc33d06621b1c351861eab2b198c2c2559385f6054a7b6c5c70c3d36e61b184889b6b36d46dc8f6303923db2ac8c05b041e01fa58cd59116322c2c2868b0c9633143c28a8b18ab23146428e8513181d563e061827901d112e625c92feab1b111c29c9388ab17152437b5589820e151495a5587853613548a15355a6aa1e3c1c25585861e05c2749ce271d26116c2278e9aa7c303449b5c55f02d9480e21b8584a11b10ec9014fdd85c64f82196c541065937be2a280c926d511ae216846a9b9f373cac2908d039e37ba6e7d0051b9e07247ee5585838a070c708471784fe1c5aac1c4c90b0955fe053957b885609fc95e476b8166040a0e9c1850ed645940e95575885e1d5a94dc1f703e23a128fac2df061a0d12303c6072535326e0d18c9b23e955ce26884310b0955be0c68964a1bb404c86e8818aadb2224431885b0d920c0c89b82d30426))))) (q (q (q (ReplayFast.packedGroup 6 0x61455441a580a6069432d87670c9605e4070865d0e8a198401c85890c5616142278abd04120cf411282312786006c06d931f0aba056c2a9861b06e6516c29485b30b8e0eac77f8ff315722aec482891d104a248448a8a9512212af622780390b0a192c0bc80e10e8a19842c486230c422afc2d985c70d3a1a9ca4f831306160c541af8c2f0bee575c7f9854f0816047c9b9945b1dfe2ae455d88fd120a24744128921122a244410a8a909577404c54f476781c219743a286610072131c320862b0b0a14dc2aa84a30ab215346e08ab70a52171c353835f185e575c3b38621157e47ec18681ff023e4dcca2d8eff150e404c54f8ab9814602944ce4a8781c2476494c47678b8e05e4330833504120894118860b280e0b0c03992052a1a047c57788d118b63dd43648767120a2a1c48e8915122209fc1244767a0261714a7e83f519c9069602980390ece13549798585094e06923b3c0530cba1d14330886b10c6217c0c28ab9044a08c43b3801b10be00e432594ef0cb6348c2c2916f21b92ae6029886b0cba1d1442f827d0cc200e431085d715762ae4325886d0cb616142aa85592ada21e255cc8890c822ae42a1887e9577014c3b38a978072541c3b6c65b0b091d9e32081a48e8b08bc0d841a58c96198432e80390cb618ac2c28537157203041378abf046208940d2882f134226744d6886b12ca12bc93a830711a64d5cad6872513361ebc2a78487088e268a0d2cabf044a08bc1188209018200e42c285370cc206944b089331316215444482d3030a09f40bd927500d623ec182935700b61c8461e8768834b1b2455f822f04620cf410480c10072161429b82590cc22a5c7dc893712f224044ba882b10ce0b4c257827d02f649d408188cf0006007c1848375065e1db456087670e8a055424481a500ba488a54bc6c9157e08c419e8209018200e42c285370cc20c1c55d92750206000c015806b157a09f45608ac905a6061454b922f0e8a205c0d2913503e207dc7294ac991964d5c4144ac184fa1b24390872920522054af786b31b7e24fa55ec22f04620cf410488fd157a2094463872700b61b8c03f8079084e00dc01e8915266e223a55fc6230d4e0d1255ec231045e20949ab88c69577113c01c85850b12036c98f855d02b6154c310861b06e621e4a2d852911020cf411785c706be575c2ef8c5b1eee170c42f4ab98cba4bcc13893c310d6222443182f506260c5431081b10d920b4c433885b0bae217c1058175226a09f48ad4ab78b124cf430d4aab883a1b242a3879a95532a9482e838306f6400a553c213041a2e2238bc4bb0e2d2a966948ffd03423f3a550c18519e22a8458380a715552a860548ac8953f33f483a8cf0953b0d3c28a818a9533330c667819f19891f2621185150f912a5e36483070ed92a5654a8a9180822a4254ac51508462d6c55b86c90a86029c3e44a918a2a108cabf87d915821e5c36485430f812a0e5ab8abf16c62a0c5484a938d924992545c17915762af455c8abf069e0d8c6544a89896e12fc55e4299853206c23b9c6c9060e150c3b94a8796ba0c0c17f8b60950b007c0814249884612dc28a87c904921dca0e9c17b0a2a109c020879b150a12bc5ed82d303a52a16020842702f61f1437286e32bde01f45df805700be081c5ec479b8a2a12dc3e2879b0fb12a0e020957e8fdf0de468546b7833a067c6ab45e583e207dc71845c58b864e6c6a445c3833a067c6c745739d123f6c86f8b7080a7014c34e91390c35113618186b684cf577424340538c5a18ac59e95bb0b1a0cd4104833d0456089411885c30b8a186c36993410bae178c2f28053089a1b24133857317162e4c5718b53175a0c1c0bb82d504fa46122b9cb190fde0b0c2b98a848fdf2c645868bdf16ee303c3f78aa48ae715cc5414a8597a22dac6018aff0fde2a722b9c6c905fa19d489b880f101644c43b08a8715b215cc5784a8396e62c245ee8c0104fa0bf4ad7426780a62c641618267150a2a0c1d78a89153e2f4c6038b0115262db2544c3af0a7a1b2417e8675226a203c40591310ec22a1c545857315e52a1e166810d2aed2a0e5b7804300822a245438a830cea06148074a85952a2a1417e830717912a163649137101e2a148988b0317aa302455080a923e12a565548b1317c62dec60a8a9380822e3a542c8130dc6202c20d8a950ae62b745498a8516bd2a5620d8af515322f04542c04300be01f22b9c18520522ca463042678d92099c5728ba9172e2d645da817705fa151c952902884cf14f454b86410ae62a141334573952a2e8c5cd8b51170e017c181818d0ae5099e29e82fd0cea44d440788110f721d7427783af172a2d545c68b9d04fa063411a8266952f14f43648a9705fa19d45429135101e1ee427784ed075e2ecc2238bb0952f2e9c54a8b9115c22e9425784271dba00fc0549180950b14f433a810d15be2b5c542817b16fd2a2e56e83af15b511360298b1915de19042268a9705862a2a54bcb7916222a9c5f04a8b95162bac54b8b9895d72bac5b78b17075e2c7460e8b8f17052dbe5b28df095d72f5c5f38bc317ca06dc5b74aa7954e2ebc60987ef84fa0614054803d0fdd2a5e54b8aeb177a2eec5dc8bb702f6109c0548447075e32dca314b17962e305c5be8b8f815209f476c4b659c3207146e84aef85862d940298aef17d2) (q (ReplayFast.packedGroup 6 0x285a292c347069224d43b3896289c71b243579173102a208c147c17b0dc909364ca899f133226bc46a84b7084614548b940a98b0a1a7c02985c9068e115c2c2853300aa18ac31680bf0a4a283c1a483a3051e0934489891f122e23fc4ee88910152010c6d5428f80aa0d2c1a38995133e266449d889d134a12dc211834f00863e9c61a91411c12138c95a424d80a60d1c1a5862b0c5a161429980bf0a4a0d241d184570b9209344a789451292255c44a80a91df23bec2728f02849b029c2c285330a4a014c1a58185068e115c1a483a30c5609341478f6b02360c3c056428f8dbe27ea126c34b068e3fec3129000814f014c1a384570c5a17241a583490cb60e8c507862b051e029c2c285250a661a9434f811d0c463e7c11889a5124e255c00f81851549029e029834708ae196c315828f141e17241a483a30c5a093400f82310c461a7405390b31ffa420c87582b1128226440c2890e814f196c507805306920d1c1d1824d003e08c4311869d0cba40bc3608abf0c56029c22b85c90c5a161c4e18313062a17dc2a7811f0eb225fc4d28927142e255c51e88f114ca0834169827d0846145425b92e4849b014c1a38457069618ac1478a0f014e18b41a4824d0a5e1a9c4e8905c8d4f14dc1a583470d4e18a46b846a7868e0d240d18381123e241c48b8ca9195609143e4452f8c52438222bc52f0f710a3e32d8a0f014e014c1a48347074618b42e489dd152a0a3c22b8231003e2aa2147c29b051e210a22bc65b0c461a942c2869d0d4e1884029862d014e283c2e48a950696161c55f86c108ae1c0c18a85f70a9e047c7b586df942e0d3c51e4457941e014c316834b08ae270c32590092022406c2a684e50dbd172611585c90c452a564ee8949030a267c1a789989293253c1a7894893bb247c1a7891693a30d1c1a4838107063fda421c3470692575c5548843120d270e32d845713861614053862d00a6277454a89d1023e157c2ac864a93a3014c32d8457138616144ee95a713a12a561a587590a0e1b7a4eec5870d761a3c4e8c54d0c95270e053862d00a6149429986df023a1a7c3acc34b068e0d243ac49b5834641ea3accf9f06f2234236fc9a513ba08d44e1445780a6029c1a483470cb60e8c12695d7003e0a6c118902f157e188c19886c30d3a1a9432585850aaa15642a691fb023e07fc22b86df068e0de485c8c968dbf0d2c1a490c50c4a42f222bcf951d1909361a383491fd5029e0298349068e196c1d1862d132a274405389b5046a0b2c31589f3141e0d241a383a3132a26d413a834b0b0e244c86f86df0c46171c2e486a50f0225142c281850a6e3fa4631824d1fde3fb463284570eb24d4a36fc913044a08c44b6801f031a34ea053c05306920d1c32d83a30c5a26544e882cb051e18ac31f864113e628244fb82fd095e283c48980a70dbe08ac1128231128a25b400f8185036e4dac7e581a11a491b7e029862d132a283c489827d0c8227dc31f8a090a860a3c3118621157e17242eb826f128a44d49798185101e028436f40a786920d1c1d1891314121b242c38875014e4e3c41b8231205e4dcc3118abf03fe1a942fb840b0b09283e117829890870d1c1a48aa920ba210c430487d868e0d244a78767123d210e1a383491fb6002c487823512151d5e01088b113e621f4507899f123e210c00595a089e30d1c1a481d38b8a2aa20ddc6c9230d014e31680530cba00e40d28c710c56161405e80bf152a074c2ac81bb0c95074e32e8c710072161431580bf152a0bc429b80bd0142074ca4f8757074613c44ce89ad1326234c36481750f921ee44cb475780721614a4f858906be0d742e3927107564cf4355833501da460c87d44f18072161432e949f152a0bc43158dc10a6e0e8c3ab93170aaa153c27887b98b8e0f7a278c64b0bae0bc432e87450cc200e42c48ad70c461aac347833504624f0ca0386690582007c060810515b22b6c3cb8add0f72255450a884909e227e256ec9f10ece253256dc80f0e461abc47d898b26ae21523dcc50d0f2e1ee4276844712a228444fa884509e3061402084f10fb12b66499891d12422dd449288c712020c1c223872a95af19743a286610d3a182c55f8ec104de047cac3802b15b62b5c499891d12222b6448a4adb94c6285451d89f915b31b243e447579b8214dc3a28661156e47ec2e3869d0c161c0c55f864b061a153408f875715ae298c50a8a3b11de27e436481750f912b5e7cf8f6b030a555c4a1475792662474488891916ea24944638915121a12dc20d867522e5074e01c8585017e2a5417885370e8a1984310861b066a082411282310b66171c34e835f280e0b0c816811f0eae15341b9864b185e09c40608ac903a624cc48c88c7157a2402564c9ad1336234c55e896483a7007c1b9858904fa2b045548943140e27c441a878112d61b2418381d295833ee40c288cb12c2252c55ec3052b592a5617880390d761b042a8855f0d8a1b4c16186210b8e047ca038144834b014c32e87450cc2069454a8abd098e133426a84d110d6218c42f837106ba21cc0108766957b00e43158585231e18f431f86c10abe0dcc30d80df0b8e4bcc6178f4a952b19743a2803901c2196c3158585231e18f431f844f0d761b042a8855f0d8a541c1b986211f060cf41128231058601cc00d811f2a1a47a4a578d008ecf) (ReplayFast.packedGroup 6 0x468a429c5dd13c2271c5208a4f05a20be413b8517245e4dd2423ca0514d628cc4c489310bba13c230ac5af0d3a08ac905951d0689159634e86330b5e45442e88439126a0d2c2b289630abe18549c0876c8c2b15948a889350696258c18e855f0b5e1a742e89359120e18cc21c834912820d1ca7d82950b6619a416f8683068a185411782250462253c037801f0cb618fc0b7858501ba0414088850b25f202844238853117222c444a88c1114a111c25b82db2bd9214e4008a051466257c4988853084200241c9484792a62954423890f1169258e2d7869d0d1214a42918553022e1402483c5650b5e1a744838689261e14a2483c565126a16bc34e85d10c6653ec14a93590d164d3c483920b044a4982483c5650d3a18cc8a885af0ba210e49c0855f0ed9159634e863322a216bc2e88439128253ec14a8565120e2c8c4abc30b04e1159621c85af0d3a037c06d84d50c7e1a2429482df2656148c30a860b0ac9250626389411293148c2a68584920f53ec34e8633052a45442d785d1126a255c4a4890692af0d2c1a484390b5e1a744ab89630d1226442a7844d081a182c905499180e601b411191f492c710e41a3852307c20d2c9ac85510d0601b428080470231255e294911f26b20b7c188807300da088c1a2494986960d24263937d128318f429449078d3a2504a88869d0c6653ec14a89570d3a18cc8a885af0ba210e449a8349068e253c4a4890692af16bc34e87450ba1253e26883a29293007c010902109aa0f72483c93506960d1c8a885af0d3a174421c863329f60a54ac383a9120e148c1f0850127f225163b98256920f24d48a885af0d3a174421c863329f60a54294911f05be0c4412b83450176182c595812f120d250635d864a92771a74a8849358d3a544423047fb8ff629fc53b806114f5245e71b80351c61243e01e914a88c7145c23191990d25242e58a8b1f15a62bb457e83032b5911868a889170a52148ca7d869d0b5e1a2416f8461088a174421c8633052a095c487890a922f1a7431991510b5e1a742e884390d7612ee32d84ba88c345442d7869d0ba210e4319858d0072118429488ff8d761db2230c5af0b1a00e4230847f22a21a742e884390c6653ec14a88ff0d120b7c12b890f2292192a487c4fb022a161426a80ba921710e4160844d120e0c348fd48ff8b5e454434e85d1087218cc3dfc5510ed915962b28584889b148c2a7850084cf099c226456d96862d045a2856b8a82107436592a88acb13ec4834461a2a216bc34e85d1087218cca7d829508c21594291856b0b0a154434482df04ad15ae34e865b0c65159614a8529223e0c4416f93b1068911868a885af0d3a174421c88ff095a118429486bb0977161401c858c88c323fc2b58565095a53ec12a80a122a216bc34e85d1087216cc33485230b0a15442a9854d08c230645a58c1b0d261ff440592b688c310e425685230b0a15342a984fb2bd215b42b586690976242c3498803100a201c3d486e30e3e11841a683e1006e1efc487902520562b0c55a8acb1502017410a807c921f22cc2c6490b94a6163247fc0a1121645442d7869d0ba210e431988ff0a461db2483c9070c4123fe05085af0d3a18cc33485290c7a23fa485c90b0d7614a2485c5af0d3a19a42a688ff91fe1632483c335058123fe51b8a5312a20b6c28b95ec91e3002c46acaa51ae6067c69e489da7221304073d1cf01cd16f6a8885bd272d22466ca81c91cc121f6ab9837090eb10e49224861852630da421c59528a520ee04190308e8709843a1482384420c4c101481b84564e523ebc65929861ee632486bd04e11dce097804c8e7b12a432443e58d3a1a7c1f245e187ea4abc0fb873d0fae1782374c1a107021214a0b91e70f06098c12e86e9223a1f1c00791e50312166410a91a705a64e123acc69d06b6454490485ce8eaf01b4a0d806e8dbf0c6499046af833a068c76f46a790221ebc244429b8a2a0a6a352c5790afa13fa2e4c42b0f810fde1b1841d07ed161e1b18f6e8a5f1c5c8cb91e08a4b10ac618429b88460a6a271c4e30a4a145c28c8b0e8a4b138c585851f1821138e28a851b0a3a2c6a15ec423084e2a8a14dc34f0791093615e86888153018c99c40a7914a452c50240538cb6029c1728053068e115c31685c906920e8c507862b01520934271801f00a214bc14d80bd240a1d5c29286a50b0e241c413890b10c2224413a800727511a960548577014e0b94126865d00a618b41a3862b09c60d241d185c90d56283c00f829b017a115c02892050eae149425b852f0b6618fc320830b157e082430593190b0e241c48b88ff1516209c5488a828b0f0d1c1a48aa90b0e41ec6b945878012002c40d429b8536161a297c01f05ca18ac32e852f0b0f561c08184a7017e0b14088853381be09bc161452f80a2007c1a38349017a48143ab852513ba2a541a7905d001220ea292c0bd003e26544a28913106e2a84002887489c708c481780a90aee029c172824d0d5619743608abf06160c34325855523f50936054853700a60d1c3158a0f06920e8c05384570c5a17242c386690d7619fc34e933b0c46186c99e931f041208c42eb8555003e0934271887d13e5138e00f85870a5e138c4a28781122625b441b8a0913ee0b4c13e817b084e12bc3b944e3896e14942718423085620ea297c5150a1a))) (q (ReplayFast.packedGroup 6 0x4172458c0a70f110afe34e9511057d22b62a9830f022e05ba454c5dd00be567c452ce71033a398a44cc5dd00be38a244ac68d0aa21a22446c42f2bd2463c29443fd86c60ff2429c17502f62a3241bc00b0b2a50dc6c3482d863a01ca413cccf0246347a3d4ccd919ce067c66b46afa33e0ce22bfd0dd1a050dae08a9162857f1a742d785cf29f6159417386330cb60afc1b594fb0d3a18cc14a85650b5e0afc17383450d7a1a24294854d10590f5e10e8826857f159419a869d0c66196c2d785cf057e0f5c1e885850d761a2429484fb2a5115b66ab836d805a339a1a3ccd91a920fd469f4329953e1abc76942bf8aca087cadc8229044e075434e86330cb616bc2e780a729f60b9c14a85b30cd20afc346868927021544af4863d0c7e0f848bf91fd0b1a095c1b68419020a0284037801f06520d1c526897913ea289c42289210bba165402f8eb4868f01bc14a834701ba39546ed851710022914518898710a229a425785190a82225228bc8bb1ece228c44b88ab0bba165487f4347ab0e4d3c42d88dd11ca3e0c2c34329829205d428b811901be151472a857f107e0ca4511858713e10ca62578346857f159410f95b90452089c0ea83350d3a18cc32d85af0b9e029ca7d82e7052a16cc15f83290292163412b803901420b041f08105251615ec217843706de145c32084ab0c7a030406c8e550ad9145e0a4806b149a25e44fa8a27108a24842ee859509e3016c75a4329857e1a742d785cf0aca0cd405394fb05ce1a7431982950b5e16cc2c6825701420b04082928b06522004278863d11d6044445944f1820a1a742d9852912c6045419643298d3a294c47b863d12c50afe2b28229044e087c34e86330cb616bc2e780a729f60b9c14a85b30cd211fc15f825701420ca434186bb0c7e163401c95c70b0a13c420c842f003e214c28b8a451462261c4288a6114d212bc2a0850d1129145e0828801111a12bc28b8837100620143d487e108be111c52d89f90b062492446c8e7022222ba429c10508fe05240ba85450236037c72a857f0d9620fc426830102a21c8c8cf93a3106e28ea426c9c1137a211e2869462907f052423f8f83019221b22bfca031462272c0648586865353ec2b282e70d3a18cc14a825701424a2c0828229044e087c104865b014e16bc2e785b30cd214a44b184f509f604542c295e923fa106419493c30b1a0304196856d8a1620045188a73157a261a285c8c3112e2af4455432d91ee200444543298a1612bc194883f0afe15b418195c3101e204c8cf87a3106e2d1c59b8b49151e017c2ef832c907f12bc0ba854501920d1c5f58b6717de2f145fb8a9b17f20d8c2ef805b0b2a3a1a194c4af065215b40ba8545068e2fbc5e28abd17f115b62b68ace86530ca42bf83032b86150c257880f1022467c3d78489106e2d1c1b18b48906f145c349457f969e200456a4329895e05d42a28301068e054448587210a3237bc19487708a17142c2a2857f01920c040a887250e521d7440a95c3170209ac5e6457f95f220045f9450b95a220045a643478d96145c28542bf906e1592053d4fb0aca0b9c34e86330b5e0d241a3834b057e24ec278857f014e11fc4168837866a54a22bec57d0b020f82416c295068a4cac188864a8aff16bc34686890aa214042bf85230b9e1ae43eec22b0c4113c64a784372ab1029e2b282bf014e0c3ca9440a78d3a53ec3198565014e13c22bbc54b29aa1ac2278c29525c1118e29185010af60f82053c69d29f618cc2b282bf05ce16cc33482c122920cd418881d90a5200dc05383d51282192a053c0a106960d242bb84f102ea131c9be80d90162029c2318a4714ea287c3e0c6c90b93152c3e44463a29622c423188a88aef23a447c88e311be118e25b834f08c514c636584230a36142e3e0919f0d2513c64768a1314aa28e44fb8a5902ea152c36587c8867305ec25885c8857f53ec2b282e70d3a18cc14a85af0c2a173c3ee82bf0672142ca8884f08a170b9c28587b286730c6c19c44f18d3a18cca7d82950aca0b9c2d786150b9e1f7415f8349068e253c4a0850b263a0f8427a853102362c84970801f017613c4ac380d1227913c61a48347129e142c98e8b21003e5694942884706920d1c4a785b30cd24234037883709e2289448d8a2d0a2e160c919869289e310741a385b30cd2142c98e84f107c225ec29884b10a824aa444c450b866a0c4418e81d900960462278c41d068e16cc334931d068a0f84104850b0aee13d4298869309e2574c3fe863f138e24ac060875b05fe09aa15fc3470b5e1a743448529057e148c98e83e08fbb1a742d7863329f60a542b282e70c2a173c082834b0b6610bc21d83d5086e1f74344852912c617bc15f8115229e0ce497080bb0b52007c0509587108e200406088c5111a226455e88ac8fbb16bc2e78437087610bc20c95a505ce0a542d9863d0d7a1ecc19c83450b52007c2f982090c7e211c41b92e101421f744dd8973123620fc516882784ee06343f347dd8cd2209c341884d09e225ec4bb897f0fba20b2426ca41109a293c52e87dd8a2e05eca3144f18bba180427887dd2756249a41bc9f713e627bc4b6883713fe150425788a4904f214c491892b123e240c41384b10a82229628b88958bba4692429c34706922aa42788c2310a625ec4bb882d130612c42a085170b2a) (q (ReplayFast.packedGroup 6 0x187470392f90d2610c4462c435003d1a4eab183f7a556177c2ee8a6c865b289c4728a35096245ca0e9c93312c229cc869885483771624322865d0d121a1c325830b08b2175413880c10cd206ec1fb81d309fa0b041718055065913de4808965126e20ac8698986865b1624344864b06161a1c27e82c1067a13dc322865d04e2036c26a920f2612030401c94c308d2381c0d892f9065a080c211801f00d655cc2928693119e20ac02e89708d27109c02d805f11c9149675b8d9f078e3a62213c82110aa2af4876442380ea10d421f90ed11ba281c55e896a865b27ac9a3869283a719a432285890d12192c185865d04e20304343845903760fdc2ea80db09aa074ca618423065a0b0419e86930c4610cc220806d0e8d0cb601c810509f604542c289eb26de0d6c1968a7c88470c2c13880db06be18ec16f83551caa0b04a56810521860cb20e9c1d306be0d6c33486450b121a24325830b0cba09c4060868708b20fdc2ea80db09aa00e4a61847b262a4be49fe8399002a0f142c285370a9e13ec03682c1040a0b2456d919f0d2e22fc4ae8a6910a228c44c380430b72017c28441d38cd219142c486890c960c2c32e827101821a1c22c81bb07ee036c26a80392986074c160810509f604542c2936f065a0d54a7c432d814252b41d389431406560445141d38b12175401c82df05c618ec02a847d295a430c1d389431406228c02185bb1c4506ee322864b0cba1624344830b04e2036c26a80c10d0e19a40dd94c3084e0cb40e983f791c2397429241d38b1211642ea81d30582041408a8055078a0fdc2118749919623dc982888a83a70dd41b8835b0b12175401c833d05be0b8c0d8863b00aa0f1453e83f7084652b40e988c6865b109ca6181bb0b12191432e86890d0e192c18584590baa09c406d84d5007219a427e93091c0e483c160862f27fa106419e82c900aa18740d8832d07ee0f1421188cb11ee231c44588d311e6010c0c285950e911f4e01c920b0c3e15ec28041bb8c8a109c32c81ba8d5f12dc2588a368d2700e4adc8c530402153c298c4030b09109e322865d0b121a24343864b0616116413880db0182530c2134459aa520b8408a8fff263a060a213c37506e20d6c2c486870d1219a48a884271cba149422c84b114a625442dd90d706fa439a292ca21143a0c24973880f102a467c394930102a2229c082954e88b300e421185150a360f1452280b327f9109e1ba835b119623dc47588fb11c216ec2588543195e14c20ddc6450c9619742c4868906160dd41b8866903760d140d88ec126560b24170915100aa0cb41e283f70846232c44588f71b9e010c2dd83791c3d108e21181751cba45cc4b08a730b7614c21fbc37506e20ddc2588dcf12a10f1628d851d117d0cb64708a21122a265c4a381751cba0c2413e8213152506ee322864b0cba1624344830b04e2036c26a837506b61a1c01c8669067a0b0408284fb022a161420c86110b9e56e40c182230442014400f92f9014206ec41c8915001215920ddc375003e06ec1dd9565065a200472e881d1166146c36586af0d250eee1e3866b1532002441441bb925e23f42dd8dda814f029c1b8835f089e00e40388669084e06ec35d86bd0c7e18e4319828928521a8433d827104ae036ca5680a101e239542c28b1908320eec4f8883513ea28044fc817b0d9a518a1ddc11f1f5a54d415ec7d3021a041c47741bb86e206ec4628459146e239c50682bd149212c42a292b7078a45cc409861b08660eec3d183f7144511661a784b708b223845088839144205d429248c5a2220de487c43c588460d3c51b884111ce28fc52484b102f6151495b8c3110260f143f09364884f438c31490b6837727a44f8883511ba27d4503851502f6109c2a284af0375029e1b8844f007201c433480df227a192c32486bb0d7a196c2c28419014e23144f489f1106a26cc46e89f513fa14540bd80c90a8a12bc36794731ebe3d747998f270dee16e47d540a78cba037c3a28433003e561c05348c58cba0d7c038844311c623140ee804f05da0d14113801f1aee35f4a1c8d8a918b19741af8051118a237c00e801f164a06c431d833d0cf219ec08f902c91c7000c0d9958721ba477442f48c586be231405092f3003a237e0d9905d0b8a455a462c8c5003a02ec67f48c58cba561c00f81b1044222c603582068acb28744a395eb114d12ee4258591109d0afe36786cd14cd0a565548295034606748224295916a35ca053c01f01be3d2c5438f830afd01c634e94fb0b5e18cc14a856505ce029c15f822b068a22c4188852900e2153c21984ba918300e43b646858d6a4b9c2a188ea80e30afca7d856504561a74319829505ce0d14458932b061e1a1403883110b5e0d648fd9511205d1a16a7d856505ce1a743198295057e08ac1a288b1062216bc1ac859d23f64cd2038c69d0b5e53ec2b282e70c660a5415f822b068a0d640388685014e22c418885cb0b6606c442988b98b1a22e40ec4685a9f61594173869d0c660a5415f822b068a029c45883110a52172c2d9859f0d0a076442988b9922a246448e8911126600dc55548b18b5e1a74a8e435986360c34344407180e2065c34e863329f60a542b282e7057e172c4588fff06de007c0278e5521ba03642b282bf0b960d6434e95111a0615b445a8c331366030c43948b5a0f6) (ReplayFast.packedGroup 6 0x41411481d3029e26b44c58a6d12c21ca413e83050d9e57ba03cc0792b710ff672e800d0376191432580390b1219a41b083712ae6153c347830b058204140e98a5713160c140a887250f5e1d842444323840e0032128c35b1442281c524823f869e0a5211bc5cd0096077203cc4330cb2014a006c645037618b432e864b007216243348373001a1a3c2b082e506160b0413881050182036c26a8585046e17dc0398079159205d472e81d3146a262c744830500c205443908729047e24cc13e82510cc225845608c3d2bdd094613e8a351316018418285890bee1a4c35382411cc508fe2c485f706160d1410495a92b7a258434982d3188e1d1c731407980e616242fb830b04e203041a2837311de23ac47d88e511a614e446780791d120c1c2ef88c72b5256f411688cb11e62084169817b00be2cbc11f8e62846f2324381806d0333314c102407991ca23ec20c82090b1217dc03988cf060e177c35988130dc61f8403c882100be229403f4121833a39c203cc23108461b44479400d86e619140dd862d0c961624334867f02420bd4198833504de0c4c2fb807300f2558447588fb11ca234c46785430d66177c40987e10332231c1068b7f1962003462281ef18f9066632e81b10b1e167c9cf88f280f316242fb865d1cba01e40d781b10006163c2d1859f0d26066495b8811102620543c787e10e5208dc4b889ed145610a49dd4237846e25e44b584b1083a0e1a11bc323273e277a0ccce5d14ae28d44c58a0714da01841fe40799cba05d42c485f70c5a066452b89e7146a26b4499898b059609f41068061046e40a4917832f0e421e4c37c959302aa041408380c511862224a2d93792b0e02cc01b8003149201e442a80152b32281c6de8a20846f08dc620419982ea1b2495b881510161ca4128850b00c2177c1918e631ce23a444c7890d048206643a3c23f0ed1142e4b2890111be086c10989810cc224da191c0610bbe564c74182af1d2109464ea899b123225c41069028824306ec33f86450c5a1974325866904e20304090825102ea3974191880f0d920c2495b881510161ca40aa80570e8e08142858ac905e20d1410488df157a2754814891891bf25a48148900901f279c51a89ad118624cc17d82cb05e209f435386610e0625844c58073158201840db8e528d4f28d40ba8c5314da3ab4390815500ae0184102898a864709440dd86450cba192c33486a713ce28d446182f1068a56f4113822118a61a4c4b0898b00e6018419146a79cba192c32e82710182074c18492b7020a2054394815500ae4ed4285945b295a0cb632c81b284a319140dd862d0cba192c334956111d623ec44588e511a60bf42a182f10d660d144058251118e56f41138221045a314c46580730d26233c410805f064706dc741425184121b2417e902902f630841918821046223ca090c64b0c8a197413880db018206ec33f862d0cd20484128832d0d4e150c40788ed2ac20bf435988130dc6237c47cc62b017d23b63348309256e041c40a89d50e522af40aa896900ae1d1c102480f8cd20304353854304a2036c1b986450c96074cab082cf05fa1acc407881322621b8c46f80a1295a04a428e851911c245c447348df91ca4be49468003002a231c410806d084208643a3820500fe017c467432d8376191452b88fb065a1d8625785678c562922196c67f13ce041c17d8669059e192c322865d04e2030452b854502a21c8c3b082b90e4a1ebc314848684a3094452b88fb13ce28d4503854505f6041c1b184b102a212243d7872484a30cb43538251139e159c46e46a791d627642b3c10703a5094625882512ac2239417e83630d4e1aca128c4b103a64adc083881113aa1ebc6dc41bb8c8a197432580390b1219a43448687061609c406080db09aa06ecaf4837304a2158c46f832d11da159c5018a5311ee28c425883630d4e4ada476c88b11660cb47b388a3256e12c43534563822a553a196c5630659159e12880390b121a1c322864b0cba1a24185827101b613540dd95e906e619a4090851f11be23b4196c5670a86151c19689f491db19142c486890d0e192c185865d04e2036c26a81bb007257a41b9812111be147c0bb82510d92030433488ed256e56dc40748ed91d623943a488dc91bf00e4af4843723fa13ec1609529067a0b7c46f894f06ae18ea46fc437007216242ce8c530ba2080c65a83df00e60d5c92f920c84a300e42c486870c8a192c32e8689061609c406d84d5037657a41b980c114ae23ec5398a350a8a05d436588df058254a419e82c905be0b8c4b089ad1186147c3a48a07086e2cb4499827d030a23b41288a4906ae530c4a748ed8b6616dc536859d24e11d262588363083a1d2246fc6cb007257a451a84fb022a47f42c288c3140e106428f84b106c61d26a7987708377192c322865d0b121a24185827101821a1c334845903760cf41608105022a1f4c3a481d312c2230c9828a728fa7238451081d39cba0c2476241bb8376175c2c486450cba1a24343864b061611642ea827101b6135401c932b0406237c3e986930a9e1614ab9936f086a19640e948e98b7216ec53441d386b606c400f876709ee176c51081d3135913de27b896e8ecf24a44fe89590ece269a46fc64b0b121a2418581bb0bae080c322865d0d0e11642ea827101b6135490786590362)))) (q (q (ReplayFast.packedGroup 6 0x21144fa80092b211d8e2d5843d0b4d0b5e4bc82d7064e24843b187650c32169a3b2c6fb03de07d49cd46fb8df606840d18e508ec70234035474783de07d483146fb9cbe06747364327867a25e447585892b7a08b411381b3149a211403589510f96016c50885d300a216e40208d9c85af0cf44bc936f04b223ac16b81972b7a08b40d9884500d6169402d837519b2479c67042d792f24dbc47589210576186430b9315086610e44fa8a2700e60d6c45a806119cd0aee4908a51149a169c2c98d8f03e2351215bc41904b2078c10288230406088c1128057015601b44908209108a29344fa83eb050a1bec25e8009242e069a0f3c00d03d6037c18b86b904ba25e40f386db054307a4123c24710123992123c1ef03ea40fa0f4c2b7015d079e00681eb01be0c5c06d828d0d7209744bc94ad0c7e294406088eb0cd2079c12389d903d2041408388b304d3516c8d941e9815e0c140f489a104ae0ba416482eb11660aec5298765260107a618286cd02ea0a0416582bb0ec61d7c394876903d20532123c67b06aa18d20f3c8eb001a07ac06f831701b60a3435c825d12f20c14a56863f14a219a412389d90cf61a0c1aa8a531496268428882d70a7e0c9c14081e6848f000c20c8a510d9a23ac0ba82fb054206dc4a892e113420a041238345041202543b788450dc6564212ec7d3040507ae475800d007219a413489d90e8e1aec35e86b904e226fc32487bb018621fc26a95870b0a08e40f580af207e0974101897903ea399436dc08b00d5097681f80af012a1f4c035897903ea39920f5c8eb018621fc17d817504ba203c0f580950fa601ac4bc82b7aa6639d20f5d07919061b6c10182c912f20adc0f59234901f203c1018979031a07bc0f8892123d63a42407c0950fa625e403581ef101307c474847d3812a081411080ab003d1eee3a3800d0d7a09c44df86b911d609a44ec82fb0f763cdc7908f291e9207c44bc820304ca0884111822512a224844228a4d038a070413b819f22591eee13489d90e8e003435e8271047226fa3c9c2e9237e095a3a3c65d0e8e50fc4d04761841a086c4bc945d14991d1e3a3887f0cba29443668341066623ac13489d905f60034165875d05161ae4490820312f208348c5858f0b26165c526933513e91d7632e86488e8f1974357c28d0c91159e33c863484d31abc13488eb001a0c443418a4b064e14fc33d8a530a2219a42b38a510cba09c44df8f83060221fc39589a105ae09d40f3472b85be39547b245678d5e09a4475800d06221a0c52583270a7e19ec52985110cd21cac4df8f83060209ec43f874703ce0b2416b82dd1342395445941e78d9605d434b87fd10121c8491781530412015c0f385668e8f1b2c0ba8293052e268449082d70d2e1ff44048721245e054c106821300ae25e49de89508e5719ec52986cb062205d49e1827105161ae4995820304e60a3449089a112f221fc16b8305041a4e32357c26911d60034188868314960c9c33d86af279626fc9e186a68d5f02bc32e8271137e3e0c130887f1ef61354979811b164a19fe059863a84d30034341845304d23cf43148f3684d323ac00683110d06292c193867b14a61abc4df867f04d10c9e082810905820b8c4594269860214fc288866902a21c8c392919f0eba1a5c19382688d5f19ec9e1863f0d4f4cac31a467f8d06292c22983110cf619a418086291e5e096c29f8a530a2219fc4d082df05820414314872a8cff294c3658175047a0b5c31a86970cba1ff44048721245e055410481e500ae159e1a2924d12f1142e06d842381e20a3e26784d503a72cc431c41bb888217ba053c0b3023501e633085f0801b19a432586450cba06ec006807911d623ec2a186c9014e239c25781d30cfe558417e86b3102a196c2a780392bd216144708419086a1454147882083a712bc47d85430b1219a434788ef05ca0c2c160850d088e09c408284ed01824e1c3dd40a7837618ac3224079801a06ec322865d0c9600e42c5866900f20c4c13880c101b6135421180a70a16153c3158a4922fe04140e9450b8c96191432e81bb001a01e4189827101b6135421180a701821624334868f05ca0b0408281d30acd108e1898271018200e42c48669083216142a7868f05ca0b044648703020a074c536842d10a9029e32586450cba01e41898271018205d40dd85890cd2029c34782e505821c0c08281d314ae298c53683fd895e1434367958c814f115422786450c96197403c831304e2036c26a80c11cba05d400681bb007219a433f854f2bd216142198501020a074c3e98a5713ce29b428a84af05f61b3c959407983761a8400681bb0c8a1974325866900f2029c211830b058209c41a2810501820ff40e98933045a22c2211c6450376003403c80390b121a3c2a7957306e2196c2c28323886a22c2128c4af0d5e27d2053c00d0376191432e864b0072162419180c104e20c2c347854f014e10ccaca8052814f003432280390b12192c32e8323018209c4185868f0a9e55cc1b882f52786065c0dd80791cba05d431686690b52108c21784350c560d6c00f869d014e09440ed86c9256e1d9c40585db0a15108e32280390b121a3c2a7876c864719140dd800d00f218b432e864b0072162433483fd0646015c03584352986196c02985850846153c34744239cba05d418582c1068a) (q (ReplayFast.packedGroup 6 0x18fc35c86bd0cba0c7c15b936f03ce0aecac3800304ba1b6c288801900261f0c2cfc59f0e891f0e3e188cf11ba2084479820711ca17741b1805f1d411f0e0648967138a26cc418805b2b6a1bc43cf87af040e26e23d7c5dd2b65144636d80030832144412384dd0192259c4e287af003e26cc21a84b10b2a26e41c391af273d1ebe21f8431106226e402d85dd2b3e2cfc395c19f1cc5137646b88cf031a137421f843110424e6447244dd91e602bc46e85a90b2a1d1c7364247888210f400f41f3863e0adc9b781e7001a091c26e86bd0d7219241028271051609cc144828d0ec62024a27872b018a12d446381f30866110421e88e521ba208446e836300be3382395d44f0ec6217c44284b303e610cc21c8441087a21e41ad90dd08ea21cc1b1907b1af1137618f82b709ba0032288c9090192231a123c31f056e003412384dd8dce0c6c39542478a22137418f82b703ce003435e86b90c9209c4145827305120a343b1944f0a16231c42f890d120a240412380af0bca3cfa123c247055e5704122802d1c59137618f82b7001a0c443d784dd0c9209c4145828d0ec624b4a27850a8f5f0adc0068311063e1b9c395d3110def080c9e186488dcf01ac21a807289bb1374288d311040913760f384b309ba14e415b8589001a0c4433d831f26de106437386f7085e10dc21c87cb0be623dc2888649278609c4145932b04e60a34a2781f310be14ac8de46f789661b3429c8a1d11c225bc28881750d720c1410386f700c2282a373c1e709661b3426e82b7001a0c4418f936f0a1e1ae4324820704e20a2c1468763289e142c463891923a2240226ec00d0d060c4433d82b70832079c4778a5f14c205d42a286cd0966137450a851b0aea1f0c373916925fe268c16f82c1020a046c0a8814f0f260c141808057051245f44b344dd83ce003434188ef0a8a297c15b8311085e10dc21c88ed26221eea18fc2b726de079c00680c101be036c18b828d0d7218fc3d784530e560c5c20c86690cf6047c47d84dd086610c421a8207057e169447f805700d6208c132820304ba014419e902d116e14e4483831f11c2237441088cb118e247e020890f80122a62483c5130a1e229a18fc1750f861bdc8b4831f05f6194c4f148b791de276c50a89552b1222da26ec8fb023e10643dd8073120e110421e866100a213744778a2913f2212450a895506c601740208d9a89bb01cc46f84dd11ea238446e88e510421b34287817b0e91137647f84dd0d9a278c09e810f18ad241e46f811f0832241c21f890f0966297c47a89e3130a28bc50d8a67021e0ebc2ee8fba921f0afc039811f121e23bc5148a5b109225f474485dd00ba246e3148eae921f01cc26e88e111ca23cc41088cf075e242e2ee805f1d51241e15f807311be047c47f890711da137447088dd11ca23cc467850f075e177465d874889bb05d426e89d51416043c17d850f256513760ba84dd12d225bc08788cc920f01cc52f88f5130a137451748fb883210bc21b843908761f2c3dd88fb11ff12cc2588a0091f70afc03988df023e23fc52f88f511f628ba47fc07311be047c47688ff11ba23944798821119e16441b1805f1d3923fe47d89d5107a25c451589ed021e016c2c88e4a91f713744b4882b021e01749f644dd82ea0c1403086f727da138426e8ea291db23bc51489f914b623b44be48b38a2e223a395c5890d1a1cac31a47af801a037c31f82b70cf21a0c3d788b291ef23dc5378a03146229a44c388ed8b2244a246fc5450a822392459c57b00721404445d1b302311ebe00686830cf2037c06d828d0c7e1ae406082b703ce19a4222927d26121ebc45991b3111622fc0ba8545117a1b342c0857b0832121c3d587eb25fe1dc444d851b18f602d49d888a723fa10ec3e58c92916700e425984b1117a2804059843f086e0da40a047af81824dbc20c88b311be151408382fb02a21c8c392919f0f5e121c259930114dd237e0bb841911ea23dc36684b30a3e4e242a088e5085e10cc2188435040e238447988dd1042015c2da8591007e4a9a459c17711b2278c4f285450d9a12cc28f93889163162421784330b9d22961bd8910907f18e407c8b308f77080c102822300d91aee01c86bb2b2a192215bc00d007223fc15b86488a17340c452850a857720fc7c1885a856f079c0068039062e0adc1a082730cba0a2c144828d01b61aec35c858504060aec19385aa857712b431082bb03e60c9c01041f38f7617140f98d03114b067479841f398460afc404820d101e02bc0f988a5018a23d446988f30b2640ec120918a914b0afc43588851106164caae903b0fee0904917480f83e21ada404c8cf018a219a3ddc50b0fa6031447a88cf0f7623ca3e9c8851106219c3ddc5931fc640640f88fd28a17340c78e81a11e490aee463885f1202031415d8f1f1e4e07c478e42bb90be241449682bb0a560c9e265863885773d1c122889c856f003418b803904e2036c35d863f03d716140e9c0f1099e074a0f3c00d007207ac35d81e70a1616120f3c00d03d6037c18b80db051a18fc52886b903ce0adc15d87610ec60c9c0d74761815e06cc49082d78d6e34940d08fe2857723ac18b863f14a20adc4bc830508321b340ba82d7068a06bc1648921050a1d843b7922f0dc61fdc3b187bb149a0aec9df8765015627d23ddd02f266a) (ReplayFast.packedGroup 6 0x16242e781dd13ee015c1029343020a4c144a5805f126d28162c485cf009e077441c8a19141628744538c8d0b6e0f646e7893196de0fbc711439385721ae49b7800d0cd224c421784351162013c0ee820700ae01a41c989ff1072286450e89d3114e25bc64685b707b206dc6fa49ff809e077408589ff11262c1445f804113dd27fe0ee83d913ee25744f288e92af236d24fbc1dd07b20f1416e89ef12b224fc50285b52af127be10a88e90d31042e0ee884b10562144419881d105206dc2da810a87270034498936f0d72081c02b88b1086a10bc02781dd0c920ae418e84190cd204140ab89ef13ee000c00e92f3014215941c98851103a4c144144393878a000c32e8419072606c4104807f0de6467c8988127160a1a5c45f4393878a000c2c781ab068a0b244ff8a0500820e4c95388ba940b25644fd889293ff0f144748ae712b227ee1ec92d88acb159441c49f78c9219743eb81b293e720a4003886293df10d421785a9003e238c8ab49318c92197415c800d0b1224c421d85cf133e4d3c06e80c10fa224a449089151232244444786cf0a820f140bb87488fa308b43e8499fa6de02340458087035e07744d24931a6de003418e86b90572271c0379343020a00349b7831d0d720ae44e3806f269e0374324865d0cd2267c00f80ed1262278632c81b093bb020410e820f130124c600f936f0b12082411393b10ba20134498817b124623b436589d125aa147c980803d233e254419cc9430a820ce24e8c8931ece373a4e3c589040608141328221249e17444d2499f8c92197400685810cd201bc9a780dd02060284196861c91db294c4ae895314051876447892f05ba07ca15cc6b9001a0c742c084330872110421e899900de4d0c082934f0c2e576c1a2920b133e192406e87c30b3e040c098811d0cf20ae44908825122a2464488888f125e12c40bd83c511d90ae6006844108660c7435c899900de4d0c30b934f2bb6482c1a2899f0c921f0c2c080dd020604c408e86790872013c1648105087a0d6c334861d05ce077430982b8933f1104219831d0d722664037857b0c7e56fc4cf42b9abb64dbc2c080dd0206028416589c3139e0ae44c9461d887245440cb86b9001a0c744cc86170c3a19643b149638b12250c3c088a3260a280a30bc441086601bc21c843d06b616249b794070456185c117861912be091c4d289c312861e044f6896312d5270e0048295155241ec39989bb806a36024d7c597155236340e28d56934b248447e891912a624424cfc441087a007421c8589068a06bc3b1861d0d4617541738634933308941014995863a0d041368203132301bc9a74989806e14224c1c0410b7214224bfc9192b6624424bdc1110d1925de14b8973803a06ca4b6c9590b6a25722b8c4410ae1258e020805f0cd636724afc845105220f441a895386c6373a4a0c9d3086e273a49dc4b30b261954965935a926b03744228831104a2064063850a926316242e888451062212c428883d106620d4414882f06c616dc11a90c09257207496a8850859720c44178833049f0b2c12749278ebe254247dc9b71432274c47d89968ebf25644aa8947129a1b3c28794628eab18342d385a5044210c497b45718b1210d442180630be50ae6127889f03e6272a127c2f7049e08d43aa875f057115be2b7857111ed248e4dc8a2b13aa266c47dc6cf11ef0bdcaf848ed8a82474a46fc9f511fe27b44f488a31286150495a4821843a063413b88209087162421a955b0be5208600488428ff71b8c3d187e100fa0fec1e093648a23097c9c24323855a143c91b431f8006567a179c4030b1201bc22085f2856f100c0fe808d00dd097630685a70b4a0e7c0d741f3a602147c65241e7844206bcae48200801b07cc32e831f056e4dbc0f3800d0d7a1ae431f851111ee097417983230e2b088410142f38f761b9c17988e512e228ac36782110e2a20f402d87ef9c6238bc0f88e3c8e2b26e44b882ff02ea01d411690ed035e0d14258800300260b2443c958f04f24da2179c7bb0dce10641798587087e08b40d781b1068a000c009858f05921fbc030896712d6219c25883870e2a563a3f7c8d7119e23cc42d82ff042217740bc8279225d161e47688cf00be2082179ce351c7a0fbc71b425d856e4dbc18f81f3001a1af435c863f0a2223dc0f3858704ba1b6c179801f08620e7c47d84dd0ff61fbc46f88ed1c5a067c71d48ed80c2017441548df9e5a0fc471747ef907a25c4a7e805b1c5d0bce18f81f3056e079c9b7800d0d7218fc28886bd11ee161ca2792f30142097436d865d0b1210fc21d8435012a02442d488df068a1a8412a85cf0c76077405982f311661a0c0bb87ef09ba1feca9e88ed06c63e4ca7e81851e3923b62c489f914061e044a181092b011fee7958f23033e3d423f7c9111252246448a86cf078a1d222c3d5870fde10fc21d84350b520d6c28589110b0e24623f7c7ef015610c410288fb12461fec4768005285620f42ee884a91db341468688ed1a1d1feea7787fb1c5d248e7998f27033a344a47dc205118e209449489191202177402e8e3c8fdf16a42bf885f104a244445b8007085e3444686835b0fdd23de2198441087a1eec3e195870b3e22dc86e8d051a1a343c68988ed87de53f245bca8710bd167e32e859e8f87110432e824723f21d12288c00d03e6))) (q (ReplayFast.packedGroup 6 0x5ec2b488db10890f5e491853b0f8909ae42089d7137a05ec9db42498cba0c7417883450c5a4dbc20c80390b1208cc21f843b012602542d485d306b6283c903937b0ece1c7c05086cf04922b744ce4249908e111c6118c6a847f192432e800d063a0b6c1788345041219e4316867b05721ae49b78419007219a402b808d047e04140ab862b0492481c979803704d61f5c241842f086e012c1e9806f003a088449a876702f601f437a86e30e1e0f5c19490dd207213b4a9e8add0e2e0914554887289db35f46bd85fb1af1120e0468057041219749b7841900a20d7c1328227224a0e9c037893511c605ec03f88fb0de21b8c89587b707ae142c38f9039219e14e428784ed090a120c614857487af24a4484890d120a1b3c9db426b87aa4c7402842498c920b6c315862d017a192432e800d063a0b6c1788345011a028435c82b90cf219ec11f8105025e055c1048581228602cc334864905b618b433d82cb02f619e415c86b9083201c40ee824906ba0f8c49388fb008219ac5b7824b806a37d2124c1dd02f64dbc20c8431086e0e64491892711f6373c020866b126108fe324865d063a0bc41a2808d00ae0824316936f0af61064345902d164e516c0608037014202cc07683d704ca458c113806f08621964124871f047e05ec03e86f10dc61d6c12586cf064a260413589c4847f0d7c41c8835047e210238fc35f142227d411f8a3684970d7c426824b108e285411f89f88497275c9db899c849324044128929124224244868911120a245448e892505fe05ec3678539049609d412443d7811a082422986490c5a4dbc20c8051085e10dc1e9806f044219643b386cf07ae2094490891d124a05ec42343d78d9e0f5c14a8aa91fa21654240851786f6067482744818c52361a1ebc8351366250c4e7899302f630fa16dc6490cba1ae4006831d0af6162416d839326862c9c1eb84812a9e1a32240c57b0072162c24080870a2d12062bd80390b161204028851787b20502240c57b0072162c217806f04060cf40a183d9816645fa1ebc00d07260c742bd80390b120bb41a282292a52050c34691631a723ffa1c9c589022625ea1c2d0fd06f6363216dc6490cba0ae435c800d063a4dbc3348393032e0f5c24082db04ca077401b804f087e10d404385a90a2e4d3c0bb80c10e3e294c5348a1d1462280c36783c50e910b6e334800d0d720ae4324839309020f5c0cb805505b610c421a85a9070a1ff41ec88038d2e20e23fec197003e16a42dd87991756243c41c479991d225b22ddcde71bae06746684385832e007c02a881d1126229c48f88a285b719a400686b9057219241c9848100aa0f5c9b78385087e28142dd881d112622ac45f8dcf00820b6c5b783f113dd16ee50280550d2e282450286970cd21e6498285bb29391e6650280550cd220a44ac894b13ee16d43418e190f1f0ebc4aa469787b2010c41443858cd2003435c82b90c920e4c240805507ae065c32e936f0b0200e422188ed13a20b7428f8697100620143c787e10e3e1ff4001808b26864d3c082927d2462258c53e8799070a28644038946870b4c147c983848ffb19a400686490cba1ae415c83930902110c9b783d700aa23b44e88581032e16a438f835b063a15ec01c87af0652040c0918b2712c649f414a8a7d0e020d3c3cc47af8a3e0b7434b88050fc21ff43cf81970b520d6c221831d26de02840f981052686015c0468063068a09543b3880712a2252c4a187af126d201e02185b70b0627a238fc51f05ba1a5c403871f063a16042bd92d5025a04140509343164e022c081448187ae065c32e936f0b02106421784370876007c2409567009a257c4e888ed0d96147c9808805100e467c371871f067200f48f880810142040c86e433992a20ce44a54481832e16a418e826503ba01bc28b80372686041496a892b14d228c450189cb130e177441043d7832e197418e936f0b0216242d988b10b9e174421b843b04ca16a400f806f0a2e4d0c9a780dd020a040c050880114d2214450189cb07ae261a1c9c6490cba0ae435c800d063a16042c486690726120445885cf0ba210dc21d82652a524a240378105003e18749a78a0d01b912061c986830c92197415c86b9001a0c749b785810cd2120421784370876271c0379343269e0374082920b01820824095804d044e007c30e8a0d8142040a095d36f083207744e8895f02ee23b4365851f025625444a589430e9315043a4412b9b9e00f40958b6e91db07744768a30825700f4095871d0e3e1b8c403807d0faa0fc42db8a2a8903114c32e936f0832060c02a8a0f141a20e450c8a11143a229c50a8c8d0d9e16dc1ec85391b9e387424092a8941b197402a8a0f08a64dbc5068a17040e015c0348a1f112622fc10a88e900820b6c34c4a1f87b2287c4ac895d043a16d416e8698943f085447482d91c4637d46f3869903e2261a50bc65d00aa283c2218a131232223c47e8925075e0f645b74a138cba168c6d681b10032088406e8990941f4dbc21f8435133e26949a780dd0026577a506c84b10a2207442488290b6a010c5b7930509ce38721c9c2b90d72003418e936f0b1219a41c9843f086210dc2e7804f140a27dc4128715021527de2c485cf03ba27dc44988ab1b9e23a4020893093ef16242e781dd07b227dc504c95d1462373c474893093ef) (q (ReplayFast.packedGroup 6 0x12d45284251925a209442f8915124a13041284899840a0ca441289291202226448c484d821600341c982f1063a4d3caed834524fa08fc31f8581109a024c028812f07a6095ca63484d821600341c982f1063a4d3caed83450af608fcadf81110226041431f82b90d7200e43349207223e02849b78207040a0afc16d81f30492163ca278233087e0d6c295870d1842067c0d1812b068e21e216dc437036a0f8a124c1f30b1e06cc001802b025621fc44288791102092443b412ba9ee2944517812b143507ce0608865007607cc50d865710ed07ce0f9887f110a21e4440824989664cfa0f9c65714a228bc095ca5f096a4cfa085c23f0c7e0ae435c936f001a16240f9824902161f2c3b185a5073e0a2c4118431072e463403785d32686201c50287990d2e0ee4091c02d1be9042e12481f305721ae4006831d0b120b6c085826503ba0f442e7835b0cf219ec218811d00de4d0a085c2db049207cc11f82b90d72003418e936f021610bc21b83d1132a0d744e8827101a200740d989a52ace4374095884d08f60ca40918851998e00d4665484d9b6a346c410cf93128504ae11f800d063a1ae40f9899504e2030412482b90cd2041409588078cf219ec08e410b8c7e1ae418e84190b1219a41ad85d308620e644ca8271100e080c03793432416047433c810a900f034406081b306be19a4104833d0466081402b815722921ebc33c863108f6200c50d8839122a21dc00291d4900706cc2c485d30d2e1f143ff83291006201644989390146218a401cdb50e2e2dbc2dc83af14551ffe49485b911f91f166e185bb2af224323d7c5890ba628143cc869713ee16ec41242db849207cc11f863f05721ae4006831d26de160416d8431086e0e9c4ca827101a2513c41181b100de089c9a1927d0eb61d7e05c94c68eb716242e9823d276202ec22a8631140a1e6434b8e1f1bce375c70593cd1c211a5e38f869711250ee67538e97077e3672085ca0513ee042a16dc24903e608fc31f82b90d72003418e85890cd20b6c93e84530d164d0c9f086790d06576c02b801d0366381c31a92e11c0217441f189ff1436245445389e9143a0a1425e87fe85b708fc31f800d063a160416d8635298e19e433d80b9023a4f8216dc24903e60ae411f863f057e1ae4006831d26de160420c85890cd20a2413880d1003a06cc16d83b9068a095c11980a10176081403486310ba2271c4af89d111da4374af5851f2602467c19c43b980721a8412a922085b707cc11f800d063a0a2413880d1003a06cc124863f05721ae49b7826503ba4b842d9869d014222c403788b3268604146ed880121ba0ee45188987068e203c2e2424983e608fc31f82b90d72003418e936f0b0215ec3348037009a013c132842f086e1f2c1e9806f132a4d0cadf810524fa00740d988b325aa092497080bb0c6224ac5348a6f1462261c4978593115109261d994c683e708fc31f82b9001a19a40f986790c6a162421d84350b9e4dbc21f85a5057e0c742bd841900720a24707827111da077406080d113a253fc0bb851f036626941248501088a0b6c3ad8e070652048c2dd8a990f32002c43b475b93ea28044f684b328d90b6e1ad936f0832237c7d68294849310d421d843f020a055c04b93b10f5e4b520f9c2b9047e18fc21f843b086a003418e936f0b1219a412485cf0d1a060c02a89d111da0b7431a835505be0284160810503e50926006831d0cf6047434593432bb602343508344847f003418e85810af6192432e82db0cf219ec316823f023a4d0c5938249011623e40814249801a0c742bd82db0cf219ec11f811d164e4d0c22986490c5a197415c86b90b0219a4124875b04ca0bbc03783450c5610c411380bf15091d6e3a48461085e22ac41e8a2b13aa26e4514899b02ee0854367810d11ed1d264ac893d112624fc414893912aa1b3c10e82f702ee0434af844618b12174c026811d1b6a1c7c2308b650e2e139c70e81c51ba51c5e50a89db14b616e4abc44619be237ac6f984e7219d0926006831d0af60b6c33c867b047e047459393430c9218b432e82b90d724dbc2c084190b160fac037820304ca0884927862b017e040c00f839f086e11841248dcf292e1c5c38fc71f007a200a38fc81d0082229a38bcdf107de37da2b4cb3b038607146d843d7965200ea124c95111261d2c0bb875e847f0b6c33c86490c5a19ec32e82b90d72003418e936f0cd20bc41a28209047e08149a18207020a543413586cf049208a431584831d1208dc1eb84ed02f623ec99f83af121625e4257897489db20c411a883287af26844178997133a12bc128c17b267d09269b786b905720b6c33d86490c5a19e411f826b040e54340069343020a4d3c18e80dd040a197417883450412114c3348249045a284c315844306ba120c12885b307c619643b983d7105e54f44b2805f2925094633482b905b619ec324862d0cba003418e82f1068a082433c936f0d7208fc1039343020a114c102934f01ba5434124822d090618ac509826b0832162c128858f08c206cc07683d7134254f44ce844721ed120e41e817b12450f5e1ae82051d12120c11a89bf106226cc4b383d71379120e1ae883313b225a44e789d707af017c1b18e9284d7081c51589c513be269c11a8e8884a31b3c30287db0fc21edc128826b13390946286825107ae) (ReplayFast.packedGroup 6 0x25b631688f891ff042c32e864491b7077c219844102160034304869d046f1624344830f12d9077e085936f0af600342c488db0cba127c11b843f087610d423a869312e618b447f85a90fa208b40d7808b012204cc48580b90c56077c2e986a303b1077e0ef89d112f6213455c8f0f1e1631e46d9484d909a21e24bdd00d006a3f9247fc9730216003446d849f046e11d421a8693087e19749b7864b11fe1a8418a827101a20d14a7f8229012608b41ec89a492e7042c00688db093e08dc23a84350d2610ec21f865d0b121a2434385cf115a267c04588df832e22662d483d98b8a170c7ea81a1203108de006810b11b6127c32e858907b2163c325831504e2034447f823711321a24343896d0ac61164218804f0d2e53fc3fe81b311be217a44cc237001a042c46d865d07b2163c47f864b062a09c4068849f26de18b431586a1068a25cc0ab8205040e22624b9c10b0af6003401c858b0b124a048bf868e9167242ca2d4899817a0d7c2bd84430d2601bc1d3816f289e242c113804d0d2e1d2e6d9871f0e9508de006810b11b619741ec858f11fe192c18a827101a2127c9b7842f086e53fc0d9896d0c5a18ac350835d017a0d144b9821f046e01bc4598899157221cc40c885f001222d24b9c0bd06ba163c0d98767046608140ab940f28b626944e883290b2a2ae4439496d8b121a243438117115a4a04037833d040523fe2c4896d123d0f66006810b0b1223fc1ec896daa3e20862c485cd0d121a1c18781172a510f6647f8437085e003408588db093e197441083d9009a248c4a982650b521a4c49d49538b124a24113868905de0d1249dd10b006a4292491c33129450f66217810b0af6003401c858b0b12242c491806f02de04cc198830f02860f643474923801a042c485849f0af600e42c4831904060cf40a192811245208647f8437085e003408588db093e19749b781dd12be208449d8319047e16a400f89a50c96249c13889d101a200f486e896112b2252c2ec8d8e927700349b7810b093e23fc2178437104207744af857b007201bc49d803d13a2242c0a2833102dd24ee349896112a225644a58943126e150c10e8f9300be3a1a410c1dd127608fc3498e130e3e208249dc1dd0b52007c4d28dd5199e06746f248ff821623fc325471f9bb237dc0e28e228d2f1c7c34b8946926b15a46d349278072162448581450d420b8c34448ff821615ec00680390b1223fc48f81dd009e0bb448591490286248e3478e070a01247e2c4950a9217162408981110d1d23fe46d865d001a0c54138810b093e15ec01c858b0b1223fc485806f02ae080c19e91490d121a3c315917e9217162447f84430ba60144006810b093e0814349890b073e442c889901918f23882485c00d062a15ec0b7810b11b6127c102865d0b1236b4119834524161a8434448ff801a236c32e831504e2034408594c311d310c400e85890ba601440d988e321ba23a43e9449fa6de15ec2c485f10bde100c18c842f086210d410093bd02e201442e982210b52007c32580d111c643743e9849f11d334c46678c791b19127e86e835b093e22d44fe48e3886210d400f88e310bd127e86e85950fa600d424f48db821619123acc06904091c5650389fd0def176c4b544758632490215cc5c50e1a406211fc3190e29069e0d38a670b2a28020d3c5930b2e27f2085d36f001a00e418e86b9057208fc31f810b0dee1a2c9a193e10182576c23a85a7289e069c1f5875900de080c132833d028a050c02880a1086e203c454c92d10be14ac32b480fa1ba170c3e983ef1a7e35e40cf8d2a8fa736046968d408b8734d42e18d488eb300e404384bb828a0ba4178863488eb208c23a843f045a470223ac06f086216944b941a7834e015c9b784190b4e513c3e984bb00de11d449688251252477410e91d4897700e41018069067a2114050814288eb015c9b7841900de10bc218835b202611d4427884b106a12ec10d8aa90eb24b423e9c087011a2ab4466475980ae10640378431202611d441a882b0976203c6a244758506086403f91d50dea294438788ff01d1069e43f8885110621e42598431086a01a42d2801d1032219c0d9821d10be11d486e82850b8a203c0d346f7821608fc31f82b90d72003418e936f0cd20414089839305e21d640ab82710dee4f0c1458289051a169c45488e911b6217c43187d3030a21aa474c39305e20444089911f03b5236e146828b289e18fc2d382f1007223344ca842f086201441ad92070142238c86e88db29ee2802471c42f11bf47748ab48dba1ba270ca7b884e919b169c2c48075087e10ec21a90ed06b6174c5178919129622fe00589ae91530a34145944f0c7e169c14482bf26de106401c858907d6265421f843b010e0d6c90381d90ece02842e989a52ace21340bc812b001650f4500889d8b264b42426c87f10e6254c4314759821600341c982f10226044408282b9047e18fc35c831d26de15ec20c8205269e56fc10380c12bb60d144268229046e449411384430b4e1d641d34845945e21e45158919050a164c44e475986be169c2c486690eb211ec93981dd006e211443c883d11522462422c5a7057e094445f884f107221144258849105e206426085410b26312c46648bf915221fc442888310ce0a142ee893a91530a0c00289dd0dea45a4387938b01d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1abc08580390b0a15cc22a870c8ae70c7426a863f164d0a3e1c0891083a3198448f41a59372259c2ef89cc8257042c01c86af0b0a003409581d102ae0694206837109a215ca0d2c00d034a242c18e81a903a2055c87d41d1801a0694485812b02161abc0e841a5834a042c01c86af0b0a06a414787b909a2132c05d92e10c711ee608580390d5e16141b887b9099a15cc09586af021600340ab931108291ee6147810b00721abca168584851f069408580390d5e16140d484d5051e4b840788572851f042c01c86af0b0a133c05f828e8f5f133c26a8638834b1abc006866302ae042c09581a5082a00e42c2865b262106960d2810b00721abc2c281a906e24d3426984d101761c3631c86bb84ae1a843194663821600e435785850cb615ca2bec85710c600f440c457383521ee4322428f821600e4357828f0b09069608580390d5e16140d4800d0846069426a84cf1caa18e20d2c00d121604ac08586af034a074635c8412834b042c01c86af0b0a0694268800d12160c740e8445982f615f20d2c00d12160c740d4842307260444089812b021600e4357858506e215cc0ab82712a2e135c316800d063a06a4138810b00721abc2c2858b09ae02f490392db08b21aec0d24459801a0c740d48345021600e4357858508b2198c0d9457d82f220622b9c6af02164e4c20a445980ca01a4119412b821600e435785850cb604aa211c2f107251046114821f00dd09362c486a1049904ae006812b02ba07460d48157036f09c4324413d8b1207f4931412b821600e43578585001a26ac9a7812b01a2108a095c00d13564d3c082810b00721abc2c284ad035219a406e86b90c7e081422c812b03e6163c09e80a12762095c1aa92e10c3e0b24acb82e90b6601c48a8846f0afa00dc1cd864f0fda467c8b2869512ba261c4f2820b036e07421cdca6f25aa22f20f9c10b00721abc2c286210c364ec42398070827b042c35789ab001a4d3c06080dd0d7218fc102837300721614a0c857314a207cc26b813d08e63c142088e2683e700344d5934f01ba18fc060866902161abc35c812b0ae628bc5288205283249f408280390b0a132c038863314864c5430f926d285219ec1cd823114be115c427844703e6017c6214573821600e43578585095a193c32b87eb10fe21e43d58541090e12241b18873099618cc43d9429088e2202124c1f703ea02ba095c00d13564d3c06e81a90c7e0afc22c86b9040a0dcc082810b00721abc2c286690ae6135c0388633100e50a433d82f104ae02848e483e503ba0d7c12481f30b4e0e9c001802b0256221442f8593110515ce31f80390b0a132c318846f08e616943c993b106aa4b84a7f81b1013a48341f087ae88b326ac0d4800d063a4d3c06e86b9040a18fc0608373021600e435785850c7204fc23784730c6a1a8426583df100e48141a294070b4a53fc0d988a90e1a15cc12284588ae706cc74485731f9a2462386c1b30e1a397c0179008915316940d98329115126be286958c9357042c01c86af288e16124b9c8ff157221aa211c42301b91abe0d4800d0b12154c2af89730d0e0c3c17282c102b609c432541a98cba1abc0d449a5a1ba20948ca885e91b73f6c86f89108f7b26a443589ab133a1ef444d47918a1a10b4a31475d83de24020d4c65d03521d74144813e8d53223c96a892e87471a4c15c41a98cba0d0408581a92622187a1c3c9c9138226dc366933f137106a646d833b066600340d4828b070e242c9408973164d0e1e32e82910c720a2c06e833b0216003401c855f269e161433384cb240e169496d81b283531974a1f865d0b4e236c19d834103b618d431c86a906e60e8c010899f034e559c32e8273134a26bc0d48655149a27f451588830fe6002c20e8791070d26be25984bd13e926961b98a511402221409e800b1af106a64d289ed1336252ca1a81850351269613986550fe61f843c883410666107c9cf92cf0bae080c4b5897910ce002c1c3499f8cba09cc42f891911fa24b4494852b083e085c260899f259d0e8e085800d0072132c1d1858508f6157c459499f86820ccc2eb85dd04062402354c65d0c72169c46d833b0682076c085800d007215742c2846f095a199c232934d0996481c010899f006e1d9c354885f11fa24142958911104a085c003957b20ba09146b246a98042169c86e90390902169c386907b0d5116de44188630b6e221a4cfc06526e526563ff891491b70cec199800d11b64a044b995db02d925ce2c485530abe1a3a457c65d04e622bc5228a430a3e47da47fcca31e2221ea46dc75d051219743228851900e18d222cc99b12ca24144d385dd0b89077e1458648821700342bd85810216077c2198439088210f41ad88db11fe1164199833b0cba0aac02889270d2e2144ade8291164e02e493e94c690a300749b78763134a213686e8a9888b3077c220843d11fe007430b88db087210cc085936f001a06bc22c866100a2213449389a520261a5c428445983be185c220843d11fe00740d788db08721624219810b26de003433486890d0e0c3c2b18459009e1a5c4e8884d11da269480992d50062331a47fc8ff03be185c2c484330882042c2bd800d0072162c4b986890d0e08dc90592d322fe14043a28e07048e30aa4b9c8ff03be185c085800d0d4225ca30bc2250c2d25ce1a283150c95) (q (ReplayFast.packedGroup 6 0x49ca3adc00d0502034c01c91830ab205bc9a18331066608dc0a282570cc718c405d43c5801a0a0406980c10b1200e48c18559098a161421b843d02b2055c1e280a10cc6000c9638399073e4fd414887b30362174c02882210be61d6c08887ed0f5a53dc4318877008220623d6c5890be61eb44c247ed82461fdc43487ed29ee1c7c4ad47f79be200bc6cc47ed90d22194a7b85fb14cd048e0918d9c878b0a040ab8159020a003406985890072460c2ac84c50b0a10dc21e841903e619a49d8891f040250142f980510fd21a5c3fb863307360e8c14384c1094212a43299413140a1fb41a68799078a4a823fbc8070c8d198e050828102b2003401c8559098a161421b843d04a6095448f83450716198a3dcc1dd10c6217c43b870d1031198e0ee828102ae003406980c10072460c2ac84c50b0a10dc21e81f313d6191c10282330366163ca0c866302261eb432b887910c6220443b881900820ebc5b747ad83ba28bc4ad8a671436213c02085dd0e3d198e08286690d2e201c1cd865707450e2e0978e0e850300342ac8039098a161421b843d0832460c0f985890cd20a0419a8209067a0d040b68171020a015c09e806f082208fc2e9866304ae0284ae78af707160e3c8a186af057e191c3d381130cf21a5c49583a3073601f49b1938a8f4f116402882510f5a1e9c386884f1032212441e84c1267d1e9e4ad88630f4e20a23d6ca1b10ee20e43d3c00529ed1abe317862d072602ea331c00d0ab200e42628585086e0a048c1833502e21044028843d0b12174c09e806f047e05b41a086630d5e450c31e890b25ba1a5c8a2862b25160d7ca7487430f2323fc4b9889a8e870ca449a88fc8d5f00e400684c50d5e1612331c00d0ab200e426285850502460c19a8171027a01bc11f816d0682198c357d2c7071e0604ae784aa8cc700342ac8039098a161421e82bf086e0a048c1833502e2104402885890ba604f4037823f02da04141a0833d041207cc334914308b2198c47d86af0226481c12880a1017a0b2c23d870d127224fc47b893c8e1b010433585ba8d5f003426280390b0a04748a284fd15ee0e2ca63466383e6191c33d863488bf229c96a8a1c84a3094448c43a3910e4b5442b4391816603f2140c00d0ab200e42628585086e10f48c181f30b1227ac134806f02d64d3c0b8958512164b74323869306621a3c027862d09fa076457b862b0d2e0e2c1c7838d017e36dc6d98e211c06334c6f487431c1909a618c820283e700342ac803901ae4c8c18a93c303e6460c262858513d610fc101806e83e700349bb80d70c86242c18a8271051a0a2405c8559051600e4963833b0c8204149e193230cd216ac0858585028212ac27e928b027e11a40ed81a900aa09a4219843511c61a5c0f942698b5609a4220857108ea0e8c4cf426980aa16ac34b81f312322e1412841f38a1643741949039199e3314a2c8cc2835310ec02683e2828310041b7410b898618e2006c03902161abc2c2865b26220032095c5890d164fc40b6400d821600e435785851bf60034357810b00721614095826906e20dcc9a6839109a61344099864500ca140422c81410d9a06a405080bd08be07cc43f887b103222043c88882835306a4357810b00721614134837109a24d34386414183521abc08580390b0a09a41b884d10c8a134c9a6888508be1aec0a089a884d31abc08580390b0a26ac134828108e6117a2b5c2c105c60b7c05c4539814200e417880b7068a05144d48209010a00dcabd884e88bf0284006812b0d5e042c01c85850cc615cc06084ad0c6619e407382f994be290c2868a510a72111c17c40e7850e039c9c542818142003418e812b0d5e042c01c85850cc615cc32493e1018212b443f8281099621ec3198679110214e4223850d05f3121c22f87a70f590a0618e93e10072161423984d684d300344d5831d025606a4357810b007216142b9864927c24d0c25682f9028221fc442828104d2135c439856b0c9e16ac42f83290b2e1a5486f824508de2aa234ad133207115ae4398003003a53fc032858f10f210746364269847a0c9a0a0c23d001a04ac33481a90d5e042c01c85850cc615cc31c827f063a00e42c285730c924f849a180c1095a132c134864f0006007497694ff035603a403281410b1e16941a287130c3e565c3fa85b30caa15aa327c1af036608bc2d24269804216ac32789110652028c13488a28c9f08f434a800b0652193c051863528b622f234ac92d1242193c003882500ca24641b1854109121eac3f592fe8c9f09fcaaf42f9801a26ac18e812b03521abc08580390b0a198c2b9864927c2030425687b91152132c17c89a910d6264c143835501d21c4c3fa86550b1e165ca7f8ca686ab000c0058007120a20bc11681ae85f3042c01c86af0b0a132c006831d025619a40d486630ae619249f09343018212b4970825706aa4ec470082c905d20bac32780210b5607cc15f899d05f22804496883714cd0be60bc938b050e1fb43fa87f7233e1c4c074869525d254dc0058aa7139e0be491746958d2a280c5348837125d2676442886710e6215c42f888310de16dc0bb842905f24562327c1b1035e163c2d28003003a187c03285b30ad6193c4ce87ed274a221a2b5ca51145e280445e856b14dd2676327828728cd22a635d899c8f7300344d5812b0352) (ReplayFast.packedGroup 6 0x118428888ab1176097c31e8b2f1185028e1698105103a212c41e80a30d9e1abc27681171092144c29d8b6902510666169827f017200740cd85830502002c0038825103a06bc051820903310a062308cc3048a32fa0cdc2d304fe26cc4518835014608540cccc2d0d5e369412f9166807f0414086801d03e619a40cc819b007e193c0d9822f06760a442c781d901720e2c1408a0110e626cc4518835132600f405186af05ba3692140c1f3021a19a40828199033600fc00e864f052206cc2c7822f067607641c58567110a213c45e828113520854ad1456783e6043400e8669020a06640cd803f0c9e09cc14881b30b1e08bc19d81d90716160c05c84590d9a12f42b38717103215f4435821511ee21bc08b88812472222440383a28e2f001c40e882f01461abc16e80af1b4a070c76546af9b523b3c0e18ee28b0721b4418889f131a028c8bc45678a22118425e86cd08b20f2c40c885708560b62288c0af1a46070c66244619a4e35340e18cc887970984a34438b8172007449e895b1286201443189f319e633dc16ec2610cad00fe00e8459125a2424488885f104a223c3668287000e10ac16c88fd007e077216cc2d9042a00f40408cc50a22332201fc5b30cc2172c49789150a360b743ea803f2739066e0cc810d003a16240cb90dd0b562a640cd82810b2e228c41a803f007a1e043d289428503213c45e803f007a286c3d2895a8337043400e81970b56437454c81990bf207cc6ab8d310386066c418889f127a00fc3d289b68337043400e81970b5643746a2903903e6003423f8261031a191c35c857f0b861cf40ab8d790f0e339a0ccc10d003a07cc006814908fe16940cc82370b66094486e81a720722a646a28d571a62066c0e183cb0716160c14087df110a45a49df438b9a8a07cc4d98943031a208435c838b12d50a0625f858305021f94418871304c203a21e5cd4503e627144ac818d10421ae44c0838b863a0992140c4bf0b061f9437c871308d603a40f780ce84a300742d281b31212244442f88250a5624a400391751a8a35943f282610e2636ea11bc01d0b4a06cc0ee82371222217c47e88250a56223c003803d199d08de2d2801d21ba2a640d380271aad066600e85a503660d6c48f81dd0f721a5c4268911216a455a086c1f3001a156401c8589098a161421e8437046e159c128810d023a06642e7867b0c8d0666140810d02ae0e2c0068251079608dc2c48039230615642628585086e10f40ee8697033217cc1e288510d2506660068559007213142c28281021a055c21e9183033104361288567079600342ac8039098a161421e823707160a040698589230610dc0f98669021a4a04346868f268601bc891874909421182086c0b90ab200e42628585086e10f48c1858906620cf419d816f0d5e01bc0d795ab0ec6077434b8743100a04342b7c2e50c6904366da81dd0d2e02e44018717114e04344e942518ace0f2c1c5800d0502034c01c8589116609440a2929524850946006828101a60e2c1e585670ab200e42628585087a08dc8c1843703e619a4082815902ae108c088825118a60afc22c820509521eb4a86826b09de23ec241933f098221b4435856f10dd094615f84590b1219a42e995ab03b217cc1048341044e1d2c892876304a21f4c9a8942b265e1d9405748b380724a5c05e8423240d159e11b838b0ace08dc1e6c1f30c8d0f2e1c5800d0502034c2c480390ab213142c28437087a013c02882ed0796173c1e6890b11664a0405e8795a5be1a3a1e6c00d0ab200e42628585086e01441e581d5087a16242e785b3009e0bb401b8237057e0e2c14080d308b210648c181f30cd20c7433d8679068a0a741e6816f00ae01bc11f85d70f2a23fc2848a67110628ac3f68a1891ff11644278819107a20e43f6c4c10a760c8a3cac8490a12296a3a5c8fb09060ebc4e089a311ee276a1e6c31d01a611642c4810502ae4ef42f984a92a1a09ac27788fb09060ebc1e644ef8422087441543cd91f6120c287853b09de0f321e5c00d0ab200e42628585086e014402782ed006e08dc1c5828101a6116421e918303e61624334892303b60824208821f02de17cc082812f0226044447d8483094212a4a63950d069a14ec1d7850f079613be27787b70f2908de01c800d230615642628585086e10f411b804f00a20bb448f892303b610440b7863d121508de00680390ab213142c28437087a247c1c5800d0502034c2c48039230615642628585086e10f40ee87ed067a1fdc2f78237124e18ac34b80b90e961a4c102815725021a3c454c4a10a0120de4a589590bb225823a5c1dd0e951fde31e800c8fdb003431e81dd001a156401c84c50b0a10dc21e91830b1217bc134823700de1a4c1e2869712160bc40a243c583ba367c6fb871f21ea37a21c5c00d0b120f1432e862d0716095c16f875b8c7a1a22357c4c50b0a4b1c1cf81b0871700342ac8039098a161421b9183078a197421e85890c5a173c1c580510502034c357875b0fda1afc2f7438b92460774a0292e108220e2c0b743c5801a156401c84c50b0a10dc21e891f078a00342ac8039098a161421b91830fee01444919405082205ba3fbc00d0ab200e42628585078a460c21e8c530eb51fb600680390b121fb23adc00d0502034c2c4803923061d6c03781631c021fb6ae6856b25be))) (q (ReplayFast.packedGroup 6 0x34c0f983cba69e191a0ccc00d0ab20094069810d0cba561c00f819902da0cd44f042cb80f64a9c37989fd147e28643cb87d88333003401280d30c7a028c31692f3121623e2051d2dd001a15642c4868b28fa1a22012c00d0b12009405182db0596066431692790eb50b6e1748039016e050c3188392859707cc165831d0c8d0b2e0f986470596114433c8632859704341ae801d01460e2c0d989a5001a156401c82db0b0a0b2c1ea86b9074610cc1e5880f13d90e8e01c8585058e0e8a1eac559007216140a084a902e10f2e006855900721614086801d036626940f9843306de22d435c8d45101e2664a7e42cb86ba00342ac80390b0a0e8c0d981f31222247454482cb087210cc48a836f12320d3c6b78d6d0d720fbc6bb43a3836640e46b289110a56499c84242db821a0d7400e80a3071606cc4d2823d00e218cc34882db1ace357c81c8d4d1a4e0714488891d07370d3c2e0438baa7e555216dc4ad0b02009405182e9047a043400e81f305b6095c1aa838b0d72186a1c5c1a705950d566ab8d311ae63634aea8031199e04bc68f42cb8366217c484892d0a560a1c16542db803a06cc2568581068209cc31182c710be2424496852b05970f2c6a242c7834e12020f4c6610b8e0142051c025001a028c48581e90c7a18e2140c5a512ed08dea0f865710da093c43541e9801a009405181130ab208dc59a84c312160c74088810505e2043400e81f3007219a434e862b0502481c0ee80a12b9e06d416d82cb05ee10cc1b784ab0182055c35c820506aa06cc2c7941910ca507c0f4838b0cae0b1c436438b939208d44d4435586de077400e85ab0f4e09fc4e186cd14010bde00e85a5088606cc47181a711d10a0608282f1003a1164334812f05ee014421c842f0f960afc1b781b3053a0d14104848305021ae440742f7803a116433081db043e0afc2d28209044e0a0486e8329034e1a546a2956f13190a06484890511ee2432051c025046e00342c4945b014602f4140831d0f290a060068559046e0094a2d80bd021a05bc0b680c1014600740f9869d0c56191c35c8281036608fca71806e8503516c05e80a1003a0a742d5827f21ba40e4140886d10de0b1e11a886a8503516c05094f7140212fc29c427f90be0a044964237804a00342c483930c6a1d6c051c039061e15ac9f94025801a1564012804f014602e411b863b001a00e42c484c30b0a0f4ca098635089609fa11bc0a3004a01340278037021a00740f9800d0ab2162433082ef0b9a248c0ed8209044e087c2d48237166a18ac1e9842f06de10442f9816f100e1a4c15c852b127508de2d480b9003a1e44194885f121224a44888825151209e421492bc81470094026804f014618b42e682c70cc64ec2051c037001a156401c8669046e04140cc92dd0c66130c2c283dd014650149a793b1018202841d1839b050313040734237801a156401c858924f21a243469343014616147b8819b898e18ca051c3d5085e1044a02403f933201ba012c03f014649e4086801d033600940de800d0ab204a4140862d0c6208dc2d5835d01764ec49388697126a1f143358701114d0a06006803f014649e42c486890d1a18f496f86328147009405c80a30f2201c449a85691dda073c76640a3801a15640518025037a00fc086858902520a0411b42d9a5be1a1a051c0b9007e043400685590072162405184c30b0a10e453e92df05b218d435092810d1e0b9e250868a85b300342c48281a5be18ac13fc63d0d0d028e05c8025037a00342ac80390f2201c431c8935098e1df434b403d8986131c31c4025807e00342ac802503ba028c19a822b02de104401e8215898601c201ec0390b0a10bc48f4025807a00fc086801d03e600342ac8039127a250c414889313e609e425f842b025200940cd88fd0432085405095cd23ae130c34b8585087218bc11b421591fa250c10a80a5129a18bc2d5895b0b2e209a10accef006233d2012c0b9100a33bc0128cbe8253003401c85890d3a01c48a885d109861df2051c03f0b12077405181d9039a1a8c344800d0c7a04fa01ec03f021a007422c81f3001a1564334886d10e6206442b803d10c607742d980a310d609d416a812903b2073419d86a310de06bc44382f710be1b2c3ea8219250504a61048227043e08ac42f94ef0fce220a051c1dd001a156401c82e72502076419a821f276208ac0b78071223e247c03784732bd100f643988190856215c00e8459007a028c0cd885f21ba09dc094419b80720a4432781af276218bcae640a39032215c01e8215037a21cc215801d08b202e4435828121ba217c05181af06660cec32e816f2502221402b886f0d9a01f437193b681470cf4110928110d221bc11a8dea807f043400e81f3020a00fc32e81990172028c436881910ae21ac13a82d5033606f410a803d0502437442f859f035e06cc11088830b1e219c36782ff22ce44b43c8862b0b6d066e051803f10c61fdc0ee869d25b9028e086803f033202e4006801d03e6028c3fb92dd0c561e4434e865903ba06cc55d88fc83330034316863d25b9028e2ac8039098e161420c865d003a11640518993131a226c417835504f200f4094cc1f05b1028e32e8105003a066405188a3007a20d2051c5590072131c2c281bd0d2e10bc21c82d304fe02e420c84590b0612fc0518007007a) (q (ReplayFast.packedGroup 6 0x10e0ee824d0b9d00fe2c48079004a00e40068559007a0214046843b087e0dbc2c09021007e19a42e98093020a13f408984ab01a60564629955b0146201c31e89630b4a010a051c025007a003401f8079010a024c01c8559011a160421f836f09fa12ac0ac955b2042314c0698113087607cc96e86930c8e0f14316862b01721e444bd8f0b18f23c3a049c0390ab222a49894085807a00fc456802503e600342ac80390b1202142c2843b01260154089931302de4d0c96f80d306621a2432385270c5a02f2049c025001a156401c80850b0a10ec220803d012605bc48f8922812700940228079001a156401c80850b0a10fc1b78093007e07cc27e84ab02b2028c33c82ef0c8e19741a240a3801a02142ac8079004a00e42c2843f06de00fc27e84ab01a6110421d858925ba173c31e8e0f0539021601e81f3001a131c24a83ca80f300f401f88ad004a00342ac80390b1210d42c2808d010a4c4c054816f2686408c247849306621a240a1844d082a01e402a4085807200342ac8025007a10d404691832bce161401f85890226104c8b084932b62028c36f85f10cc2115c02a403f807a00940068559007200fc21a85850986131c26480850176066404e819ba76218e2042c039001a1564012803d007e10d42c28085121656c42499160833300e40068559004a00f401f8435011a023c2c284c9258e131c2618085023a5484905410d83321612046c5850992043201fc085020a00f4012800d0ab200e42c48669007e0e4c96e868d2ba60c74069955b011a161421f843b088215c41b785cf0c7a060c2d2805512c6010e02192c729fe0a4431a408d807e0664006403f810a0094006855900720234403803f0876011c2c28b35156213141ae403f807a0234012831d001a47bc04285590072066c22083a90462161459a92c7007e131ca90419b810a02344038423007a4d3c0608025063a556c00691ef0cf616240f98559007217cc31e84950952161421f835b0b4a066c1269207014208dc04a822d05b6211413f81a7057250f44328d56846f028401e800d23de0214082802503e619a401f809704a6000c135830f29ee08dc2c88872861f27244f1824f1351066e0068559011a0c74012803d2ab616242f9863d00724d3c24a8585087e169425084a9010a201c8f7867b03e6024c0488045007e06cc16d88cd133e0e8ca1e82b8811b1624042802503e600342ac80390d1e02342c2819b01260d9a0cdc025007a0c3caad84410d2610ec2c485f7001a47bc48581f3049a174c1e2819b06cf5074905419b888210ec2c4824d0ba61a4c21f835b0bee025411686470b5218b431580bd0f223c3c3a68c791e15043604d8099045a4b1a046c03d001a16243478559092a5612042c03d001a15642c4816f26860c3c347403d804a0034046810d007a066c0428047100e12543454085801a023401e84c9098a4b6c26384c3010a0b1e1c58638810b0094032810d033619e433d800d011a1324262803d25b615642c09333098e130c25686690366021449689111232217c48e890d122a24943668179069e0ebc99f90b1055e41fa042c00d011a1324262803d25b606cc0f9802500c60434042819b0cf619e41b38559063a37fc2c084c7098600e431c832905d6447c0ed8e0f0c460b6c0a181570a16038c163903886cf0c7426484c3017602f409c825306890b6ea7782da8337003404681998986066a01ec00d011a131c2618633001a1564046810d063a009403284c506de160499984c7033200f43508345045a02242d588db1a9a009c664424d85de2c8201ec199004a003404684c50ab21604999803900ca043433c8ab10cf61a4418e84c9098e130c256806303e619a401e823d0d760bac05095cd068a04140ab911f045a022409e82310b5609341b38261070a069c6f290451fa6575483043858b5614ac49489191202177483143678a1609fa126c86d02f20e1a01ec00d007a02320ccc025001a02342ac85810072132426384c30682027ca9092c6821b003404684c707990236012806300ca07cc0068559007216242c28441011a021c04582f3021a1a4c323865d124e06641a2830f02ba058c34495870c5a18ac05c87911d8d066600680390b121a8412686890d0e0b7c1b38500821b16240128065001a156401c8585087610fc1ad806305e605040458087011a11040f9831d0c7a16940d9810d01a612840ab850103320a7493c868d05d60d14590899f07460ae4a1a9351287a3c3416dc869015d0a761ad875e833300e425d410d804a00342ac80390b0a10fc220831d0c7a16940d981f309561a2c94584fd007e04341c882db0539043619d8b21020a10fc21d800d0cd2201c4b18043280618d2021c441087616242e9843f0b4a06cc1ad810d03320e144478915008623f21c2c5a5034e0e1414a4199887e11042d281b3087616dc97487992a6e233400585c30bba2862086c5a5036604342db92e900162a62086c5a5036616ec2958e1e807f0d149058423023900960f9800d0ab200e4086802501a613242c2819907aa015c0a084ab0c8e1ae418e868b251600fc230806f085e117cae78ca088bf2184082800d09921624334801f22860e441a0833b009e201c0ec85d509ee1a5c4b186dd08be1ff450f882488c309a411f8341003e450a01fc433007d0f560cc800d004a) (ReplayFast.packedGroup 6 0x35121b6c01d084d08ae006803d098a132400e8581098e130c012822b07260db4213c2270366463488a85a50666198430f8999130e16cc415896b12ea219c4b280070a5d0db6211836d04ca0c4c9fd44238b560b4410f86210797069c2954393801a00f426284c9003a131c012823706d20e4c14ec29d05a2069c2f5806d05b10e4e006803d0992131400e8237134a131c2d589bb04550db62d589a5003a01ac1b64369801a00f426284c70992007411b85ab004a0fac03682d91202161c168808485b316249de83590d7e19842f742d192d626142cb890084571314264801d0af2160499984c7095a08ac11b82d10b5626941f58d4f06de1cca115c01d0456089c0d9918d222a163c2d283330cc221d430f8999130e16cc4b78965130a146c383422b803a16ac4d28d571a4a353c0cf87330a5608ac9a542d1898a132400e84c7046e16ac4d28d57053a1adc692429d923224042f5852a846f131426381b3231a2bec2d2833b0555012e72981f11ca100fe25b9354807b00f411b82ef0cc200fc0ed8227272900fe34e8236807b08dc177803d044e0b4201ec23705b20e4c14e823705de198410a8025001a162413283cb0242007c00d803d007e012c951811b24f500fe1c98265046e198414e83cb042a0bbc0128121003e006c01e8693006e003401c8589009e00fc2c285370a9a1a3ca948105025e45aca6581210006108c1b486f10e42109c4b888e500b64fda213c06b0b0e2cfc3958eb4884701ac415842310790da64ee8421085a28aa01fc215009e099411b866105de007c00d803d004a00dc0068669007e0da4059916b0c56191a211c831031a161c59f4369803e0e3c20c804f0d260dd400d8003004a01ac01b80390cd24a2c22882c106d2409407b80ed068a09c410484dd04d605d436783d513ba1bc4371880b25ce27344d693b713cd0f5641790ed09da3a2201fc01f071e15ec20c869306ea006c001806b007e2bdc8b580c109ba0f5437889dd084e20aa1eac80b0e424b9c4e68a350b0e371201ec00d0072155c33c803d0b0a10dc0278143007e02cc22843cb804a01ac00680392306155400f858507b210bc1e583d50df60924415800912d50f561ad806b07a2069c31583d511e6212c50c89fd14da28fc2a588b50d9212dc1b0935487ab165437b8a0687a302141e6c02d1aad0f2e01c800d0aaa161420c83d923060094035863d070a081c1248361130220ac4b5898500120a1425e91b0872708dc330802500720e4c1d193bd2b710e8e036840b0a610e4e11b82d98d3a248a14ec23705de198410a8037104a0a7410f82d18d3a076a14ec929085a087401288c70cd2240402d807d0de2202c390829d0cf619e448689250a7e043c9fb429da55a4b9c49942539cda3ad40f88e7e846f085401b8025007219a41878585046e10e4a038433087a013c03682ed03b616cc3048613040a094c16c833312ee0a749a4812110a624bc48a892d1222246416886cb097a4972090c06d040a0f6409086fb0f510b464638825120224bc48a890d041e016c168869885b308dc10a8039061e161421c804f05da094ca0381db263a1af410a9407009e0bb40ed931d0b121a24185864684a700e41878585042a10e4a0381db0b12003432e863d00e2185416c423780720c3c2c28215006e009400685890cd208dc49183930096094c217806d277a17cc1d1865d0c7a1a244a986932a52007c2d4810507b21aa21d1c42f0b1217cc3e5836b044e25dc0d84393842a0c3c11b8923001a013c17681db06820a7431e82b98f2618d214ec5890d0e158c34442378b120f742e74215804a00e42c481dd046e172c2e6830f053a0ae410a8585116201b42f9835927790ae610a82b8853b08dc0ee85cd04a6003414e8393211a4f6415c4393853a08dc0ee85cd04a60c3c0068039072610bc1b3429d83ba08dc2e685890d36453c14e868c872700940368205046e07742e682530b9600342c4836b00e218f4317829d0d0d094e00684c504a50dae1b58078870f12442c2436b803e169c0358121070a240449485dd12310d9e99983e0853b00340ee82370b9a0c3c14e8367155a190c31e802505da2c8410f806b22c6041411382090b9619a41b592a3222e01e400f85a700d60dbc241826b0b0e17744808385834e02121b3c1dd046e17342c4868706d61a22187c00d0b1215347fc429d842a0a7411b81dd0b9a094c15c830f003e172c2d48025007219a42c283d1116201b41028367039a0cd41a095290206041408d80a10d061a4c1ec861c86cf009400685890d1a046423192df017e128407e430f83ba08dc2e685cb001a162414b869b044e1a240d8863d0b490ae60ee82370b9a00e42c482290876073415c429d842a0a7215cc8950b090a7611b81dd0b9a094c012800d0072162409f888d00e2190431e836f01b21a1c225937c84a7003401c8589086e4a8c7fc8584842b077410a800c849b53fc00e833b164108de0ee82370cc208ac0e68aad0b121a340128119001a4b7c0384237923e07720f9c58711ca20f402d897083332364419805b12d104862c380a3849225c2049c12119d5021637d8ce680f316a400f8079034e171480c40798b5201ac4638825120214ac278403f8b0203b41c784aa807b009433d8679023d009600680390b121564012803d010a4084046843b007e)))) (q (q (ReplayFast.packedGroup 6 0x250c4a580610bba3aa475b8ea107ce10ec414851b1d32495448d451b86f60de4acf43e786b6251c1de8e9886b3009410b81e300721614373803d02520ab400683e70a36566c219844106b60dbc0f9805100960d644a3894b0772149459f846303e231e473d43598a5e239450583591079146e0f186e7007223cc4ac8a190a36460c21a835b00a20d64425451b94560184025852f06de0e341c781b287cf078c37383e7087210dc21d8a2b12b20dbc0f983238a5e012a10bc0250646233c01e8937055a0034334851b0af614dc2aa854d0aae25c4294898b0612544c4c08693042e107c35a88130dc61f84301858f0ac64bf42dc896e8ac706cc00184e3061e15ec1f28037010220ac116804703620ccc247451b807a0c8c49b82ad004a00e42c281290dce146c21f843b088210d44b7898112e20dbc2dc85318a62158c88083f321e5158e1fa83f1221914e680e900b07de4012298c52f1cc1146e37388cf126e146c1f3843712e207cc1b7852f1cc6396c1f78e588a5f14bc73c81c51d3d14be29781c51d060fbc73d452fa7ce3ada28dc82b126e01444b7835906b60e641cb81b286b3010433580591b390c8e156802500721624102822108c2080c199830d06b206c40c0869d0b0a02ac04594e300d90ab6012800d0072162435c82ad0aaa16140dd84330be208848be81b123064e5a156c6b90bae009400680390b1219a42fb85ef0442167c29785850a6e15340c084e309e214a428d830d05820d1499e8057074604140d682ad1742011c191452f8b1217bc2fb803903764b4c8be87448a5705d40bc885a8a4f03b490341bb880606ec1d1451b861a378a278c00d0b12155427184f1091d144e26195ca864b0ab4191c8e11442517c97342ad864a0c8c0a987270e521e8c40a86b5146a0ab4531432591ca23bc28782ad075e21643d0432382ea0c941848301146a29c453189cd08360c8c14684c1111114462aa85570bdd140649b82d312c913f600f824709ef022c421448f804a00342a6848e89e30c342fb44e3861e0b940c042f7886a10bc21982f689bb12446e444bb9336177c4b2448f9eca0602241c54b02a91206033820488c709246cb81f11b31118611081af0666080a22fcfe503de3f52226c1cf038642a2213c8cb00b620a216ec937105601044b742d9803e4b1c21a9582855715542c2849108190a7622095f884530a7474c404b8096398a10ac2e92049075e262843f0b09060600685890a9a551a0bbc2490e8e429209fc4c70c8d02964b2899b00c2234a024c0bf03021e44777802d1c5100f600680390b12085401e8049008a0294262843f02ed043646b89b900c2259a052c215007a011411480a5012204340eb82ab29fe008419d8291027e076a155c215007a01140528091021a075c012800d0072162426485850a9a155c187868f02360bbc8a4864683af003401c865d098e53fc2c284a7061e25b40c0410d842a00f405280910092011400680390b1204342d284c702ef16142a68557061e1a3c34e8182821b085401e80a50122003401c8661061e0432096ce89054225c2052c12d014a06cc8c6842306660cec32e89992a4a0aaa052c215007a04b49f182d9010e003401c80a50b5216ac33084c7061e1612052c12d0b12029413289230d3a0d62052c215007a04b49f182d9010e01241ad8045001a00e42c482dd111e244448a81772616155c2c284c3098e132405d891d0796217c052834f1df905de10a803d008a04b416e888f02ee4f8c16c8087009208a4006858b0b12198431185e90b66075c3438f7111710b7601e93e305b207fc10a8087045200342c482dd0cc2188c2f4931d0d0e19741e8cf710c650b7610a803d010e0114024800d0072162498585570b0a130c26480bb06521e4448f8e0e85b30b64102412d842a00f4024835b04520094006847f0b1204b41d4809d084e108c2d4843506de17cc11b896b130224045548595052a145c1e8423784920f640e8c91900c2231a096c215007a01140248229006e009400680390cd21b9c03985550b0a130c26384c901760b7409685ab046e0ca43c8863303a2383a11bc0bb06b6223c48e885f12222454052834f1dfa33e4226838108123bda096c4c9098602ec26384ad06b606cc8c69115046e108c2c787910cc2187c27185b30f7a11340968a010e0e280a226c44d1db504b6271953505aa04b4457871b069e45a486c8a1a889b3c040f88ee485bb011405d804906b606f4784896f12d625d44c28867069e02947688edb19f23bcc0058901066e463416e828b12cd109e024835b045206f42c483a9013a10d41b785f300f20e4c4b58971167e108c48085a9010a068445a44238366463432e85a487270dbc1b4818704560dec733829d83e239da115ce6903e239e20c3c9fd0bba27b203ccceb1cc639c474c8ea1033a061c91491f2807b0094006803d0b02130c26384c9098a0074115829d058e01e21b4ccdb03e2336203cc1e300d606cc3ee807907960924129429d804a08ac0f1806b001a00f426284c9003a131c26182370b5626941b4836d053a0f2a1b6cd5703de339a1b4c00d007a1324262801d046e269426385ab1a8a0f2c006803d098e130c14ec6610c6508ae006803d098a132400e84c709861604012822b06da08dc1b485ab134a0a746a2436d803a0db42d589a50846) (q (ReplayFast.packedGroup 6 0x7cc349898b2ace107c97388130fc21b44300860312d616e42c7859312de0f644c29545002a1974320862b0c5a2a5c024414187ca15ec629814088bf040c72a83e7816618e21f2c2c100ae01e409c803d001a11fc01c91830aaa16140948435086610bc028801f07ca0814480893712de260441585b9008216ea1f2c42f06b610cc2d48435003e01441f583ff07ca23f44a1882912b2251c14a80090b2a0eec6c643e58b52007c0288dcf07ce0f9405786b7084300bc7ef43e78b52007c0288911104a455c9af8077070237921f2cdcf06b60f944f4870d10690f9614a8aa906f60de40e18cce858301e409c803d001a00e416091830aaa16140948435086610bc028801f0b520d6c19283ff08060f9a192c4330b5210d400f8325040a24044c0896b0b2a0212192c42f06b610cc2d48435003e00e4993832511fa250c4e18828864b16a400f80511b9e0f9419289291222209448a915707020104953432586b616ecab8832487cb0d6c2d4801f00a22654192870d0b72212a192c35b0b121e044e18838858301e401e8025001a0c9416081410a9a155c0c0852907ca01cc18687ba87cb081449b86931cc63adc0e28e82828301e409c803d004a003401c85850252050421b843b003e16a40368121040a24020a0c3e500e601b405581410f76022c04385a90636108447e883707b110861ad8421123228ac50585b9084f55c42dd44218b520d6c2108915143228842ec83d88843373c2d484210ffe16e433589fd078e0a52210d57112610f9601c8205126e25c44b789810b7214c491f836f071e075c0a642c1864a01e409c803d004a00e4160858502521104123843d087201b41ad820502990b061928079007a0094006857b0a6e15342ab830f0302138c29492910c3e24dc467807312e2262c19a820904620c24160882b020a10840a987270dc601f401b83e5072e109a192c025001a00e42c4832518a610e42c289490aae060427882170a520c34aa2822507460802192cc53004a117c03981ff00720e8c09e85d7001a19a422085e90b0a14dc2a6818109c60b041a281050cba0c9222fc139001a00e42c4845f0b0a0604288821708c70c349dc445f807a454422f8c52872f0e5c448445f848e10f4220860d06de0d6c02883e7884e117c0e88397835207146ce41d191fa250c04286fb116905360288901126e25bc386882a80f316240f183e7227600940f183e700e6074409c803d001a00e402580790b0a15342ab830f0302138c294814d072e1a4c7548eb71d0607144a5878f128d0e5e00685570a9a14a4271830f007a187c19a9407091e0b4c8c48cac829b14a401281e300e600f401c83e507be451c0a68357072e1a4c925861b066a0d04118859d0582251431c439792360a820a6c35d0c5616ac55b83cb04a501e601281e307ce01cc0e8804b027200f4006847f0af604a403c8439086e10ec2d4836f003e048447e852f123101e6025814d00a2024421f844106de0d6c1c98eb71d06071403c414d8096078c169814d084e0d6c1cc839706d207c41ba8253193639ba1f3c1d103c600f4012800d0072460c2aa858502521b9c21a842f00a20d6c1f382d288bf395c4488e5919ae0dec4a144279ca639ec7408c791b3107460f18025001a00e42c481d1042e161415683e7886656e21acc7331a9d0ab62c485f3088207ca10bc5550aae17da0e8c249007a00340e882170aaa15342ab852909460f5a10bc1d103de0c8c124803d004a00e42c2812920ce0714465842700c210d44a541d18646092402b81e3027200f40128039042e161409481d1086a10bc0288427089a0f120e8c0af064609240f181f303a210fc220819f0b52429210bc0af064609240f1803d004a00342aa854d0aae060429481d1031a06740868d5b042e232c030894a842f07cc02b844d078a0614052808f265504e601e8025001a0ab410b81e3027215ec2aa854d0aae01cc29495130d260d640f9822d013a005c1b783d707c700bc84b43d7864607bc833905920a607141f8894a86b33aa401a8e828647092422f4139804a085c0f180390b0a1b9c01e8129055a003409c9183086a10bc028835b05a6109c124871f089a40740e48fe485a7078c025814d08c606a44a383b907820f1c74a41a98386073c740413986b2009410b81e300721614373803d02520ab4006813906ea075c21b81f300a2012c0a684630bba252c87680411415053675b8ea918f20f1209cc359004a085c0f180390b0a1b9c01e8129055a0dbc1f381390a6216e419181e303e6018421d88e08273009401e82ad042e00e42c2812906b20f9c0f1813903e6092421d8a0b0b7242a40f790668273009401e82ad042e00e42c2812906b20f9c0f186e7027210ec50585b91cde3a040f88eb682730ab4012821703c600e42c286e711ca0c141b7800d007a04a41ac83e705a608442fc82a10832110c41e81a907c600dc03e86f10e42053428d81b312ee0f5c00e81b12b9e03b40588139066a0b049e190d08a3717e49cb43d7836600742508ca0829b00e42559397018206cc4bb814d003a03b40d88105067a050a169c36f04221b3c2fc81e300721614373835b07a649540da843b095607cc9cb83d7009606cc4bb852f000600740d888e5107a11ac8b593b1060a1b8c4dc899b04ea0b4c3b743e786de078c37382a11196) (ReplayFast.packedGroup 6 0xd3c4b5470d8b0a10cc9cb470792e225e41b1896a8e0b003401c854f0a091c06a47947a8def275451a866f14611b7e01c835d06be131490146dd8b1217dc09646d587021b54a4042b5856a1b74a7a8f868dbb0ac41578fc6856b41dc86a82b51f2d1b460ad85848d7f087c101833103b51aee6a18d87033e34ba254c4a901bd1ade21e85848d630c4436341f58d6207dc0fa90268d6339ac0f88e7a8d5f110403746a9a2be037a352c1db27d20772351cce31a8207bc6a946a18b0a131c634469b80c64a3a251c4a320de52247bf44a38d36128c15a90c48d373e3c1588fb28d33019400e44a385660abc847438789460e1a249c4930b091a561cc835a8d1f4d3c094468791aa2a9434381a320891a363bd83508d13422434482b505623e32344d1531ef91a1e0ce8aa48d07353466e81ef1a750e5e0ce818883530e5c6cc81a91ca519ee1b78373094a480a33cd47120d919c6a6694432a2119a6010809e8cc708840d84657844e567230ed4611fd9186e82584e52085092e1258e188bc7446c1de91da8ad7113c229834b0b1a530c2b5865908ca178c82f839f0b49185600691388c1f1564069816c8723133c1c84603896230c22e5c903120200022e4c36f15ed171600980d88b8715240a941518a9205422e0c85f000116f674082b11d1d14a614585288b734c4c0b5855d06e516de0e3801e8b0f51bc8584583a8ee42c2114c5830452399a2c1d08703de07d4824457d877a446c1a8845506ea16f22bbc45500e115ae32c94c30c920c5c9d741338aba04ca2b4c60f0b4d159e265905e8ac714f435a41f98ce207e46f582b31bf114c62258a7c8a5f1c149b2452b887a16740294529844206ba195c179065512be25789ae8a4b05ec597452388e61d4217bc43105ed04b6103812c8a3710cc4714517861215da133c54304cd144e29d90be8a23065c9a844f18af6468212ec75504b9120e184848289c710e47b643558d4a0d52247c3152b7d115e18a93e087d3089482343e588120dba1cdc2e518490d5629195e88417196431982eb2999073e32485570c8d071e0ee822724ad062e21f80172a0105068c981908253192c323941115ee156403cc4c70b0901266d780271dd500f61228e62804b0c6418980d8801b003402484c3098e18e403c8025007a380435d85ed0512191a01ec02500f2003402484c7098618cc3488639007a15e409484c50b024ccc26486670a26062c9f1864f134a05020c5c01d29fe12042f585a4828308f41c5864f26760f2c1aa4025801a012401e8579025213142c09333007200940a083df12dd05060068049098a00944b584c910ce130c4ba84c70c7215e42c0933300720d3c0a086bb052254fc96388f1120105060068049098600944ba8515098a25ac1a784c910ce131c4c282870142199c0c580030016193c480402580f2003402484c7098618cc3508025099214ac31c803d0af204a42628581266612b401c866902820a4412b864f0142144c001801d29fe08b42c785a524920d142eb85e705ea073c16081c706160e6c4a388e1143628844e9820b25ce1b341f4439b8736281c53883e514910e6e364839b11ba250c50089cf25ce082c1f4c287059a456a1cdc39b11ea239c1f2c28715390e6e364854b25ce1f244088a4322d24eb2160c52b10b621cc43d8acd1112172443b41cf808e0fa20e3c1bf01d61c2c389880b0fea1ac432a8a70837f09e414389c8828300340248491001a012426384c50b5600f42bc81290b020504adc862327ae003402484c728764f0a0a0c0490b0215e4206807882730a5428b8aa880f3003402484c7098618cc35086910c7200f42bc8129098a160499984c9004a00e42c4836f00f204e402b8141037e16ac96383a9038e17cc11b41c78b5624dc4c2886712d622fc48041bf82820034012803d009215e409484c7098618e431986910d4201e426285810b120a4411681b1068a1694a8986bf0bed05060068049004a00f42bc8129098e130c31c86330d221a8403c813900ae08148be955b11921afc09f4139801a009401e80490af204a426384c30c7218cc34886a100f213142c084c90b1204e42d285ab2a7e08bca8983450d7e17dc381813e827308f4999847f007204e4963829129fd04e61b781b3027201cc0f1933b057e0f2c0a08d8d20c2416c80b414183660dbc0a088fd1286253414a839b155105061b78141200634c47e98fe31ffa071c0df837b11ba27b443987370a924e0a0a0c1c5015e416c6ab413983660ea40e883cb1cfe3acc0e28e5e80f313141b785790b024ccc26484c700da00741c581b3134a01e40f981d119d2336c0e28cd680f31314263838b036608f42bc858126664cec8be83cb04ae0d542894049807a009409c82c107ca012403c915102821104123843d00a20dbc1ad830f1b9e073c210957116de16ec1f889188843282c470805d1071073e10b81cf03921082187c8cb1296017441442179b9e19ac5b7818187e2282a0a0c03d00f2454402483e50582015c012800d007216242c2818108c6085c0f982310c3d01e602483e50582015c09c8025001a00e421c89490b0a155c18781810a52115c55b80790752118c0f94079a4be0e7431585aa80930f94160805700f204e401e8025001a00e42c48669028216142a68557061e14442948205120224dc46789711302))) (q (ReplayFast.packedGroup 6 0xac472781011f790ab602e80a3001a390c7c0810187e20fcc25184e706de46441c782ad22fa0402133c05d03eb1c04006875a828700e4006850500ba28a40a181698ebe0aa20a1c039001a14140848a2900ba028c380858908a2114c6278585028619947c58e4f1ef207bc4b8820522fa05a496985ef0e8a3f0c0cf891882d3028c01c800d0a0a13a4229805d0c861e8425081f6828719d43398a351462190c31893db046a266a084ca2900ba028c38082af021e0aa427488e480bb003401c805d0a0a1d342a8810909b2192a084c05d007200342828551058a05a4ab089d50e0216244b485f702760184a62405d801a0b140b4956113aa028c01c89db0ad2132402e85570b0a04244b4806102861b1c31e8333066a05441d789d30f9610e421d843703620daa0a8c1f51d51050e01c84c90b0a16242f98ed525ee10e421e890d048e1bec1ad836f139e22d46734109aac22754102917d0bd20c6c2eb89df0c7a556c0f389e30ec61adc419405d814615a4264800d058a276c4ea81692ac215242c489e704ce0c24102917d0bae17bc89a88150e5201740e5913f01fd0176060917d249a0c2400682c50072120c0a8805d021220cc450934507521f4491881428ad3003416281692ac2114c0e580df0ad213641334569801a0b144ea89d908a6276c1b988d106c6273c05181690396037c14695610c7e278c2dc8205249a4d149d98703276a175c419856913be1ade486805d0df6164cacf45b98146003416289d513b2114c4ed837311a20d8c4e784d305521d5401c858912d207c43e285f30d821ada0b4c0a30f7a13a43c385b902d20c54347478781464d0c06980d10c9513a627480d308a5028e00682c50b12028c3d287a70f5a17dc3c389d52ac225a409d87bd13b63ddc3e290ad212e13ac7c447c5801a0b140f78e4d1d52315475d47bd801a00e42a985048f5b162410280251c351e1e05187a70b121e1c2fb84e68f4f4d0c3cac0db0c8603623c3c701001a1e5405787a705664264742929b0f0d1e9605187010b12052406d80d90e9a190c26c85f704ce139c3ca87a505661e9e7c08e4304921e1a3d2c0af001a3e2c94d810f12f91e56380800d055e0ac47de8f791c9e07c43c3c3f312e1139e380800d0f2a0abc1588fc889b31624102924d22fa1c0c2f74267801a0b144ea858912d217dc09d80611c9a3aa475d8c551d05028e00682c50072139c22284e9014621c44ea956109b2276c282874d0aa227644f380c5096a099c4b48061122d099e10285e50bae099c4d844d9801a0b14274956113aa1e944b4806109b23a1472184eb1cf5136600682c513aa13a4ab087a512d2018426c84530f4e1eb44d880c30f0e1ee662a8e368f5b003416289d509d255844b4806108a6162432193a10bee04ec9f68c551d511e9e4ea896900c200342c48e3f1ce6030c0f889b12a963aea3d2c4d9001a0b1427495610bca26c4061810d00621e1e78c8e2b07e24e8478b410d801a3cec78a84eb1e81028e27384e90e02003405184d903ee04342f287a1015e09844dc88d7021e3e043c38e428f431364229845109861c040068039055e0ac47de8e4f1ef209844dc88d7075e0fc402e89b7094620c421d8fbe821b1364380800d021a0abc1588fbd1c9e3de40f7878712e104360fb84d908a613a43808589015e09843d082b30cea390c08686430bee262c1248f888f431364274800d21323a147c5810f11ca1e1e9d083f1094507de380800d03ee0abc1598f4083ef1c040068f1505623c6a051c4e709d207dc9f580a30e9a28a4477805d10921e1c030897c8f0f1624102878725de556a3c3d17d249a1c0400682c5044a1c0c10090cf227e2cca3a6c00d007257ea051d3eb09ce1c0400680390b12114c1b98505094615440518205249a45f43a685ee814716242fb85df07ea028a2efc00d1ec20ac479f41f789ce13a4380800d007216242ef85050af6125c2a8854d09461e1c63a875127864ecc2fb878f0f2a4a6c0fb82b31c851e56380800d1f120acc856478f901225e23c3c4e709d21c0400682af05623ef47278f7903de0fc43a889710bcb4f0c9d945df89ce13a4380858908a628a444088ef018627049e1864327424ecc53185f712fa01842ef93ed055e3a0a274d3ef2bf9139e00685890a0e1d540e585b926264d0c0b48315063217dc273875f055222044e08a4b018e1792273c755001a141c16289db10e227644d889690552031c0f787ee8397003428382c50396276cab082a90efa052c27584e9005a3a8a0a5c78709ce3ac40a58f5a8f0f3aac0a58f588efb0034162850713b60aa4a6e877d005a39223bec4e529750aa6006877b05523e2a3bdd5f5001a1fc20e5c00d0a0e1c043af81cb056642648508f411d0a139c0a588ee83971d7c3aa800d0a0e1c046608f8b1e2a3e0472184e504c228a447789c100c24f0c0e5475f8e020034157875b8c5233023aac00d0a0e1c041628f75015e276c15794be8bcb003416285890bee1d542f2897112d2128c1fa93ea8eab1c0400682c512363d8479f82b103de25a23a8cf8304c20aec563474d8e06192a3a5c69303e633aa3a4c32919fa33ec37f8cf88e8f37b44dc47438b4a00740d983cb134a359239ecc690b091cae189864a8e3711942c244818b4a16ac2f58461090200722e3c5a50b8e545238bc96f12ea) (q (ReplayFast.packedGroup 6 0x78c012870104c206341be890d01a60a5c3e8806a8383003416289b105fe009401c80e102f209e41bf80d92a0e058ca7589e70d9212542c283cf0a0a06344ed890d0a7a128432382a91ed607c40f29135102e48bc16481c10cae24fa1bfc00d058a26c4380803906fe030c13095610d1615643aa95e3079f003416289e703c600e428289db1eee04ec2ed89d50866277a1bfc701001a0df43138f3486fb1c04006837d03e2189c7a0437d8e0200343138f6085770d3c4eb42ad8e02003415642158c5207d6380800d19820abc15990a082d307d4438414b8852164496841338cb61922080cf83057621fa062d5732909017624a858480b344840c9402580b2017406281010af64a3c099802501b504ce02e870500b204042188435003a03148bd89a5029615ec94787010bca0854099847f0ea1052e00682c5015e352c68b8c551a81009601280d9277a190417b413380ba0314102810107fe10c421a81e30e0a01641f58701001a0b142f2821504c226c490b84a28203031402e800d296604042aa81688203003402e80c529660164080855d01b604362f2864a8203003402e80c5296605a2062c05900ba00e4080810d0eaa03140a5813301b5052e2aa8493081d043602e800d00724ca494995ff081d0316080805d007203148c18555081e137420940c5801a0b1402e80590202052c086837d0e0a4a4c3af82a91102292c06281690aba23ba1bec87102d215542ae81f593b20314ab041698072103c1c3887d0c89043602e8705001a0b140fb896913b604340f78e371c5613ac71f414b820201743828059001a0b1401c918f26861e9c8b0934d08a21d540b481f72ac225a44ed877d0552052c0f787b882d3017438280390202463c8b0934d08a21d54380800d058a09840fa8643136205a44e041f580b21e9c02e855b26861c0401c83710ea255cc62f816b851218e2080c05d0e0a0164380800d086a10c40b581010f4e07d431f82150c7a4a4c3a88754842b007400682c503ee340443889cf000e20ca0fac05900ba10d4218801d08660bdc2d2842302df2694084c3cb0ad9040602e84330e0a16242f88207274205ac02c805d086a10c400e87050e0200341628101055204244ed888113f22124003903682031d540b5805d086210bc1ad8433086a1c1400682c5020207d44b481f10f89040602e87050e02003416282af13be276c08089d282d7016402e84330af616249a1816b02de17c418a9331040d06661e581439b0e18946c8405980b24d0c02e855d02d6034c247864a816b161426480a389aa191202cc0a300ba003416280390e0a016410a956113b625a40ba853f060a0f3c0cc8e471c9e054c7208c3b09ca137c39081f1200e39349949293028602d48c18e45083210d421989cf0ee220cc4ef837f06fa567a0ccc3cf00b20034162821512d201740cc81ef086a1d5499480b4879f0034162805d0e0a08544ed80590146390c1548199265210d405a421581461c040068215055b189c7c54215801a319c380410980ba1c1472182a911de25f402d884880b3028c02e83eb001a078c102924d22fa52cc2f58059028645842518267021202d42aa864b04b217949da88c924460dd42d4801f0d523eb40da86888213099c006805d29661c142178215142a0424a828f8a84cf1c0400694bf015d085600683b700ba10c41ad86890832128c10285d72966078c1f58701042a08e446b89cd1382488c0ba82fb0a7e1b2433a850f06ee473210ac05d086208140f183eb04b20c4c9da922309fa510490a4143880a0ffc05a41098e020ac433a86731ec60aa453984510c620ab44d64059840a175c02e85eb001a52cc9268705058a00e42c4956113b6279c4ef81750a7e0c2402c8215076e143c2128109028620cc29793650cda1f944f2879d0d560f3c01b95aa842b0034162805d0146085202cc00d058a0174ab080a300b208564e9842f016a4ca43be4059801a0b1402e94b313ce0c240ba82050bd6277c38289db0bae4934051850f084a04240a1883300b2391c1df850882870034a5989e7040a175c21a9345016a273c2aa860313b1042600680390b6616d435589e4820320cc006820512d206641148151077e0ef42758d891ce5028e018870100ba003416280a30e0a1dec4ed82b30396428205ac0390b0a103c26484d306e1028e02e800d00724ca4282805d0072313c9948585085e0034162845109d20af408080a3021218c405a821505264b8445888a1112655ac15a4109931e234c08789a282031c0400682c5297a3f9c7ef84eb13b5028e2288701001a0b1412280a30566276c45084eb01663b9a051c00d08da3bc202ec701001a00e4051805d0202050c13394bd055e0acc08485070f7a3704472810711560854059899b048a3bc2133c1430202028c0068267092e141c1548a28892f00347c58f630e020b146e082ad133618c443086f709365502156c24508da3afa133c14300ba0034080870105621cb47278f7903de25c4926917d039633046e0846d0e02003412b8ec9048a266a0e5c6290e01050e02e800d0286128c38081cb04ce0ac472783f11f79099e72183f11f01072e00682af056642641f88e848287040424b83730ab212940e5410180ba1c040068101055e0acca0690988203050c01c800d0a0a0174051870104ce313c2748585055a) (ReplayFast.packedGroup 6 0x175c012858913ce192c32386c903820c0c32e896903fa07fc1a282c90376018c3078069106621c44ea85ef226e167c486845904f2205c10c922e8377003416289e7038225a40a586470c96131c4d883030276175c01280570e0200e42c49561074606ec2a580670b0a44d44ea8499102a1ca43aa82611b89052e09d85d7004a015c00682c502960c840fd89e303da190c9bb89e72ac207042a58969226a07fc1fc41fb801a0b1431f81fb13cd07b60a5813b001a0b14326864503da52cc2f389690422277a0f6c13b0c9a1914361814b004a003416281ed06ee09c4039828b0bd2243410d89de83db003416289d50276193432286c113b212cc0a585d7004a015c01c80c104da090c4e781ed03d6036c05584d30b0907b6104858912d217cc106890d0b4206c20f5c13b004a003416285e900c6277c10e8832829704ec2eb800d058a0ffc4f386430c7e27644f181eb08ae1a2c438826d029617b42f489d513be107c968858f0b26198c486414b850e05e434580c10d9a12cc09d86c30d82175c0128057001a0b1401c896905e616140a589d5027a15041a282c90486273c6e584cb0a06275c4ed8755088e0aa424381ed245e1ed2121c54106c656cc3d88488829705e434580c10d9a04ec2eb8025001a0b142f380650e0a277c41989db085a052c25789cf0996275a0f5c00d058a0ffc4f3863f13c6190c4ec84b3004a04ec36186c10072090c13880db060a0bcc0f543058276175c012800d058a17b42f489d500da277c3e8841f121a55742c992cc84870034162956107fe279c31f89e30d9a190c4ec813b0bae009402b870104e60a34144828b10e205a44c7890d04860c144b485ed0bd227544ef841f1139090e2a2817502aa1c94390870f0ed2090c3f143ff8276175c0128057001a0b1435681c112d207fc0fd89e30c8a4ddcab0854b061244d41fcc811102a45a43948483018209c4146938b10e107ee09d8025001a0b140e0896903fe175c02b865d0c8209c44ec80c10a8607ec0b295610612535a0fdc00d007207ec1e7c50508a507ee012813b2456003416289d90d5a00e42c4850313b6234432d8585080606ec24f89d5087a0d8c4e741c18d5a04ec2eb8025001a0b1401c858903c60c1c17985f708161c142c289db0a7a44d440891690cb60034162813b004a1c144ed80390816161420489e30c8a460c2649333091a273c4388f9f11a20de49c84163801a0b144d88969060a04ec2eb802500ae1c040aa87250e4e1c3c3a781fb04b6063448687d1035e55f4438413b8382058c012813b079e192c2af86c50f7601ca1e7c025057a05941bb413b801a0b140e089d502c6009402b83c913ce192c32282bd062a0ddc068887102761a6c41189991066243400d83ce82770034162802503820f244f3816313b227542a08057007225a4037813b060e44d440987a32b66273c21f84d10b090f2600686c727be20b20e0c163004a003401c81c10c9652cc2ad932d063a1b9c1bfc1330b090cae26780f11661090636682410dc1070600682c502c627641bf837701a221c425a802500d225a418a932d13ce0c1c2a180651066083c2ae81c100ae00e4a439573139e10ac003807f0de20cac40587ab0d66121c22284db0a06276a1bfc1c1001a0b140b189d9004a015c38095610a8a0dfc99689e70612120c39488150c4e1aca1bfc00d058a058c4ec95610a8a0704012805705ea0cd418b831302aa25a4394881513ce27642a291350bb6277ca618c9083830034162816313b2009438080390182070413089b106ee05a415e828d0e0a4a4ca43827113b6135418982a9264e25a446881f1090a00d488343778d160c54322865d04e10af603983130f75070600682c502c6276401280390eaa4a4c22985050f7a14b4ab087bb01920c4c4d841638e02003416281c112d2058c2aa854d0ab255843dd8333062626c415e80c1018609844378755227e31ba15ec00d058a058c2a689db057a1d5424d8f131e6a13ac79642bd801a0b140b1855713ce009402b85592ac2120c39488150e4e1e8c39291690e461e5c2aa81c112d21eec19a857b13aa0af42ec89df0c3e16cc310858f062626c4364830902ea15344ed85370e02096c359866d13ca138c4e9865108360ebc28789e307f20f24ac5859d06ee273a15ec00d058a07044b481630aaa15643dd83131362155c4f39561061215344ed8537004a015c38091351eee205413087290905058e00682c5038225a4012803927be279c1bf8585057a27540b18441087e022c4ef84610bb222644864163801a0b1415e89d5038225a49ef89e7004a015c01c875700da20cc0b1823f01a62664963890d10e20f3e4ef80050bb2567c2c783d8857b00e41bf85850832003416281c112d24f7c4f386c9004a015c8c18435086610bc3ac8505139e20cc4ef89d32ac2276c0bd821d0a1e0c242a583cf10de0ffc8e391a7097a1bc44f187210cba120c0a982bd114212dc0608a7913ad0ffe4e98589006e0104ad586bf127d0f3e0bd84bf000e15d4895846a86ff003416281c112d24f7c09f800d058a07044b4831306fd07060e0802503c64ddc03986e700720aaa1bfc4c7092a09c40f2c289021507060f18025001a0b1401c81c110de13240f2837d0ab2183c2c2831d079d0df601c80730dce15542c241e5801a0b140e0886f1362))))) (q (q (q (ReplayFast.packedGroup 6 0x24442518379070240cc34481c10151054e0648701007210dc0a98584838313f4999414b81921c0400694bd167219920a2c0c90e0200340a582af05623f0a054c0c90e02003481b95311a310126095805d004a041c0ff81fd03da032438081b105160a5c0248b2701ba0702024c03903f2161402e8025020e07f409581b1052e0a44145833b036607b40648701001a11fc262933309860dbc4bb92db0d1202f425180a90b8a05140fb879104c20124a8c8ebc83f30174012810703fa04ac0d88297051606cc0cb81ff03c607b4064800d1bba022c251806d003a064459383750e8205b623f92468257017408381e303da032400680390256065c0b6858524b6128c0c887410f161964306825d0b4a0a2c1ba92bb0c9105b6095805d020e05b4a7285e90b3e07ae3228647092a20320b6c4d10742131429486488257041c02e8039025619742d387630b5617a42c284c50c8904ae02e8025020e07fc0fe80c9001a00e42c4834502da018c0f585850c1a510421b93e903f256ac0ee82b5132a009c09541eb80ba543c26884c50b4e17a4322416d80ba009408381ff007201b40eb858502da09c424a865f01b6134c2d541d7887e51020b6c65f02d907063a881f682db017401c85a70b5617a40e0410780ba009401c83c902da08944cc826906620ccc189806d088240bc2c2865f020e16ac0e0c1d70c95041e02e81ed01920094380803908c21f4400180d9010607dc0a282610202227c43689c911ae130c16781070e3226f20b6c05d0192009401c816d057a1eec0368333066a070423081b10fa20364045801703ee16142d284c7020107060e0802507920324273812b0375070602e816d0f760cd419980250792032427381ed0e02003415782b10e5a07040d88fc3033e06ea0e0c00d019201740b6802500da07042308083004e07e20e0c0250072169c2d4865f038105b601283c90192139c02e81ed0e0200342c48319047e09940b68837037604ac15782b10e5a14d4562819f033a07e42e98fc31a42548c1ee412b83da0324380800d007204ac0cf819d0296169c2d484d10b0a0e7c81b8d18837724a449985d91231052e0648701001a3e1415990a680bb0324012858900ba06ec03985f30296139c1e4869283771c0406481bb042904ae0648701001a04aa0ddc3eb037603240128701001a00e499481fb09461c14949845108fe130c2c2837d08064ddc17384e703d6176c11c89cc83d703240f687010472485a0ddc0c9001a06ec0f5805d004a1c04382929308a2130c1be9377047227120fdc025001a00e4993848b252506ee02e80c9004a162403985f31456052c27383c907ed04aea5e8f6280bb0324095805d004a01cc38087bd08a608520a9cdcb042904ee25d89ac8257032409581f7007200940aa81530b0a1254064800d252606ea02ec0c9004a04ac0fb803902aa054c02e412b807200940aa81530b0a0324006812b07d604ec251934d0e0a11440f5412b83da1c0413080c101920094039812b0d1605b42738315034904ee01c81530192003409d847f090a0f3c0fa413b83da1c041308039004a05540a9858502761c240a4807303d612340b141ed81921c0405782af04cd07ae06481bb842a1c020b1c00d0c8a179ca434153827600940068579029601cc1be840b290d052e012852d01921c042c4931f0ab205942af855d09ce114c0fb837702c504ee06480250e02197409d84e702a6052c2ac852d02ce05942af855d08a609c40fb8163834a09843aa414b819200940aa87010072052a0aac4330d5d054e064813b004a1c04006807300d608c4817865f06fa4a4c10a413b8b3e0324012870100720bcc09d80730816052e35082148277009417980c90e02003401c8589263e161426684c709aa1344227802103ea04ec2fb8065134a40dc3128d208277131c2b940c9804a003416280390276052c0dd86c101920bcc2c2815313be179c039868b092a15cc3244153801a0b140a58039027606ec360802501920bcc2c2951713ae12b44d8896905fe015c38085890bf208442f9870513b611443aa8261031a24340a9883300ca08b4ab0853f02aa058c392865d052245a44f184b9131d054e00682c5029626c4380813b004a03242c485f90be600e40dd86c105e61614a8b870508a21d5413089db0d9e275c361807502f610b481884af092a2762064c13b03761b0c00682c5029626c42eb802500ae1c042f481fd13be1b3c0a986490cba0d1416480c903d6018c419817b03da07ec48682770ede097c3de84530ea907ee0d881af0b1e0c7a0f6c00d058a00940648063106600e409d81bb0d82052c0a986490ae616140f585ed13aa27642a085e913be107c2eb80570f461fecad9894081930034162813b037617b44ea815313b21504360814b0c9226c42eb802500ae00e4ab083010192055439387a32b66273c26881c1815616120a9c00d058a04ec0dd85ed13aa17a44ef841f0d9e1b040a589b10bae009402b80390c7a278c13d81c12ac201b40ba85490602075c4e793bf097a1fac3fa879f0e421b941fd815309c214144ed41c1801a0b140a589b1037618f44f1827b027617b44ea85e913be107c0f186c30d82009402b870100721a2c17381eb00c6183c06085031066116443891d513b61d542608f6b04be090482d41bb801a0b140a589b10276) (q (ReplayFast.packedGroup 6 0x1a400780c5023d00fe00b803912d6012401f89670192219c0548f2b1a7e030c00388cf00ca20aa064c555001a00e426495872286161419984032915012600b80af001a00e402484c9022e4c9c4b4952b2069012600b8555001a1a6496d86e706fa579c02490350c4e4152024c4c3001a00e4245836709fe1c5c4be861b2081005e01c80a90092005c02b8555001e041400680cf12d225ac08b88670d32008400e92db097e0df4467822d039a131c49b89851b9e0a1c06694ff0b1e2bec35880c91315033600680cc822f015c2aa800f020a003401c84c90b0a0df4219842f086a057408b81111302007c41582c312fa225c483829725120b244fd40cf8aaa00e4033801d003e132414b82210e1a06c2024c017001a00fc0248403086610bc200843506b604dca5984610c8e561c06789a5004904de006896912d6259c41583b5004a561c0038866818b00340348e24809300e42aa85850986132426395e7007e005c00683870c8e52cc4b4896b12ce0ed402485e70b4a3dba01fc00d00721e34320803f070e05141858137058500fe21984010189005e14f8017007e4f0c320805d020e051421980c5886a0bdc2d28423134a03120a2c1072786190402e86430aaa00e42c284ad091a05140a581eb062612044d283e90189052e007896b130a219c035882b050e0574215800704e252c414582d0828b003c006803902570194087c4ff023d041e9e1864100ba190c02b800f020a1a64010801d023e203414581b1086a3dc44c288671316233c2c78ff3050e03269b393dd0ca901762aa803909921e341468585011610cc8e0801e807f0a7c00b8555001e003401c80c9099216142558433085e10d402e8967136627144db8831296601a43678647139a047c46b95870a96112c001803f13790176083805c8193005c02e8555007203242c28403086610bc21a835b019e041e1309498819f00744b389b310da20c42308007121216a445a8d788193005c02e84c7098601244b389b310da019c240801d10624c5c0d98007018b0f2c6bc40498092019c03288670186233a02ec00d1e863ce41588f528093007401289a5058e06ca012cd6104c2343200bc0390151003e00680390e02009406481ed00ba078c00783eb002e07dc130804908fe485c25180a988020e1a024c04903da1c04064801703ee098402e800f07d6078c00683710946485c242929303e901260f687010192005c0fb826100ba009400783eb03c6003401c83752306488c25184070812031200bc05d004a003c03483eb03c607b4064800d0072005c1ba918301be036c12c84d324464c9c2514017804a0174007806707d6052c0f181ed0192003470284a3002e11fc9af8197033a007c0544017802e009402e800f00ce01a400694b303c6015c01c858901be036c322831309aa0fa42c283a3085e208c13285d30649005e064800d004a003c70284a300ba019c03483eb03c607b4205855501be0c4c41183e9003e16a405486d50289003e02480cf094e009402480cf02ca01b400b82bd01920034007836f0946052c0f680db051a1b043e89033033e530c0a240cf80ba005c18980c9001a003c1b784a3029607b4138880d0cba0a3401085ab015205140ce828e802f07b4064800d001e0dbc25180490a6e01740f1802500ae1c0400b81f704c226e43a3847f0aae153406789cd13820bec33a810f2b263ef439483ef102a158a00bc049004a059425380de801f01240a581ed01920094380800d06ea003c0cf819d028a02a41ce8689002e096413081f702ca541c00a806c802f07b402e81e301921c040ca87410efe0d4c22a8dc10429003e024805d004a041c007880d0a52059490d400f820e0174110812b06ea01240a581e303da032401280570e02541c0fb8261031e21b439c87c702a609cc32e8291139226342608245001e02a407581ad002e1c440a288310dc611ac2cc400f82a607b438080c9020e0174110812b0092541c0fb826103c6063c3a086ed06ea00940018da3001e01d4a67415382960324083805d044204ac024950703ee07b4380826103c6063c39c886d06ea00340d781b1000607841ce85a309461a244e487370eee12cc559412b852e2cb2083c04903da032401280570e02246409581530bae059c46382fb020e09641308dc503ee1ca406f88150aae44dc4994107804a01240b3806d00ea04ac0a9810706ea15e40a5805d03c607b4064800d007224240b681f70cf6128c39b8ae908fe02a400a80da82db01740f181ed019200340608271031e527c360865d0e82128c0b6864482cf07b406480250e0205942ac81f706ee098448441538092017406484e70f7626642af81ba82572464024805d03da032401280570e020cd40ff831302ce0c6c2738909118e06ec130825b1b8a4cd4392858f0b3a45a4328892c820f245448c80c90e020034083812b05665422095c3b11f01041e48a8919009214dc02e80c9004a015c380800d054e0abc1588fbd075e24943a687bd0aa21eec46389330bae564ca6986848093052c0f680c90e02003401c812b009205140cf8919020e07e415782b102a6245428281c11f7907e6083814b025605140f6819f0e02012448c80c9001a00e415682b302a62454282909903830ebc492410783da04ac0a2814b033e012402e8025020e07fc064800d06de) (ReplayFast.packedGroup 6 0x49e00b800f001a00e409589a4811b002c01c808d086a192c099918e822f00e4994873c821b00e4325865f231d0236015800b001e003401c808d00d605740af86490c964cb4179876c811b002c00694b30c9500ae005800d005652cc086402b804200ac4d2800b001a02342198117024e16ac0a581011a12189c68a414b80721574aca4127822e0084015800b028a2694010857f1a0e34143ae8cd4822f0234219800b06e200e406480170b0a10542f39446811b008401589a500160dc400685890b5204242b6865d022e0234217835b024e0514064863f04e217c418a878f02d21a0c1148ff102161cca0a2c64b269e0402093c9a5004215fc68686ff1a15045e2ad8017021f0324325408d804200ac084800b06e200e42c48585082a17c431f81328057002c0068039086a027419a833d27860b0c1bf8017801e153c2ae811e8017003c01c85550016005c0158585098e13242618021021e023404e940b0335043e00580170072155401585850992008426385ab001a269408493170ada0b4434185210d060034a19810b8d0600340f7862719d904264d280210b560422015c01700161554007800d0b0210cc21784350b52007c01589a5021e013c08581dd11620bbc0ec83352635043e00b84350aaa515c0058581086610bc01589a5003e16a420c800f001a00e40878037025e4fa402881bd024e045c458892303b605c416193b1023e050e298863a826f0ef46c6412799be35cc69e8d4f1f5634a208bc9a5003e16a409381172071049e4d2891110be24a448a8825097e08741a78081123a1bd4318862b22d224141e590d91259045e006856d022e067c69b4117815e00b466c410f802e10d42aa800b0b0210cc01589a5003e16a4007800d0072042c0ee8aad05da16cc45883352786481c0b882c3023e13fc22580bd0c5a09441e580c28217146c3e98029153100ae00f800f2286561ca018333019a05c408c83910c71005e0058555001e003401c8589002e132414b8585086610bc015805d0b4a06c419a833d044e05c416185d302321b4c592863680bb0a5c8a18003085e10cc07f800f00ba2c94098812f10ba00342c485d32a8503162c485d30f321d4a02ec42f0866106405082970fa21fe405f862d229e22c42b286970f32048a015c0390aaa003c0068a79190a574a00bc5550072005c2c28433086a00749cb81b2800f25ac43380071055005e26184c70b02005c00585550922191c20a85e70b4a06cca9094fe802f002c2aa800f001a00e499193c30c820324145811f023206c42d28433070e3dc420a95250da618ca005c00f001a005c0f1800b2786190c32080c900ba031414581af04e2000c015869925b60cc41be811f023212b4261848d06aa0e5405082c1156629c447a8a0114861f0450d40c5801619049e1805d002e078c2aa800f007200fc2c284c302160a24138833102ba095c035940b0cd100fe2d58021086610d41e589a501d1002e2aa803900160b6400b81e3007200fc0aa859f0c8e179c155403f801603142aa8039007e161426384c90b4a53fa01fc00b0006031400b81e3001e003401c858908321604201842f080210d457b86e7003a057407f932d0142537c0d8913f067a089c08984170ba61a5c35585650f3237d46f381f11c45009613093028017005ca2b8555007200fc00584c70c7a16149938403086610d419685a9134a03a40838025015e00d46a040258b5203a40f1818d004a244495683791aed041e4d989090b2a2712074c00d2861002e062801703c60034323864f0b56002c06783cb2861033e00681550bce188419a8c76818740e4006942e8017031432785ab007e005c0f1945700722694067843500ca0e1c074800b1222231c0618f4d1edd002e005850b01862372074c5ab10e62214a77885f0b2e41141bd904e819f3e6443640c5802e078c199865d019a03142aa800f001a00e4323932d05e61614264848d0d32043a062c65d0666003432380c518ee16940d940c58cba16ac01f80cd0666005c0f18555001e003401c8647265a31dc17983cb0b0a123427f811f00ca019e4d28142802f0034033896b002e031401f886701d2033c0d98107066619742d28c770c8d033e4b585550072172c067800b098e161421989810b5216546a24107801a06bc19a833d045a0b0c4158969000e3fc469d40e9a78619048ef80cf92d6172c2d582d100163512064c0cd12ad0316033896b00ae003c0828003018a1a640108867119e12fc0648967020e0c2c3ba40c98602030c80a958e818b000c03380570aaa003c08280390992045c2c28969020e10cc217843512ce26044b7882b003e1b3c10e846b02f6328437986e3014244c49db812712ca02c444b4017802e155423f83eb00724d7c0cb82d908fe0fac00b935f032e485c033896b0aaa00e401f8867018a10d40328585119e131c06185ab0a15031600584bf02f209dc02b800f001a01ac415815d0856086403f86f50df21c3c074826104c635ac6a68c27065e0b2415282c312d1019e00b855508fe0fac00680392966019c062921726be09640cb801f007e437432384c70b0a10cc2d4903904c2142a062c067001a033c01f80a9134a50cc69d40a98366088424080698cba06ba01fc78d0191005e00b803f009202bc2aa800d007213fc0348035209901a624593268093))) (q (ReplayFast.packedGroup 6 0x1f6441c4167807610d400f842f0866162402781671162174c177885c82cf00ec2178435009e007c2198049001a00e40ee869702a61aac19e862b04160a620a9c1dd001a031427983ac80770dc402484d5001a00e497c8153007618b405881630b0a10cc21784351162383c0ee869702cb03146d041638016058c007415380924be426a800b001e00e405981530b0a058e0ad854f0235054e22a804907d615ec219842f086a49a402780e703ba1a5c0a9862b0189054e6688e0b284238420a5c157005a3672073c0490c5622c201dc04925f21354005800f001a00e42c492bf017e04c431d86ab010a1614219842f086a00ecad59212810b002c007800d02b614cc00b403b8072012497c800f017e04c4006863b0d564afc050865d001603042c48419086610bc21a85d32b5646340ec85a9066a0b0c042803b0ec200fc488891d1252245406786cf0f92044c2a288c6810b0dc421784330b52043421a857b0832113c1ae80490016030400680390b12039c0f881ef01de17c427f863f019e06340838084819f033c49240ef84520f640778ceb07062442073c371085e10cc2d4810d01ce0192086c35d12d6172c38b829481cf10d4219857b0832113c024800d007216242f884ff0c7e039c69d8d4b1a86350427290ce81cf16a41ae83710016030446d90cf019e1bec0118de50346371a067c91d104a24a4490817b07f901962d4800d265a01941ec906320a60a3c6a44065a55a09243b28cd880bb0a2c32740498016012424a81630092002c0e980e700ca0174005800f27a6033a073c05d01ce019400f83cb0b4a012400684c90e862694a1740658092002c24a805d06e20124005864904de45842bc800b001e003401c806527a6313c27f9127023d03be1ec8d8f21d2229487f40e780ba1694024800b036603d4a7f828b092a0372024c05d0016003c01c804902ae056c2c28433086a4534067c5a5003a06cc0b7404980ba002c0078039019e033400b8119023e1614aba8433086a01240a5828d01de0a4c06f85310c71033e02e800b001e00e406780170232047c2c29575086610d42d280e7003e052c08181310219052e00f83cb0b4a0d6c007811f001a036c3a189a51b22355c6b986290562361c4e789d308960aea086c05d0072033c00b8585086a003c08c84330b4a039c00f845e81cf017400580390c9e06c4a7f833d199a149a067c05d0016003401c80cf0aaa1614219842f086a169407380d9021a06c4099c335067a0b0a086c5a50796007c081810d024f02c41f3410d801a013c08682e1022f073419a82c2821b013c2c486970ba6333c6f28dd51c3e06744ca40e78b4a003406a830b003a0b0c0d982e305c23f741e589a50d2e333a067c00b001a037c18582c3005615ba02ec039230610c402e918f0c890176007800b0072460c26993d300ba030425684cb01b64bd4145818b02b200343228c770152033c1d0819b0361033e265819b035d02a615f8459001e028405d8113019e039c43f8883110221ec0548818819f0afc5288a4314ce297c42780a9885a12ba02ec00b001e00e48c184d301b6056497a84cb095a0304006832705121914a438c770bae540c1a282570412028405d91b3022609fc36985b305f20a1432980e70fe6220c3f085930bfd00ae00682df0585002e01c802b0016460c06480172ae6191418b827108621614265816a807f0b5c057402b8072002c8c1864b0c92156cab9400b807e002c325802b00ba0a5c01f800b278619140d8859f272d023614d834f0711017601f802b001600e4051805d01920a3400b808c80bb043401fc02b0016003c2ad803f00ba0cc4199831d0622046472a87af001600ac2ad803f00ba0ccc01c808d8b0a23148a1405d801a1b1c02e81730c91017601c84d52b0e13f42c2403f8056002c01c8297007e463c26a81b7062e192201fc03f00560a5c00694b3001e1604219914301fe023419a831d03621b6c08c85a501660172046c02b052e160407f803f001a52cc2ad800b001e09c432486c705e605c402e80b3023100fe01582970fa20034a59855b0016003c01c858901920c4435892890c9231dc16184d525e60b8c17285850ee6174421782f30d2e0314091402b801600ac046803f086a08b40d880cf022e0c440544117819e0324086c00b0c95033e046802b007e08b40d88435001600e400b8585279200e401f8435002e1614046802b045a06c400580a9062e04ca054c271021a192201fc08d007e00ac0058371001e003400e81b3015206bc3278335067a4f0c16180170c96043436382f302e2571408f408d801619740ef802a80931974067403f805600fc024808d019f10cc21a8280811b002c227932900721c6a024c03f00164ca401583710c9e53fc00e85a5086a10342f38644807f00fc015800b001a00e42c4865d0b3e045c2178435003a06bc8c6833d0ba6014435580c51ab2009c668403f8056000c0d986590056000c0d9800b089e4ca401c85a508661c6a015c049011a00ac00580cf007e197408b827106261b9a01fc00b0092113c04680c9002e00e401f40cf80160124227808d0192005c015800f00720574138865d007f00fc38d4049811a032401580210016003c00681270296047c024815d00ca09c432e85ab0c8a033c1e5942f0e85052e04680c9002e04ae006803909fd) (q (ReplayFast.packedGroup 6 0xc4c18d81ff000653fc2c785c7058206fc075870b0e261c843fa8655145e170c47a40b58016372c26280b501cb01cc189831b0c9502d606d800b066a026c322831b062e07cc0808e390c5238ca032c31d062a006432340498072003c024831d02c202d2024c039001a0cc4355833506660064005800f0092014c2c280e501ce49bc08a8119023e32b42a6855109f2037c23e831325e2579403991fb002a4cd403241158616073a073c0e5001e02cc08c811b01470c2c05140e5866a003c31c8b310162046408d932b014715343244053899e20fa024c00f007201242c284c9099e18e459880b101460c4408c4049866a0ccc00785792286040c01d86390166046408d854d0616037a01dc00f0162046408d932b0a9a037a00cc62d0c5600ec01c800d0d56012400c84d10b0a3704295865d0016003ca6586592ad20eac617894f0b9a0f6c0298015016e0814119834502c21b14032c1f30d263aec3128eae80a7002c007800d017a006c99b80e523da0cd4161953a803300e426885850cba002c007800d1b5a168c0d894cb0032253c19a8c2f017a0f6c16193372a75012601c800d00761aac315862d0cba002c007858906de0d7402484d50b0a370432c80532ad201940cb81b3002606c405b8335044e088409682c30ba60edc1f092bf25e6056c0f9811f0aa21a4c7148e631d32509c7574065807213542c2800b2ad20d741b7800f0b12039c1f080652b56174c2088b21003e561c086815b046e03be1c980ee81cf197400792bf25e64be40ad84a7003e023c06f826f068902eea6280a5801602944bd82451f723bbc0f78ee0807b00f47144065807216240ec9324809318b431580bd00760124656835d00160dbc01c800d0d561974007865b0cb21614a7f81b300a655a402d80b7040a019497d931d021a05843628237024206ec07740b78016003c0af806c80cb002cab481b306de003c1028233068a0584362812103e606ec077890080b7162402380450ba50126316862b017a0d74005836f0cba003c01c87910cb619642c294ff0366014c194853701ca1d2448c885f111e247448289111252269420e84bf0a320b543678099006e460201dc00f00720bc41728119023a005e2a9876c801700e402d8163001602ec2c2400b8016005c01d805b0092019431680b90cba003401c8589086610bc21a80b70ba6007434b86ab0c560cf43c881af134a32fa005c0170076016c02480650c5a02e40b1800b001a00e433092fb06b618ac3c880bb0b0a10d400e84230b52269495c87488177196c024406580b6058c00b803b00921974005800f0072019407388b10b0a131c266837127a6036c06e835d017610540ac863f25c24c749de865f0f2217d4a7f81b3134a1d22073c05b02c6005c01d80490016003c01c858903ba248c05b8585098e0dc49e980dd082a4ef431f865f28aa17c205bc05b085e3202032c0b71162019205bc05b02c62304024406580b6005c01d80490016003c219842f086a014434b80c51bea052c06d864101b1016e02d8064810b33446ba83bf1b05016e00b803b0072016c2aa8049098e161421a801d085e10cc32e800f0b120cf409a82ed05e206bc2e980c50b520212032c03900b6155402484c70b0a10bc219800f001a01940978115016e039c36981dd018a4db40424115801e01940978017007600e402d85550092131c2c2842f086602f43168fff116203149cb8085802e00ec21a801d0366269428d8d471a66067c6c64065802e00ec01c805b0aaa01242638585086a10bca2b865d0016003c006920704ae014432084a101b211f40ac863b263a1aaa02dc049002e00ec005800f01b6037431f815b27a60dc420782070866127a00bc0490072460c00b95728077012426a800b001e003401c8589007615540698585086610bc21a805b009e046403288b10ba60b9408b4065801600ec069800f00b6046c08c8039009213542aa8585085e10d40c1839b0d2e00e42aa8585085e10d4027843302a5016e01c804909aa00ec2aa8585085e002c069800f010a047c02d813105e20ba40a1405b8072012426a803b0aaa161421a842f0cba003c02d8065025e01442db810280cb003402d86d30092197472a80390cfe481a02dc0490cba395401c84d5007615542c2842f0866002c06994570b12174c073805b240e56ac0ec80ed0dce0cd411385a90c7a4ae42f8810d0452023406a873300ca07bc0f880ee81ab16242f8838306f643fc09c92ac811b16242f885a912221c541ec405b8b1200e402484d5007615542c28433085e174c07385b3001e002c0698085086a106406a94570cba00dc09781d50206000c00f81b10b1e016c41a8841107220bc27684b7069e51dc046405b801a05ec02d94b3022a08743028167a3c6020208aca3f14da27f44798a190d92152c3cd405b859605a4479805b1301021601c804909aa00ec2aa85850866002c069800f001a162417181150586389418885f10dce4ae4103403b8092135401c803b0b0a005e00b808505c6058a01dc00b007603b4024800d007210bc21a801f02ce05b436981c700a21fa4903833d26da0a620c5c93d127e251c11a8dcc82df20bc49c8041132d05b60b3803b086a007c217835b0af6002c076804909aa22c407392050c5a113ca748ccc82d313bc30287e50df21e7404088351082) (ReplayFast.packedGroup 6 0x8400b80190016003401c85890b5255a404482c300560cf417182e10c76027405c804d0ba247fc53e4089808e008400b800b066a0c2c04e8121116d011e02280470cb2022204cc00b001e00342c4815f00da01cc1868e250f7615449854089807213442c2800b29960eaa023c039008a13442c280170cba0064005800f001a162400d80472996014c4a7808901320cc419a831106160c348f686dd0bee192c310854d0d26046caa48aaf04ae02ea04cc00d058600ac19e82e305c218ec8f6835700a90226022865d007213442c2804700a6005c00c800b001a1624039808301120c348fa8e25039a080c31d8551267a1b5c2ea40478cb2011200bc00f002e047c022865d0072011c0298584808f196c0224017808a00e400b8039008a01e432e80db008e09c402480390eda0112023c039008a01e400580e5007201143df8039008a01e400583730e56011a03cc54d00f1011e19a8331001e0464022865d0032002c2c485f7013207ccaa6809b025e011c12b85d50dba187c34980a50cb20a6204cc00b0dba002c2c485f7066a0bd400c800f020a003404c8e831d763a8475482b10dee0fb4ab089e70b861ca440a91348133002c2c485f7008a006400686930b3e18842ce802126e626946768ce119c60fbc37b40678016398c0258e5b1cb20fbc4b8405380c6002ca658053001d018e377800e80a7056c0b0815f04e21a3a024c5510c95011600c804900c60c5402294f104e1011600c8633001a0124031800f02b609b401c8585008a006402993b126561e4c232806589fe0472031c019007218cc0e795170b09014e00c86348093006400780490236047c06682b8809300641e88019001e036c32480c91115011600c8633008a014c7b885670c890116007804500a6044c097801900160124010805b00da269402e81f322fa0ae202eccdb004e32f202dc00b01324a1c0394049801e01140298113025e00640058049045a026c03983d101b620343244049801e01140298113009204bc09880a1001601b400e805d22f6193c0d980d903e60d04148858f03b202f47b8810110ca38c2029c049001e011400c8039023e014c2af831d0b0a016c0b884952365016e0068053001e012408f855f063a1b1c01c85850b12002c022812f0262006409e834503b2016c3249517098a02f41b3953f052217549638669134a188c1e580c51b19016e0078045025e04c4005800d00a6012408f855f063a1b1c09e81d9068a015c2eb80390b0a162400c864305160a241b980bd08e2132c1f080210b5619a44d285d50c46257c1e5959f0ecd014e0078049023e00e402986450c8e156405a81e50b09014e18a86468093003c0228131001a45541614045801a00e405c84770b0a009401580a308910096a9d800e803300640248039013e039c2c2800d015a003c01281170239009601c8049013e039c2c28019004a133c0298639065602c407d4025803200e4024809f01ce161400682f1022a1b4c36385d7095a02b40129517166a132c2399525240a01141a294ff0c16017402d83cb00cd0116007800d007213fc08f82732bb60a2c0b8802100ae018c022850a80c7002c48c892d1222248432995b30f461fca022c021065200fc03289a501c6018c022886880cb40e431486ba804b006401c8049013e039c2c2800d05e204543698065095a1b1c056800f0c7202a424a8643098a0e1c57d80d7068a199c1488147258e13fc08f817100ae00940318045008e0b6c08480c30a15042648e8911069e2452061c34d0652038c35d80c308b622d44f84025806e16cc0f489a50e8609441e5857f004a351206bc00d0092027c07386c70032002c0078341276204f430594ff281606cc04c81088153002c00785890c920a241388257068a03049e980db0c1602a42f94065801a027c02480e70072161425686c7015a0064005800f0b120194095811d05e21b4c06b86310272395412b8345027a182c0b885f301821254054d55b015104e600684ad0d8e002c01c827305220a4c14493c50c921b7c26292c70d0e2464496885f123a2444492841d0d9a194c0bc850d0a764b1206bc039001a0124056800f0256047417886d30032027c07385850d8e019400586390a46132c23792050272035ca8b934d099e549496d805d0d0e40cc83e890c8273002c2c48171092a1924aed848f068a182c2f994e500b64ed409c412b827e012404f80e7025504fe00c8049013e039c01c81150b0904e6a7f89a5079635ca032c00d0072019408bc4ff022b372c2468c4f08ca135a073c55f0aa2019204fc0190c8e027c0248019016a05ac32280d78ab22cd205ac27101ae191204fc049003200e404f85850c8a2cd431c80b50512125413840b5827e191204fc04900ca006404f40ad801a02b2032c00f001a046c08f82f10585012600c800f00720194024858501ce02d2075c00b034a24f46cf81c31d05039e00785510622047a05ac1cf0616047c04fc54d0c8901260328039001a003c2bc804908ca13fc08f830b2a2d01262568065009200e400683310d560cd419980190016003c31c8257281602d426b809f013600740d7838b134a039c18d864303e61ea445b40e786660cd400e81af0016191c18991fb0c420daa04fc049001e0cc419980190c72095ca0580a100ca0cd417a800b020a015c0368073013e)))) (q (q (ReplayFast.packedGroup 6 0x4ecc0f9805300ce01e4480882b0e0e25ac0048ce080f3002c1b9822902a2016c819809306d201961f7837b13d9016e1158ea080a74ecc00b843906b61104005858925ee18242fb8317068a4fa40ee804983520742012c01901be0a3400b85810d52002c0078589004a17bc2f9826f0c7e14a412e83cb00924ecc02381270231012600585890be6005c00782b7245a0d1421d8087026256ac08c811b22ee0e6c0628e1f004e428a01dc3cb00160dcc1c290331d39009600c80df051a005c005857b001a0af4102826f0d8e1a4c0128ebb0c4e3a42012c00b03e61f442d4823707b2240200cc0c1002e1604007815701a205640698019004a0cf41a080470c2e040c00b857b0016003c00680390b12192c36385710be645ec9de8773007610dc2e986ab018a012475c81a90b7a24fa024c5890ba6003c3b980490d2e092a024c5890ba6002c007877306e6005c20c80b10166044c1af80cf0b7605bc0c581851b9e55c40c0900a8077003c3b980a100160dcc00b84190b52381c0da803b016202cc0898767019e1b3c029817b009225544a6884712a1014e01f800f020a20d44198831105e3f44158824e809300fc005837302f601240048aa903862a62024c017083227d44fc84af13e100ee00b857b001e003401c8064804b006400580d306e6003c0ac80d102ae005c2bd8419020a00342c494510402192c32495db0d8e4be41a285710be602841648131087a182421c81b527d209540ee895f017e274434b814d041e18ac09288ed0e3a44c436588010a3e1b8c19c821700f90066069800f02b203440ab80ed0032192a010c1dd049217846e789368033002c00b857b001a00e42c486490d8e1f0c2b885f3249a08049de822109fa10dc02885d3240e1aac03c4017801e00e400b805b004a008400c80df01ea1b4200cc05b0042005c00c92f30c91006601c8025002e03e42c2802100b6003c00c803b0092046a01dc039004a005c07c858501ee014a00cc017003200f2010c05b002e0064007828d0076008406482710c8a0c549798119007b02c433f40218016162401d802109b217dc00b828d004a016c00c800f007203b407a80d10b0a158427c803d06620cd418582570232481c04486930c42187caf294f88113005c068800f007a0c2c08c828d004a03b419882570016008401d84d900b60dcc36e85890bee023c0f98aaf0fa2029201ec025002e003c06880ed051a00640448119007a51ac31d408f8042002c02d83730b1200ec26c85f70dba018e00694c4807b005c068800f0112046402d803b0c8a002c01084d906e61b742c485f7001a196401e954d0fba018a01ec039004a005c076800f01ea1614005805b007603442b084f908fa022408c802109b20dcc36e85890bee003401e833d240e023c02881f306ae51fc039403d80b600ec00b828d0c8a003c01c802501ea161400580d101da18bc32c80890232008426c83730dba16242fb8019068a06c49a481350d26174404d83c523fe029401e816e8113016c01d8017051a1914005802109b20dcc01c802501ea161436e800f01a2158427c80ed0b1217dc006804726560b0c170865903624d2434980a5123501e634b815280c71a4c0f994c48077005c1468025001e00e418b827101ea03442c28551023e046c0238ec0804b016c00b80252b0e1914324831702e5009602d8017003200e4aed8063007602242c2810300f2009204ec1a905a624da044c063002e0064044403b80c6005c00c8039013e011c031805b2bb6005c2bc80530206037c01d8ec1017d018e02d95db00160dcc0108017001e003401c8589099e31ec61585850166014c03180250236037c023855106164ecc04e85f70dba191416181f305c2019c051847b0749028e00b94510016016c1b9802101463ee432c81b50c4203ba051c00b00b60dcc010953d0c523a6a04fc585011313543194079816218ea039c6932989016e0078039002e13242c285590a9a047c066811b05c6395400c84a714f218ea010c0170016003c0068039004213242c285590a9a01cc026ce25023d008600b800b001e00e41b9802109a616140af80b700e6005411184f1008a487caed86a9119200eca96812f017e0b848b88054808b003c8a180fd019a54b2010c0170032003c01c804d00b6197426a85850a6e00940af80b7023e1f442a8800b00e62abc02b864b057a0c4c46485d704e20b2417480c1008a1b2c03c80890042237450389cf0cde145a02dc04d002e002c00780390c921914146831704e248740ab9219245a154408c88c90b0a04d407a805a8133011c005830d04d21eea026c04d013203243244099809a011c00c800f0d4e487a026c047019a015c00b80190016003c082800d007213542c285370132057c2cf8073061a1eec2f491f50586175c16482e10c96032406080450d9601e40448021132623745038911009a250a044c00b001e041451a88e513362464026894a80f3003c08288eb14ae26844a88921009b05d40a7830904fa084c91d4045801628c45018a53004312c41214017802e011c022865d13c20082023c00d0265008602280390eda005c022865d0016003401c8053004201cc04c830d1c4a1eec2f4807901b6043a010c0450cba014c0238021002e002c0268463075226940f98ce3006a336a026c0450cba014c0318579008e) (q (ReplayFast.packedGroup 6 0x8bc0d981af0522184c19d807280ab002c0078017004611049168205002a10f400e836f134a33ac6be8d8500fa0fc441e402580fa2092011c015002e1064005800f0b16009400c8023087e10ec033809724321a4c02a8aaf008602440d983d9011a01e42e0888f122a24a448c8933097e05e428e86cf0a8e0c1c8c340558016009400c80970d26003c90c802300ce162400b843b087e0dbc006829d0112015404886d303660f6497480791d6e0f5c85440978046009400a800b040a11d415e80d88113005c0118589053a00540128067087610fc1ad8089289e024e1ec808f922a23f44ca95710e3d022600b80230b120a74033800d007208b40d8833b0cba0a44039c6ab0c69019e00b843f272d010e00b843b0b12010a011c0250032005400b84190016003c0068459245a081434980230056163c033838d073e04b4039808903e601f40ac883d104a20ac42a881910964e7c1068547060e0a0c3ed912f10160b2435a82c3054620ca044c20500c604b203ec00b00ee25c4480942b1afa0fc46c240778016017c43c8919000a35240f78d5a80e70094005800f245a005c00a820500321a4c011802b00ce0e7c8c685a30516191a033c01d084616a2015c205001600ac00e81b307b2269441289190b96017c675402b840a002c006802b03660f6441289190b96017ca6282a08057002c00b843706ea1064001944f1bba014c3d98227038e06c42d9833b019a0a2c0ec826b07aa00dc10e81670c01008e0058025001e48b410280190d26005400b800d0b1200ac01180670366007421b80510ba60f1434b86d3018a3adc80e9067222642a42268faa80cf08140068067003a16946758d491ad2356c6c9865d03de0ac40d7804712d1019e00b839f00bb33ac0178d8480a7005c1998335035e57640d84019802e15ec00686c7063a0062011c0250016003c91682050d26008c0318e908047002c012800f245a0814349802b000606cc00b8023007719643e54023840a162402885d300460f12015c0250016003c9168205002a005c2bd800d0b1200ac4d2803d086e01442e981a903e6056436386930e3e113403b8323105500ae00a8017289e0094005800f245a0814015815900321d2a015c205002e15ec005800d0d8e1a4c6758d491a6a35a46ad8d93056207bc4b48fb900562592012c015002e15ec005800f001a00e42c485ef0be6078c18d92eb003200940ab8571249a08049de84430586088402885d306ea513c35580c50076037431e84a10ec613fc1d3811d0dbe11ec903403d90c620a400288fc8077005c12c863f0ec600ec02e81a90df623f201dc03b21fa40148288dcf066d00ee006803b007a40f43139068807b0654911873907e244748058e1926fe425201dcd8d1c3e418480b8077033a0502012c00b002e16242f785f3002a003c21b843b245a00748bd85a9134a009406e863f07960f3401d4025802e10ec00a84370016003c91685890be600748bd89a50b5217bc006863d0942066200cc795002b005c0058589003200940798015086e10e421d801f007a17bc2f9831b03cd00f600b801508760064005806d040a07cc2c080390cf610e400680530259005601280170d2a006401280f3007a002c0768017001a004c0558015071e0184102812d03e6014e0398019002e15ec007800d00721b1c358826f023e014c06f40618016003c00685890bde17cc926831b05864ef408f811900a20e52009c00b0b12005c221808b0026016c2f785f3063613f202dc5a9001601e4114805b145627b448c859502ee094a02dc0790b52002c1b7804d00ce2444463837900c2016a033c20500160dbc03e88dd030e0184738819f00cd01f61bc859500b601844794079840a16a4005836f12e226044b589010b2a0136752804d22160fc487f404d87ea0fcc878403d8016005c21e824708820d6c3a2806d0c1a184c10281c703e6014404e40258032005c2c0857b0016003c00680390b12009401e843d088210e41ad806d009a128427f811f02360334023846305c63954081945103e60b0c95f8311039a17dc03c861300f901e6005806d06b60dbc090810d021208a2024c00b06de0122032c00b06de054402d836900ca08a2026c0170af6003401c8c85002e1604007811f023603343b5403d8032005c0078089086e00f41ae83d300f2029caf0403d809a00f410280190016005c044843b03e6160401c867b086e003c0478079023d023e10280170af6002c00680470d62514434985a9011a33ac06a8e988113013401e82050032005c2c0800b001e162403c811f02360334023810328a204bc0598097155a0d7c0f985d300fb0b4c0a64079802e00942bd800d0072014e25084fe807b006400b800b001e003401c8589243248b43dd80990876021c1989361023256ac355803c809b009400c80170af6002c007800d007216242f984a109fe0132012c019002e16042bd800b001e003401c858906e6037c354828d004a02ac21e80530bde17cc31f93b304ba011c1d3811f02fa13fa029c017087a10dc21f80ab0af6003402994511b5a0cd4a9c405380160dcc10281f300ce014c09080930b4e18fc3494053801607cc00b8419001e04142e58915104a24a448c88c71242083c2ee85410ff61c9c9fb40258032037c012828d00160dcc00b8617088210e4a28806d06b6) (ReplayFast.packedGroup 6 0x249ca87d3006a00fa00cc00b0b12001c2f78015001a16a42859039285e069c00c863d0c7e220c4e280c7149900660d385950c7a18fc43989b3018e27d2004c017000e0adc02b800b0b1217bc2f985d7083224a4412821d0012567c03f86f10df21e7c3f286010b66006421b83cb12fe18f449040198d4a455a004c8251252005c2c489a5086e24544c1803d0d4a16cc4c495aa800f005c2bd800b001e003401c85890012012c00380190b52439421f84370042081404c93df00da05741348265067a01442e986ab018a42ac042803d2ae2388c2dd81ba8043002c00b8009000e00642d4843f0ec6012c0098015120201bca15805d0d26011431e863f03e6051466a4019800e0024025858f002e118400c843f00c500660098981002a005c2bd800b001e04140068053105601bc0b886c7119e07cc34991c51315001e004804b00b6004c00b800b0bf210f422084390c261864012835b12e201bc003805d068e1a940a68051126e065c01081a88013004c00b800b0366006421e844108720dbc1ad802512e220ac480896b00de002445a804c804b005c220800b001e08144cc815d00d900660d98013002a005c2c0857b0016003c0068019004a0f642e58825123224a4102809927be01b40ae890d126609a413282fd06824f0c47e914312120b3442f82790a4900960d98013002e15ec005800d004a172c9ef81ba804b00640d98015002e16042bd800b001a048401f850b008a09a404c93df06824f0c8a18025086e0dbc4d280e92072041c13081291a463fc492a89b517f500960058045040a09a420880170af600349ef8837067a026401c858900a2174c01286ab247e031485585bb0082070c29c883c808b005400589910d25009600585890026005c2bd800d007201442e9814d04d202649ef833d106e1aac01240198366004c00b857b0016003c0068589087e10ec1ad80790792021c021829d00321a4c0dd883708ea026408c86d3004b031421390aa8033005c2c481b3002610fc21d8079010e010c14e835b0125004e00b857b001616240f1801305e605541e4806f010e1a4c21f843b0116010c1ad829d003200940d9808e804b004c00b81e3001601bc0aa80668033004c00b81e3001601bc045843f02aa0bcc2bd83c90d26237a009c1e3002a005c2bd800b001a004c97b82a1008a012c02a805d00b60064191805f087e00940f9819d2b0a02bc83582b10091017e0258015002e15ec005805f00c607cc029817080c7005c220822d00d2169202fc0170b5211044d24025802a005c2bd800b087e07cc0b880530049006602a801880b7005c005925880ab004c022804b0016078c00b92f7002a15ec00682490fde0154349934f0d8e0ccc19a8317035e040431e876280ab0924022800b03c6005c00992f7087a10e41ad80648097005400b85812286561c14b8762808b002c0f1801700264bdc1cf804b088210e41238613003a46e40cb81c701c20144022824905a5012e0098017073e4e5a022c00b03c6005c00992f7054200542bd800d003207cc0a495850092177c02280af056241aa024c00b13aa017c41940458016078c00b801325ee1cfc15040198016078c00b801325ee018c150401383c6002c2c48019004617cc0094023802e10f42208247003a0a5c3a24013854200640f18015002e16042bd800b001e003400984370876007400f8297036203fc19a93c3044e05c4363877303e61a4c02587ef1ce2098407540138032005c00680390b1201140118013087e0244a2794ff049a0a4419d865d053a01ca022c00b0542078c00a934f0d26018c1f181ef005e4162009c019002e008c21f835b0025008e00582a103c600340f980630c4e4a6c739401983c6005c00581b30032008c024843f086e01140f9812102a224541d88918808b005c0248437087e078c00c8045004606cc00a85810af6002c2c48171269e0ccc349914307b200ac41280510ba623f403b81a88093078c00c8045004606cc00a80170b0215ec0058049087626948a19587066605c41b5404980160dbc0f18019008a008c0d9801506b6016c114934f01aa0232022c0230366005400b85810af6003421e8441134a450cac38333051a522a011c1b3002a005c2c0800b0b1217cc30486110bee10f42208439269e26941ad81f322860114024833b03b100660f180170016162403e805d0be610f421c800b06de0d6c3518359021600bc66c4015802e002c0078015004610f4220843906de0d6c00e922d003218340d989a50112015404b809b1222209448c805f19c20de466f409b812e005c0118441002a10f400e800b001e48b421c80190c1a06cc4d2808900aa1a8c304835b06de1a1c45a89ed106a27a402f9408812f022402a80170046110400a843d003a006430681b3134a002c007922d06da3512044c0190016003c00b8023088248b400a85e90f59015600b80230882005421e801d003218340d989a50c12002c21c835b06de219c480896f12d623c43e988b5026d00660058017004610e40078441245a005421e801d06b60dbc10280550032269403e89711202203c30986190d4a053203ec24906d1006602a800b001e005c0118441245a10f41b78205025a006400a801d045e06bc1458291019a069409d82352aa2275202ac0170046110421e8015003a003401c80550b3e))) (q (q (ReplayFast.packedGroup 6 0x242f985ef0636001427b80168043002c0118589001217cc2f7831b0bae001c0028015002e003c2218375073e0e641c78025037a087c9de86a500ae01b4ad5931d0042013c32e8113005600dc3248af70082114422a8045046a011c41e884b109e21241d790b121923fb42c991b4808f003c00580230b1200242f985ef063600949de806d043e1a94ad5804f0226175c0038057004200140018017083201ec28486f11456296c3cf8c5c808b16240118025001600242f9821f0d4a173c00785ef06364ef403695ab009e044c00b800508860e3c00a931d0cba00dc3248af708a218c402b85d7000e269c284882e8083002c0118589001217cc012821f0d4a56ac2f7831b263a00dc9de80570bae001c4e28509106100de0028015002e0a34406944e8057002c0118589001217cc2f7831b004a087c35285cf015a4ef402b85d7000e277c2848832804b008c2c4800700a2174c12540098046001c00280170016003401c858900120814045806d063209a4132833d00a2174c3558164801300940118007000a000c0098015002e160420c800b001e260401b882b00de13bc04086f90fca0024020804f025e010c015860101fe16cc1a086a48087004c4c084ef1056002c4b88007002e15ec20c800f020a003434980450d62233c0f989690a9232e2020c0370012001c009882b002e106400280030046260427780810df21f942bd800b001a16240ee85b30b9e4d94177869303b20cd43634009802e0014011800b08860e64037801312de162400380510ba6002201bc00b002625c40118981004a16240038005002e10fc048808b00860a741b783c5024617ec02640258046002c2c48007000a004c00b839f2372110c048808b00860a740918205126e19ac4b74023800e00140098017087a110412380230c1a184c012835b038e05544b78051001324dc3358122800f004c00b80370012010400384410c1a184c01281dd05b90106002801700120e7c21c9396807b004c415817b09de001400180170af61064005959f225e07cc13a848f12cd00660058017087216242f9843b002620ac4c08005000600542bd800d02e21b1c0f986932b3d00260028013002a005c2bd800b001a16240118007086e10ec00e801f052e06c419a8047044225a403785f302e21b1c0f986931d223aec1588e82800f006401b80050026005c0058589000e25bcad5803d012a022c004403fa5de081201ec037191a0774005800f001a1a5c3698a1d007a01b4088811313a62854339901e807b3234009896f002a005c2bd800b27ca10840d44019806e00140098015002e15ec005800d0b120edc00c804303ba110c2e795ab071e0bbc03785f3025a076419a8047278605c4363896912ce07cc34985df04c239c200cc3b7000e002c2c48037000a000c00b800f020a00342e9801908861a5c1cc86d32ae225744a5882912b200f402b806d08d6044408986f1127e25543db8512807b004c49b800b002a005c2bd83b927ca0c3a00cc589076e174c003800b000a004c00b843f012a022c1ad9571126e002610292ef0401001e01b8005002a005c2bd800f001a00e42d981dd018a1aac36982e506621a5c08c808b02e1001600b8005087a10e41ad80090032001c1e083c7004e41fa003c0190012005c00284410872001c30886090d4a18340d98915128e072401f4019802e00142208439000e184430486a500a218340d9843d0b12006441c8915121e1e0200cc009002e00142208439000e184430486a500a218340d9843d06b6002c1b7866b128623f41dd82948013005c00284410872001c30886090d4a0144005860d036610f41ad836f0031001600385d7002e1064005800f0b1217cc00281b322f608842c7804b00ae06bc19d865d05221f2c2d2843f01561164004803700a2013c0e381130b66008401e85fd0a121f7c40c9465109d00f615f80170832002c4418a2b14ce1fb452d40219432142441c4009802e16243e5800d007256ac355936c800b002c2c480070bde17cc18d8017000a15c421f843b1086075c1b7835b010e010cad58009018a006600c8911122a23f404295711b9e0dec7054019807e009c2dd4009801e003436980ad0231001600b800b002a1604002914301fa561c025834106760334149828d01421924004803f004e00640ec803d086e00842e4403d801a00e42c485d30d5603142dd4021802a00140259587002e16048a180cd05260a3407e80a100160024324803f004e0064a5b817d074e0f2c01a8e168033005c2bd800f001a00e495f8c852391002615f8929104a2424486890502f60874983915d1fe900160058589000e17bc2f9831b002a005c2bd800527ca17949de80190012217c543843722ad0066007800b0b1217cc00a80170af64f942f7831b001a4934161811f277a00e44d2803d086e018402885d309fe06a4355817d08420314ab881228013002c2c480070bde17cc18d8005277a493400b800d0072006421b80510ba61aac0628ce9005a3562002c009001601b400b8021134a10dc9ca800b0b12001c2f785f306360054007800d007e142c86f804104c20124158800502220b0c05682e1009e1a5c2e780c51bcd012600680488083437c00a8017001a14440648041000a0ac4024d06503463f5a002c833000a21ba020d0df001a06740d0944a8043) (ReplayFast.packedGroup 6 0x43bca2483490e5e1cec9128615220d010e01c94a4807f355401a8d7e807318a401c9477008500e600d8039007e18a40228035002b0674771845b006e00541f78779004a41e2022c0351a9900fe314804b1dea116c6b1819d06f63b5c8da8739007d00e601c80350c5200e400d906f06923534771819d08b6002483b83bd009a466a01cc01b009618a401690bb1ac63bd41a4819d08b6002486581c5247a46d439783750e760f9491290cc8037012400d8038807701641ee401b809200d400d4021825e523200dc049005a016c00d8045005237cc097803b010601643b9804f037a0f74010909c808b18a4016805b0036005c03280451bd5019601480498092161a02cc4fb02be046a024c02d00b6006c00b804b00ca18a40138e15025e00ec0418773009e06f41db805901da03dc7aa8261233a065c9ca80490fae21d49be921080cb005c0138dfd008b04bc01d80830ee6013c0de83b700b203b407b80490fae482c9be91c880831154960401b8082006c01cc0350cf1006e020803500b6010401c8029005a01946f98ee920e6020c1228069008a006c79e40658c52016c0208039005200b46f58ee30106116c034823d008a019479b8375284900e6020805f008200d401c4061802e41ba020c02d00b6012c030802700823c1c70a90c70106091403480451eaa006e1309445032e006c1498bfe808b19640ab922d00d60fac0f18b3326ba011435c82028083010c02d804b005a0184013804100ce08f41228dfd00d353a4a2694cc80cf18a422d8dfd010601941ba942523563d141f5922c80cb4b6ca9780e1032e3162030c061002e43ba031c0172175018600b949a8097012c838405f806a005c845405b800a016a02ec19d006e0914a6c91bb278e004c13083c30a2a1174a36401186f6067482d8191047a00443a0405b839652ac006405981064ffc96d40558afa4272029d22b2ba252d47aa405180620032026d483047a53a2024c1ab103500be8498ee728b23cea016c049005a00bc01a8629000a3a8a017c02d009a001473e402d805a00ba005d1050016441a017c02f009a0014848404d8c520122025c62921210126a7394951d15011e7ab92b12215011632c94c3244e191a021c629216101063148ef48073005c01c403f8372064201ec0f127a6036423f825900b100ee1d080f925b500e6314906e800f0384003403786f6508c76b8782801b0034a5440258e761e1435c85b10326064412c81e3227a30342fb400d80560032007c19f06f20fbc1b2859b0db21e0a006c00f001a00d47c586271ef5003e012800e800b001493b402b800a4802012d4910019003e006800f28e900661bc8c0b253e1de41f587cd24d6314a007c00d001e52e4af98005069644e42c685af004a3e8c7cd8fa11f4a00647be4025804a0ef4a60819f005607148db85bf06f217ec7d8402b9efe3e241f7929e804b3f047e28faf1f0e0fbc0f880238b360cda007c00d001e51d2010c3bd0ce211542f183430d22007e11e936c801f0014006834b238644e400f94b9004200d4a5086591efa3dfc75f8f7b1f120ef41f7929d1a32003c78a826129b2065c9ca85ab0bf210f41ba868d005e187c9488db51c860cd441d400f8942003a010c00506961634236913f0cfa544200fc0050696163432c9253093a530c32486bd0cee554c138401d8dd64f3a00cc5fb07de07c49e04001800a000200bc00522d9003600686291f21003e00b8452801b3e447da8f69001e00347d4844f08aa00747db80191d86091400f93cd1ee500760078fb508a6005c68e8f911f6a3da4007800d1f52113c22a80191d86091400e801f84763e7200ed3c71ee500667da800f1c0d005e002834b0ad6163434094c2802b0dec1a9400f802e3e7423f8f73001e3edc00a8f911ed200347d4819f23ce53641ba81b51d85005e00a800f1f6e00347d48f7308fe54647b440159ee63ed400a8f90801f003c7b9401584c2128478c4013a3e648a41cb400f9ed23ed423f84a1091a126478c8f9104c2003c7ce846902fa497c76194ed1a39003e32c8fb5001a3ea45fe8d1d001e11b42338ec30b0a53641cf833e801f1964a8894cd047a511431381971f7a16ac34f839f0b090036af98fb480171ae43034009800a1e22003c24518b10016010800d000a005c00484370876007c21c8007002600542bd800b0b12003c19a822102e226042f9882b008607cc284400f802e15ec0048581001e0f7400c8005086e10ec00e801f052e10e4009800b0b1206c41a281d90b1e1f2c17a85ad0ba20814316898100862594280803c801f00640068005002e002421b843b003a00542c0801f052e03fc003800f02461dcc11381da801b001400b8009086e10ec00f84390026003401c85b30042006435580230442089ca9b4023807216cc006802100321aac0028017001210dc21d801d003e0a5c21c8013001616241a281db007e54da00cc005002e002421b843b003a007c14b8331067a49340d8858f003100860028017001210dc21d801d003e0a5c005806f044200ec0d84009800a005400b857b0016003c006803900460024012844300420e7c2d9802b027a1a9402880c50d560bac36982e5067604740d884ff289e30e4a0a402b804a00842d9800b0046162400485f30bde0c6c0068039249a4ef435580510189009600580230b12)) (q (ReplayFast.packedGroup 5 0x400580092135000e0058009000200d4002910280030014006800b2122002c006801721de001c78380131eaa067c01680011afe03b401590db06f201440ab93d32592415a000c00b001a005c877819f0012000c1c081b300560002006c005000e002c01a8ee900be00cc006802b2102003c84f8379033e009400c872f0ef20efc0c48353008237ca003c0130022005400e801b033e536412c84a1089e037422a80068037006c00880a1001200ba00ec00b002a004c848801b805a00240058011033e5124397801d003e006c39d878529b2327c12c803103c60034afb95d124f9007e39d8047004a014c7a7401b9eaa006c883401d8e5e1cec9ea401b804a52d48774015800a00b40058011002600cc006819f289200d479e81570e5e1cec3c294d9193e09640f184a92bee422a009c005002a004c0059090802b004c00882610dfa08f4a7081bd28b2002c0168033005200340028ee91be64afc3b992c3025e11cc23c847b010e00ec1ef40138022098437e823d29c206f4a2c80c1001600b401380350062071400680051e0e3854882877307661a7404195870c69004600294a5001718a40158011006a004c008800b005a015c0658c8320da01842428029006646b440f86e91bd6003477183b700423532009c01d0023002c004802d00ae42c48388c99193a43240138dfd00c61ba424291ad103e358c3808ef5076e0082005c02b002251dc008803500160044019800d003e00a40168f371bd6006c6a680130029007e008801d8012536a008c00b06c2002401690711e8a4324858819f06f200446fe8701003606cc000c3a71226000200dc157010648b403583eb03c6008a008d0b1038646dc8da83c70aee3732005c03f00c50026002802b0036002400f8037002218a4005401180b600443148035033a005c845837b005237cc01c83b723760d4411e8779003a0eca008c6292122005c877837b004e385401c8011076e06e40bf4037806e18a401a8d54806f18a46bf401f8b06002400d94a500b600dc00f803f006a004a01cc19d025e4b0c02781bd00ea500491e4013805a00e40ce801103c600f479b848526e20104009403d825e01640ab921900d6046c1f5808709ea00f42c2403f806a018201cc0291bd5007e01b806320e200e4865869d00e2115400f93c6807306740e2923d24a21cbc0f88025219900de0228d628013006c01c80430012002ea3c90da8013002401f800b0096091401b83b12375002e7839091196e32cc122803720b60fac02e81f10015002601f819d00920134a2487350e6200d43bf87cf21160d240048054809b0124025c0351dd101260ce8f072122) (ReplayFast.packedGroup 1 0x1c0048003000a0004003c005294d000600080068013000c00280012a364422003d4d12991000e0028fe1006a1872000c0050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok46301 : (runProg 6 (evenMask 217) (s46301,get4 s46301 0) p46301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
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
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h66 h67 h73 h82 h83 h85 h89 h101 h114 h115 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s46301 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z3875,(R Z7530 u82 82),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4578,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2010,Z5717,Z2010,Z2010⟩,⟨Z2864,(R Z6987 u89 89),Z2864,Z2864⟩⟩,⟨⟨Z379,Z4102,(R Z7645 u85 85),Z379⟩,⟨(R u32 Z1426 32),Z4745,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2191,(R (R Z6450 u85 85) u89 89),Z2191,Z2191⟩,⟨Z3145,(R Z7113 u85 85),Z3145,Z3145⟩⟩,⟨⟨Z616,Z4258,Z7787,Z616⟩,⟨(R u32 Z1578 32),Z5140,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2343 u101 101),Z6764,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3418,Z7253,Z3418,Z3418⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4406,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1828,Z5402,Z1828,Z1828⟩,⟨(R u112 Z2481 112),(R Z6857 u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3641,(R (R Z7426 u85 85) u101 101),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3982,(R (R (R Z7567 u83 83) u85 85) u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1232 96),Z4618,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),(R Z5973 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2891,Z7023,Z2891,Z2891⟩⟩,⟨⟨Z459,Z4146,(R Z7672 u85 85),Z459⟩,⟨Z1471,Z4854,Z1471,Z1471⟩,⟨(R u123 Z2231 123),(R Z6509 u89 89),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u122 Z3191 122),Z7141,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z671,Z4290,Z671,Z671⟩,⟨(R u32 Z1629 32),Z5194,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2375 112),Z6792,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3460,(R (R Z7309 u82 82) u89 89),Z3460,Z3460⟩⟩,⟨⟨Z999,Z4446,Z999,Z999⟩,⟨Z1864,Z5455,Z1864,Z1864⟩,⟨Z2673,Z6902,Z2673,Z2673⟩,⟨Z3682,Z7447,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z263,Z4022,(R (R Z7589 u83 83) u101 101),Z263⟩,⟨Z1312,Z4660,Z1312,Z1312⟩,⟨(R u112 Z2076 112),(R Z6127 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u123 Z3035 123),(R Z7069 u83 83),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z512,Z4184,(R Z7700 u89 89),Z512⟩,⟨(R (R Z1513 u85 85) u89 89),Z4951,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),Z6716,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u123 Z3254 123),(R Z7191 u89 89),(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨Z719,Z4328,Z719,Z719⟩,⟨(R u96 Z1652 96),Z5248,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2406 48),(R (R Z6810 u83 83) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3505,(R Z7342 u85 85),Z3505,Z3505⟩⟩,⟨⟨Z1100,Z4494,Z1100,Z1100⟩,⟨Z1934,Z5516,Z1934,Z1934⟩,⟨(R (R Z2759 u50 50) u53 53),Z6939,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3758,Z7474,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z320,Z4060,(R Z7618 u83 83),Z320⟩,⟨Z1374,Z4702,Z1374,Z1374⟩,⟨(R Z2161 u58 58),(R (R Z6353 u82 82) u85 85),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u123 Z3087 123),(R Z7090 u82 82),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z565,Z4218,Z7748,Z565⟩,⟨(R u96 Z1547 96),Z5091,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2304,Z6739,Z2304,Z2304⟩,⟨Z3333,(R Z7223 u83 83),Z3333,Z3333⟩⟩,⟨⟨Z766,Z4366,Z766,Z766⟩,⟨Z1765,Z5339,Z1765,Z1765⟩,⟨Z2453,(R Z6830 u89 89),Z2453,Z2453⟩,⟨Z3591,Z7394,Z3591,Z3591⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4540,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R Z1972 u101 101),Z5624,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6963 u83 83) u101 101),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3829,(R (R Z7505 u82 82) u85 85),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3879,(R (R Z7540 u82 82) u101 101),Z160⟩,⟨Z1201,Z4588,Z1201,Z1201⟩,⟨Z2022,Z5733,Z2022,Z2022⟩,⟨Z2869,Z6994,Z2869,Z2869⟩⟩,⟨⟨Z385,Z4118,(R Z7651 u85 85),Z385⟩,⟨(R u96 Z1440 96),Z4757,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2214 u59 59),(R Z6457 u85 85),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R Z3153 u121 121),(R Z7119 u89 89),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z622,Z4266,(R Z7802 u101 101),Z622⟩,⟨(R u32 Z1582 32),Z5157,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2347 u101 101),(R Z6768 u89 89),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3430,(R Z7267 u101 101),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4416,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1844,Z5421,Z1844,Z1844⟩,⟨(R u113 Z2517 113),Z6864,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3647,(R Z7430 u85 85),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3990,(R (R Z7571 u83 83) u85 85),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u96 Z1241 96),Z4630,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),Z5995,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 (R u49 Z2913 49) 57),Z7049,(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨Z478,Z4156,(R Z7678 u85 85),Z478⟩,⟨Z1479,Z4878,Z1479,Z1479⟩,⟨(R u123 Z2235 123),Z6533,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u122 Z3203 122),(R Z7148 u101 101),(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨Z694,Z4298,Z694,Z694⟩,⟨(R u32 Z1635 32),Z5212,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2385 112),(R Z6796 u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3465,(R (R Z7321 u83 83) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z1015,Z4458,Z1015,Z1015⟩,⟨Z1868,Z5459,Z1868,Z1868⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6906 u89 89),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3710,(R Z7453 u101 101),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z289,Z4030,(R Z7593 u83 83),Z289⟩,⟨Z1324,Z4670,Z1324,Z1324⟩,⟨(R u57 Z2089 57),(R Z6185 u85 85),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),Z7075,(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z531,Z4192,(R (R Z7706 u89 89) u101 101),Z531⟩,⟨Z1519,Z5014,Z1519,Z1519⟩,⟨(R u112 Z2275 112),(R Z6720 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7201,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z724,Z4336,Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5290,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2410 48),(R Z6814 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3528,(R Z7349 u89 89),Z3528,Z3528⟩⟩,⟨⟨Z1105,Z4502,Z1105,Z1105⟩,⟨Z1945,Z5537,Z1945,Z1945⟩,⟨Z2775,(R (R Z6947 u82 82) u85 85),Z2775,Z2775⟩,⟨Z3762,Z7485,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z346,Z4068,(R Z7626 u83 83),Z346⟩,⟨(R Z1383 u59 59),Z4714,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u122 Z2170 122),(R Z6365 u82 82),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3105,(R Z7098 u83 83),Z3105,Z3105⟩⟩,⟨⟨Z590,Z4228,Z7755,Z590⟩,⟨(R u96 Z1557 96),Z5100,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2314,Z6743,Z2314,Z2314⟩,⟨Z3351,(R Z7231 u85 85),Z3351,Z3351⟩⟩,⟨⟨Z771,Z4378,Z771,Z771⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5362,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2460 48),(R Z6835 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3614,(R (R Z7403 u82 82) u101 101),Z3614,Z3614⟩⟩,⟨⟨Z1154,Z4554,Z1154,Z1154⟩,⟨Z1976,Z5662,Z1976,Z1976⟩,⟨Z2822,(R Z6967 u83 83),Z2822,Z2822⟩,⟨Z3854,(R (R Z7512 u82 82) u89 89),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3883,(R Z7546 u82 82),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1210 32),Z4598,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2026 u101 101),Z5800,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2876,Z7004,Z2876,Z2876⟩⟩,⟨⟨Z392,Z4128,(R (R Z7660 u85 85) u101 101),Z392⟩,⟨(R u96 Z1450 96),Z4793,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u123 Z2223 123),(R Z6466 u85 85),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3158,(R Z7124 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z647,Z4274,Z7819,Z647⟩,⟨(R u96 Z1602 96),Z5164,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2351 48),Z6773,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3436,Z7286,Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4428,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1852,Z5432,Z1852,Z1852⟩,⟨Z2645,Z6873,Z2645,Z2645⟩,⟨Z3656,(R (R Z7436 u89 89) u101 101),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z4002,(R (R Z7577 u83 83) u85 85),(R u5 (R u1 Z211 1) 5)⟩,⟨(R u96 Z1247 96),Z4642,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2061 112),(R Z6053 u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 Z2991 122),(R Z7056 u85 85),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z497,Z4164,(R (R Z7689 u89 89) u101 101),Z497⟩,⟨Z1484,Z4926,Z1484,Z1484⟩,⟨(R u48 Z2247 48),Z6585,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3233 u59 59),Z7157,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z703,Z4308,Z703,Z703⟩,⟨(R u96 Z1643 96),Z5217,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2389 112),(R Z6800 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3491,(R Z7326 u83 83),Z3491,Z3491⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4470,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u5 Z1875 5),Z5481,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R u113 Z2718 113),Z6912,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3721,Z7457,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4042,(R Z7600 u83 83),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1333 u58 58),Z4682,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6301 u85 85),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R (R Z3074 u58 58) u59 59),(R (R Z7082 u82 82) u83 83),(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨Z544,Z4200,(R Z7713 u89 89),Z544⟩,⟨(R u32 Z1523 32),Z5066,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),Z6726,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7205 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z747,Z4346,Z747,Z747⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5316,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R Z6820 u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3559,Z7364,Z3559,Z3559⟩⟩,⟨⟨Z1119,Z4516,Z1119,Z1119⟩,⟨Z1962,Z5599,Z1962,Z1962⟩,⟨(R Z2782 u114 114),(R (R Z6951 u82 82) u101 101),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3794,(R (R Z7494 u82 82) u83 83),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4080,(R (R (R Z7635 u85 85) u89 89) u101 101),(R Z350 u69 69)⟩,⟨(R (R Z1407 u83 83) u89 89),Z4726,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2177,(R Z6397 u82 82),Z2177,Z2177⟩,⟨(R u57 Z3112 57),(R Z7103 u83 83),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z595,Z4236,(R Z7770 u101 101),Z595⟩,⟨(R u96 Z1561 96),Z5118,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2327,(R Z6750 u82 82),Z2327,Z2327⟩,⟨Z3392,(R Z7237 u85 85),Z3392,Z3392⟩⟩,⟨⟨Z775,Z4390,Z775,Z775⟩,⟨(R (R Z1815 u67 67) u115 115),Z5374,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2467 48),Z6841,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3618,(R (R Z7411 u83 83) u85 85),Z3618,Z3618⟩⟩,⟨⟨Z1161,Z4562,Z1161,Z1161⟩,⟨Z1990,Z5686,Z1990,Z1990⟩,⟨(R Z2835 u115 115),(R (R Z6974 u85 85) u101 101),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3861,(R (R Z7516 u82 82) u89 89),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3974,(R Z7553 u82 82),Z187⟩,⟨(R u32 Z1218 32),Z4606,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2030,Z5841,Z2030,Z2030⟩,⟨Z2885,(R Z7011 u101 101),Z2885,Z2885⟩⟩,⟨⟨Z401,Z4136,(R (R Z7666 u85 85) u101 101),Z401⟩,⟨(R u96 Z1457 96),Z4833,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u123 Z2227 123),(R (R Z6501 u89 89) u101 101),(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3182,Z7133,Z3182,Z3182⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4282,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1606 96),Z5173,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2361 48),(R Z6781 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3452,(R Z7299 u101 101),Z3452,Z3452⟩⟩,⟨⟨Z990,Z4436,Z990,Z990⟩,⟨Z1857,Z5442,Z1857,Z1857⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6889 u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3674,(R Z7443 u89 89),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u5 Z256 5),Z4014,(R (R Z7581 u83 83) u89 89),(R u5 Z256 5)⟩,⟨(R u57 Z1267 57),Z4652,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u112 Z2070 112),Z6081,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),Z7061,(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4172,(R Z7696 u89 89),(R (R Z506 u66 66) u73 73)⟩,⟨Z1489,Z4943,Z1489,Z1489⟩,⟨(R u48 Z2254 48),(R Z6604 u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u123 Z3248 123),Z7166,(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩,⟨⟨Z714,Z4318,Z714,Z714⟩,⟨(R u96 Z1647 96),Z5236,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2402 48),(R (R Z6806 u83 83) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3498,(R Z7334 u85 85),Z3498,Z3498⟩⟩,⟨⟨(R u5 Z1045 5),Z4482,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨Z1925,Z5493,Z1925,Z1925⟩,⟨Z2750,(R Z6932 u82 82),Z2750,Z2750⟩,⟨Z3735,(R Z7463 u101 101),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u5 Z302 5),Z4052,(R (R Z7608 u83 83) u101 101),(R u5 Z302 5)⟩,⟨Z1360,Z4692,Z1360,Z1360⟩,⟨Z2141,(R Z6318 u101 101),Z2141,Z2141⟩,⟨(R u123 (R u122 Z3080 122) 123),(R Z7086 u82 82),(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4210,Z7740,(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1533 32),Z5079,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,(R Z6735 u83 83),Z2295,Z2295⟩,⟨Z3318,(R (R Z7216 u83 83) u89 89),Z3318,Z3318⟩⟩,⟨⟨Z762,Z4354,Z762,Z762⟩,⟨(R Z1759 u114 114),Z5322,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2434 112),(R Z6824 u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3566,(R Z7376 u101 101),Z3566,Z3566⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4530,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1968,Z5609,Z1968,Z1968⟩,⟨Z2795,(R Z6955 u82 82),Z2795,Z2795⟩,⟨Z3823,(R (R (R Z7501 u82 82) u85 85) u89 89),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z374,Z4090,(R (R Z7639 u85 85) u89 89),Z374⟩,⟨(R u32 Z1419 32),Z4736,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u122 Z2181 122),(R (R Z6407 u83 83) u89 89),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨Z3134,(R Z7109 u85 85),Z3134,Z3134⟩⟩,⟨⟨Z606,Z4248,Z7778,Z606⟩,⟨(R u32 Z1574 32),Z5131,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2334,Z6754,Z2334,Z2334⟩,⟨Z3397,(R Z7249 u101 101),Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4398,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1821,Z5389,Z1821,Z1821⟩,⟨(R u112 Z2473 112),Z6850,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3633,(R Z7422 u83 83),Z3633,Z3633⟩⟩,⟨⟨Z1172,Z4570,Z1172,Z1172⟩,⟨Z1999,Z5707,Z1999,Z1999⟩,⟨Z2840,(R Z6981 u85 85),Z2840,Z2840⟩,⟨Z3866,(R (R Z7523 u82 82) u101 101),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3876,(R Z7533 u82 82),Z141⟩,⟨(R (R Z1196 u83 83) u85 85),Z4582,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2013,Z5718,Z2013,Z2013⟩,⟨Z2865,(R Z6988 u89 89),Z2865,Z2865⟩⟩,⟨⟨Z380,Z4106,(R Z7646 u85 85),Z380⟩,⟨(R u32 Z1430 32),Z4752,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2193,(R (R Z6451 u85 85) u89 89),Z2193,Z2193⟩,⟨Z3147,(R Z7114 u85 85),Z3147,Z3147⟩⟩,⟨⟨Z617,Z4260,(R Z7797 u101 101),Z617⟩,⟨(R u32 Z1579 32),Z5143,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2344,(R Z6765 u82 82),Z2344,Z2344⟩,⟨Z3420,Z7256,Z3420,Z3420⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4408,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1834,Z5411,Z1834,Z1834⟩,⟨(R u112 Z2483 112),(R Z6858 u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3642,(R Z7427 u85 85),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3984,(R (R Z7568 u83 83) u85 85),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u96 Z1235 96),Z4622,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),(R Z5977 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2892,Z7027,Z2892,Z2892⟩⟩,⟨⟨Z471,Z4150,(R Z7673 u85 85),Z471⟩,⟨Z1473,Z4861,Z1473,Z1473⟩,⟨(R u123 Z2232 123),(R Z6517 u89 89),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3193,(R Z7145 u101 101),Z3193,Z3193⟩⟩,⟨⟨Z676,Z4292,Z676,Z676⟩,⟨(R u32 Z1630 32),Z5198,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2376 112),(R (R Z6793 u82 82) u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3462,(R Z7311 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z1005,Z4450,Z1005,Z1005⟩,⟨Z1865,Z5456,Z1865,Z1865⟩,⟨Z2674,(R Z6903 u82 82),Z2674,Z2674⟩,⟨Z3684,Z7448,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z267,Z4024,(R Z7590 u83 83),Z267⟩,⟨Z1313,Z4662,Z1313,Z1313⟩,⟨Z2079,Z6143,Z2079,Z2079⟩,⟨(R u123 Z3044 123),(R Z7070 u85 85),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z518,Z4186,(R Z7701 u89 89),Z518⟩,⟨(R (R Z1514 u85 85) u89 89),Z4960,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),(R Z6717 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u123 Z3255 123),(R Z7194 u101 101),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z720,Z4330,Z720,Z720⟩,⟨(R u96 Z1654 96),Z5250,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2407 48),(R Z6811 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3506,(R Z7344 u89 89),Z3506,Z3506⟩⟩,⟨⟨Z1101,Z4496,Z1101,Z1101⟩,⟨Z1936,Z5520,Z1936,Z1936⟩,⟨Z2762,Z6941,Z2762,Z2762⟩,⟨Z3759,Z7478,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z334,Z4062,(R Z7619 u83 83),Z334⟩,⟨Z1377,Z4706,Z1377,Z1377⟩,⟨(R Z2162 u58 58),(R (R Z6357 u82 82) u89 89),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 Z3092 122),(R Z7091 u82 82),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z567,Z4220,Z7750,Z567⟩,⟨(R u96 Z1548 96),Z5093,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2306,(R Z6740 u101 101),Z2306,Z2306⟩,⟨Z3335,(R (R Z7227 u85 85) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z767,Z4368,Z767,Z767⟩,⟨Z1770,Z5346,Z1770,Z1770⟩,⟨(R u48 Z2456 48),(R (R Z6831 u89 89) u101 101),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3595,(R (R Z7399 u82 82) u85 85),Z3595,Z3595⟩⟩,⟨⟨Z1148,Z4542,Z1148,Z1148⟩,⟨(R Z1973 u101 101),Z5627,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨Z2815,(R Z6964 u83 83),Z2815,Z2815⟩,⟨Z3830,(R (R Z7506 u82 82) u85 85),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3880,(R (R Z7541 u82 82) u101 101),Z161⟩,⟨(R u32 Z1203 32),Z4590,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2023,Z5757,Z2023,Z2023⟩,⟨Z2870,Z6996,Z2870,Z2870⟩⟩,⟨⟨Z386,Z4122,(R Z7653 u85 85),Z386⟩,⟨(R u96 Z1444 96),Z4767,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2217,(R (R Z6461 u85 85) u101 101),Z2217,Z2217⟩,⟨(R Z3154 u121 121),(R (R Z7120 u89 89) u101 101),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u5 Z627 5),Z4268,(R Z7804 u101 101),(R u5 Z627 5)⟩,⟨(R u96 Z1599 96),Z5158,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2348,Z6769,Z2348,Z2348⟩,⟨Z3432,(R Z7268 u101 101),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4418,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1845,Z5422,Z1845,Z1845⟩,⟨(R u113 Z2520 113),Z6865,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3649,(R Z7433 u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3994,(R (R Z7572 u83 83) u85 85),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u96 Z1242 96),Z4634,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),Z6005,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 Z2984 122),Z7053,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4158,(R Z7681 u85 85),(R (R Z480 u2 2) u9 9)⟩,⟨Z1480,Z4911,Z1480,Z1480⟩,⟨Z2237,Z6535,Z2237,Z2237⟩,⟨Z3208,(R Z7151 u101 101),Z3208,Z3208⟩⟩,⟨⟨Z695,Z4300,Z695,Z695⟩,⟨(R u32 Z1638 32),Z5213,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2386 112),(R Z6797 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3467,(R Z7323 u83 83),Z3467,Z3467⟩⟩,⟨⟨Z1034,Z4462,Z1034,Z1034⟩,⟨Z1869,Z5464,Z1869,Z1869⟩,⟨(R (R Z2678 u114 114) u115 115),Z6907,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3716,Z7454,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z293,Z4034,(R Z7596 u83 83),Z293⟩,⟨Z1328,Z4674,Z1328,Z1328⟩,⟨Z2110,Z6209,Z2110,Z2110⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),Z7076,(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4194,(R (R Z7707 u89 89) u101 101),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5030,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),(R Z6723 u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7202 u82 82) u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z735,Z4338,Z735,Z735⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5292,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2411 48),(R Z6817 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3531,Z7353,Z3531,Z3531⟩⟩,⟨⟨Z1107,Z4506,Z1107,Z1107⟩,⟨Z1946,Z5558,Z1946,Z1946⟩,⟨Z2776,(R (R Z6948 u82 82) u89 89),Z2776,Z2776⟩,⟨Z3763,(R (R (R Z7489 u82 82) u83 83) u85 85),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4070,(R Z7629 u83 83),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1385 u59 59),Z4716,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨Z2171,(R Z6373 u82 82),Z2171,Z2171⟩,⟨(R u57 Z3106 57),(R (R Z7099 u83 83) u101 101),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z591,Z4230,Z7758,Z591⟩,⟨(R u96 Z1558 96),Z5101,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2315,Z6744,Z2315,Z2315⟩,⟨Z3352,(R Z7232 u85 85),Z3352,Z3352⟩⟩,⟨⟨Z772,Z4382,Z772,Z772⟩,⟨Z1796,Z5364,Z1796,Z1796⟩,⟨(R u48 Z2461 48),(R Z6838 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3615,(R Z7404 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z1155,Z4556,Z1155,Z1155⟩,⟨Z1977,Z5670,Z1977,Z1977⟩,⟨Z2823,(R (R Z6971 u85 85) u89 89),Z2823,Z2823⟩,⟨Z3858,(R (R Z7513 u82 82) u89 89),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3884,(R Z7547 u82 82),Z184⟩,⟨(R u32 Z1212 32),Z4600,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2027 u101 101),Z5801,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2878,Z7005,Z2878,Z2878⟩⟩,⟨⟨Z395,Z4130,(R (R Z7661 u85 85) u101 101),Z395⟩,⟨(R u96 Z1451 96),Z4794,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2224,(R Z6468 u85 85),Z2224,Z2224⟩,⟨(R Z3179 u58 58),Z7128,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z648,Z4276,Z7833,Z648⟩,⟨(R u96 Z1603 96),Z5167,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2352 48),Z6775,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3437,(R Z7294 u83 83),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4430,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1853,Z5434,Z1853,Z1853⟩,⟨Z2646,Z6880,Z2646,Z2646⟩,⟨Z3660,(R Z7437 u89 89),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4006,(R (R Z7578 u83 83) u89 89),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1250,Z4644,Z1250,Z1250⟩,⟨(R u112 Z2064 112),Z6061,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R Z7057 u89 89),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z498,Z4166,(R Z7691 u89 89),Z498⟩,⟨Z1485,Z4929,Z1485,Z1485⟩,⟨(R u48 Z2248 48),(R Z6601 u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3234 u59 59),Z7158,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z704,Z4310,Z704,Z704⟩,⟨(R u96 Z1644 96),Z5222,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2390 112),(R Z6801 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3493,(R Z7328 u83 83),Z3493,Z3493⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4474,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u5 Z1880 5),Z5482,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨Z2734,Z6913,Z2734,Z2734⟩,⟨Z3722,Z7460,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4044,(R Z7601 u83 83),(R Z297 u69 69)⟩,⟨(R u122 Z1349 122),Z4686,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6302 u85 85),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R (R Z3075 u58 58) u59 59),(R (R Z7083 u82 82) u85 85),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z545,Z4202,(R Z7717 u89 89),Z545⟩,⟨(R u32 Z1530 32),Z5071,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),Z6727,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7209 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z748,Z4348,Z748,Z748⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5318,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R (R Z6821 u85 85) u101 101),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3560,Z7369,Z3560,Z3560⟩⟩,⟨⟨Z1121,Z4518,Z1121,Z1121⟩,⟨Z1963,Z5600,Z1963,Z1963⟩,⟨(R Z2783 u114 114),(R Z6952 u82 82),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3799,(R (R Z7495 u82 82) u83 83),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4082,(R (R Z7636 u85 85) u89 89),(R (R Z352 u67 67) u69 69)⟩,⟨Z1413,Z4730,Z1413,Z1413⟩,⟨(R u122 Z2178 122),(R (R Z6401 u83 83) u85 85),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨Z3115,(R Z7106 u83 83),Z3115,Z3115⟩⟩,⟨⟨Z599,Z4238,(R Z7771 u101 101),Z599⟩,⟨Z1570,Z5119,Z1570,Z1570⟩,⟨Z2328,(R Z6751 u83 83),Z2328,Z2328⟩,⟨Z3393,(R Z7238 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z777,Z4392,Z777,Z777⟩,⟨(R (R Z1817 u67 67) u115 115),Z5382,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2469 48),Z6842,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3619,(R (R Z7415 u83 83) u101 101),Z3619,Z3619⟩⟩,⟨⟨Z1163,Z4564,Z1163,Z1163⟩,⟨Z1993,Z5691,Z1993,Z1993⟩,⟨(R Z2836 u115 115),(R Z6975 u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3862,(R (R Z7517 u82 82) u89 89),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3976,(R Z7556 u82 82),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1219 32),Z4610,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2032 48),Z5842,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2887,Z7016,Z2887,Z2887⟩⟩,⟨⟨Z403,Z4138,(R Z7667 u85 85),Z403⟩,⟨(R u96 Z1458 96),Z4847,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2228,(R (R Z6502 u89 89) u101 101),Z2228,Z2228⟩,⟨(R Z3184 u58 58),Z7138,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4284,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1607 96),Z5176,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2362 48),Z6784,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3454,Z7306,Z3454,Z3454⟩⟩,⟨⟨Z991,Z4438,Z991,Z991⟩,⟨Z1858,Z5443,Z1858,Z1858⟩,⟨(R (R Z2652 u50 50) u51 51),Z6892,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3675,Z7444,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u5 Z257 5),Z4016,(R (R Z7582 u83 83) u89 89),(R u5 Z257 5)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4654,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2071 112),Z6111,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),Z7062,(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4174,(R (R Z7697 u89 89) u101 101),(R (R Z507 u66 66) u73 73)⟩,⟨Z1490,Z4944,Z1490,Z1490⟩,⟨(R u48 Z2255 48),(R Z6613 u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u123 Z3249 123),Z7169,(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩,⟨⟨Z715,Z4320,Z715,Z715⟩,⟨(R u96 Z1648 96),Z5237,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),(R (R Z6807 u83 83) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3500,(R (R Z7335 u85 85) u101 101),Z3500,Z3500⟩⟩,⟨⟨(R u5 Z1050 5),Z4484,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨Z1929,Z5498,Z1929,Z1929⟩,⟨Z2754,(R Z6934 u85 85),Z2754,Z2754⟩,⟨Z3737,(R Z7464 u101 101),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z308,Z4054,(R (R Z7611 u83 83) u101 101),Z308⟩,⟨Z1362,Z4694,Z1362,Z1362⟩,⟨Z2145,Z6345,Z2145,Z2145⟩,⟨(R u123 (R u122 Z3081 122) 123),(R (R Z7087 u82 82) u101 101),(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4212,(R Z7741 u101 101),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1534 32),Z5080,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2301,(R Z6736 u85 85),Z2301,Z2301⟩,⟨Z3324,(R Z7217 u83 83),Z3324,Z3324⟩⟩,⟨⟨Z763,Z4358,Z763,Z763⟩,⟨(R (R Z1761 u66 66) u114 114),Z5326,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2435 112),(R Z6825 u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3572,Z7382,Z3572,Z3572⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4534,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1969,Z5611,Z1969,Z1969⟩,⟨Z2796,(R Z6958 u82 82),Z2796,Z2796⟩,⟨Z3826,(R (R Z7502 u82 82) u85 85),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z375,Z4094,(R (R Z7642 u85 85) u89 89),Z375⟩,⟨(R u32 Z1420 32),Z4737,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u122 Z2182 122),(R Z6425 u83 83),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3135,(R (R Z7110 u85 85) u101 101),Z3135,Z3135⟩⟩,⟨⟨Z612,Z4250,Z7781,Z612⟩,⟨(R u32 Z1575 32),Z5133,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2337,Z6755,Z2337,Z2337⟩,⟨Z3399,Z7250,Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4400,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1822,Z5392,Z1822,Z1822⟩,⟨(R u112 Z2474 112),Z6851,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3635,(R (R Z7423 u85 85) u89 89),Z3635,Z3635⟩⟩,⟨⟨Z1173,Z4572,Z1173,Z1173⟩,⟨Z2001,Z5709,Z2001,Z2001⟩,⟨Z2841,(R Z6982 u89 89),Z2841,Z2841⟩,⟨Z3868,(R Z7524 u82 82),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3877,(R Z7534 u82 82),Z158⟩,⟨(R (R Z1197 u83 83) u85 85),Z4584,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2020,Z5724,Z2020,Z2020⟩,⟨Z2866,(R Z6991 u89 89),Z2866,Z2866⟩⟩,⟨⟨Z382,Z4110,(R Z7647 u85 85),Z382⟩,⟨(R u32 Z1431 32),Z4753,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2204,(R (R Z6452 u85 85) u89 89),Z2204,Z2204⟩,⟨Z3151,(R Z7117 u85 85),Z3151,Z3151⟩⟩,⟨⟨Z618,Z4262,(R Z7798 u101 101),Z618⟩,⟨(R u32 Z1580 32),Z5146,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2345 u101 101),(R Z6766 u83 83),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3424,Z7261,Z3424,Z3424⟩⟩,⟨⟨Z894,Z4410,Z894,Z894⟩,⟨Z1840,Z5416,Z1840,Z1840⟩,⟨(R u112 Z2487 112),(R Z6859 u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3644,(R Z7428 u85 85),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3986,(R (R Z7569 u83 83) u85 85),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u96 Z1236 96),Z4624,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),(R Z5981 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7030,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z472,Z4152,(R Z7674 u85 85),Z472⟩,⟨Z1475,Z4871,Z1475,Z1475⟩,⟨Z2233,(R Z6519 u89 89),Z2233,Z2233⟩,⟨(R u122 Z3201 122),(R Z7146 u101 101),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨Z692,Z4294,Z692,Z692⟩,⟨(R u32 Z1631 32),Z5200,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2377 112),(R (R Z6794 u82 82) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3463,(R Z7314 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z1010,Z4452,Z1010,Z1010⟩,⟨Z1866,Z5457,Z1866,Z1866⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6904 u83 83),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3688,Z7449,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z287,Z4026,(R Z7591 u83 83),Z287⟩,⟨Z1315,Z4666,Z1315,Z1315⟩,⟨Z2083,Z6153,Z2083,Z2083⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),Z7073,(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨Z519,Z4188,(R Z7704 u89 89),Z519⟩,⟨(R (R Z1517 u85 85) u89 89),Z4971,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),(R Z6718 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u123 Z3256 123),Z7197,(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨Z721,Z4332,Z721,Z721⟩,⟨(R u96 Z1658 96),Z5256,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),(R Z6812 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3510,(R (R Z7345 u89 89) u101 101),Z3510,Z3510⟩⟩,⟨⟨Z1102,Z4498,Z1102,Z1102⟩,⟨Z1941,Z5530,Z1941,Z1941⟩,⟨Z2768,Z6945,Z2768,Z2768⟩,⟨Z3760,Z7479,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z335,Z4064,(R Z7622 u83 83),Z335⟩,⟨Z1381,Z4708,Z1381,Z1381⟩,⟨(R u122 Z2165 122),(R (R Z6359 u82 82) u89 89),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u122 Z3093 122),(R (R Z7096 u83 83) u89 89),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z587,Z4222,Z7753,Z587⟩,⟨(R u96 Z1549 96),Z5097,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2312,Z6741,Z2312,Z2312⟩,⟨Z3337,(R Z7228 u85 85),Z3337,Z3337⟩⟩,⟨⟨Z768,Z4370,Z768,Z768⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5351,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),(R Z6833 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3596,(R (R Z7400 u82 82) u89 89),Z3596,Z3596⟩⟩,⟨⟨Z1149,Z4546,Z1149,Z1149⟩,⟨(R Z1974 u101 101),Z5631,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z2816,(R Z6965 u83 83),Z2816,Z2816⟩,⟨Z3831,(R (R Z7508 u82 82) u85 85),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3881,(R (R Z7542 u82 82) u101 101),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1206 32),Z4594,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2024 u101 101),Z5759,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2872,Z6997,Z2872,Z2872⟩⟩,⟨⟨Z389,Z4124,(R Z7655 u85 85),Z389⟩,⟨(R u96 Z1445 96),Z4768,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u123 Z2218 123),(R (R Z6462 u85 85) u101 101),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R Z3156 u121 121),(R Z7122 u89 89),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z628,Z4270,(R Z7808 u101 101),Z628⟩,⟨(R u96 Z1600 96),Z5160,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2349 48),Z6770,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3433,(R Z7271 u101 101),Z3433,Z3433⟩⟩,⟨⟨Z941,Z4422,Z941,Z941⟩,⟨Z1850,Z5423,Z1850,Z1850⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z6869,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,⟨Z3651,(R Z7434 u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3996,(R (R Z7573 u83 83) u85 85),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u96 Z1244 96),Z4636,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),Z6035,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 Z2985 122),(R Z7054 u82 82),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4160,(R Z7684 u85 85),(R (R Z483 u2 2) u9 9)⟩,⟨Z1481,Z4922,Z1481,Z1481⟩,⟨Z2242,Z6541,Z2242,Z2242⟩,⟨Z3211,Z7153,Z3211,Z3211⟩⟩,⟨⟨Z697,Z4302,Z697,Z697⟩,⟨(R u32 Z1639 32),Z5215,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2387 112),(R (R Z6798 u82 82) u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3488,(R (R Z7324 u83 83) u101 101),Z3488,Z3488⟩⟩,⟨⟨Z1035,Z4466,Z1035,Z1035⟩,⟨Z1870,Z5473,Z1870,Z1870⟩,⟨(R u113 Z2708 113),(R Z6909 u101 101),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3718,Z7455,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4036,(R (R Z7597 u83 83) u101 101),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1329 u58 58),Z4678,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R Z2130 u121 121),(R Z6245 u85 85),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3052,Z7078,Z3052,Z3052⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4196,(R (R Z7708 u89 89) u101 101),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),Z5055,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),Z6724,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7203 u82 82) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z745,Z4342,Z745,Z745⟩,⟨Z1712,Z5296,Z1712,Z1712⟩,⟨(R u112 Z2428 112),(R (R Z6818 u85 85) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3536,Z7356,Z3536,Z3536⟩⟩,⟨⟨Z1108,Z4510,Z1108,Z1108⟩,⟨Z1948,Z5571,Z1948,Z1948⟩,⟨Z2780,(R Z6949 u82 82),Z2780,Z2780⟩,⟨Z3764,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4074,(R (R Z7633 u85 85) u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨(R u123 Z1396 123),Z4718,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u122 Z2172 122),(R Z6377 u82 82),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3108,(R Z7101 u83 83),Z3108,Z3108⟩⟩,⟨⟨Z593,Z4232,Z7762,Z593⟩,⟨(R u96 Z1559 96),Z5113,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2318,Z6747,Z2318,Z2318⟩,⟨Z3357,(R Z7233 u85 85),Z3357,Z3357⟩⟩,⟨⟨Z773,Z4384,Z773,Z773⟩,⟨(R Z1812 u115 115),Z5365,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2465 48),Z6839,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3616,(R Z7406 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z1159,Z4558,Z1159,Z1159⟩,⟨Z1988,Z5679,Z1988,Z1988⟩,⟨Z2833,(R Z6972 u85 85),Z2833,Z2833⟩,⟨Z3859,(R (R (R Z7514 u82 82) u89 89) u101 101),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3885,(R Z7551 u82 82),Z185⟩,⟨(R u32 Z1215 32),Z4602,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2028,Z5818,Z2028,Z2028⟩,⟨Z2879,(R Z7009 u101 101),Z2879,Z2879⟩⟩,⟨⟨Z398,Z4132,(R (R Z7662 u85 85) u101 101),Z398⟩,⟨(R u96 Z1452 96),Z4802,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u123 Z2225 123),(R Z6489 u85 85),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R Z3180 u58 58),(R Z7129 u101 101),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z654,Z4278,Z654,Z654⟩,⟨(R u96 Z1604 96),Z5170,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2359 48),Z6778,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3439,(R Z7295 u85 85),Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4432,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1854,Z5435,Z1854,Z1854⟩,⟨Z2647,(R Z6887 u82 82),Z2647,Z2647⟩,⟨Z3671,(R Z7438 u89 89),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z4010,(R (R Z7579 u83 83) u89 89),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1255,Z4646,Z1255,Z1255⟩,⟨(R u112 Z2065 112),Z6063,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),Z7059,(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z501,Z4168,(R Z7692 u89 89),Z501⟩,⟨Z1486,Z4931,Z1486,Z1486⟩,⟨(R u48 Z2249 48),(R Z6602 u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3235,Z7159,Z3235,Z3235⟩⟩,⟨⟨Z705,Z4312,Z705,Z705⟩,⟨(R u96 Z1645 96),Z5224,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2399,(R Z6802 u82 82),Z2399,Z2399⟩,⟨Z3495,(R Z7331 u83 83),Z3495,Z3495⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4476,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u5 Z1886 5),Z5483,(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨Z2748,Z6916,Z2748,Z2748⟩,⟨Z3724,(R Z7461 u101 101),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4046,(R Z7604 u83 83),(R (R Z298 u66 66) u69 69)⟩,⟨(R u122 Z1352 122),Z4688,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2136,(R Z6307 u89 89),Z2136,Z2136⟩,⟨(R Z3077 u59 59),(R (R Z7084 u82 82) u89 89),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z548,Z4204,(R Z7726 u89 89),Z548⟩,⟨(R u32 Z1531 32),Z5072,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),Z6732,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7210 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z749,Z4350,Z749,Z749⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5319,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),(R Z6822 u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3563,(R Z7370 u101 101),Z3563,Z3563⟩⟩,⟨⟨Z1137,Z4522,Z1137,Z1137⟩,⟨Z1966,Z5603,Z1966,Z1966⟩,⟨(R Z2785 u114 114),(R Z6953 u82 82),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3813,(R (R Z7497 u82 82) u83 83),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z353,Z4084,(R (R Z7637 u85 85) u89 89),Z353⟩,⟨(R u32 Z1414 32),Z4732,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u122 Z2179 122),(R (R Z6402 u83 83) u85 85),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3121,(R (R Z7107 u85 85) u89 89),Z3121,Z3121⟩⟩,⟨⟨Z600,Z4242,(R Z7775 u101 101),Z600⟩,⟨Z1572,Z5122,Z1572,Z1572⟩,⟨Z2331,(R Z6752 u85 85),Z2331,Z2331⟩,⟨Z3394,(R (R Z7240 u89 89) u101 101),Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4394,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1818,Z5383,Z1818,Z1818⟩,⟨(R u48 Z2471 48),Z6843,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3620,(R Z7416 u83 83),Z3620,Z3620⟩⟩,⟨⟨Z1164,Z4566,Z1164,Z1164⟩,⟨Z1996,Z5701,Z1996,Z1996⟩,⟨(R Z2838 u115 115),(R Z6977 u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3863,(R (R Z7521 u82 82) u89 89),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3978,(R Z7557 u82 82),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1221 32),Z4614,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),Z5846,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2888,Z7017,Z2888,Z2888⟩⟩,⟨⟨Z404,Z4140,(R Z7668 u85 85),Z404⟩,⟨Z1463,Z4850,Z1463,Z1463⟩,⟨(R u123 Z2229 123),(R (R Z6503 u89 89) u101 101),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u122 Z3189 122),Z7139,(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4286,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1608 96),Z5186,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2363 48),(R Z6785 u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3455,(R (R Z7307 u82 82) u83 83),Z3455,Z3455⟩⟩,⟨⟨Z992,Z4442,Z992,Z992⟩,⟨Z1860,Z5446,Z1860,Z1860⟩,⟨Z2671,Z6896,Z2671,Z2671⟩,⟨Z3677,(R Z7445 u101 101),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z261,Z4018,(R (R Z7583 u83 83) u89 89),Z261⟩,⟨Z1307,Z4656,Z1307,Z1307⟩,⟨(R u112 Z2073 112),(R Z6115 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u123 Z3031 123),Z7064,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4178,(R Z7698 u89 89),(R (R Z509 u66 66) u73 73)⟩,⟨Z1502,Z4945,Z1502,Z1502⟩,⟨(R u48 Z2259 48),Z6713,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u123 Z3250 123),(R Z7188 u82 82),(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩,⟨⟨Z716,Z4322,Z716,Z716⟩,⟨(R u96 Z1649 96),Z5239,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),(R Z6808 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3501,(R Z7336 u85 85),Z3501,Z3501⟩⟩,⟨⟨Z1095,Z4486,Z1095,Z1095⟩,⟨Z1930,Z5502,Z1930,Z1930⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6935 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3741,(R Z7467 u101 101),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z309,Z4056,(R Z7613 u83 83),Z309⟩,⟨Z1368,Z4696,Z1368,Z1368⟩,⟨Z2151,Z6347,Z2151,Z2151⟩,⟨(R u123 (R u122 Z3082 122) 123),(R Z7088 u82 82),(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4214,(R Z7743 u101 101),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1535 32),Z5083,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2302,(R Z6737 u89 89),Z2302,Z2302⟩,⟨Z3328,(R Z7220 u83 83),Z3328,Z3328⟩⟩,⟨⟨Z764,Z4362,Z764,Z764⟩,⟨(R (R Z1762 u66 66) u114 114),Z5328,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2436 112),(R Z6828 u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3575,Z7384,Z3575,Z3575⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4536,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1970,Z5617,Z1970,Z1970⟩,⟨Z2797,(R (R Z6959 u83 83) u85 85),Z2797,Z2797⟩,⟨Z3827,(R (R Z7503 u82 82) u85 85),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z377,Z4096,(R Z7643 u85 85),Z377⟩,⟨(R u32 Z1424 32),Z4740,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2184,(R Z6433 u83 83),Z2184,Z2184⟩,⟨Z3139,(R Z7111 u85 85),Z3139,Z3139⟩⟩,⟨⟨Z613,Z4254,Z7782,Z613⟩,⟨(R u32 Z1576 32),Z5136,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2340,Z6758,Z2340,Z2340⟩,⟨Z3413,Z7251,Z3413,Z3413⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4402,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1826,Z5396,Z1826,Z1826⟩,⟨(R u112 Z2477 112),Z6852,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3637,(R Z7424 u85 85),Z3637,Z3637⟩⟩,⟨⟨Z1184,Z4574,Z1184,Z1184⟩,⟨Z2002,Z5713,Z2002,Z2002⟩,⟨Z2861,(R (R Z6984 u89 89) u101 101),Z2861,Z2861⟩,⟨Z3873,(R Z7525 u82 82),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3878,(R (R Z7539 u82 82) u101 101),Z159⟩,⟨(R (R Z1200 u83 83) u85 85),Z4586,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2021,Z5725,Z2021,Z2021⟩,⟨Z2867,(R Z6993 u101 101),Z2867,Z2867⟩⟩,⟨⟨Z383,Z4114,(R Z7648 u85 85),Z383⟩,⟨(R u32 Z1432 32),Z4755,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2212 u59 59),(R Z6453 u85 85),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R Z3152 u121 121),(R Z7118 u89 89),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z621,Z4264,(R Z7799 u101 101),Z621⟩,⟨(R u32 Z1581 32),Z5150,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2346 u101 101),(R Z6767 u85 85),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3427,(R Z7265 u101 101),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4414,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1843,Z5420,Z1843,Z1843⟩,⟨(R u113 Z2516 113),Z6863,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3645,(R Z7429 u85 85),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3988,(R (R (R Z7570 u83 83) u85 85) u101 101),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u96 Z1238 96),Z4626,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),(R Z5987 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 (R u49 Z2911 49) 57),Z7044,(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z475,Z4154,(R Z7677 u85 85),Z475⟩,⟨Z1477,Z4875,Z1477,Z1477⟩,⟨(R u123 Z2234 123),(R Z6529 u89 89),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨(R u122 Z3202 122),(R Z7147 u101 101),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z693,Z4296,Z693,Z693⟩,⟨(R u32 Z1632 32),Z5202,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2378 112),(R (R Z6795 u82 82) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3464,(R Z7316 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z1014,Z4454,Z1014,Z1014⟩,⟨Z1867,Z5458,Z1867,Z1867⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6905 u85 85),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3708,Z7452,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z288,Z4028,(R Z7592 u83 83),Z288⟩,⟨Z1321,Z4668,Z1321,Z1321⟩,⟨Z2084,Z6155,Z2084,Z2084⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),(R Z7074 u101 101),(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨Z522,Z4190,(R (R Z7705 u89 89) u101 101),Z522⟩,⟨(R (R Z1518 u85 85) u89 89),Z4996,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),(R Z6719 u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3261,Z7198,Z3261,Z3261⟩⟩,⟨⟨Z723,Z4334,Z723,Z723⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5275,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2409 48),(R Z6813 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3515,(R Z7347 u89 89),Z3515,Z3515⟩⟩,⟨⟨Z1104,Z4500,Z1104,Z1104⟩,⟨Z1943,Z5531,Z1943,Z1943⟩,⟨Z2774,(R (R Z6946 u82 82) u83 83),Z2774,Z2774⟩,⟨Z3761,Z7482,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z336,Z4066,(R Z7623 u83 83),Z336⟩,⟨(R Z1382 u59 59),Z4710,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R u122 Z2168 122),(R Z6361 u82 82),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z3094 122),(R Z7097 u83 83),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z588,Z4226,Z7754,Z588⟩,⟨(R u96 Z1556 96),Z5098,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2313,Z6742,Z2313,Z2313⟩,⟨Z3339,(R (R Z7230 u85 85) u101 101),Z3339,Z3339⟩⟩,⟨⟨Z770,Z4374,Z770,Z770⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5361,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2458 48),(R Z6834 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3613,(R Z7401 u82 82),Z3613,Z3613⟩⟩,⟨⟨Z1151,Z4550,Z1151,Z1151⟩,⟨(R Z1975 u101 101),Z5646,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨Z2821,(R Z6966 u83 83),Z2821,Z2821⟩,⟨Z3832,(R (R Z7511 u82 82) u85 85),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3882,(R (R Z7545 u82 82) u101 101),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1209 32),Z4596,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2025 u101 101),Z5797,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2873,Z7000,Z2873,Z2873⟩⟩,⟨⟨Z391,Z4126,(R Z7659 u85 85),Z391⟩,⟨(R u96 Z1446 96),Z4782,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2219,(R Z6465 u85 85),Z2219,Z2219⟩,⟨(R Z3157 u121 121),(R Z7123 u89 89),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z634,Z4272,(R Z7811 u101 101),Z634⟩,⟨(R u96 Z1601 96),Z5163,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),(R Z6771 u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3434,Z7283,Z3434,Z3434⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4426,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1851,Z5430,Z1851,Z1851⟩,⟨Z2628,Z6870,Z2628,Z2628⟩,⟨Z3654,(R Z7435 u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3998,(R (R Z7574 u83 83) u85 85),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u96 Z1245 96),Z4638,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2058 112),(R Z6045 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 Z2988 122),(R Z7055 u83 83),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4162,(R Z7688 u89 89),(R (R Z484 u2 2) u9 9)⟩,⟨Z1483,Z4923,Z1483,Z1483⟩,⟨(R u48 Z2243 48),Z6549,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3232 u59 59),Z7154,(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩,⟨⟨Z702,Z4306,Z702,Z702⟩,⟨(R u32 Z1642 32),Z5216,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2388 112),(R Z6799 u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3489,(R Z7325 u83 83),Z3489,Z3489⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4468,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1873,Z5480,Z1873,Z1873⟩,⟨(R u113 Z2712 113),Z6911,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3719,Z7456,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4038,(R Z7599 u83 83),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1330 u58 58),Z4680,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6293 u82 82),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R (R Z3073 u58 58) u59 59),Z7081,(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4198,(R (R Z7711 u89 89) u101 101),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),Z5061,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),Z6725,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7204 u82 82) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z746,Z4344,Z746,Z746⟩,⟨Z1723,Z5312,Z1723,Z1723⟩,⟨(R u112 Z2429 112),(R Z6819 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3540,(R Z7362 u101 101),Z3540,Z3540⟩⟩,⟨⟨Z1114,Z4514,Z1114,Z1114⟩,⟨Z1950,Z5597,Z1950,Z1950⟩,⟨(R Z2781 u114 114),(R Z6950 u82 82),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3793,(R (R Z7491 u82 82) u83 83),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4078,(R (R Z7634 u85 85) u89 89),(R (R Z349 u67 67) u69 69)⟩,⟨(R u123 Z1405 123),Z4722,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u122 Z2176 122),(R Z6381 u82 82),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3109,(R Z7102 u83 83),Z3109,Z3109⟩⟩,⟨⟨Z594,Z4234,(R Z7769 u101 101),Z594⟩,⟨(R u96 Z1560 96),Z5114,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2319,Z6749,Z2319,Z2319⟩,⟨Z3359,(R Z7234 u85 85),Z3359,Z3359⟩⟩,⟨⟨Z774,Z4386,Z774,Z774⟩,⟨(R (R Z1814 u67 67) u115 115),Z5372,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2466 48),(R Z6840 u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3617,(R Z7410 u82 82),Z3617,Z3617⟩⟩,⟨⟨Z1160,Z4560,Z1160,Z1160⟩,⟨Z1989,Z5685,Z1989,Z1989⟩,⟨(R Z2834 u115 115),(R Z6973 u85 85),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3860,(R (R Z7515 u82 82) u89 89),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3886,(R Z7552 u82 82),Z186⟩,⟨(R u32 Z1216 32),Z4604,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2029 u101 101),Z5822,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2882,(R Z7010 u101 101),Z2882,Z2882⟩⟩,⟨⟨Z400,Z4134,(R (R Z7663 u85 85) u101 101),Z400⟩,⟨(R u96 Z1456 96),Z4812,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2226,(R Z6494 u89 89),Z2226,Z2226⟩,⟨(R Z3181 u58 58),Z7132,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z660,Z4280,Z660,Z660⟩,⟨(R u96 Z1605 96),Z5171,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2360 48),(R Z6780 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3451,Z7298,Z3451,Z3451⟩⟩,⟨⟨Z989,Z4434,Z989,Z989⟩,⟨Z1856,Z5438,Z1856,Z1856⟩,⟨Z2648,(R Z6888 u83 83),Z2648,Z2648⟩,⟨Z3672,(R Z7439 u89 89),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z247,Z4012,(R (R (R Z7580 u83 83) u89 89) u101 101),Z247⟩,⟨(R u57 Z1261 57),Z4650,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u112 Z2067 112),Z6065,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7060 u101 101),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z504,Z4170,(R Z7693 u89 89),Z504⟩,⟨Z1488,Z4937,Z1488,Z1488⟩,⟨(R u48 Z2253 48),(R Z6603 u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3236 u59 59),Z7163,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z707,Z4314,Z707,Z707⟩,⟨(R u96 Z1646 96),Z5233,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2401,(R Z6805 u82 82),Z2401,Z2401⟩,⟨Z3496,(R (R Z7332 u85 85) u89 89),Z3496,Z3496⟩⟩,⟨⟨Z1044,Z4478,Z1044,Z1044⟩,⟨Z1924,Z5487,Z1924,Z1924⟩,⟨Z2749,Z6928,Z2749,Z2749⟩,⟨Z3733,(R Z7462 u101 101),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z300,Z4050,(R (R Z7605 u83 83) u101 101),Z300⟩,⟨(R (R Z1354 u82 82) u89 89),Z4690,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2138,Z6315,Z2138,Z2138⟩,⟨(R Z3078 u58 58),(R Z7085 u82 82),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z557,Z4206,Z7736,Z557⟩,⟨(R u32 Z1532 32),Z5073,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2292,(R Z6734 u82 82),Z2292,Z2292⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7215 u83 83) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z761,Z4352,Z761,Z761⟩,⟨Z1749,Z5321,Z1749,Z1749⟩,⟨(R u112 Z2433 112),(R Z6823 u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3564,(R Z7373 u101 101),Z3564,Z3564⟩⟩,⟨⟨Z1141,Z4526,Z1141,Z1141⟩,⟨Z1967,Z5607,Z1967,Z1967⟩,⟨Z2787,(R Z6954 u82 82),Z2787,Z2787⟩,⟨Z3821,(R (R Z7500 u82 82) u83 83),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z354,Z4086,(R (R Z7638 u85 85) u89 89),Z354⟩,⟨(R u32 Z1418 32),Z4734,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2180,(R (R Z6405 u83 83) u89 89),Z2180,Z2180⟩,⟨Z3133,(R Z7108 u85 85),Z3133,Z3133⟩⟩,⟨⟨Z605,Z4246,Z7777,Z605⟩,⟨(R u32 Z1573 32),Z5129,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2333,(R Z6753 u89 89),Z2333,Z2333⟩,⟨Z3395,Z7248,Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4396,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1820,Z5385,Z1820,Z1820⟩,⟨(R u112 Z2472 112),Z6844,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3632,(R Z7419 u83 83),Z3632,Z3632⟩⟩,⟨⟨Z1167,Z4568,Z1167,Z1167⟩,⟨Z1998,Z5703,Z1998,Z1998⟩,⟨(R Z2839 u115 115),(R Z6978 u85 85),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3864,(R Z7522 u82 82),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3980,(R Z7560 u82 82),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1229 96),Z4616,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),Z5955,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2890,Z7022,Z2890,Z2890⟩⟩,⟨⟨Z405,Z4142,(R Z7669 u85 85),Z405⟩,⟨Z1466,Z4851,Z1466,Z1466⟩,⟨Z2230,(R (R Z6504 u89 89) u101 101),Z2230,Z2230⟩,⟨(R u122 Z3190 122),Z7140,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4288,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1628 32),Z5192,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2364 48),Z6787,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3456,(R (R Z7308 u82 82) u85 85),Z3456,Z3456⟩⟩,⟨⟨Z993,Z4444,Z993,Z993⟩,⟨Z1863,Z5453,Z1863,Z1863⟩,⟨Z2672,Z6897,Z2672,Z2672⟩,⟨Z3680,Z7446,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z262,Z4020,(R (R Z7584 u83 83) u89 89),Z262⟩,⟨Z1309,Z4658,Z1309,Z1309⟩,⟨(R u112 Z2074 112),(R Z6121 u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u123 Z3032 123),Z7067,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4182,(R Z7699 u89 89),(R (R Z510 u66 66) u73 73)⟩,⟨Z1508,Z4946,Z1508,Z1508⟩,⟨(R u48 Z2260 48),Z6714,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3252,(R Z7190 u85 85),Z3252,Z3252⟩⟩,⟨⟨Z718,Z4326,Z718,Z718⟩,⟨(R u96 Z1650 96),Z5241,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),(R Z6809 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3503,(R Z7339 u85 85),Z3503,Z3503⟩⟩,⟨⟨Z1099,Z4490,Z1099,Z1099⟩,⟨Z1931,Z5511,Z1931,Z1931⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6938 u101 101),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3756,Z7473,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z310,Z4058,(R Z7617 u83 83),Z310⟩,⟨Z1371,Z4698,Z1371,Z1371⟩,⟨(R Z2159 u58 58),(R (R Z6349 u82 82) u83 83),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u123 Z3086 123),(R Z7089 u82 82),(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4216,(R Z7747 u101 101),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1546 96),Z5089,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2303,Z6738,Z2303,Z2303⟩,⟨Z3331,(R Z7221 u83 83),Z3331,Z3331⟩⟩,⟨⟨Z765,Z4364,Z765,Z765⟩,⟨(R (R Z1763 u66 66) u114 114),Z5335,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2437 112),(R Z6829 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3589,Z7388,Z3589,Z3589⟩⟩,⟨⟨(R Z1145 u85 85),Z4538,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z1971 u101 101),Z5620,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2807,(R (R Z6960 u83 83) u89 89),Z2807,Z2807⟩,⟨Z3828,(R (R (R Z7504 u82 82) u85 85) u101 101),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z378,Z4098,(R (R Z7644 u85 85) u101 101),Z378⟩,⟨(R u32 Z1425 32),Z4743,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2189,(R (R Z6449 u85 85) u89 89),Z2189,Z2189⟩,⟨Z3141,(R Z7112 u85 85),Z3141,Z3141⟩⟩,⟨⟨Z614,Z4256,Z7783,Z614⟩,⟨(R u32 Z1577 32),Z5139,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2342 u101 101),Z6760,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3417,Z7252,Z3417,Z3417⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4404,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1827,Z5398,Z1827,Z1827⟩,⟨(R u112 Z2478 112),(R Z6856 u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3639,(R Z7425 u85 85),Z3639,Z3639⟩⟩,⟨⟨Z1194,Z4576,Z1194,Z1194⟩,⟨Z2009,Z5716,Z2009,Z2009⟩,⟨Z2862,(R Z6986 u89 89),Z2862,Z2862⟩,⟨Z3874,(R Z7526 u82 82),Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p46301 ok46301)
